import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilySum

/-!
# The translation exchanges the two roots

Where `s` is invertible the windows at `0` and `s` split the window of `tᵃ (t - s)ᶜ`, and the
translation carries the sum of a lattice at `0` and one at `s` to the sum with the two lattices
exchanged at the opposite parameter.

## Main definitions

* `LanglandsSatake.slotRootSplit`: the splitting at the two roots, on the slots.

## Main results

* `LanglandsSatake.familySumAmbient_productTranslation`: the square, given the matrices.
* `LanglandsSatake.exists_inverse_slotRootSplit`: the splitting is invertible.
* `LanglandsSatake.familySumAmbient_slotRootSplit_exchange`: the exchange.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian Polynomial Matrix

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- A root splitting commutes with a change of rings. -/
theorem rootSplit_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n a c M : ℕ) (s : R)
    (r q : R[X]) :
    (rootSplit n a c M s r q).map φ = rootSplit n a c M (φ s) (r.map φ) (q.map φ) := by
  have hm : ((X ^ a) ^ 2 * ((X - C s) ^ c) ^ 2 : R[X]).Monic :=
    ((monic_X_pow a).pow 2).mul (((monic_X_sub_C s).pow c).pow 2)
  have hB : ∀ p : R[X], ((p • (1 : Matrix (Fin n) (Fin n) R[X]))).map (Polynomial.map φ) =
      p.map φ • (1 : Matrix (Fin n) (Fin n) S[X]) := fun p => by
    ext i j
    simp [Matrix.one_apply, apply_ite (Polynomial.map φ)]
  rw [rootSplit, rootSplit, Matrix.map_mul, Matrix.fromBlocks_map, windowTranslation_map, map_neg]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _),
      Matrix.map_zero _ (map_zero _)]
  · rw [windowSplit, windowSplit]
    ext (i | i) j
    · rw [Matrix.map_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inl,
        ← Matrix.map_apply (f := φ), ← windowMatrix_map φ hm, hB]
      simp [Polynomial.map_mul, Polynomial.map_pow]
    · rw [Matrix.map_apply, Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inr,
        ← Matrix.map_apply (f := φ), ← windowMatrix_map φ hm, hB]
      simp [Polynomial.map_mul, Polynomial.map_pow]

/-- Multipliers at the roots commute with a change of rings. -/
theorem IsRootMultiplier.map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {a c : ℕ}
    {s : R} {r q : R[X]} (h : IsRootMultiplier a c s r q) :
    IsRootMultiplier a c (φ s) (r.map φ) (q.map φ) := by
  refine ⟨?_, ?_⟩
  · simpa [Polynomial.map_mul, Polynomial.map_pow] using Polynomial.map_dvd φ h.1
  · simpa [Polynomial.map_mul, Polynomial.map_pow] using Polynomial.map_dvd φ h.2

/-- The root splitting is invertible. -/
theorem exists_inverse_rootSplit {R : Type*} [CommRing R] (n : ℕ) {a c : ℕ} {s : R}
    (hs : IsUnit s) {r q : R[X]} (h : IsRootMultiplier a c s r q) {M : ℕ}
    (hM : 2 * (a + c) = M) :
    ∃ D : Matrix (Fin n × Fin M) (Fin n × Fin (2 * a) ⊕ Fin n × Fin (2 * c)) R,
      rootSplit n a c M s r q * D = 1 ∧ D * rootSplit n a c M s r q = 1 := by
  nontriviality R
  subst hM
  have hf : ((X ^ a : R[X]) ^ 2).Monic := (monic_X_pow a).pow 2
  have hh : (((X - C s) ^ c : R[X]) ^ 2).Monic := ((monic_X_sub_C s).pow c).pow 2
  have hfd : ((X ^ a : R[X]) ^ 2).natDegree = 2 * a := by
    rw [(monic_X_pow a).natDegree_pow, natDegree_X_pow]
  have hhd : (((X - C s) ^ c : R[X]) ^ 2).natDegree = 2 * c := by
    rw [((monic_X_sub_C s).pow c).natDegree_pow, (monic_X_sub_C s).natDegree_pow,
      natDegree_X_sub_C, mul_one]
  have hd : ((X ^ a : R[X]) ^ 2 * ((X - C s) ^ c) ^ 2).natDegree = 2 * (a + c) := by
    rw [hf.natDegree_mul hh, hfd, hhd, Nat.mul_add]
  have hco : IsCoprime ((X ^ a : R[X]) ^ 2) (((X - C s) ^ c) ^ 2) := by
    obtain ⟨u, hu⟩ := hs.exists_right_inv
    have h1 : C s * C u = 1 := by rw [← C_mul, hu, C_1]
    exact IsCoprime.pow (IsCoprime.pow ⟨C u, -C u, by linear_combination h1⟩)
  have hp : (X ^ a) ^ 2 ∣ r * (X - C s) ^ c * (r * (X - C s) ^ c * ((X - C s) ^ c) ^ 2) - 1 :=
    h.1.trans ⟨r * ((X - C s) ^ c) ^ 2 + 1, by ring⟩
  have hq : ((X - C s) ^ c) ^ 2 ∣ q * X ^ a * (q * X ^ a * (X ^ a) ^ 2) - 1 :=
    h.2.trans ⟨q * (X ^ a) ^ 2 + 1, by ring⟩
  let W := windowTranslation n (2 * c) (-s)
  let W' := windowTranslation n (2 * c) s
  have hW : W * W' = 1 := by
    rw [windowTranslation_mul, add_neg_cancel, windowTranslation_zero]
  have hW' : W' * W = 1 := windowTranslation_mul_neg s
  refine ⟨windowSplitInv n (2 * a) (2 * c) (2 * (a + c)) ((X ^ a) ^ 2) (((X - C s) ^ c) ^ 2)
    (r * (X - C s) ^ c) (q * X ^ a) * Matrix.fromBlocks 1 0 0 W', ?_, ?_⟩
  · rw [rootSplit, Matrix.mul_assoc, ← Matrix.mul_assoc (windowSplit n _ _ _ _ _ _ _),
      windowSplit_mul_inv hf hfd hh hhd hd hp hq, Matrix.one_mul, Matrix.fromBlocks_multiply]
    simp [W', W, hW, Matrix.fromBlocks_one]
  · rw [rootSplit, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.fromBlocks _ _ _ W'),
      Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [show W' * windowTranslation n (2 * c) (-s) = 1 from hW', Matrix.fromBlocks_one,
      Matrix.one_mul, windowSplitInv_mul hf hfd hh hhd hd hco hp hq]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {a b c : ℕ} {R : Type u} [CommRing R] [Algebra k R]

/-- The splitting at the roots `0` and `s`, on the slots. -/
def slotRootSplit (a c b : ℕ) (s : R) (r q : R[X]) (j : Fin ρ.count) :
    Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j b) R :=
  (rootSplit (ρ.size j) a c (2 * b) s r q).submatrix
    (Equiv.sumCongr Equiv.ulift Equiv.ulift) Equiv.ulift

omit [Algebra k R] in
/-- The splitting on the slots is invertible. -/
theorem exists_inverse_slotRootSplit {s : R} (hs : IsUnit s) {r q : R[X]}
    (h : IsRootMultiplier a c s r q) (hb : a + c = b) (j : Fin ρ.count) :
    ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j a ⊕ ρ.Slots j c) R,
      slotRootSplit ρ a c b s r q j * D = 1 ∧ D * slotRootSplit ρ a c b s r q j = 1 := by
  obtain ⟨D, h1, h2⟩ := exists_inverse_rootSplit (ρ.size j) hs h (M := 2 * b) (by rw [hb])
  refine ⟨D.submatrix Equiv.ulift (Equiv.sumCongr Equiv.ulift Equiv.ulift), ?_, ?_⟩
  · rw [slotRootSplit, Matrix.submatrix_mul_equiv, h1, Matrix.submatrix_one_equiv]
  · rw [slotRootSplit, Matrix.submatrix_mul_equiv, h2, Matrix.submatrix_one_equiv]

/-- Exchanging the summands exchanges the blocks. -/
theorem splitEquations_submatrix_swap {A ι κ ν : Type u} [CommRing A] [Fintype ν]
    (M : Matrix (κ ⊕ ι) ν A) (N₁ : Submodule A (ι → A)) (N₂ : Submodule A (κ → A)) :
    splitEquations (M.submatrix Sum.swap id) N₁ N₂ = splitEquations M N₂ N₁ := by
  ext v
  simp only [mem_splitEquations]
  exact and_comm

/-- A translated sum is the sum in translated coordinates. -/
theorem comap_splitEquations {A ι κ ν : Type u} [CommRing A] [Fintype ν]
    (M : Matrix (ι ⊕ κ) ν A) (W : Matrix ν ν A) (N₁ : Submodule A (ι → A))
    (N₂ : Submodule A (κ → A)) :
    (splitEquations M N₁ N₂).comap W.mulVecLin = splitEquations (M * W) N₁ N₂ := by
  ext v
  simp [mem_splitEquations, Matrix.mulVec_mulVec]

variable {σ : R →ₐ[k] R} {s : R} (hσ : σ.comp σ = AlgHom.id k R) (hs : σ s = -s)
  (P : ∀ j, Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j b) R)
  (hP : ∀ j, ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j a ⊕ ρ.Slots j c) R, P j * D = 1)
  (Q : ∀ j, Matrix (ρ.Slots j c ⊕ ρ.Slots j a) (ρ.Slots j b) R)
  (hQ : ∀ j, ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j c ⊕ ρ.Slots j a) R, Q j * D = 1)

/-- **The square of the translation and two families of sums.** -/
theorem familySumAmbient_productTranslation
    (h : ∀ j, P j * slotTranslation ρ b s j = ((Q j).map σ).submatrix Sum.swap id) :
    familySumAmbient ρ P hP ≫ (productTranslation ρ b hσ hs).hom =
      prod.map (prod.lift prod.snd prod.fst) (baseMap k σ) ≫ familySumAmbient ρ Q hQ := by
  refine Limits.prod.hom_ext (latticeAmbient_hom_ext ρ fun j => ?_) ?_
  swap
  · rw [Category.assoc, productTranslation_snd, ← Category.assoc, familySumAmbient_snd,
      Category.assoc, familySumAmbient_snd, prod.map_snd]
  have e : (productTranslation ρ b hσ hs).hom ≫ prod.fst ≫ latticeProj ρ b j =
      prod.map (latticeProj ρ b j) (𝟙 _) ≫ matrixImageHom (slotTranslationGraph ρ b s j)
        (exists_rightInverse_squareRows (slotTranslation_rightInverse ρ b s j)) ≫ prod.fst := by
    have hf := congrArg (· ≫ prod.fst) (productTranslation_factor ρ b hσ hs j)
    simpa only [Category.assoc, prod.map_fst, prod.lift_fst] using hf
  simp only [Category.assoc]
  rw [e]
  let X₂ := (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R
  refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra k A)
      (N₁ : Submodule A (ρ.Slots j a → A)) (N₂ : Submodule A (ρ.Slots j c → A)),
        IsPointOf (x ≫ (prod.fst ≫ prod.fst ≫ latticeProj ρ a j : X₂ ⟶ _).left) N₁ ∧
          IsPointOf (x ≫ (prod.fst ≫ prod.snd ≫ latticeProj ρ c j : X₂ ⟶ _).left) N₂)
    (fun y => exists_nhd_isPointOf _ _ y) ?_
  rintro A x ⟨i, N₁, N₂, h₁, h₂⟩
  let p : Spec A ⟶ (baseOver k R).left := x ≫ (prod.snd : X₂ ⟶ _).left
  let _ : Algebra R A := (Spec.preimage p).hom.toAlgebra
  have hp : p = Spec.map (CommRingCat.ofHom (algebraMap R A)) := (Spec.map_preimage p).symm
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq' <|
    congrArg CommRingCat.Hom.hom (Spec.map_injective (a₁ := CommRingCat.ofHom (algebraMap k A))
      (a₂ := CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom (algebraMap R A)) (by
        rw [Spec.map_comp, ← hp]
        exact h₁.comp_hom.symm.trans ((comp_left_comp_hom _ x).trans
          (comp_left_comp_hom (prod.snd : X₂ ⟶ _) x).symm)))
  -- the left value
  have hl : IsPointOf (x ≫ (familySumAmbient ρ P hP ≫ prod.fst ≫ latticeProj ρ b j).left)
      (splitEquations ((P j).map (algebraMap R A)) N₁ N₂) := by
    have := isPointOf_familySumAmbient ρ P hP j (g := 𝟙 X₂) (x := x) (A := A) (N₁ := N₁)
      (N₂ := N₂) (by rw [Category.id_comp]; exact hp) (by rwa [Category.id_comp])
      (by rwa [Category.id_comp])
    rwa [Category.id_comp] at this
  have hl' := isPointOf_matrixImageHom (k := k) (slotTranslationGraph ρ b s j)
    (exists_rightInverse_squareRows (slotTranslation_rightInverse ρ b s j))
    (x := x ≫ (familySumAmbient ρ P hP ≫ prod.map (latticeProj ρ b j) (𝟙 _)).left)
    (by rw [point_comp, Category.assoc, prod.map_snd, Category.comp_id, familySumAmbient_snd]
        exact hp)
    (by rw [point_comp, Category.assoc, prod.map_fst]; exact hl)
  rw [point_comp, squareRows_map, matrixImage_squareRows, comap_splitEquations, ← Matrix.map_mul,
    h j, ← Matrix.submatrix_map, splitEquations_submatrix_swap, Matrix.map_map] at hl'
  simp only [Category.assoc] at hl'
  refine hl'.unique ?_
  -- the right value, with the algebra twisted by the involution
  let g : X₂ ⟶ (ρ.latticeAmbient c k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R :=
    prod.map (prod.lift prod.snd prod.fst) (baseMap k σ)
  have hr := @isPointOf_familySumAmbient k H _ _ _ ρ c b a R _ _ Q hQ j A _ _
    ((algebraMap R A).comp σ.toRingHom).toAlgebra
    (@IsScalarTower.of_algebraMap_eq' k R A _ _ _ _ ((algebraMap R A).comp σ.toRingHom).toAlgebra _
        (by
      rw [IsScalarTower.algebraMap_eq k R A]
      exact (congrArg ((algebraMap R A).comp ·) σ.comp_algebraMap).symm))
    X₂ g x (by
      rw [prod.map_snd, Over.comp_left, ← Category.assoc]
      refine (congrArg (· ≫ _) hp).trans ?_
      exact (Spec.map_comp _ _).symm) N₂ N₁
    (by rwa [prod.map_fst_assoc, prod.lift_fst_assoc])
    (by rwa [prod.map_fst_assoc, prod.lift_snd_assoc])
  exact hr

omit [Algebra k R] in
/-- The splitting on the slots, translated. -/
theorem slotRootSplit_mul_translation (hsu : IsUnit s) (hb : a + c = b) {r q r' q' : R[X]}
    (h : IsRootMultiplier a c s r q) (h' : IsRootMultiplier c a (-s) r' q') (j : Fin ρ.count) :
    slotRootSplit ρ a c b s r q j * slotTranslation ρ b s j =
      (slotRootSplit ρ c a b (-s) r' q' j).submatrix Sum.swap id := by
  rw [slotRootSplit, slotTranslation, Matrix.submatrix_mul_equiv,
    rootSplit_mul_translation hsu (by rw [hb]) h h']
  ext (i | i) l <;> rfl

/-- **The exchange.** Over parameters where `s` is invertible the translation carries the sums at
`0` and `s` to those at `0` and `-s` with the lattices exchanged. -/
theorem familySumAmbient_slotRootSplit_exchange (hsu : IsUnit s) (hb : a + c = b)
    {r q r' q' : R[X]} (h : IsRootMultiplier a c s r q) (h' : IsRootMultiplier c a s r' q') :
    familySumAmbient ρ (slotRootSplit ρ a c b s r q)
        (fun j => (exists_inverse_slotRootSplit ρ hsu h hb j).imp fun _ e => e.1) ≫
          (productTranslation ρ b hσ hs).hom =
      prod.map (prod.lift prod.snd prod.fst) (baseMap k σ) ≫
        familySumAmbient ρ (slotRootSplit ρ c a b s r' q')
          (fun j => (exists_inverse_slotRootSplit ρ hsu h' (by omega) j).imp fun _ e => e.1) := by
  have h'' : IsRootMultiplier c a (-s) (r'.map σ.toRingHom) (q'.map σ.toRingHom) := by
    simpa [hs] using h'.map σ.toRingHom
  refine familySumAmbient_productTranslation ρ hσ hs _ _ _ _ fun j => ?_
  rw [slotRootSplit_mul_translation ρ hsu hb h h'' j]
  congr 1
  rw [slotRootSplit, slotRootSplit, ← Matrix.submatrix_map]
  refine congrArg (fun M => Matrix.submatrix M _ _) ?_
  rw [← hs]
  exact (rootSplit_map σ.toRingHom _ _ _ _ s r' q').symm

end SatakePackage.LanglandsSatake

end
