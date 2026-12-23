import Canon.Other.Proofs.Lemmas.Category.GradedProjective
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.Factor
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.TensorLocal
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Finiteness.Bilinear

/-!
# The Grothendieck group of a tensor product of graded algebras

Over a field, let the homogeneous parts of `A` and `B` be finite dimensional and bounded below,
and let all their indecomposable projectives be absolutely local. Every indecomposable projective
over `A ⊗ B` is then a shift of some `X ⊠ Y`, in an essentially unique way, and the outer tensor
product is an isomorphism of Grothendieck groups.

## Main statements

* `Canon.GradedProjective.exists_iso_boxObj`: indecomposables are shifts of `X ⊠ Y`.
* `Canon.GradedProjective.exists_shift_iso_of_boxObj_iso`: the factors are unique up to shifts.
* `Canon.GradedProjective.bijective_tensorHom`: `K₀(A) ⊗ K₀(B) ≅ K₀(A ⊗ B)`.
-/

noncomputable section

namespace Canon

open CategoryTheory TensorProduct

open scoped Classical

variable {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}

lemma tensorPiece_bddBelow (hA : ∃ b, ∀ n < b, 𝒜 n = ⊥) (hB : ∃ b, ∀ n < b, ℬ n = ⊥) :
    ∃ b, ∀ n < b, tensorPiece 𝒜 ℬ n = ⊥ := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine ⟨a + b, fun n hn => (tensorPiece_le fun i x y hx hy => ?_).antisymm bot_le⟩
  rcases lt_or_ge i a with h | h
  · rw [ha i h, Submodule.mem_bot] at hx
    simp [hx]
  · rw [hb (n - i) (by omega), Submodule.mem_bot] at hy
    simp [hy]

lemma tensorPiece_fg (hA : ∀ n, (𝒜 n).FG) (hA' : ∃ b, ∀ n < b, 𝒜 n = ⊥) (hB : ∀ n, (ℬ n).FG)
    (hB' : ∃ b, ∀ n < b, ℬ n = ⊥) (n : ℤ) : (tensorPiece 𝒜 ℬ n).FG := by
  obtain ⟨a, ha⟩ := hA'
  obtain ⟨b, hb⟩ := hB'
  rw [show tensorPiece 𝒜 ℬ n = ⨆ i ∈ Finset.Icc a (n - b),
      Submodule.map₂ (TensorProduct.mk k A B) (𝒜 i) (ℬ (n - i)) from
    le_antisymm (iSup_le fun i => ?_) (iSup₂_le fun i _ => le_iSup_of_le i le_rfl)]
  · exact Submodule.fg_biSup _ _ fun i _ => Submodule.FG.map₂ _ (hA i) (hB (n - i))
  · by_cases hi : i ∈ Finset.Icc a (n - b)
    · exact le_iSup₂_of_le i hi le_rfl
    · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
      rcases hi with hi | hi
      · simp [ha i hi]
      · simp [hb (n - i) (by omega)]

namespace GradedProjective

variable [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]
variable (hfA : ∀ n, (𝒜 n).FG) (hbA : ∃ b, ∀ n < b, 𝒜 n = ⊥) (hfB : ∀ n, (ℬ n).FG)
  (hbB : ∃ b, ∀ n < b, ℬ n = ⊥)
  (hA : ∀ X : GradedProjective 𝒜, IsLocalRing (End X) → IsAbsolutelyLocal X)
  (hB : ∀ Y : GradedProjective ℬ, IsLocalRing (End Y) → IsAbsolutelyLocal Y)

include hfA hbA hfB hbB hA hB in
/-- An indecomposable module over `A ⊗ B` is a shift of the product of indecomposables. -/
theorem exists_iso_boxObj (Z : GradedProjective (tensorPiece 𝒜 ℬ)) (hZ : IsLocalRing (End Z)) :
    ∃ (X : GradedProjective 𝒜) (Y : GradedProjective ℬ) (n : ℤ), IsLocalRing (End X) ∧
      IsLocalRing (End Y) ∧ Nonempty ((shift n).obj (boxObj X Y) ≅ Z) := by
  set φ := NonUnitalAlgHom.id k (A ⊗[k] B)
  let P : GradedProjective (tensorPiece 𝒜 ℬ) := boxObj (free (𝒜 := 𝒜) 0) (free (𝒜 := ℬ) 0)
  let f : ∀ j : Z.index, Z ⟶ (shift (Z.deg j)).obj P := fun j =>
    homMk (Matrix.of fun r _ => Z.idem r j)
      (fun r p => by
        show Z.idem r j ∈ tensorPiece 𝒜 ℬ (Z.deg r - (0 + 0 + Z.deg j))
        simpa using Z.idem_mem r j)
      (Matrix.ext fun r p => (Matrix.mul_apply).trans
        ((Matrix.mul_apply (M := Z.idem) (N := Z.idem)).symm.trans
          (congrFun (congrFun Z.idem_mul_idem r) j)))
      (Matrix.ext fun r p => by
        show ∑ _q : Unit × Unit, Z.idem r j * (1 : A ⊗[k] B) = Z.idem r j
        simp)
  let g : ∀ j : Z.index, (shift (Z.deg j)).obj P ⟶ Z := fun j =>
    homMk (Matrix.of fun _ s => Z.idem j s)
      (fun p s => by
        show Z.idem j s ∈ tensorPiece 𝒜 ℬ (0 + 0 + Z.deg j - Z.deg s)
        simpa using Z.idem_mem j s)
      (Matrix.ext fun p s => by
        show ∑ _q : Unit × Unit, (1 : A ⊗[k] B) * Z.idem j s = Z.idem j s
        simp)
      (Matrix.ext fun p s => (Matrix.mul_apply).trans
        ((Matrix.mul_apply (M := Z.idem) (N := Z.idem)).symm.trans
          (congrFun (congrFun Z.idem_mul_idem j) s)))
  have hsum : ∑ j, f j ≫ g j = 𝟙 Z := hom_ext <| Matrix.ext fun r s => by
    rw [show matrix (∑ j, f j ≫ g j) = ∑ j, matrix (f j ≫ g j) from map_sum (matrixHom Z Z) _ _,
      Matrix.sum_apply, matrix_id]
    conv_rhs => rw [← Z.idem_mul_idem, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    show ∑ _p : Unit × Unit, Z.idem r j * Z.idem j s = _
    simp
  obtain ⟨j, -, hj⟩ := exists_isUnit_of_sum_eq_id Finset.univ f g hsum
  set a := inv (f j ≫ g j) ≫ f j with ha_def
  have hab : a ≫ g j = 𝟙 Z := by rw [Category.assoc, IsIso.inv_hom_id]
  obtain ⟨m, U, s, r, -, -, hrs, hU, -⟩ := exists_local_decomposition hfA (free (𝒜 := 𝒜) 0)
  obtain ⟨m', V, s', r', -, -, hrs', hV, -⟩ := exists_local_decomposition hfB (free (𝒜 := ℬ) 0)
  have hone : ∑ t : Fin m × Fin m', boxHom (r t.1) (r' t.2) ≫ boxHom (s t.1) (s' t.2) = 𝟙 P := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun t _ => ?_).trans
      ((map_sum (pairMapLeft φ (fun _ _ _ _ ha hb => tmul_mem_tensorPiece ha hb)
        (𝟙 (free (𝒜 := ℬ) 0))) (fun t => r t ≫ s t) Finset.univ).symm.trans (by rw [hrs]; rfl))
    rw [← hrs']
    exact (Finset.sum_congr rfl fun u _ => (pairMap_comp φ _ _ _ _ _).symm).trans
      (map_sum (pairMapRight φ (fun _ _ _ _ ha hb => tmul_mem_tensorPiece ha hb) (r t ≫ s t))
        (fun u => r' u ≫ s' u) Finset.univ).symm
  obtain ⟨t, -, ht⟩ := exists_isUnit_of_sum_eq_id Finset.univ
    (Y := fun t : Fin m × Fin m' => (shift (Z.deg j)).obj (boxObj (U t.1) (V t.2)))
    (fun t => a ≫ (shift _).map (boxHom (r t.1) (r' t.2)))
    (fun t => (shift _).map (boxHom (s t.1) (s' t.2)) ≫ g j)
    (by
      simp only [Category.assoc]
      rw [← Preadditive.comp_sum]
      simp only [← Category.assoc (((shift (Z.deg j)).map _)), ← Functor.map_comp]
      rw [← Preadditive.sum_comp, ← Functor.map_sum, hone, CategoryTheory.Functor.map_id,
        Category.id_comp, hab])
  have hloc : IsAbsolutelyLocal ((shift (Z.deg j)).obj (boxObj (U t.1) (V t.2))) :=
    (isAbsolutelyLocal_boxObj hfA hbA hbB (hA _ (hU t.1)) (hB _ (hV t.2))).shift _
  have := hloc.isLocalRing
  obtain ⟨e⟩ := nonempty_iso_of_retract
    (inv ((a ≫ (shift _).map (boxHom (r t.1) (r' t.2))) ≫
      (shift _).map (boxHom (s t.1) (s' t.2)) ≫ g j) ≫
        a ≫ (shift (Z.deg j)).map (boxHom (r t.1) (r' t.2)))
    ((shift (Z.deg j)).map (boxHom (s t.1) (s' t.2)) ≫ g j)
    (by rw [Category.assoc, IsIso.inv_hom_id]) (one_ne_zero (α := End Z))
  exact ⟨_, _, _, hU t.1, hV t.2, ⟨e.symm⟩⟩

/-- The powers of a pair of endomorphisms of degree zero. -/
lemma matrix_boxMap_pow_succ {X : GradedProjective 𝒜} {Y : GradedProjective ℬ}
    {M : Matrix X.index X.index A} {N : Matrix Y.index Y.index B} (hM : M ∈ endPiece X 0)
    (hN : N ∈ endPiece Y (-0)) (m : ℕ) :
    matrix (boxMap hM hN ^ (m + 1)) =
      pairMatrix (NonUnitalAlgHom.id k (A ⊗[k] B)) (M ^ (m + 1)) (N ^ (m + 1)) := by
  induction m with
  | zero => simp only [zero_add, pow_one]; rfl
  | succ m ih =>
    rw [pow_succ, End.mul_def, matrix_comp, ih, pow_succ' M (m + 1), pow_succ' N (m + 1)]
    exact pairMatrix_mul _ _ _ _ _

include hfA hbA hbB in
/-- A pair of endomorphisms of opposite degrees that is invertible on `X ⊠ Y` has degree zero and
invertible components. -/
lemma isUnit_of_isUnit_boxMap {X : GradedProjective 𝒜} {Y : GradedProjective ℬ}
    (hX : IsAbsolutelyLocal X) (hY : IsAbsolutelyLocal Y) {d : ℤ}
    {M : Matrix X.index X.index A} {N : Matrix Y.index Y.index B} (hM : M ∈ endPiece X d)
    (hN : N ∈ endPiece Y (-d)) (hu : IsUnit (boxMap hM hN)) :
    d = 0 ∧ (∀ h : M ∈ endPiece X 0, IsUnit (endMk M h)) ∧
      ∀ h : N ∈ endPiece Y 0, IsUnit (endMk N h) := by
  have := (isAbsolutelyLocal_boxObj hfA hbA hbB hX hY).isLocalRing
  have hno : ¬IsNilpotent (boxMap hM hN) := fun h => h.not_isUnit hu
  obtain rfl : d = 0 := by
    by_contra hd
    obtain ⟨m, hm⟩ := exists_radicalSpan_pow (Y := Y) hfA hbA hbB hX
    refine hno ⟨m, ?_⟩
    have h : boxMap hM hN ∈ radicalSpan X Y :=
      Submodule.subset_span ⟨d, M, N, ⟨hM, fun h => absurd h hd⟩, hN, rfl⟩
    simpa [hm] using Submodule.pow_mem_pow _ h m
  have key : ∀ m, M ^ (m + 1) = 0 ∨ N ^ (m + 1) = 0 → False := fun m h => by
    refine hno ⟨m + 1, hom_ext ?_⟩
    rw [matrix_boxMap_pow_succ]
    rcases h with h | h <;> simp [h] <;> rfl
  refine ⟨rfl, fun h => (hX.isUnit_or_isNilpotent _).resolve_right fun hnil => ?_,
    fun h => (hY.isUnit_or_isNilpotent _).resolve_right fun hnil => ?_⟩
  · obtain ⟨m, hm⟩ := (isNilpotent_matrix_iff _).2 hnil
    exact key m (.inl ((pow_succ M m).trans (mul_eq_zero_of_left hm M)))
  · obtain ⟨m, hm⟩ := (isNilpotent_matrix_iff _).2 hnil
    exact key m (.inr ((pow_succ N m).trans (mul_eq_zero_of_left hm N)))

/-- A module of which a product of maps of opposite degrees is invertible is a shift of the one
they pass through. -/
lemma exists_shift_iso_of_isUnit_mul {X X' : GradedProjective 𝒜} (hX : IsAbsolutelyLocal X)
    (hX' : IsAbsolutelyLocal X') {d : ℤ} {M : Matrix X.index X'.index A}
    {M' : Matrix X'.index X.index A} (hM : M ∈ homPiece X X' d) (hM' : M' ∈ homPiece X' X (-d))
    (h : M * M' ∈ endPiece X 0) (hu : IsUnit (endMk _ h)) :
    ∃ a, Nonempty ((shift a).obj X ≅ X') := by
  obtain ⟨u, hu⟩ := hu
  let s : X ⟶ (shift (-d)).obj X' :=
    homMk (X := X) (Y := (shift (-d)).obj X') M
      (fun i j => by
        show M i j ∈ 𝒜 (X.deg i - (X'.deg j + -d))
        convert hM.1 i j using 2
        ring) hM.2.1 hM.2.2
  let r : (shift (-d)).obj X' ⟶ X :=
    homMk (X := (shift (-d)).obj X') (Y := X) M'
      (fun i j => by
        show M' i j ∈ 𝒜 (X'.deg i + -d - X.deg j)
        convert hM'.1 i j using 2
        ring) hM'.2.1 hM'.2.2
  have hsr : s ≫ r = (u : End X) := hu ▸ hom_ext rfl
  have := (hX'.shift (-d)).isLocalRing
  obtain ⟨e⟩ := nonempty_iso_of_retract (End.asHom ↑u⁻¹ ≫ s) r
    (by rw [Category.assoc, hsr]; exact u.mul_inv) hX.1
  exact ⟨d, ⟨(shift d).mapIso e ≪≫ shiftShiftIso X' (-d) d 0 (by ring) ≪≫ shiftZeroIso X'⟩⟩

include hfA hbA hbB in
/-- The factors of an indecomposable over `A ⊗ B` are unique up to shifts. -/
theorem exists_shift_iso_of_boxObj_iso {X X' : GradedProjective 𝒜} {Y Y' : GradedProjective ℬ}
    (hX : IsAbsolutelyLocal X) (hY : IsAbsolutelyLocal Y)
    (hX' : IsAbsolutelyLocal X') (hY' : IsAbsolutelyLocal Y') {n : ℤ}
    (e : (shift n).obj (boxObj X Y) ≅ boxObj X' Y') :
    (∃ a, Nonempty ((shift a).obj X ≅ X')) ∧ ∃ a, Nonempty ((shift a).obj Y ≅ Y') := by
  set φ := NonUnitalAlgHom.id k (A ⊗[k] B)
  let F : Matrix (X.index × Y.index) (X'.index × Y'.index) (A ⊗[k] B) :=
    matrix (X := (shift n).obj (boxObj X Y)) (Y := boxObj X' Y') e.hom
  let G : Matrix (X'.index × Y'.index) (X.index × Y.index) (A ⊗[k] B) :=
    matrix (X := boxObj X' Y') (Y := (shift n).obj (boxObj X Y)) e.inv
  have hF : F ∈ homPiece (boxObj X Y) (boxObj X' Y') n :=
    ⟨fun i j => by
      show F i j ∈ tensorPiece 𝒜 ℬ
        (X.deg i.1 + Y.deg i.2 - (X'.deg j.1 + Y'.deg j.2) + n)
      convert matrix_mem e.hom i j using 2
      show _ = X.deg i.1 + Y.deg i.2 + n - (X'.deg j.1 + Y'.deg j.2)
      ring, idem_mul_matrix e.hom, matrix_mul_idem e.hom⟩
  have hG : G ∈ homPiece (boxObj X' Y') (boxObj X Y) (-n) :=
    ⟨fun i j => by
      show G i j ∈ tensorPiece 𝒜 ℬ
        (X'.deg i.1 + Y'.deg i.2 - (X.deg j.1 + Y.deg j.2) + -n)
      convert matrix_mem e.inv i j using 2
      show _ = X'.deg i.1 + Y'.deg i.2 - (X.deg j.1 + Y.deg j.2 + n)
      ring, idem_mul_matrix e.inv, matrix_mul_idem e.inv⟩
  have := (isAbsolutelyLocal_boxObj hfA hbA hbB hX hY).isLocalRing
  set S : Set (End (boxObj X Y)) := {H | ∃ (d d' : ℤ) (M : Matrix X.index X'.index A)
    (M' : Matrix X'.index X.index A) (N : Matrix Y.index Y'.index B)
    (N' : Matrix Y'.index Y.index B) (hM : M ∈ homPiece X X' d) (hM' : M' ∈ homPiece X' X d')
    (hN : N ∈ homPiece Y Y' (n - d)) (hN' : N' ∈ homPiece Y' Y (-n - d')),
    boxMap (mul_mem_homPiece hM hM')
      (show N * N' ∈ endPiece Y (-(d + d')) by
        convert mul_mem_homPiece hN hN' using 2
        ring) = H}
  have h1 : (1 : End (boxObj X Y)) ∈ Submodule.span k S := by
    let mat : End (boxObj X Y) →ₗ[k]
        Matrix (X.index × Y.index) (X.index × Y.index) (A ⊗[k] B) :=
      { toFun := fun G => matrix G
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h : F * G ∈ (Submodule.span k S).map mat := by
      rw [Submodule.map_span]
      have h' := Submodule.apply_mem_map₂
        (LinearMap.mk₂ k (fun (F : Matrix (X.index × Y.index) (X'.index × Y'.index) (A ⊗[k] B))
            (G : Matrix (X'.index × Y'.index) (X.index × Y.index) (A ⊗[k] B)) => F * G)
          (fun _ _ _ => Matrix.add_mul _ _ _) (fun _ _ _ => Matrix.smul_mul _ _ _)
          (fun _ _ _ => Matrix.mul_add _ _ _) (fun _ _ _ => Matrix.mul_smul _ _ _))
        (mem_span_pairMatrix hF) (mem_span_pairMatrix hG)
      rw [Submodule.map₂_span_span] at h'
      refine Submodule.span_mono ?_ h'
      rintro _ ⟨_, ⟨d, M, hM, N, hN, rfl⟩, _, ⟨d', M', hM', N', hN', rfl⟩, rfl⟩
      exact ⟨_, ⟨d, d', M, M', N, N', hM, hM', hN, hN', rfl⟩, (pairMatrix_mul _ _ _ _ _).symm⟩
    obtain ⟨H, hH, he⟩ := h
    have hFG : F * G = pairMatrix φ X.idem Y.idem := congrArg matrix e.hom_inv_id
    exact (hom_ext (he.trans hFG) : H = 1) ▸ hH
  obtain ⟨H, ⟨d, d', M, M', N, N', hM, hM', hN, hN', rfl⟩, hu⟩ := exists_isUnit_of_mem_span h1
  obtain ⟨hd, huM, huN⟩ := isUnit_of_isUnit_boxMap hfA hbA hbB hX hY _ _ hu
  obtain rfl : d' = -d := by omega
  refine ⟨exists_shift_iso_of_isUnit_mul hX hX' hM hM' _
      (huM (hd ▸ mul_mem_homPiece hM hM')),
    exists_shift_iso_of_isUnit_mul hY hY' hN ?_ _ (huN ?_)⟩
  · convert hN' using 2
    ring
  · convert mul_mem_homPiece hN hN' using 2
    ring

include hfA hbA hfB hbB hA hB in
/-- The outer tensor product is an isomorphism `K₀(A) ⊗ K₀(B) ≅ K₀(A ⊗ B)`. -/
theorem bijective_tensorHom : Function.Bijective (K0.tensorHom 𝒜 ℬ) := by
  constructor
  · obtain ⟨s, hU, hneU, hsU⟩ := exists_local_representatives hfA
    obtain ⟨t, hV, hneV, hsV⟩ := exists_local_representatives hfB
    let b := (Module.Basis.mk (linearIndependent_of hfA hbA (fun a => hA _ (hU a)) hneU)
      hsU.ge).tensorProduct
        (Module.Basis.mk (linearIndependent_of hfB hbB (fun a => hB _ (hV a)) hneV) hsV.ge)
    have hb : ∀ p, K0.tensorHom 𝒜 ℬ (b p) = K0.of (boxObj p.1.1 p.2.1) := fun p => by
      simp only [b, Module.Basis.tensorProduct_apply', Module.Basis.mk_apply]
      exact K0.tensorHom_tmul _ _ _ _
    have hind : LinearIndependent (LaurentPolynomial ℤ) fun p => K0.tensorHom 𝒜 ℬ (b p) := by
      simp only [hb]
      refine linearIndependent_of (tensorPiece_fg hfA hbA hfB hbB) (tensorPiece_bddBelow hbA hbB)
        (fun p => isAbsolutelyLocal_boxObj hfA hbA hbB (hA _ (hU p.1)) (hB _ (hV p.2)))
        fun p q n he => ?_
      obtain ⟨⟨a, hea⟩, a', hea'⟩ := exists_shift_iso_of_boxObj_iso hfA hbA hbB
        (hA _ (hU p.1)) (hB _ (hV p.2)) (hA _ (hU q.1)) (hB _ (hV q.2)) he.some
      exact Prod.ext (hneU _ _ a hea) (hneV _ _ a' hea')
    rw [show K0.tensorHom 𝒜 ℬ = Finsupp.linearCombination _ (fun p => K0.tensorHom 𝒜 ℬ (b p)) ∘ₗ
        b.repr.toLinearMap from b.ext fun p => by simp]
    exact (linearIndependent_iff_injective_finsuppLinearCombination.1 hind).comp b.repr.injective
  · rw [← LinearMap.range_eq_top]
    refine span_local_eq_top (tensorPiece_fg hfA hbA hfB hbB) _ fun Z hZ => ?_
    obtain ⟨X, Y, n, -, -, ⟨e⟩⟩ := exists_iso_boxObj hfA hbA hfB hbB hA hB Z hZ
    refine ⟨(LaurentPolynomial.T n : LaurentPolynomial ℤ) •
      (K0.of X ⊗ₜ[LaurentPolynomial ℤ] K0.of Y), ?_⟩
    rw [map_smul, K0.tensorHom_tmul, K0.T_smul_of]
    exact K0.of_eq_of_iso e

end GradedProjective

end Canon

end
