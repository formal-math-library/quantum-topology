import Canon.Comodule.Forgetful
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.DerivedGeometry.Representation.CharacterLine

/-!
# Inverse matrices up to a character

Let `A` be the functions on a monoid that is the open part of a group where a character `g` is not
zero. The matrix of a representation has an inverse over `A` up to a power of `g`. So a
representation has a dual up to a character.

## Main definitions and results

* `FDComod.characterObj`: the line of a character.
* `FDComod.IsComatrix.exists_inverse`: the inverse matrix.
* `FDComod.pairingOfMatrix`, `FDComod.copairingOfMatrix`,
  `FDComod.whiskerLeft_copairingOfMatrix`: the duality.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory

universe u

noncomputable section

namespace FDComod

section Lines

variable {k A : Type u} [Field k] [CommRing A] [Bialgebra k A]

/-- The representation on a line through a group-like function. -/
abbrev characterObj (g : A) (hg : IsGroupLikeElem k g) : FDComod k A where
  toComod := (DerivedGeometry.characterLine g hg 0).toComod
  isFinite := inferInstanceAs (Module.Finite k k)

/-- The line of a product. -/
def characterObjMul {g g' : A} (hg : IsGroupLikeElem k g) (hg' : IsGroupLikeElem k g') :
    characterObj g hg ⊗ characterObj g' hg' ≅ characterObj (g * g') (hg.mul hg') :=
  isoOfLinearEquiv (M := characterObj g hg ⊗ characterObj g' hg')
    (N := characterObj (g * g') (hg.mul hg')) (TensorProduct.lid k k)
    (TensorProduct.ext' fun x y => by
      change _ = (TensorProduct.lid k k).toLinearMap.rTensor A
        (mulTensor k k k A ((x ⊗ₜ[k] g) ⊗ₜ[k] (y ⊗ₜ[k] g')))
      rw [mulTensor_tmul]
      rfl)

variable {d : ℕ} {c c' : Fin d → Fin d → A} {g : A}

/-- Two representations with inverse matrices up to a character have a pairing with values in its
line. -/
def pairingOfMatrix (hg : IsGroupLikeElem k g) (hc : IsComatrix (k := k) c)
    (hc' : IsComatrix (k := k) c') (h : ∀ i j, ∑ a, c a i * c' a j = if i = j then g else 0) :
    ofMatrix c hc ⊗ ofMatrix c' hc' ⟶ characterObj g hg :=
  ofHom (M := ofMatrix c hc ⊗ ofMatrix c' hc') (N := characterObj g hg) (evLin k d) (by
    apply ext_single_tmul_single
    intro i j
    refine Eq.trans ?_
      (congrArg ((evLin k d).rTensor A) (tensor_ofMatrix_coact c c' hc hc' i j)).symm
    rw [LinearMap.comp_apply, evLin_single_tmul_single]
    simp only [map_sum, LinearMap.rTensor_tmul, evLin_single_tmul_single]
    change (if i = j then (1 : k) else 0) ⊗ₜ[k] g = _
    simp only [TensorProduct.ite_tmul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← TensorProduct.tmul_sum, h]
    split_ifs <;> simp)

/-- The dual vector of the pairing. -/
def copairingOfMatrix (hg : IsGroupLikeElem k g) (hc : IsComatrix (k := k) c)
    (hc' : IsComatrix (k := k) c') (h : ∀ a b, ∑ i, c a i * c' b i = if a = b then g else 0) :
    characterObj g hg ⟶ ofMatrix c hc ⊗ ofMatrix c' hc' :=
  ofHom (M := characterObj g hg) (N := ofMatrix c hc ⊗ ofMatrix c' hc')
    (LinearMap.toSpanSingleton k _ (coevVec k d)) (by
      apply LinearMap.ext_ring
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply_one, coevVec,
        map_sum]
      refine (Finset.sum_congr rfl fun x _ => tensor_ofMatrix_coact c c' hc hc' x x).trans ?_
      change _ = (LinearMap.toSpanSingleton k _ (coevVec k d)).rTensor A ((1 : k) ⊗ₜ[k] g)
      rw [LinearMap.rTensor_tmul, LinearMap.toSpanSingleton_apply_one, coevVec, Finset.sum_comm,
        TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      simp only [← TensorProduct.tmul_sum, h, TensorProduct.tmul_ite,
        Finset.sum_ite_eq, Finset.mem_univ, if_true])

/-- The pairing and its dual vector exchange a representation and the line. -/
theorem whiskerLeft_copairingOfMatrix (hg : IsGroupLikeElem k g) (hc : IsComatrix (k := k) c)
    (hc' : IsComatrix (k := k) c') (h : ∀ i j, ∑ a, c a i * c' a j = if i = j then g else 0)
    (h' : ∀ a b, ∑ i, c' a i * c b i = if a = b then g else 0) :
    ofMatrix c hc ◁ copairingOfMatrix hg hc' hc h' ≫ (α_ _ _ _).inv ≫
      pairingOfMatrix hg hc hc' h ▷ ofMatrix c hc = flip _ _ := by
  apply hom_ext
  change (evLin k d).rTensor (Fin d → k) ∘ₗ
      (TensorProduct.assoc k (Fin d → k) (Fin d → k) (Fin d → k)).symm.toLinearMap ∘ₗ
        (LinearMap.toSpanSingleton k _ (coevVec k d)).lTensor (Fin d → k) =
    (TensorProduct.comm k (Fin d → k) k).toLinearMap
  apply ext_single_tmul_one
  intro j
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply,
    one_smul, coevVec, TensorProduct.tmul_sum, map_sum, LinearEquiv.coe_coe,
    TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, evLin_single_tmul_single,
    TensorProduct.comm_tmul, TensorProduct.ite_tmul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end Lines

section Images

variable {k A B : Type u} [Field k] [CommRing A] [Bialgebra k A] [CommRing B] [Bialgebra k B]
  {i : A →ₐc[k] B} {d : ℕ} {c : Fin d → Fin d → A}

/-- A matrix is that of a representation if its image under an injective map of bialgebras is. -/
theorem IsComatrix.of_map (hi : Function.Injective i)
    (hc : IsComatrix (k := k) fun p q => i (c p q)) : IsComatrix (k := k) c := by
  refine ⟨fun p q => ?_, fun p q => ?_⟩
  · refine TensorProduct.map_injective_of_flat_flat (i : A →ₐ[k] B).toLinearMap
      (i : A →ₐ[k] B).toLinearMap hi hi ?_
    refine (CoalgHomClass.map_comp_comul_apply i (c p q)).trans ((hc.1 p q).trans ?_)
    rw [map_sum]
    rfl
  · exact (CoalgHomClass.counit_comp_apply i (c p q)).symm.trans (hc.2 p q)

/-- The image of the matrix of a representation. -/
theorem IsComatrix.map (hc : IsComatrix (k := k) c) :
    IsComatrix (k := k) fun p q => i (c p q) := by
  refine ⟨fun p q => ?_, fun p q => ?_⟩
  · refine (CoalgHomClass.map_comp_comul_apply i (c p q)).symm.trans ?_
    rw [hc.1, map_sum]
    rfl
  · exact (CoalgHomClass.counit_comp_apply i (c p q)).trans (hc.2 p q)

/-- The matrix of the product with a character. -/
theorem IsComatrix.mul_right {g : A} (hc : IsComatrix (k := k) c)
    (hg : IsGroupLikeElem k g) : IsComatrix (k := k) fun p q => c p q * g := by
  refine ⟨fun p q => ?_, fun p q => ?_⟩
  · rw [Bialgebra.comul_mul, hc.1, hg.comul_eq_tmul_self, Finset.sum_mul]
    simp
  · rw [Bialgebra.counit_mul, hc.2, hg.counit_eq_one, mul_one]

end Images

section Inverse

variable {k A H : Type u} [Field k] [CommRing A] [Bialgebra k A] [CommRing H]
  [HopfAlgebra k H] {i : A →ₐc[k] H} {d : ℕ} {c : Fin d → Fin d → A} {g : A}

/-- Finitely many functions on the group are fractions with one denominator. -/
theorem exists_forall_map_eq {ι : Type*} [Fintype ι]
    (hloc : ∀ h : H, ∃ (n : ℕ) (a : A), i a = h * i g ^ n) (h : ι → H) :
    ∃ (n : ℕ) (a : ι → A), ∀ l, i (a l) = h l * i (g ^ n) := by
  choose N a ha using fun l => hloc (h l)
  refine ⟨∑ l, N l, fun l => a l * g ^ (∑ l, N l - N l), fun l => ?_⟩
  rw [map_mul, ha, map_pow, map_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel'
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))]

/-- **Every matrix has an inverse up to a power of the character.** -/
theorem IsComatrix.exists_inverse (hc : IsComatrix (k := k) c) (hi : Function.Injective i)
    (hg : IsGroupLikeElem k g) (hloc : ∀ h : H, ∃ (n : ℕ) (a : A), i a = h * i g ^ n) :
    ∃ (n : ℕ) (c' : Fin d → Fin d → A), IsComatrix (k := k) c' ∧
      (∀ p q, ∑ a, c a p * c' a q = if p = q then g ^ n else 0) ∧
        ∀ a b, ∑ p, c' a p * c b p = if a = b then g ^ n else 0 := by
  obtain ⟨n, c', hc'⟩ := exists_forall_map_eq hloc fun p : Fin d × Fin d =>
    HopfAlgebra.antipode k (i (c p.2 p.1))
  have hH : IsComatrix (k := k) fun p q => i (c p q) := hc.map
  refine ⟨n, fun p q => c' (p, q), .of_map hi ?_, fun p q => hi ?_, fun p q => hi ?_⟩
  · simp only [hc']
    exact hH.transpose_antipode.mul_right (hg.pow.map i)
  · rw [map_sum, Finset.sum_congr rfl fun a _ => show i (c a p * c' (a, q)) =
      HopfAlgebra.antipode k (i (c q a)) * i (c a p) * i (g ^ n) by rw [map_mul, hc']; ring,
      ← Finset.sum_mul, hH.sum_antipode_mul]
    simp [apply_ite i, eq_comm]
  · rw [map_sum, Finset.sum_congr rfl fun a _ => show i (c' (p, a) * c q a) =
      i (c q a) * HopfAlgebra.antipode k (i (c a p)) * i (g ^ n) by rw [map_mul, hc']; ring,
      ← Finset.sum_mul, hH.sum_mul_antipode]
    simp [apply_ite i, eq_comm]

end Inverse

end FDComod
