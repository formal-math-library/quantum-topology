import Canon.Lemmas.MainEquivalence.Parabolic.Generation
import Canon.Lemmas.SatakeTheory.Parabolic.Levi

/-!
# Functions on the unipotent part of a parabolic subgroup

Let `v` be a vector of weight `χ` in a representation `V`, killed by the roots of the unipotent part
`N` of a parabolic subgroup, and let `ξ` be the coordinate of `v`.  If `χ` is not orthogonal to the
roots of `N`, the matrix coefficients `n ↦ ξ (n w)` generate the functions on `N`.

## Main results

* `FDComod.coeffMap_mem_grading`: matrix coefficients are homogeneous under conjugation.
* `SatakeTheory.Parabolic.adjoin_coeffMap_eq_top`: they generate the functions on `N`.
* `SatakeTheory.Parabolic.exists_mem_pow_mk_eq`: homogeneous polynomials of high degree suffice.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic WithConv
open Multiplicative (ofAdd)
open scoped TensorProduct

namespace FDComod

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {R : Type u} [CommRing R] [Algebra k R]
  (V : FDComod k H) {χ μ : X} {ξ : V →ₗ[k] k} {w : V}

/-- A point of the torus on the right multiplies the matrix coefficients of a weight vector. -/
theorem pointHom_mul_torusPoint (hw : w ∈ weightSpace φ V μ)
    (ξ : V →ₗ[k] k) (g : Points k H R) (t : Multiplicative X →* R) :
    pointHom (g * torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t) (coeffMap V ξ w) =
      pointHom g (coeffMap V ξ w) * t (ofAdd μ) := by
  let L : V.carrier ⊗[k] AddMonoidAlgebra k X →ₗ[k] R :=
    TensorProduct.lift (LinearMap.compr₂ ((LinearMap.mul k R).compl₂
      (AddMonoidAlgebra.lift k R X t).toLinearMap ∘ₗ (pointHom g).toLinearMap ∘ₗ coeffMap V ξ)
        LinearMap.id)
  have h : ∀ s : V.carrier ⊗[k] H, Algebra.TensorProduct.lift (pointHom g)
      (pointHom (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t)) (fun _ _ => Commute.all _ _)
      ((coeffMap V ξ).rTensor H s) = L (φ.toCoalgHom.toLinearMap.lTensor V s) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x a => simp [L]; rfl
  rw [pointHom_mul, comul_coeffMap, h, mem_weightSpace.1 hw]
  simp [L]

variable (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ weightSpace φ V ν, ξ x = 0)
include hξ

/-- The restriction to the torus of the matrix coefficients of a functional of one weight. -/
theorem apply_coeffMap_of_forall (w : V) :
    φ (coeffMap V ξ w) = ξ w • AddMonoidAlgebra.single χ 1 := by
  obtain ⟨f, hf, rfl⟩ := exists_finsupp_weight φ V w
  have key : ∀ ν, ∀ x ∈ weightSpace φ V ν,
      φ (coeffMap V ξ x) = ξ x • AddMonoidAlgebra.single ν 1 := fun ν x hx => by
    have h : ∀ s : V.carrier ⊗[k] H, φ (TensorProduct.lid k H (ξ.rTensor H s)) =
        TensorProduct.lid k _ (ξ.rTensor _ (φ.toCoalgHom.toLinearMap.lTensor V s)) := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x a => simp; rfl
    rw [coeffMap_apply, h, mem_weightSpace.1 hx]
    simp
  rw [Finsupp.sum, map_sum, map_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [key ν _ (hf ν)]
  by_cases hν : ν = χ
  · rw [hν]
  · rw [hξ ν hν _ (hf ν), zero_smul, zero_smul]

/-- A point of the torus on the left multiplies the matrix coefficients of a functional of one
weight. -/
theorem pointHom_torusPoint_mul (w : V) (g : Points k H R) (t : Multiplicative X →* R) :
    pointHom (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t * g) (coeffMap V ξ w) =
      t (ofAdd χ) * pointHom g (coeffMap V ξ w) := by
  have h : ∀ s : V.carrier ⊗[k] H, Algebra.TensorProduct.lift
      (pointHom (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t)) (pointHom g)
      (fun _ _ => Commute.all _ _) ((coeffMap V ξ).rTensor H s) =
        t (ofAdd χ) * pointHom g (TensorProduct.lid k H (ξ.rTensor H s)) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
    | tmul x a =>
      have h1 : pointHom (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t) (coeffMap V ξ x) =
          AddMonoidAlgebra.lift k R X t (φ (coeffMap V ξ x)) := rfl
      rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.lift_tmul, h1,
        apply_coeffMap_of_forall V hξ x]
      simp [mul_comm]
  rw [pointHom_mul, comul_coeffMap, h, coeffMap_apply]

/-- The matrix coefficients of weight vectors are homogeneous under conjugation by the torus. -/
theorem coeffMap_mem_grading (hw : w ∈ weightSpace φ V μ) :
    coeffMap V ξ w ∈ (innerAction φ).grading (χ - μ) := by
  set t : Points k H (AddMonoidAlgebra H X) :=
    torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (AddMonoidAlgebra.of H X)
  rw [CharacterAction.mem_grading]
  change pointHom (t * CharacterAction.genericPoint * t⁻¹) (coeffMap V ξ w) = _
  have h := pointHom_mul_torusPoint V hw ξ (t * CharacterAction.genericPoint * t⁻¹)
    (AddMonoidAlgebra.of H X)
  rw [inv_mul_cancel_right, pointHom_torusPoint_mul V hξ] at h
  have h1 : AddMonoidAlgebra.of H X (ofAdd μ) * AddMonoidAlgebra.single (-μ) 1 = 1 := by
    simp [AddMonoidAlgebra.one_def]
  rw [← mul_one (pointHom _ _), ← h1, ← mul_assoc, ← h]
  change AddMonoidAlgebra.single χ (1 : H) * AddMonoidAlgebra.single 0 (coeffMap V ξ w) *
    AddMonoidAlgebra.single (-μ) 1 = _
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, add_zero, one_mul,
    mul_one, sub_eq_add_neg]

end FDComod

namespace SatakeTheory.Parabolic

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  {ι Y : Type*} [Finite ι] [AddCommGroup Y] {R : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} (F : RootDecomposition φ R) (l : X →+ ℤ)
  (V : FDComod k H) {χ : X} {ξ : V →ₗ[k] k} {v : V}

omit [IsAlgClosed k] [Algebra.FiniteType k H] [Finite ι] in
/-- A root vector shifts the weights by its root. -/
theorem lieAction_rootVec_mem {M : FDComod k H} {μ : X} {x : M}
    (hx : x ∈ FDComod.weightSpace φ M μ) (i : ι) :
    M.lieAction (F.rootVec i) x ∈ FDComod.weightSpace φ M (μ + R.root i) :=
  M.mem_weightSpace_of_forall_torusLie fun m => by
    rw [TriangularFrame.lieAction_torusLie_apply M m (F.lie_torus m i) hx, map_add]

omit [IsAlgClosed k] in
/-- **The matrix coefficients of a highest weight generate the functions on the unipotent part of a
parabolic subgroup**, if the weight is not orthogonal to its roots. -/
theorem adjoin_coeffMap_eq_top (hv : v ∈ FDComod.weightSpace φ V χ) (hξv : ξ v ≠ 0)
    (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace φ V ν, ξ x = 0)
    (hN : ∀ i, 0 < l (R.root i) → V.lieAction (F.rootVec i) v = 0)
    (hχ : ∀ i, 0 < l (R.root i) → R.coroot' i χ ≠ 0) :
    Algebra.adjoin k (Set.range fun w => Ideal.Quotient.mk (unipotentIdeal (innerAction φ) l)
      (FDComod.coeffMap V ξ w)) = ⊤ := by
  classical
  let I := unipotentIdeal (innerAction φ) l
  let q : V →ₗ[k] H ⧸ I := (Ideal.Quotient.mkₐ k I).toLinearMap ∘ₗ FDComod.coeffMap V ξ
  refine adjoin_eq_top_of_forall_derivation (W := LinearMap.range q)
    (isPositiveGrading_unipotent (innerAction φ) l) ?_ fun ζ hζ => ?_
  · rintro x _ ⟨w, rfl⟩
    obtain ⟨f, hf, rfl⟩ := FDComod.exists_finsupp_weight φ V w
    rw [Finsupp.sum, map_sum, map_sum]
    refine sum_mem fun ν _ => ?_
    have h1 : q (f ν) ∈ (restrictAction (isStable_unipotentIdeal (innerAction φ) l)).grading
      (χ - ν) := mk_mem_grading _ (FDComod.coeffMap_mem_grading V hξ (hf ν))
    rw [proj_of_mem h1]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact zero_mem _
  · have h1 : PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) I) ζ ∈
        F.rootSpan {i | 0 < l (R.root i)} := by
      rw [← toSubmodule_idealLie_unipotent F]
      exact map_mkBialgHom_mem I ζ
    obtain ⟨c, hc, hsum⟩ := Finsupp.mem_span_image_iff_linearCombination k |>.1 h1
    have h2 : ∀ w, ξ (V.lieAction (PointDerivation.map
        (Bialgebra.Quotient.mkBialgHom (R := k) I) ζ) w) = 0 := fun w => by
      rw [FDComod.lieAction_apply, FDComod.apply_act]
      exact hζ _ ⟨w, rfl⟩
    suffices h : c = 0 by
      refine map_mkBialgHom_injective I ?_
      rw [← hsum, h]
      simp
    ext j
    by_contra hj
    have hjl : 0 < l (R.root j) := by
      by_contra h
      exact hj (Finsupp.notMem_support_iff.1 fun h' => h (hc h'))
    have h3 := h2 (V.lieAction (F.rootVec (R.reflectionPerm j j)) v)
    rw [← hsum, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply,
      map_sum, Finset.sum_eq_single j] at h3
    · have h4 : V.lieAction (F.rootVec j) (V.lieAction (F.rootVec (R.reflectionPerm j j)) v) =
          ((R.coroot' j χ : ℤ) : k) • v := by
        have h5 := TriangularFrame.lieAction_lie_apply V (F.rootVec j)
          (F.rootVec (R.reflectionPerm j j)) v
        rw [F.lie_neg, V.lieAction_torusLie_of_mem hv, hN j hjl, map_zero, sub_zero] at h5
        exact h5.symm
      rw [map_smul, LinearMap.smul_apply, h4, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h3
      exact mul_ne_zero hj (mul_ne_zero (Int.cast_ne_zero.2 (hχ j hjl)) hξv) h3
    · intro i _ hij
      have h4 := lieAction_rootVec_mem F (lieAction_rootVec_mem F hv (R.reflectionPerm j j)) i
      rw [map_smul, LinearMap.smul_apply, map_smul, hξ _ (fun h => hij ?_) _ h4, smul_zero]
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, add_assoc,
        add_eq_left, neg_add_eq_zero] at h
      exact (R.root.injective h).symm
    · intro h
      rw [Finsupp.notMem_support_iff.1 h, zero_smul, map_zero, LinearMap.zero_apply, map_zero]

omit [IsAlgClosed k] in
/-- **Every function on the unipotent part of a parabolic subgroup is the restriction of a
homogeneous polynomial in the matrix coefficients of a highest weight** that is not orthogonal to
its roots. -/
theorem exists_mem_pow_mk_eq (hv : v ∈ FDComod.weightSpace φ V χ) (hξv : ξ v = 1)
    (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace φ V ν, ξ x = 0)
    (hN : ∀ i, 0 < l (R.root i) → V.lieAction (F.rootVec i) v = 0)
    (hχ : ∀ i, 0 < l (R.root i) → R.coroot' i χ ≠ 0)
    (f : H ⧸ unipotentIdeal (innerAction φ) l) :
    ∃ n, ∀ m, n ≤ m → ∃ a ∈ LinearMap.range (FDComod.coeffMap V ξ) ^ m,
      Ideal.Quotient.mk _ a = f := by
  let I := unipotentIdeal (innerAction φ) l
  let W := LinearMap.range (FDComod.coeffMap V ξ)
  have h1 : Ideal.Quotient.mk I (FDComod.coeffMap V ξ v) = 1 := by
    have h := sub_algebraMap_counit_mem (innerAction φ) l
      (FDComod.coeffMap_mem_grading V hξ hv) (by simp)
    rw [FDComod.counit_coeffMap, hξv, map_one] at h
    exact Ideal.Quotient.eq.2 h
  have hone : ∀ m, ∃ a ∈ W ^ m, Ideal.Quotient.mk I a = 1 := fun m =>
    ⟨FDComod.coeffMap V ξ v ^ m, Submodule.pow_mem_pow W ⟨v, rfl⟩ m, by rw [map_pow, h1, one_pow]⟩
  have hmul : ∀ {m n : ℕ} {f g : H ⧸ I}, (∃ a ∈ W ^ m, Ideal.Quotient.mk I a = f) →
      (∃ a ∈ W ^ n, Ideal.Quotient.mk I a = g) →
        ∃ a ∈ W ^ (m + n), Ideal.Quotient.mk I a = f * g := by
    rintro m n _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, pow_add W m n ▸ Submodule.mul_mem_mul ha hb, map_mul _ _ _⟩
  have hmono : ∀ {m n : ℕ} {f : H ⧸ I}, m ≤ n → (∃ a ∈ W ^ m, Ideal.Quotient.mk I a = f) →
      ∃ a ∈ W ^ n, Ideal.Quotient.mk I a = f := fun {m n f} hmn h => by
    have := hmul h (hone (n - m))
    rwa [mul_one, Nat.add_sub_cancel' hmn] at this
  suffices h : ∃ n, ∃ a ∈ W ^ n, Ideal.Quotient.mk I a = f from
    h.imp fun n h m hm => hmono hm h
  induction (adjoin_coeffMap_eq_top F l V hv (hξv ▸ one_ne_zero) hξ hN hχ ▸ Algebra.mem_top :
      f ∈ Algebra.adjoin k (Set.range fun w => Ideal.Quotient.mk I (FDComod.coeffMap V ξ w)))
      using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact ⟨1, _, (pow_one W).symm ▸ ⟨w, rfl⟩, rfl⟩
  | algebraMap r => exact ⟨0, algebraMap k H r, by simp, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hx⟩ := hx
    obtain ⟨n, hy⟩ := hy
    obtain ⟨a, ha, rfl⟩ := hmono (le_max_left m n) hx
    obtain ⟨b, hb, rfl⟩ := hmono (le_max_right m n) hy
    exact ⟨_, a + b, add_mem ha hb, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, hx⟩ := hx
    obtain ⟨n, hy⟩ := hy
    exact ⟨_, hmul hx hy⟩

end SatakeTheory.Parabolic
