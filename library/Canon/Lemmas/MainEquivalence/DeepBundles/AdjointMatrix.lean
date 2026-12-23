import Canon.Lemmas.MainEquivalence.DeepBundles.SubgroupTangent

/-!
# The action of a Levi subgroup on the tangent vectors of the unipotent radical

Let `l` be a cocharacter of a torus that acts on an affine group. The subgroup fixed by `l` acts on
the tangent vectors of the unipotent radical of the attractor of `l` through a matrix of functions,
in the coordinates given by generators of the functions on the radical.

## Main definitions

* `MainEquivalence.IsAdjointMatrix`: a matrix that describes this action.

## Main results

* `MainEquivalence.exists_isAdjointMatrix`
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (T : CharacterAction k H X) (l : X →+ ℤ) {B : Type u} [CommRing B] [Algebra k B]

/-- The attractor acts on the tangent vectors of its unipotent radical. -/
theorem exists_subgroupTangent_eq {t : Points k H B}
    (ht : ∀ a ∈ attractorIdeal T l, pointHom t a = 0)
    (D : tangentSpace k (H ⧸ unipotentIdeal T l) B) :
    ∃ D', subgroupTangent (unipotentIdeal T l) D' = tangentAdjoint t (subgroupTangent _ D) := by
  obtain ⟨u, hu⟩ := exists_subgroupPoints_eq (unipotentIdeal T l)
    (g := tangentPoint (tangentAdjoint t (subgroupTangent _ D))) (by
      rw [tangentPoint_tangentAdjoint, tangentPoint_subgroupTangent]
      refine conj_unipotentIdeal T l (fun a ha ↦ ?_) fun a ha ↦ subgroupPoints_vanish _ _ ha
      change inlAlgHom k B (pointHom t a) = 0
      rw [ht a ha, map_zero])
  obtain ⟨D', hD'⟩ := exists_tangentPoint_eq (g := u) (subgroupPoints_injective _ (by
    rw [← pointsMap_subgroupPoints, hu, map_one]
    refine Points.toAlgHom_injective (AlgHom.ext fun a ↦ ?_)
    rw [Points.toAlgHom_pointsMap, toAlgHom_tangentPoint, AlgHom.comp_apply, fstAlgHom_apply,
      fst_tangentAlgHom]
    rfl))
  exact ⟨D', tangentPoint_injective (by rw [tangentPoint_subgroupTangent, hD', hu])⟩

variable {T l} {I : Type*} [Fintype I]

/-- A matrix of functions on the fixed subgroup that describes its action on the tangent vectors of
the unipotent radical in the coordinates given by generators. -/
def IsAdjointMatrix
    (G : Generators (k := k) (restrictAction (isStable_unipotentIdeal T l)).grading I)
    (c : I → I → H ⧸ fixedIdeal T l) : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra k B] (t : Points k (H ⧸ fixedIdeal T l) B)
    (D D' : tangentSpace k (H ⧸ unipotentIdeal T l) B),
    subgroupTangent _ D' = tangentAdjoint (subgroupPoints _ t)⁻¹ (subgroupTangent _ D) →
      ∀ j, (D' : _ →ₗ[k] B) (G.elem j) =
        ∑ i, (D : _ →ₗ[k] B) (G.elem i) * pointHom t (c i j)

variable [CharZero k] [DecidableEq X] [DecidableEq I]
  (G : Generators (k := k) (restrictAction (isStable_unipotentIdeal T l)).grading I)

/-- The fixed subgroup acts on the tangent vectors of the unipotent radical through a matrix of
functions, with entries only between generators of the same level. -/
theorem exists_isAdjointMatrix : ∃ c : I → I → H ⧸ fixedIdeal T l, IsAdjointMatrix G c ∧
    (∀ i j, Coalgebra.comul (R := k) (c i j) = ∑ p, c i p ⊗ₜ[k] c p j) ∧
    (∀ i j, Coalgebra.counit (R := k) (c i j) = if i = j then 1 else 0) ∧
    ∀ i j, l (G.degree i) ≠ l (G.degree j) → c i j = 0 := by
  have hA := isPositiveGrading_unipotent T l
  let L := H ⧸ fixedIdeal T l
  choose φ hφ using fun i : I ↦ G.exists_tangent hA (Pi.single i (1 : k))
  let t₀ : Points k L L := Points.ofAlgHom k L (AlgHom.id k L)
  have hP (B : Type u) [CommRing B] [Algebra k B] (t : Points k L B) :
      ∀ a ∈ attractorIdeal T l, pointHom (subgroupPoints _ t)⁻¹ a = 0 := fun a ha ↦ by
    rw [← map_inv]
    exact subgroupPoints_vanish _ _ (attractorIdeal_le_fixedIdeal T l ha)
  choose ψ hψ using fun i ↦ exists_subgroupTangent_eq T l (hP L t₀)
    (tangentBaseChange (Algebra.ofId k L) (φ i))
  have hi (B : Type u) [CommRing B] [Algebra k B] (t : Points k L B) (i : I) :
      subgroupTangent (unipotentIdeal T l) (tangentBaseChange (pointHom t) (ψ i)) =
        tangentAdjoint (subgroupPoints _ t)⁻¹
          (subgroupTangent _ (tangentBaseChange (Algebra.ofId k B) (φ i))) := by
    have ht : pointsMap k H (pointHom t) (subgroupPoints (fixedIdeal T l) t₀)⁻¹ =
        (subgroupPoints _ t)⁻¹ := by
      rw [map_inv, pointsMap_subgroupPoints]
      exact congrArg (fun t ↦ (subgroupPoints _ t)⁻¹)
        (Points.toAlgHom_injective (AlgHom.ext fun a ↦ rfl))
    have h := congrArg (tangentBaseChange (pointHom t)) (hψ i)
    rw [tangentMap_tangentAdjoint, ht] at h
    have e : subgroupTangent (unipotentIdeal T l) (tangentBaseChange (pointHom t) (ψ i)) =
        tangentBaseChange (pointHom t) (subgroupTangent _ (ψ i)) :=
      Subtype.ext (LinearMap.ext fun _ ↦ rfl)
    refine e.trans (h.trans (congrArg _ (Subtype.ext (LinearMap.ext fun a ↦ ?_))))
    exact (pointHom t).commutes _
  have key (B : Type u) [CommRing B] [Algebra k B] (t : Points k L B)
      (D D' : tangentSpace k (H ⧸ unipotentIdeal T l) B)
      (h : subgroupTangent _ D' = tangentAdjoint (subgroupPoints _ t)⁻¹ (subgroupTangent _ D)) (j) :
      (D' : _ →ₗ[k] B) (G.elem j) = ∑ i, (D : _ →ₗ[k] B) (G.elem i) *
        pointHom t ((ψ i : _ →ₗ[k] L) (G.elem j)) := by
    have hD : D = ∑ i, (D : _ →ₗ[k] B) (G.elem i) • tangentBaseChange (Algebra.ofId k B) (φ i) :=
      G.tangent_ext hA fun j ↦ by
        rw [Submodule.coe_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
        · change _ = (D : _ →ₗ[k] B) (G.elem j) • Algebra.ofId k B ((φ j : _ →ₗ[k] k) (G.elem j))
          rw [hφ, Pi.single_eq_same, map_one, smul_eq_mul, mul_one]
        · intro i _ hij
          change (D : _ →ₗ[k] B) (G.elem i) • Algebra.ofId k B ((φ i : _ →ₗ[k] k) (G.elem j)) = 0
          rw [hφ, Pi.single_eq_of_ne' hij, map_zero, smul_zero]
        · exact fun h ↦ (h (Finset.mem_univ j)).elim
    have h' : D' = ∑ i, (D : _ →ₗ[k] B) (G.elem i) • tangentBaseChange (pointHom t) (ψ i) := by
      refine subgroupTangent_injective _ ?_
      rw [h, map_sum]
      conv_lhs => rw [hD, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, map_smul, hi]
    conv_lhs => rw [h', Submodule.coe_sum, LinearMap.sum_apply]
    rfl
  refine ⟨fun i j ↦ (ψ i : H ⧸ unipotentIdeal T l →ₗ[k] L) (G.elem j), key, fun i j ↦ ?_,
    fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · let t₁ : Points k L (L ⊗[k] L) := Points.ofAlgHom k L Algebra.TensorProduct.includeLeft
    let t₂ : Points k L (L ⊗[k] L) := Points.ofAlgHom k L Algebra.TensorProduct.includeRight
    have ht (a : L) : pointHom (t₁ * t₂) a = Coalgebra.comul a := by
      rw [pointHom_mul]
      generalize Coalgebra.comul (R := k) a = z
      induction z using TensorProduct.induction_on with
      | zero => exact map_zero _
      | add z w hz hw => rw [map_add, hz, hw]
      | tmul a b =>
        change (a ⊗ₜ[k] (1 : L)) * ((1 : L) ⊗ₜ[k] b) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have h := key _ t₂ (tangentBaseChange (pointHom t₁) (ψ i))
      (tangentBaseChange (pointHom (t₁ * t₂)) (ψ i)) (by
        rw [hi, hi, map_mul, mul_inv_rev, tangentAdjoint_mul]
        rfl) j
    refine (ht _).symm.trans (h.trans (Finset.sum_congr rfl fun p _ ↦ ?_))
    change ((ψ i : _ →ₗ[k] L) (G.elem p) ⊗ₜ[k] (1 : L)) *
      ((1 : L) ⊗ₜ[k] (ψ p : _ →ₗ[k] L) (G.elem j)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · have h := hi k 1 i
    rw [map_one, inv_one, tangentAdjoint_one] at h
    have h' := congrArg (fun D : tangentSpace k (H ⧸ unipotentIdeal T l) k ↦
      (D : _ →ₗ[k] k) (G.elem j)) (subgroupTangent_injective _ h)
    change pointHom (1 : Points k L k) ((ψ i : _ →ₗ[k] L) (G.elem j)) =
      Algebra.ofId k k ((φ i : _ →ₗ[k] k) (G.elem j)) at h'
    rw [pointHom_one, hφ, Pi.single_apply, apply_ite (Algebra.ofId k k), map_one, map_zero] at h'
    exact h'.trans (if_congr eq_comm rfl rfl)
  · obtain ⟨e, he, he'⟩ := exists_mem_grading (isStable_unipotentIdeal T l) (G.elem_mem j)
    have h : (subgroupTangent _ (ψ i) : H →ₗ[k] L) e = _ :=
      congrArg (fun D : tangentSpace k H L ↦ (D : H →ₗ[k] L) e) (hψ i)
    rw [subgroupTangent_apply, he', tangentAdjoint_apply] at h
    refine h.trans ?_
    have hm := conjugationCoaction_mem T he
    generalize conjugationCoaction k H e = z at hm
    induction hm using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, w, hyw, b, hb, c, hc, rfl⟩ := hz
      rw [Algebra.TensorProduct.lift_tmul]
      by_cases hw : l w = 0
      · have h0 : ((tangentBaseChange (Algebra.ofId k L) (φ i) :
            tangentSpace k (H ⧸ unipotentIdeal T l) L) : H ⧸ unipotentIdeal T l →ₗ[k] L)
            (Ideal.Quotient.mk _ b) = 0 := by
          refine G.tangent_eq_zero hA (fun p hp ↦ ?_) (mk_mem_grading _ hb)
          change Algebra.ofId k L ((φ i : _ →ₗ[k] k) (G.elem p)) = 0
          rw [hφ, Pi.single_eq_of_ne, map_zero]
          rintro rfl
          exact hij (by rw [hp, ← hyw, map_add, hw, add_zero])
        rw [TrivSqZeroExt.snd_mul, snd_tangentAlgHom, subgroupTangent_apply, h0, AlgHom.comp_apply,
          inlAlgHom_apply, TrivSqZeroExt.snd_inl, smul_zero, smul_zero, add_zero]
      · have h0 : pointHom (subgroupPoints (fixedIdeal T l) t₀)⁻¹ c = 0 := by
          rw [← map_inv]
          exact subgroupPoints_vanish _ _ (Ideal.subset_span ⟨w, hw, hc⟩)
        rw [AlgHom.comp_apply, h0, map_zero, mul_zero, TrivSqZeroExt.snd_zero]
    | zero => simp
    | add z z' _ _ hz hz' => rw [map_add, TrivSqZeroExt.snd_add, hz, hz', add_zero]
    | smul c z _ hz => rw [map_smul, TrivSqZeroExt.snd_smul, hz, smul_zero]

end MainEquivalence
