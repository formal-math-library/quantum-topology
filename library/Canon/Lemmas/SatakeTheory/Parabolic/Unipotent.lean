import Canon.Lemmas.SatakeTheory.Parabolic.Contraction

/-!
# The unipotent part of an attractor

The points of the attractor of a one-parameter group `l` whose orbit has the limit `1` form a
closed subgroup `U`, the kernel of the retraction onto the fixed subgroup `M`.  The attractor is the
semidirect product of `M` and `U`, and the functions on `U` are positively graded.

## Main results

* `SatakeTheory.Parabolic.unipotentIdeal`, with `forall_unipotentIdeal_iff`: the subgroup `U`.
* `SatakeTheory.Parabolic.restrictAction`: the action on a stable closed subgroup.
* `SatakeTheory.Parabolic.isPositiveGrading_unipotent`: the functions on `U` are positively graded.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra WithConv
open scoped TensorProduct

namespace SatakeTheory.Parabolic

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (T : CharacterAction k H X) (l : X →+ ℤ)

/-- The ideal of the points whose orbit under `l` has the limit `1`: it is spanned by the functions
of negative degree and the functions of degree zero that vanish at the unit. -/
def unipotentIdeal : Ideal H :=
  attractorIdeal T l ⊔
    Ideal.span {a | ∃ x, l x = 0 ∧ a ∈ T.grading x ∧ Coalgebra.counit (R := k) a = 0}

/-- These points lie in the attractor. -/
theorem attractorIdeal_le_unipotentIdeal : attractorIdeal T l ≤ unipotentIdeal T l :=
  le_sup_left

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The action fixes the unit of the group. -/
theorem act_unit (t : Multiplicative X →* R) : T.act t (1 : Points k H R) = 1 := by
  have h := T.act_mul t (1 : Points k H R) 1
  rw [mul_one] at h
  exact (mul_eq_left.1 h.symm)

/-- A homogeneous function of non-zero degree vanishes at the unit. -/
theorem counit_eq_zero_of_mem {x : X} {a : H} (ha : a ∈ T.grading x) (hx : x ≠ 0) :
    Coalgebra.counit (R := k) a = 0 := by
  have h := T.pointHom_act_apply (AddMonoidAlgebra.of k X)
    (1 : Points k H (AddMonoidAlgebra k X)) a
  rw [act_unit, pointHom_one, T.mem_grading.1 ha, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp), pointHom_one] at h
  have h' := congr(AddMonoidAlgebra.coeff $h x)
  simpa [AddMonoidAlgebra.single_mul_single, Finsupp.single_eq_of_ne hx] using h'.symm

/-- A homogeneous function of degree zero under `l` differs from its value at the unit by a member
of `unipotentIdeal`. -/
theorem sub_algebraMap_counit_mem {x : X} {a : H} (ha : a ∈ T.grading x) (hx : l x = 0) :
    a - algebraMap k H (Coalgebra.counit (R := k) a) ∈ unipotentIdeal T l := by
  classical
  by_cases h0 : x = 0
  · subst h0
    refine Ideal.mem_sup_right (Ideal.subset_span ⟨0, hx, sub_mem ha ?_, by simp⟩)
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (SetLike.GradedOne.one_mem (A := T.grading))
  · have h := counit_eq_zero_of_mem T ha h0
    rw [h, map_zero, sub_zero]
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨x, hx, ha, h⟩)

/-- The unit of the group is a fixed point, so the contraction keeps the unit. -/
theorem contract_one_right (s : R) :
    contract T l s (1 : Points k (H ⧸ attractorIdeal T l) R) = 1 := by
  have h := contract_mul T l s (1 : Points k (H ⧸ attractorIdeal T l) R) 1
  rw [mul_one] at h
  exact mul_eq_left.1 h.symm

/-- The points that vanish on `unipotentIdeal` are those of the attractor with the limit `1`. -/
theorem forall_unipotentIdeal_iff (g : Points k (H ⧸ attractorIdeal T l) R) :
    (∀ a ∈ unipotentIdeal T l, pointHom (subgroupPoints (attractorIdeal T l) g) a = 0) ↔
      contract T l 0 g = 1 := by
  refine ⟨fun h => attractorPoint_ext T l fun x hx a ha => ?_, fun h => ?_⟩
  · rw [pointHom_contract_of_mem T l _ _ ha hx, pointHom_one]
    change _ = algebraMap k R (Coalgebra.counit (R := k) a)
    rcases hx.lt_or_eq with hx | hx
    · rw [zero_pow (by omega), zero_mul, counit_eq_zero_of_mem T ha (by rintro rfl; simp at hx),
        map_zero]
    · rw [← hx, Int.toNat_zero, pow_zero, one_mul]
      have h0 := h _ (sub_algebraMap_counit_mem T l ha hx.symm)
      rw [map_sub, AlgHom.commutes, sub_eq_zero] at h0
      exact h0
  · change unipotentIdeal T l ≤ RingHom.ker (pointHom (subgroupPoints (attractorIdeal T l) g))
    refine sup_le (fun a ha => subgroupPoints_vanish _ g ha) (Ideal.span_le.2 ?_)
    rintro a ⟨x, hx, ha, h0⟩
    have h' := pointHom_contract_of_mem T l 0 g ha hx.ge
    rw [h, hx, Int.toNat_zero, pow_zero, one_mul, pointHom_one] at h'
    change pointHom g (Ideal.Quotient.mk _ a) = 0
    rw [← h']
    change algebraMap k R (Coalgebra.counit (R := k) a) = 0
    rw [h0, map_zero]

/-- A point that vanishes on `unipotentIdeal` is a point of the attractor with the limit `1`. -/
theorem exists_contract_eq_one {g : Points k H R}
    (hg : ∀ a ∈ unipotentIdeal T l, pointHom g a = 0) :
    ∃ p : Points k (H ⧸ attractorIdeal T l) R, subgroupPoints _ p = g ∧ contract T l 0 p = 1 := by
  obtain ⟨p, rfl⟩ := exists_subgroupPoints_eq (attractorIdeal T l) fun a ha =>
    hg a (attractorIdeal_le_unipotentIdeal T l ha)
  exact ⟨p, rfl, (forall_unipotentIdeal_iff T l p).1 hg⟩

/-- The contraction, as an endomorphism of the group of points. -/
def contractEnd (s : R) :
    Points k (H ⧸ attractorIdeal T l) R →* Points k (H ⧸ attractorIdeal T l) R :=
  MonoidHom.mk' (contract T l s) (contract_mul T l s)

/-- The points with limit `1` form a closed subgroup. -/
instance isHopfIdeal_unipotentIdeal : (unipotentIdeal T l).IsHopfIdeal k := by
  refine isHopfIdeal_of_points _ (fun a ha => ?_) (fun S _ _ g g' hg hg' => ?_)
    fun S _ _ g hg => ?_
  · have h : unipotentIdeal T l ≤ RingHom.ker (Bialgebra.counitAlgHom k H) :=
      sup_le (fun b hb => (isHopfIdeal_attractorIdeal T l).counit_eq_zero hb)
        (Ideal.span_le.2 fun b ⟨_, _, _, hb⟩ => hb)
    exact h ha
  · obtain ⟨p, rfl, hp⟩ := exists_contract_eq_one T l hg
    obtain ⟨q, rfl, hq⟩ := exists_contract_eq_one T l hg'
    rw [← map_mul]
    exact (forall_unipotentIdeal_iff T l _).2 (by rw [contract_mul, hp, hq, mul_one])
  · obtain ⟨p, rfl, hp⟩ := exists_contract_eq_one T l hg
    rw [← map_inv]
    refine (forall_unipotentIdeal_iff T l _).2 ?_
    change contractEnd T l 0 p⁻¹ = 1
    rw [map_inv]
    change (contract T l 0 p)⁻¹ = 1
    rw [hp, inv_one]

/-- The attractor normalises the points with limit `1`. -/
theorem conj_unipotentIdeal {p u : Points k H R} (hp : ∀ a ∈ attractorIdeal T l, pointHom p a = 0)
    (hu : ∀ a ∈ unipotentIdeal T l, pointHom u a = 0) :
    ∀ a ∈ unipotentIdeal T l, pointHom (p * u * p⁻¹) a = 0 := by
  obtain ⟨u, rfl, h1⟩ := exists_contract_eq_one T l hu
  obtain ⟨p, rfl⟩ := exists_subgroupPoints_eq (attractorIdeal T l) hp
  rw [← map_mul, ← map_inv, ← map_mul]
  refine (forall_unipotentIdeal_iff T l _).2 ?_
  change contractEnd T l 0 (p * u * p⁻¹) = 1
  rw [map_mul, map_mul, show contractEnd T l 0 u = 1 from h1, mul_one, map_inv, mul_inv_cancel]

/-- The limit of a point of the attractor lies in the fixed subgroup. -/
theorem contract_zero_mem (p : Points k (H ⧸ attractorIdeal T l) R) :
    ∀ a ∈ fixedIdeal T l, pointHom (subgroupPoints _ (contract T l 0 p)) a = 0 := fun a ha => by
  change pointHom (contract T l 0 p) (Ideal.Quotient.mk _ a) = 0
  rw [← pointHom_leviAlgHom, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero, map_zero]

/-- **Levi decomposition.**  A point of the attractor is the product of its limit, a fixed point,
and a point with the limit `1`. -/
theorem exists_levi_mul_unipotent {p : Points k H R}
    (hp : ∀ a ∈ attractorIdeal T l, pointHom p a = 0) :
    ∃ m u : Points k H R, (∀ a ∈ fixedIdeal T l, pointHom m a = 0) ∧
      (∀ a ∈ unipotentIdeal T l, pointHom u a = 0) ∧ m * u = p := by
  obtain ⟨p, rfl⟩ := exists_subgroupPoints_eq (attractorIdeal T l) hp
  refine ⟨subgroupPoints _ (contract T l 0 p), subgroupPoints _ ((contract T l 0 p)⁻¹ * p),
    contract_zero_mem T l p, (forall_unipotentIdeal_iff T l _).2 ?_, ?_⟩
  · change contractEnd T l 0 ((contract T l 0 p)⁻¹ * p) = 1
    rw [map_mul, map_inv]
    change (contract T l 0 (contract T l 0 p))⁻¹ * contract T l 0 p = 1
    rw [contract_contract, mul_zero, inv_mul_cancel]
  · rw [← map_mul, mul_inv_cancel_left]

/-- A fixed point with the limit `1` is the unit. -/
theorem eq_one_of_fixed_of_unipotent {g : Points k H R}
    (hg : ∀ a ∈ fixedIdeal T l, pointHom g a = 0)
    (hg' : ∀ a ∈ unipotentIdeal T l, pointHom g a = 0) : g = 1 := by
  refine Units.ext (WithConv.ext (AlgHom.ext fun b => ?_))
  refine LinearMap.congr_fun (linearMap_ext_grading T (f := (pointHom g).toLinearMap)
    (g := (pointHom (1 : Points k H R)).toLinearMap) fun x a ha => ?_) b
  change pointHom g a = pointHom 1 a
  rw [pointHom_one]
  by_cases hx : l x = 0
  · have h := hg' _ (sub_algebraMap_counit_mem T l ha hx)
    rwa [map_sub, AlgHom.commutes, sub_eq_zero] at h
  · rw [hg a (Ideal.subset_span ⟨x, hx, ha⟩), counit_eq_zero_of_mem T ha
      (by rintro rfl; simp at hx), map_zero]

section Restrict

/-- The closed subgroup of `I` is stable under the action. -/
def IsStable (I : Ideal H) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] (t : Multiplicative X →* R) (g : Points k H R),
    (∀ a ∈ I, pointHom g a = 0) → ∀ a ∈ I, pointHom (T.act t g) a = 0

/-- An ideal spanned by homogeneous functions cuts out a stable subgroup. -/
theorem isStable_of_span {I : Ideal H} {s : Set H} (hs : I = Ideal.span s)
    (h : ∀ a ∈ s, ∃ x, a ∈ T.grading x) : IsStable T I := by
  intro R _ _ t g hg
  subst hs
  change Ideal.span s ≤ RingHom.ker (pointHom (T.act t g))
  refine Ideal.span_le.2 fun a ha => ?_
  obtain ⟨x, hx⟩ := h a ha
  change pointHom (T.act t g) a = 0
  rw [T.pointHom_act_apply, T.mem_grading.1 hx, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp), hg a (Ideal.subset_span ha), zero_mul]

variable {T} {I : Ideal H} [I.IsHopfIdeal k] (hI : IsStable T I)

/-- A point of a stable subgroup, moved by the action. -/
def restrictPoint (t : Multiplicative X →* R) (g : Points k (H ⧸ I) R) : Points k (H ⧸ I) R :=
  (exists_subgroupPoints_eq I (hI R t (subgroupPoints I g) fun _ ha =>
    subgroupPoints_vanish I g ha)).choose

/-- The moved point, in the whole group. -/
theorem subgroupPoints_restrictPoint (t : Multiplicative X →* R) (g : Points k (H ⧸ I) R) :
    subgroupPoints I (restrictPoint hI t g) = T.act t (subgroupPoints I g) :=
  (exists_subgroupPoints_eq I (hI R t (subgroupPoints I g) fun _ ha =>
    subgroupPoints_vanish I g ha)).choose_spec

/-- The action on a stable closed subgroup. -/
def restrictAction : CharacterAction k (H ⧸ I) X where
  act := restrictPoint hI
  map_act φ t g := subgroupPoints_injective I (by
    rw [← pointsMap_subgroupPoints, subgroupPoints_restrictPoint, subgroupPoints_restrictPoint,
      T.map_act, pointsMap_subgroupPoints])
  act_mul t g g' := subgroupPoints_injective I (by
    rw [map_mul, subgroupPoints_restrictPoint, subgroupPoints_restrictPoint,
      subgroupPoints_restrictPoint, map_mul, T.act_mul])
  act_one g := subgroupPoints_injective I (by rw [subgroupPoints_restrictPoint, T.act_one])
  act_act t t' g := subgroupPoints_injective I (by
    rw [subgroupPoints_restrictPoint, subgroupPoints_restrictPoint, subgroupPoints_restrictPoint,
      T.act_act])

/-- A homogeneous function restricts to a homogeneous function. -/
theorem mk_mem_grading {x : X} {a : H} (ha : a ∈ T.grading x) :
    Ideal.Quotient.mk I a ∈ (restrictAction hI).grading x := by
  rw [CharacterAction.mem_grading]
  change pointHom (restrictPoint hI (AddMonoidAlgebra.of (H ⧸ I) X)
    CharacterAction.genericPoint) (Ideal.Quotient.mk I a) = _
  have h := congrArg (pointHom · a) (subgroupPoints_restrictPoint hI (AddMonoidAlgebra.of (H ⧸ I) X)
    (CharacterAction.genericPoint (k := k)))
  refine h.trans ?_
  rw [T.pointHom_act_apply, T.mem_grading.1 ha, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  change AddMonoidAlgebra.single (0 : X) (Ideal.Quotient.mk I a) *
    AddMonoidAlgebra.single x (1 : H ⧸ I) = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

/-- Every homogeneous function on the subgroup is the restriction of a homogeneous function. -/
theorem exists_mem_grading {x : X} {b : H ⧸ I} (hb : b ∈ (restrictAction hI).grading x) :
    ∃ a ∈ T.grading x, Ideal.Quotient.mk I a = b := by
  classical
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨(T.coaction a).coeff x, T.coeff_coaction_mem a x, ?_⟩
  have h := (restrictAction hI).component_of_mem hb x
  rw [if_pos rfl] at h
  rw [← h]
  refine LinearMap.congr_fun (linearMap_ext_grading T
    (f := (Ideal.Quotient.mkₐ k I).toLinearMap ∘ₗ (T.grading x).subtype ∘ₗ T.component x)
    (g := ((restrictAction hI).grading x).subtype ∘ₗ (restrictAction hI).component x ∘ₗ
      (Ideal.Quotient.mkₐ k I).toLinearMap) fun y c hc => ?_) a
  change Ideal.Quotient.mk I (T.component x c : H) =
    ((restrictAction hI).component x (Ideal.Quotient.mk I c) : H ⧸ I)
  rw [T.component_of_mem hc, (restrictAction hI).component_of_mem (mk_mem_grading hI hc)]
  split_ifs
  · rfl
  · exact map_zero _

end Restrict

/-- The attractor is stable. -/
theorem isStable_attractorIdeal : IsStable T (attractorIdeal T l) :=
  isStable_of_span T rfl fun _ ⟨x, _, hx⟩ => ⟨x, hx⟩

/-- The fixed subgroup is stable. -/
theorem isStable_fixedIdeal : IsStable T (fixedIdeal T l) :=
  isStable_of_span T rfl fun _ ⟨x, _, hx⟩ => ⟨x, hx⟩

/-- The subgroup of points with limit `1` is stable. -/
theorem isStable_unipotentIdeal : IsStable T (unipotentIdeal T l) :=
  isStable_of_span T (by rw [unipotentIdeal, attractorIdeal, ← Ideal.span_union])
    (by rintro a (⟨x, -, hx⟩ | ⟨x, -, hx, -⟩) <;> exact ⟨x, hx⟩)

/-- The functions on the points with limit `1` are positively graded. -/
theorem isPositiveGrading_unipotent [DecidableEq X] :
    IsPositiveGrading l (restrictAction (isStable_unipotentIdeal T l)).grading := by
  have key : ∀ x, l x ≤ 0 → ∀ b ∈ (restrictAction (isStable_unipotentIdeal T l)).grading x,
      ∃ a ∈ T.grading x, b = algebraMap k _ (Coalgebra.counit (R := k) a) := by
    intro x hx b hb
    obtain ⟨a, ha, rfl⟩ := exists_mem_grading _ hb
    refine ⟨a, ha, ?_⟩
    rcases hx.lt_or_eq with hx | hx
    · rw [counit_eq_zero_of_mem T ha (by rintro rfl; simp at hx), map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (attractorIdeal_le_unipotentIdeal T l
        (Ideal.subset_span ⟨x, hx, ha⟩))
    · exact Ideal.Quotient.eq.2 (sub_algebraMap_counit_mem T l ha hx)
  refine ⟨fun x _ hb => (restrictAction (isStable_unipotentIdeal T l)).comul_mem x hb,
    fun b hb => ?_, fun x h0 hx => eq_bot_iff.2 fun b hb => ?_⟩
  · obtain ⟨a, -, rfl⟩ := key 0 (map_zero l).le b hb
    exact Submodule.mem_one.2 ⟨_, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := key x hx b hb
    rw [counit_eq_zero_of_mem T ha h0, map_zero]
    exact zero_mem _

end SatakeTheory.Parabolic
