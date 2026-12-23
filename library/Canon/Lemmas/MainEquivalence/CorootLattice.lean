/-
Weight lattices on the character lattices of reductive groups.
-/
import Canon.Crystal.WeightLattice
import Canon.Lemmas.FurtherNotions.MathlibLinks.GeneratedRootPairing

/-!
# Weight lattices from saturated coroot lattices

Let simple roots `α_i` in a lattice `X` and simple coroots `c_i` in its dual pair to a Cartan matrix
of finite type. A weight lattice on `X` with these roots and coroots also needs fundamental weights,
characters `ϖ_i` with `⟨c_j, ϖ_i⟩ = δ_ij`. They exist if the coroots span a saturated sublattice of
the dual, which for a reductive group says that its derived group is simply connected.

## Main results

* `MainEquivalence.exists_fundamental`: fundamental weights for a saturated coroot lattice.
* `MainEquivalence.exists_weightLattice`: roots, coroots and fundamental weights form a weight
  lattice.
-/

noncomputable section

open FurtherNotions

namespace MainEquivalence

variable {X : Type*} [AddCommGroup X] [Module.Free ℤ X] {I : Type*} [Fintype I]
  {C : QuantumGroup.CartanDatum I}

/-- If the simple coroots span a saturated sublattice, there are fundamental weights. -/
theorem exists_fundamental [Module.Finite ℤ X] (hC : C.IsFiniteType) {α : I → X}
    {c : I → X →+ ℤ} (h : ∀ i j, c i (α j) = C.cartan i j)
    (hsat : ∀ (n : ℤ) (l : X →+ ℤ), n ≠ 0 → n • l ∈ AddSubgroup.closure (Set.range c) →
      l ∈ AddSubgroup.closure (Set.range c)) :
    ∃ ϖ : I → X, ∀ i, c i (ϖ i) = 1 ∧ ∀ j, j ≠ i → c j (ϖ i) = 0 := by
  classical
  let c' : I → Module.Dual ℤ X := fun i => (c i).toIntLinearMap
  have hli : LinearIndependent ℤ c' :=
    hC.linearIndependent_simpleCoroots (Module.Dual.eval ℤ X) (α := α) h
  let Q : Submodule ℤ (Module.Dual ℤ X) := Submodule.span ℤ (Set.range c')
  let f : Module.Dual ℤ X →+ (X →+ ℤ) :=
    (addMonoidHomLequivInt ℤ).symm.toLinearMap.toAddMonoidHom
  have hQ : ∀ l : Module.Dual ℤ X, l ∈ Q ↔ f l ∈ AddSubgroup.closure (Set.range c) := fun l => by
    have : AddSubgroup.closure (Set.range c) = (AddSubgroup.closure (Set.range c')).map f := by
      rw [AddMonoidHom.map_closure, ← Set.range_comp]
      rfl
    rw [this, AddSubgroup.mem_map_iff_mem (addMonoidHomLequivInt ℤ).symm.injective,
      ← Submodule.span_int_eq_addSubgroupClosure]
    rfl
  have : Module.IsTorsionFree ℤ (Module.Dual ℤ X ⧸ Q) := by
    refine Module.isTorsionFree_iff_smul_eq_zero.2 fun n x hx => ?_
    induction x using Submodule.Quotient.induction_on with
    | H l =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hQ, map_zsmul] at hx
      refine or_iff_not_imp_left.2 fun hn => ?_
      rw [Submodule.Quotient.mk_eq_zero, hQ]
      exact hsat n _ hn hx
  obtain ⟨s, hs⟩ := Module.projective_lifting_property Q.mkQ LinearMap.id Q.mkQ_surjective
  let r : Module.Dual ℤ X →ₗ[ℤ] Q := LinearMap.codRestrict Q (LinearMap.id - s ∘ₗ Q.mkQ)
    fun l => by
      rw [← Submodule.Quotient.mk_eq_zero, LinearMap.sub_apply, Submodule.Quotient.mk_sub,
        sub_eq_zero]
      exact (LinearMap.congr_fun hs (Q.mkQ l)).symm
  have hr : ∀ i, r (c' i) = Module.Basis.span hli i := fun i => Subtype.ext <| by
    rw [Module.Basis.coe_span_apply]
    have h0 : Q.mkQ (c' i) = 0 :=
      (Submodule.Quotient.mk_eq_zero Q).2 (Submodule.subset_span ⟨i, rfl⟩)
    simp [r, h0]
  have key : ∀ i j, c j ((Module.evalEquiv ℤ X).symm ((Module.Basis.span hli).coord i ∘ₗ r)) =
      if j = i then 1 else 0 := fun i j => by
    change c' j _ = _
    rw [Module.apply_evalEquiv_symm_apply, LinearMap.comp_apply, hr, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
  exact ⟨_, fun i => ⟨(key i i).trans (if_pos rfl), fun j hj => (key i j).trans (if_neg hj)⟩⟩

/-- Simple roots and coroots of finite type with fundamental weights form a weight lattice. -/
theorem exists_weightLattice (hC : C.IsFiniteType) {α ϖ : I → X} {c : I → X →+ ℤ}
    (h : ∀ i j, c i (α j) = C.cartan i j)
    (hϖ : ∀ i, c i (ϖ i) = 1 ∧ ∀ j, j ≠ i → c j (ϖ i) = 0) :
    ∃ W : QuantumGroup.WeightLattice C X, W.root = α ∧ W.coroot = c := by
  classical
  let B : Matrix I I ℚ := (C.cartan.map (Int.cast : ℤ → ℚ))⁻¹
  have hB : ∀ i j, ∑ l, B i l * C.cartan l j = if i = j then 1 else 0 := fun i j => by
    have hdet : IsUnit (C.cartan.map (Int.cast : ℤ → ℚ)).det := by
      rw [← Int.cast_det]
      exact (Int.cast_ne_zero.2 hC.det_cartan_pos.ne').isUnit
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun (Matrix.nonsing_inv_mul _ hdet) i) j
  let form : X →+ X →+ ℚ := AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => ∑ i, (C.d i : ℚ) * (∑ l, B i l * c l x) * c i y) fun y z => by
      simp [mul_add, Finset.sum_add_distrib]) fun x y => AddMonoidHom.ext fun z => by
      simp [mul_add, add_mul, Finset.sum_add_distrib]
  have hform : ∀ i y, form (α i) y = C.d i * c i y := fun i y => by
    change ∑ j, (C.d j : ℚ) * (∑ l, B j l * c l (α i)) * c j y = _
    simp_rw [h, hB]
    simp
  have hself : ∀ i, form (α i) (α i) = 2 * C.d i := fun i => by
    rw [hform, h, C.cartan_diag]
    push_cast
    ring
  refine ⟨⟨inferInstance, α, ϖ, c, form, hself, fun i lam => ?_, h, fun i => (hϖ i).1,
    fun i => (hϖ i).2⟩, rfl, rfl⟩
  have hd : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  rw [hself, hform]
  field_simp

end MainEquivalence
