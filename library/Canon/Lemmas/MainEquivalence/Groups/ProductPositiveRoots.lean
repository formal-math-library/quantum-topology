import Canon.Lemmas.MainEquivalence.Groups.Product

/-!
# The positive roots of a product of groups

## Main results

* `MainEquivalence.IsProduct.mem_positiveRoots_left`: the positive roots of the first factor are
  positive roots of the product.
* `MainEquivalence.IsProduct.closure_positiveCoroots`: products of simply connected groups are
  simply connected.
-/

noncomputable section

open HopfAlgebra TensorProduct Coalgebra

universe u

namespace MainEquivalence.IsProduct

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {X₁ X₂ X : Type u} [AddCommGroup X₁]
  [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P₁ : Pinning k H₁ X₁}
  {P₂ : Pinning k H₂ X₂} {P : Pinning k (H₁ ⊗[k] H₂) X} {j₁ : X₁ →+ X} {j₂ : X₂ →+ X}
  (h : IsProduct P₁ P₂ P j₁ j₂)

omit [CharZero k] in
/-- The unit lies in the Borel subgroup. -/
private theorem counit_eq_zero {a : H₁} (ha : a ∈ P₁.borel) : counit (R := k) a = 0 := by
  rw [← CoalgHomClass.counit_comp_apply P₁.torus a,
    show P₁.torus a = 0 from P₁.borel_le_ker_torus ha, map_zero]

include h

omit [CharZero k] in
/-- The Borel subgroup of the first factor lies in that of the product. -/
theorem borel_le_comap_leftFactor : P.borel ≤ P₁.borel.comap (leftFactor k H₁ H₂) := by
  rw [h.borel_eq]
  refine sup_le (Ideal.map_le_iff_le_comap.2 fun a ha => ?_)
    (Ideal.map_le_iff_le_comap.2 fun b hb => ?_)
  · refine (?_ : leftFactor k H₁ H₂ (a ⊗ₜ 1) ∈ P₁.borel)
    rwa [leftFactor_tmul, Bialgebra.counit_one, one_smul]
  · refine (?_ : leftFactor k H₁ H₂ (1 ⊗ₜ b) ∈ P₁.borel)
    rw [leftFactor_tmul, counit_eq_zero hb, zero_smul]
    exact zero_mem _

omit [CharZero k] in
/-- The Borel subgroup of the second factor lies in that of the product. -/
theorem borel_le_comap_rightFactor : P.borel ≤ P₂.borel.comap (rightFactor k H₁ H₂) := by
  rw [h.borel_eq]
  refine sup_le (Ideal.map_le_iff_le_comap.2 fun a ha => ?_)
    (Ideal.map_le_iff_le_comap.2 fun b hb => ?_)
  · refine (?_ : rightFactor k H₁ H₂ (a ⊗ₜ 1) ∈ P₂.borel)
    rw [rightFactor_tmul, counit_eq_zero ha, zero_smul]
    exact zero_mem _
  · refine (?_ : rightFactor k H₁ H₂ (1 ⊗ₜ b) ∈ P₂.borel)
    rwa [rightFactor_tmul, Bialgebra.counit_one, one_smul]

variable [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]

/-- The positive roots of the first factor are positive roots of the product. -/
theorem mem_positiveRoots_left {α : X₁} (hα : α ∈ P₁.positiveRoots) : j₁ α ∈ P.positiveRoots := by
  have : Algebra.FiniteType k (H₁ ⊗[k] H₂) := .trans ‹_› (.baseChange H₁)
  obtain ⟨ξ, hξ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  refine ⟨(map_ne_zero_iff _ h.injective_left).2 hα.1, (Submodule.ne_bot_iff _).2
    ⟨lieLeft ξ, ⟨lieLeft_mem_weightSpace h.torus_tmul hξ.1, P.mem_borelLie.2 fun a ha => ?_⟩,
      (map_ne_zero_iff _ injective_map_leftFactor).2 h0⟩⟩
  rw [PointDerivation.toForm_map]
  exact P₁.mem_borelLie.1 hξ.2 _ (h.borel_le_comap_leftFactor ha)

/-- The positive roots of the second factor are positive roots of the product. -/
theorem mem_positiveRoots_right {α : X₂} (hα : α ∈ P₂.positiveRoots) : j₂ α ∈ P.positiveRoots := by
  have : Algebra.FiniteType k (H₁ ⊗[k] H₂) := .trans ‹_› (.baseChange H₁)
  obtain ⟨ξ, hξ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  refine ⟨(map_ne_zero_iff _ h.injective_right).2 hα.1, (Submodule.ne_bot_iff _).2
    ⟨lieRight ξ, ⟨lieRight_mem_weightSpace h.torus_tmul hξ.1, P.mem_borelLie.2 fun a ha => ?_⟩,
      (map_ne_zero_iff _ injective_map_rightFactor).2 h0⟩⟩
  rw [PointDerivation.toForm_map]
  exact P₂.mem_borelLie.1 hξ.2 _ (h.borel_le_comap_rightFactor ha)

/-- **Products of simply connected groups are simply connected.** -/
theorem closure_positiveCoroots (h₁ : AddSubgroup.closure P₁.positiveCoroots = ⊤)
    (h₂ : AddSubgroup.closure P₂.positiveCoroots = ⊤) :
    AddSubgroup.closure P.positiveCoroots = ⊤ := by
  let e := (AddEquiv.ofBijective _ h.bijective).symm
  have he (x y) : e (j₁ x + j₂ y) = (x, y) :=
    (AddEquiv.ofBijective _ h.bijective).symm_apply_apply (x, y)
  have he₁ (x : X₁) : e (j₁ x) = (x, 0) := by simpa using he x 0
  have he₂ (y : X₂) : e (j₂ y) = (0, y) := by simpa using he 0 y
  have hl : ⊤ ≤ (AddSubgroup.closure P.positiveCoroots).comap
      (AddMonoidHom.compHom' ((AddMonoidHom.fst X₁ X₂).comp e.toAddMonoidHom)) := by
    refine h₁ ▸ (AddSubgroup.closure_le _).2 fun c ⟨α, hα, hc⟩ => AddSubgroup.subset_closure
      ⟨_, h.mem_positiveRoots_left hα, h.isCoroot_left hc ?_ ?_⟩
    · exact AddMonoidHom.ext fun x => congrArg (fun p => c p.1) (he₁ x)
    · exact AddMonoidHom.ext fun y => (congrArg (fun p => c p.1) (he₂ y)).trans (map_zero c)
  have hr : ⊤ ≤ (AddSubgroup.closure P.positiveCoroots).comap
      (AddMonoidHom.compHom' ((AddMonoidHom.snd X₁ X₂).comp e.toAddMonoidHom)) := by
    refine h₂ ▸ (AddSubgroup.closure_le _).2 fun c ⟨α, hα, hc⟩ => AddSubgroup.subset_closure
      ⟨_, h.mem_positiveRoots_right hα, h.isCoroot_right hc ?_ ?_⟩
    · exact AddMonoidHom.ext fun x => (congrArg (fun p => c p.2) (he₁ x)).trans (map_zero c)
    · exact AddMonoidHom.ext fun y => congrArg (fun p => c p.2) (he₂ y)
  refine eq_top_iff.2 fun c _ => ?_
  convert add_mem (AddSubgroup.mem_comap.1 (hl (AddSubgroup.mem_top (c.comp j₁))))
    (AddSubgroup.mem_comap.1 (hr (AddSubgroup.mem_top (c.comp j₂))))
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨⟨y, z⟩, rfl⟩ := h.bijective.2 x
  simp [he]

end MainEquivalence.IsProduct

end
