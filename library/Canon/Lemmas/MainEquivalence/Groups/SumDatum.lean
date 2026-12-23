import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# Sums of root data

Let `X` and `Y` be lattices in duality, let `X` contain `X₁` and `X₂` and `Y` contain `Y₁` and
`Y₂`, and let `X₁` be orthogonal to `Y₂` and `X₂` to `Y₁`.  Two root data on the pairs `X₁`, `Y₁`
and `X₂`, `Y₂` form one on `X` and `Y`, and the union of two bases is a base.

## Main definitions

* `MainEquivalence.IsOrthogonal`: the position of the lattices.
* `MainEquivalence.sumDatum`, `MainEquivalence.sumBase`: the root datum and the base.
-/

noncomputable section

open RootPairing Set

namespace MainEquivalence

/-- The union of the two sets of simple indices. -/
theorem coe_disjSum {α β : Type*} (s₁ : Finset α) (s₂ : Finset β) :
    (s₁.disjSum s₂ : Set (α ⊕ β)) = Sum.inl '' s₁ ∪ Sum.inr '' s₂ := by
  ext (i | i) <;> simp

/-- The projections of a sum of two lattices. -/
theorem exists_projections {X₁ X₂ X : Type*} [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X]
    {j₁ : X₁ →+ X} {j₂ : X₂ →+ X} (hj : Function.Bijective (j₁.coprod j₂)) :
    ∃ (q₁ : X →+ X₁) (q₂ : X →+ X₂), (∀ x, q₁ (j₁ x) = x) ∧ (∀ x, q₂ (j₁ x) = 0) ∧
      (∀ x, q₁ (j₂ x) = 0) ∧ (∀ x, q₂ (j₂ x) = x) ∧ ∀ x, j₁ (q₁ x) + j₂ (q₂ x) = x := by
  let e := AddEquiv.ofBijective (j₁.coprod j₂) hj
  have h₁ (x) : e.symm (j₁ x) = (x, 0) := e.symm_apply_eq.2 (by simp [e])
  have h₂ (x) : e.symm (j₂ x) = (0, x) := e.symm_apply_eq.2 (by simp [e])
  exact ⟨(AddMonoidHom.fst X₁ X₂).comp e.symm.toAddMonoidHom,
    (AddMonoidHom.snd X₁ X₂).comp e.symm.toAddMonoidHom, fun x ↦ congrArg Prod.fst (h₁ x),
    fun x ↦ congrArg Prod.snd (h₁ x), fun x ↦ congrArg Prod.fst (h₂ x),
    fun x ↦ congrArg Prod.snd (h₂ x), e.apply_symm_apply⟩

variable {ι₁ ι₂ X₁ X₂ X Y₁ Y₂ Y : Type*} [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X]
  [AddCommGroup Y₁] [AddCommGroup Y₂] [AddCommGroup Y] {R₁ : RootDatum ι₁ X₁ Y₁}
  {R₂ : RootDatum ι₂ X₂ Y₂} {p : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ} {i₁ : X₁ →+ X} {i₂ : X₂ →+ X} {c₁ : Y₁ →+ Y}
  {c₂ : Y₂ →+ Y}

variable (R₁ R₂ p i₁ i₂ c₁ c₂) in
/-- The maps `i₁`, `i₂`, `c₁` and `c₂` respect the pairings, and `X₁` is orthogonal to `Y₂` and `X₂`
to `Y₁`. -/
structure IsOrthogonal : Prop where
  left : ∀ x y, p (i₁ x) (c₁ y) = R₁.toLinearMap x y
  right : ∀ x y, p (i₂ x) (c₂ y) = R₂.toLinearMap x y
  left_right : ∀ x y, p (i₁ x) (c₂ y) = 0
  right_left : ∀ x y, p (i₂ x) (c₁ y) = 0

omit [AddCommGroup Y] in
/-- Every root is a sum of simple roots, or its opposite is. -/
theorem elim_mem_or_neg_mem (i₁ : X₁ →+ X) (i₂ : X₂ →+ X) (b₁ : R₁.Base) (b₂ : R₂.Base)
    (i : ι₁ ⊕ ι₂) :
    Sum.elim (i₁ ∘ R₁.root) (i₂ ∘ R₂.root) i ∈ AddSubmonoid.closure
      (Sum.elim (i₁ ∘ R₁.root) (i₂ ∘ R₂.root) '' (b₁.support.disjSum b₂.support)) ∨
    -Sum.elim (i₁ ∘ R₁.root) (i₂ ∘ R₂.root) i ∈ AddSubmonoid.closure
      (Sum.elim (i₁ ∘ R₁.root) (i₂ ∘ R₂.root) '' (b₁.support.disjSum b₂.support)) := by
  rw [coe_disjSum, image_union, image_image, image_image, AddSubmonoid.closure_union]
  have h₁ {x : X₁} (hx : x ∈ AddSubmonoid.closure (R₁.root '' b₁.support)) :
      i₁ x ∈ AddSubmonoid.closure ((fun i ↦ i₁ (R₁.root i)) '' b₁.support) := by
    simpa [AddMonoidHom.map_mclosure, image_image] using AddSubmonoid.mem_map_of_mem i₁ hx
  have h₂ {x : X₂} (hx : x ∈ AddSubmonoid.closure (R₂.root '' b₂.support)) :
      i₂ x ∈ AddSubmonoid.closure ((fun i ↦ i₂ (R₂.root i)) '' b₂.support) := by
    simpa [AddMonoidHom.map_mclosure, image_image] using AddSubmonoid.mem_map_of_mem i₂ hx
  rcases i with i | i
  · exact (b₁.root_mem_or_neg_mem i).imp (fun hi ↦ AddSubmonoid.mem_sup_left (h₁ hi))
      fun hi ↦ AddSubmonoid.mem_sup_left (map_neg i₁ _ ▸ h₁ hi)
  · exact (b₂.root_mem_or_neg_mem i).imp (fun hi ↦ AddSubmonoid.mem_sup_right (h₂ hi))
      fun hi ↦ AddSubmonoid.mem_sup_right (map_neg i₂ _ ▸ h₂ hi)

namespace IsOrthogonal

variable (h : IsOrthogonal R₁ R₂ p i₁ i₂ c₁ c₂)

include h

/-- The root data with roots and coroots exchanged. -/
theorem flip : IsOrthogonal R₁.flip R₂.flip p.flip c₁ c₂ i₁ i₂ :=
  ⟨fun x y ↦ h.left y x, fun x y ↦ h.right y x, fun x y ↦ h.right_left y x,
    fun x y ↦ h.left_right y x⟩

/-- The root data in the other order. -/
theorem swap : IsOrthogonal R₂ R₁ p i₂ i₁ c₂ c₁ :=
  ⟨h.right, h.left, h.right_left, h.left_right⟩

/-- The two sublattices meet in zero. -/
theorem eq_zero_of_eq {x : X₁} {x' : X₂} (hx : i₁ x = i₂ x') : x = 0 :=
  LinearMap.IsPerfPair.bijective_left (p := R₁.toLinearMap) |>.1 <| LinearMap.ext fun y ↦ by
    rw [← h.left, hx, h.right_left, map_zero, LinearMap.zero_apply]

/-- The lattice of the first root datum is a sublattice. -/
theorem injective : Function.Injective i₁ :=
  (injective_iff_map_eq_zero i₁).2 fun _ hx ↦ h.eq_zero_of_eq (hx.trans (map_zero i₂).symm)

/-- The roots of both root data are different. -/
theorem injective_elim : Function.Injective (Sum.elim (i₁ ∘ R₁.root) (i₂ ∘ R₂.root)) :=
  (h.injective.comp R₁.root.injective).sumElim (h.swap.injective.comp R₂.root.injective)
    fun i _ hij ↦ R₁.ne_zero i (h.eq_zero_of_eq hij)

/-- The reflection of one root in another. -/
theorem reflection_elim (i j : ι₁ ⊕ ι₂) :
    Sum.elim (i₁ ∘ R₁.root) (i₂ ∘ R₂.root) j - p (Sum.elim (i₁ ∘ R₁.root) (i₂ ∘ R₂.root) j)
        (Sum.elim (c₁ ∘ R₁.coroot) (c₂ ∘ R₂.coroot) i) • Sum.elim (i₁ ∘ R₁.root) (i₂ ∘ R₂.root) i =
      Sum.elim (i₁ ∘ R₁.root) (i₂ ∘ R₂.root)
        (Sum.elim (fun i ↦ (R₁.reflectionPerm i).sumCongr (Equiv.refl ι₂))
          (fun i ↦ (Equiv.refl ι₁).sumCongr (R₂.reflectionPerm i)) i j) := by
  rcases i with i | i <;> rcases j with j | j
  · refine Eq.trans ?_ (congrArg i₁ (R₁.reflectionPerm_root i j))
    rw [map_sub, map_zsmul, ← h.left]
    rfl
  · exact (congrArg (i₂ (R₂.root j) - · • i₁ (R₁.root i)) (h.right_left _ _)).trans (by simp)
  · exact (congrArg (i₁ (R₁.root j) - · • i₂ (R₂.root i)) (h.left_right _ _)).trans (by simp)
  · refine Eq.trans ?_ (congrArg i₂ (R₂.reflectionPerm_root i j))
    rw [map_sub, map_zsmul, ← h.right]
    rfl

/-- The simple roots are independent. -/
theorem linearIndepOn_elim (b₁ : R₁.Base) (b₂ : R₂.Base) : LinearIndepOn ℤ
    (Sum.elim (i₁ ∘ R₁.root) (i₂ ∘ R₂.root)) (b₁.support.disjSum b₂.support) := by
  have e₁ : LinearIndepOn ℤ (i₁ ∘ R₁.root) b₁.support :=
    b₁.linearIndepOn_root.map_injOn i₁.toIntLinearMap h.injective.injOn
  have e₂ : LinearIndepOn ℤ (i₂ ∘ R₂.root) b₂.support :=
    b₂.linearIndepOn_root.map_injOn i₂.toIntLinearMap h.swap.injective.injOn
  rw [coe_disjSum]
  refine (LinearIndepOn.image_of_comp Sum.inl (Sum.elim (i₁ ∘ R₁.root) (i₂ ∘ R₂.root))
    (by exact e₁)).union (LinearIndepOn.image_of_comp Sum.inr
      (Sum.elim (i₁ ∘ R₁.root) (i₂ ∘ R₂.root)) (by exact e₂)) ?_
  refine Submodule.disjoint_def.2 fun x h₁ h₂ ↦ ?_
  have m₁ : x ∈ LinearMap.range i₁.toIntLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨_, ⟨i, -, rfl⟩, rfl⟩; exact ⟨R₁.root i, rfl⟩) h₁
  have m₂ : x ∈ LinearMap.range i₂.toIntLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨_, ⟨i, -, rfl⟩, rfl⟩; exact ⟨R₂.root i, rfl⟩) h₂
  obtain ⟨⟨x, rfl⟩, ⟨x', hx⟩⟩ := And.intro m₁ m₂
  exact (congrArg i₁ (h.eq_zero_of_eq hx.symm)).trans (map_zero i₁)

end IsOrthogonal

variable [p.IsPerfPair] (h : IsOrthogonal R₁ R₂ p i₁ i₂ c₁ c₂)

/-- **The sum of two root data.** -/
def sumDatum : RootDatum (ι₁ ⊕ ι₂) X Y where
  toLinearMap := p
  root := ⟨_, h.injective_elim⟩
  coroot := ⟨_, h.flip.injective_elim⟩
  root_coroot_two := by
    rintro (i | i)
    exacts [(h.left _ _).trans (R₁.root_coroot_two i), (h.right _ _).trans (R₂.root_coroot_two i)]
  reflectionPerm := Sum.elim (fun i ↦ (R₁.reflectionPerm i).sumCongr (Equiv.refl ι₂))
    fun i ↦ (Equiv.refl ι₁).sumCongr (R₂.reflectionPerm i)
  reflectionPerm_root := h.reflection_elim
  reflectionPerm_coroot := h.flip.reflection_elim

/-- **The union of two bases.** -/
def sumBase (b₁ : R₁.Base) (b₂ : R₂.Base) : (sumDatum h).Base where
  support := b₁.support.disjSum b₂.support
  linearIndepOn_root := h.linearIndepOn_elim b₁ b₂
  linearIndepOn_coroot := h.flip.linearIndepOn_elim b₁.flip b₂.flip
  root_mem_or_neg_mem := elim_mem_or_neg_mem i₁ i₂ b₁ b₂
  coroot_mem_or_neg_mem := elim_mem_or_neg_mem c₁ c₂ b₁.flip b₂.flip

instance isReduced_sumDatum [R₁.IsReduced] [R₂.IsReduced] : (sumDatum h).IsReduced where
  eq_or_eq_neg i j hij := by
    have h₀ (i j) : LinearIndependent ℤ ![i₁ (R₁.root i), i₂ (R₂.root j)] :=
      LinearIndependent.pair_iff.2 fun s t e ↦ by
        have e₁ := congrArg (p · (c₁ (R₁.coroot i))) e
        have e₂ := congrArg (p · (c₂ (R₂.coroot j))) e
        simpa [h.left, h.right, h.left_right, h.right_left] using And.intro e₁ e₂
    rcases i with i | i <;> rcases j with j | j
    · refine (IsReduced.eq_or_eq_neg i j fun hl ↦ hij ?_).imp (congrArg i₁)
        fun e ↦ (congrArg i₁ e).trans (map_neg i₁ _)
      exact LinearIndependent.pair_iff.2 fun s t e ↦ LinearIndependent.pair_iff.1 hl s t
        (h.injective (by rw [map_add, map_zsmul, map_zsmul, map_zero]; exact e))
    · exact (hij (h₀ i j)).elim
    · exact (hij (LinearIndependent.pair_symm_iff.1 (h₀ j i))).elim
    · refine (IsReduced.eq_or_eq_neg i j fun hl ↦ hij ?_).imp (congrArg i₂)
        fun e ↦ (congrArg i₂ e).trans (map_neg i₂ _)
      exact LinearIndependent.pair_iff.2 fun s t e ↦ LinearIndependent.pair_iff.1 hl s t
        (h.swap.injective (by rw [map_add, map_zsmul, map_zsmul, map_zero]; exact e))

/-- The positive roots of the first root datum. -/
theorem isPos_inl (b₁ : R₁.Base) (b₂ : R₂.Base) (i : ι₁) :
    (sumBase h b₁ b₂).IsPos (.inl i) ↔ b₁.IsPos i := by
  obtain ⟨f, -, -, hf⟩ := b₁.exists_root_eq_sum_int i
  rw [Base.isPos_iff, Base.isPos_iff, Base.height_eq_sum hf,
    Base.height_eq_sum (f := Sum.elim f 0) (b := sumBase h b₁ b₂) (i := .inl i)]
  · simp [sumBase]
  · simpa [sumBase, sumDatum] using congrArg i₁ hf

/-- The positive roots of the second root datum. -/
theorem isPos_inr (b₁ : R₁.Base) (b₂ : R₂.Base) (i : ι₂) :
    (sumBase h b₁ b₂).IsPos (.inr i) ↔ b₂.IsPos i := by
  obtain ⟨f, -, -, hf⟩ := b₂.exists_root_eq_sum_int i
  rw [Base.isPos_iff, Base.isPos_iff, Base.height_eq_sum hf,
    Base.height_eq_sum (f := Sum.elim 0 f) (b := sumBase h b₁ b₂) (i := .inr i)]
  · simp [sumBase]
  · simpa [sumBase, sumDatum] using congrArg i₂ hf

/-- Root data on two lattices have a sum on the sum of the lattices. -/
theorem exists_isOrthogonal (hj : Function.Bijective (i₁.coprod i₂)) (R₁ : RootDatum ι₁ X₁ Y₁)
    (R₂ : RootDatum ι₂ X₂ Y₂) : ∃ c₁ c₂, IsOrthogonal R₁ R₂ (Module.Dual.eval ℤ X) i₁ i₂ c₁ c₂ := by
  obtain ⟨q₁, q₂, h₁₁, h₂₁, h₁₂, h₂₂, -⟩ := exists_projections hj
  refine ⟨(q₁.toIntLinearMap.dualMap ∘ₗ R₁.toLinearMap.flip).toAddMonoidHom,
    (q₂.toIntLinearMap.dualMap ∘ₗ R₂.toLinearMap.flip).toAddMonoidHom,
    fun x y ↦ congrArg (R₁.toLinearMap · y) (h₁₁ x),
    fun x y ↦ congrArg (R₂.toLinearMap · y) (h₂₂ x), fun x y ↦ ?_, fun x y ↦ ?_⟩
  · exact (congrArg (R₂.toLinearMap · y) (h₂₁ x)).trans (by simp)
  · exact (congrArg (R₁.toLinearMap · y) (h₁₂ x)).trans (by simp)

end MainEquivalence
