/-
The two-sided trace of a pairwise ambidextrous family with shifts.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.Presentation

/-!
# The two-sided trace on the ideal of a pairwise ambidextrous family

A family `A` has shifts when for every `V` in `A` every object `W` is a finite sum of objects `Q`
each with a member `V₁` and an object `U` such that `V` is a retract of `V₁ ⊗ U` and `Q ⊗ V₁` is
a finite sum of members of `A`.  In a graded category with a small set of bad degrees, `V₁` is
taken in a degree that makes `Q ⊗ V₁` generic.

An object `W` is stable on the left when every product `W ⊗ V` with a member is presented and its
form is the left partial trace weighted by `d(V)` (`IsLeftStable`). Then tensoring on the left by
`W` keeps objects presented and the trace on them is compatible with the two partial traces. The
unit object and the members are stable without any further hypothesis, stable objects are closed
under tensor products, and with shifts every object is stable.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace ModifiedTrace

open PivotalCategoryB TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]

attribute [local instance] leftDualPairing RightPresentation.fintype

/-- The identity of `P` is a finite sum of composites through members of `A`. -/
def SplitsThrough (A : ObjectProperty C) (P : C) : Prop :=
  ∃ (n : ℕ) (T : Fin n → C) (a : ∀ i, P ⟶ T i) (b : ∀ i, T i ⟶ P),
    (∀ i, A (T i)) ∧ ∑ i, a i ≫ b i = 𝟙 P

/-- For every member `V`, every object is a finite sum of objects `Q` such that `V` is a retract
of `V₁ ⊗ U` for a member `V₁` with `Q ⊗ V₁` a sum of members. -/
def HasShifts (A : ObjectProperty C) : Prop :=
  ∀ (W : C) {V : C}, A V → ∃ (n : ℕ) (Q : Fin n → C) (a : ∀ l, W ⟶ Q l) (b : ∀ l, Q l ⟶ W),
    ∑ l, a l ≫ b l = 𝟙 W ∧ ∀ l, ∃ V₁ U : C, A V₁ ∧ SplitsThrough A (Q l ⊗ V₁) ∧
      Nonempty (Retract V (V₁ ⊗ U))

variable [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}

/-- If `V` is a retract of `V₁ ⊗ U` and `W ⊗ V₁` is a sum of members, then `W ⊗ V` is presented
and its form is `d(V)` times the scalar of the left partial trace. -/
theorem IsPairwiseAmbidextrous.exists_presentation_of_shift (h : IsPairwiseAmbidextrous k A d)
    {V V₁ U W : C} (hV : A V) (hV₁ : A V₁) (hW : SplitsThrough A (W ⊗ V₁))
    (r : Retract V (V₁ ⊗ U)) :
    ∃ π : RightPresentation A (W ⊗ V), ∀ f : W ⊗ V ⟶ W ⊗ V,
      π.trace d f = d V * endScalar k (Pivotal.leftPartialTrace W Wᘁ f) := by
  obtain ⟨n, T, a, b, hT, hab⟩ := hW
  refine ⟨{
    Index := Fin n
    obj := T
    mem := hT
    other := fun _ => U
    inj := fun j => b j ▷ U ≫ (α_ W V₁ U).hom ≫ W ◁ r.r
    proj := fun j => W ◁ r.i ≫ (α_ W V₁ U).inv ≫ a j ▷ U
    sum_eq := by
      simp only [Category.assoc]
      simp_rw [← comp_whiskerRight_assoc, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
        ← sum_whiskerRight, hab, id_whiskerRight]
      simp [← MonoidalCategory.whiskerLeft_comp, r.retract] }, fun f => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (α_ W V₁ U).hom ≫ W ◁ r.r ≫ f ≫ W ◁ r.i ≫ (α_ W V₁ U).inv := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = Pivotal.rightPartialTrace U Uᘁ g := ⟨_, rfl⟩
  have h1 : ∀ j, Pivotal.rightPartialTrace U Uᘁ ((b j ▷ U ≫ (α_ W V₁ U).hom ≫ W ◁ r.r) ≫ f ≫
      (W ◁ r.i ≫ (α_ W V₁ U).inv ≫ a j ▷ U)) = b j ≫ G ≫ a j := fun j => by
    rw [hG, ← Pivotal.rightPartialTrace_comp_right, ← Pivotal.rightPartialTrace_comp_left, hg]
    simp
  calc _ = ∑ j, d (T j) * endScalar k (b j ≫ G ≫ a j) :=
        Finset.sum_congr rfl fun j _ => congrArg (fun x => d (T j) * endScalar k x) (h1 j)
    _ = ∑ j, d V₁ * endScalar k (Pivotal.leftPartialTrace W Wᘁ ((G ≫ a j) ≫ b j)) :=
        Finset.sum_congr rfl fun j _ => (h.key_left hV₁ (hT j) (G ≫ a j) (b j)).symm
    _ = d V₁ * endScalar k (Pivotal.leftPartialTrace W Wᘁ G) := by
        rw [← Finset.mul_sum, ← TensorCat.endScalar_sum (h.simple hV₁).bijective_algebraMap,
          ← Pivotal.leftPartialTrace_sum]
        simp_rw [Category.assoc, ← Preadditive.comp_sum, hab, Category.comp_id]
    _ = d V₁ * endScalar k (Pivotal.rightPartialTrace U Uᘁ
          (r.r ≫ Pivotal.leftPartialTrace W Wᘁ f ≫ r.i)) := by
        rw [hG, Pivotal.leftPartialTrace_rightPartialTrace (Wᘁ : C) (Uᘁ : C), hg,
          ← Pivotal.leftPartialTrace_comp_right, ← Pivotal.leftPartialTrace_comp_left]
        simp
    _ = _ := by
        obtain ⟨c, hc⟩ : ∃ c, c = endScalar k (Pivotal.leftPartialTrace W Wᘁ f) := ⟨_, rfl⟩
        rw [← (h.simple hV).endScalar_smul_id_eq (Pivotal.leftPartialTrace W Wᘁ f), ← hc,
          Linear.smul_comp, Category.id_comp, Linear.comp_smul, Pivotal.rightPartialTrace_smul,
          TensorCat.endScalar_smul (h.simple hV₁).bijective_algebraMap, mul_left_comm,
          h.key_right hV₁ hV r.r r.i, r.retract,
          (h.simple hV).endScalar_eq (one_smul k (𝟙 V)).symm,
          (h.simple hV).endScalar_eq (rfl : c • 𝟙 V = c • 𝟙 V)]
        ring

/-- With shifts `W ⊗ V` is presented for every member `V` and every `W`, and its form is `d(V)`
times the scalar of the left partial trace. -/
theorem IsPairwiseAmbidextrous.exists_presentation_left (h : IsPairwiseAmbidextrous k A d)
    (hA : HasShifts A) {V : C} (hV : A V) (W : C) :
    ∃ π : RightPresentation A (W ⊗ V), ∀ f : W ⊗ V ⟶ W ⊗ V,
      π.trace d f = d V * endScalar k (Pivotal.leftPartialTrace W Wᘁ f) := by
  obtain ⟨n, Q, a, b, hab, hQ⟩ := hA W hV
  have hQ' : ∀ l, ∃ π : RightPresentation A (Q l ⊗ V), ∀ f : Q l ⊗ V ⟶ Q l ⊗ V,
      π.trace d f = d V * endScalar k (Pivotal.leftPartialTrace (Q l) (Q l)ᘁ f) := fun l => by
    obtain ⟨V₁, U, h₁, hs, ⟨r⟩⟩ := hQ l
    exact h.exists_presentation_of_shift hV h₁ hs r
  choose π hπ using hQ'
  have hab' : ∑ l, a l ▷ V ≫ b l ▷ V = 𝟙 (W ⊗ V) := by
    simp_rw [← comp_whiskerRight, ← sum_whiskerRight, hab, id_whiskerRight]
  refine ⟨RightPresentation.sum _ _ hab' π, fun f => ?_⟩
  rw [RightPresentation.trace_sum_eq]
  calc _ = ∑ l, d V * endScalar k (Pivotal.leftPartialTrace W Wᘁ ((a l ≫ b l) ▷ V ≫ f)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hπ, comp_whiskerRight, Category.assoc,
          Pivotal.leftPartialTrace_cyclic W Wᘁ (Q l) (Q l)ᘁ (a l) (matesAgree _)]
        simp
    _ = _ := by
        rw [← Finset.mul_sum, ← TensorCat.endScalar_sum (h.simple hV).bijective_algebraMap,
          ← Pivotal.leftPartialTrace_sum, ← Preadditive.sum_comp, ← sum_whiskerRight, hab,
          id_whiskerRight, Category.id_comp]

/-- For every member `V` the object `W ⊗ V` is presented and its form is `d(V)` times the scalar
of the left partial trace. -/
def IsLeftStable (A : ObjectProperty C) (d : C → k) (W : C) : Prop :=
  ∀ ⦃V : C⦄, A V → ∃ π : RightPresentation A (W ⊗ V), ∀ f : W ⊗ V ⟶ W ⊗ V,
    π.trace d f = d V * endScalar k (Pivotal.leftPartialTrace W Wᘁ f)

/-- With shifts every object is stable on the left. -/
theorem IsPairwiseAmbidextrous.isLeftStable_of_hasShifts (h : IsPairwiseAmbidextrous k A d)
    (hA : HasShifts A) (W : C) : IsLeftStable A d W :=
  fun _ hV => h.exists_presentation_left hA hV W

omit [MonoidalLinear k C] in
/-- Tensoring on the left by a stable object keeps objects presented, and the form on `W ⊗ P` is
the form on `P` at the left partial trace over `W`. -/
theorem IsLeftStable.exists_presentation_tensorLeft {W : C} (hW : IsLeftStable A d W) {P : C}
    (π : RightPresentation A P) :
    ∃ σ : RightPresentation A (W ⊗ P), ∀ f : W ⊗ P ⟶ W ⊗ P,
      σ.trace d f = π.trace d (Pivotal.leftPartialTrace W Wᘁ f) := by
  choose σ hσ using fun i => hW (π.mem i)
  have hab : ∑ i, (W ◁ π.proj i ≫ (α_ W (π.obj i) (π.other i)).inv) ≫
      ((α_ W (π.obj i) (π.other i)).hom ≫ W ◁ π.inj i) = 𝟙 (W ⊗ P) := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← whiskerLeft_sum, π.sum_eq, MonoidalCategory.whiskerLeft_id]
  refine ⟨RightPresentation.sum _ _ hab fun i => (σ i).tensorRight (π.other i), fun f => ?_⟩
  rw [RightPresentation.trace_sum_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RightPresentation.trace_tensorRight, hσ,
    Pivotal.leftPartialTrace_rightPartialTrace (Wᘁ : C) ((π.other i)ᘁ : C),
    ← Pivotal.leftPartialTrace_comp_right, ← Pivotal.leftPartialTrace_comp_left]
  simp

/-- The objects presented on the right by `A`. -/
abbrev IsPresented (A : ObjectProperty C) (P : C) : Prop :=
  Nonempty (RightPresentation A P)

/-- The form of a chosen presentation, as a linear form. -/
noncomputable def IsPairwiseAmbidextrous.presentedTrace (h : IsPairwiseAmbidextrous k A d) {P : C}
    (hP : IsPresented A P) : (P ⟶ P) →ₗ[k] k where
  toFun := hP.some.trace d
  map_add' := hP.some.trace_add h
  map_smul' := hP.some.trace_smul h

variable (h : IsPairwiseAmbidextrous k A d)

/-- The trace does not depend on the presentation. -/
theorem IsPairwiseAmbidextrous.presentedTrace_eq {P : C} (hP : IsPresented A P)
    (π : RightPresentation A P) (f : P ⟶ P) : h.presentedTrace hP f = π.trace d f :=
  hP.some.trace_eq h π f

/-- The trace is cyclic. -/
theorem IsPairwiseAmbidextrous.presentedTrace_comp_comm {P Q : C} (hP : IsPresented A P)
    (hQ : IsPresented A Q) (a : P ⟶ Q) (b : Q ⟶ P) :
    h.presentedTrace hP (a ≫ b) = h.presentedTrace hQ (b ≫ a) :=
  hP.some.trace_comp_comm h hQ.some a b

/-- The value on a member. -/
theorem IsPairwiseAmbidextrous.presentedTrace_of_mem {V : C} (hV : A V) (hP : IsPresented A V)
    (f : V ⟶ V) : h.presentedTrace hP f = d V * endScalar k f := by
  obtain ⟨c, rfl⟩ := (h.simple hV).2 f
  rw [h.presentedTrace_eq hP (RightPresentation.single hV)]
  change (RightPresentation.single hV).trace d (c • 𝟙 V) = _
  rw [RightPresentation.trace_smul h, (h.simple hV).endScalar_eq rfl]
  simp only [RightPresentation.trace, Finset.univ_unique, Finset.sum_singleton, Category.id_comp,
    Iso.hom_inv_id]
  rw [← Pivotal.rightPartialTrace_eq_of_matesAgree (𝟙_ C) (𝟙_ C) _ matesAgree_id_unit]
  dsimp only [Pivotal.rightPartialTrace]
  rw [mul_comm]
  congr 1
  rw [(h.simple hV).endScalar_eq (a := 1), mul_one]
  rw [one_smul]
  change (ρ_ V).inv ≫ V ◁ (ρ_ (𝟙_ C)).inv ≫ (α_ V (𝟙_ C) (𝟙_ C)).inv ≫
    𝟙 (V ⊗ 𝟙_ C) ▷ 𝟙_ C ≫ (α_ V (𝟙_ C) (𝟙_ C)).hom ≫ V ◁ (ρ_ (𝟙_ C)).hom ≫ (ρ_ V).hom = 𝟙 V
  monoidal

/-- The presented objects are closed under tensoring on the right, and the trace is compatible
with the right partial trace. -/
theorem IsPairwiseAmbidextrous.presentedTrace_tensorRight {P : C} (hP : IsPresented A P) (W : C) :
    ∃ hPW : IsPresented A (P ⊗ W), ∀ f : P ⊗ W ⟶ P ⊗ W,
      h.presentedTrace hPW f = h.presentedTrace hP (Pivotal.rightPartialTrace W Wᘁ f) := by
  refine ⟨⟨hP.some.tensorRight W⟩, fun f => ?_⟩
  rw [h.presentedTrace_eq _ (hP.some.tensorRight W), RightPresentation.trace_tensorRight]
  rfl

/-- The presented objects are closed under tensoring on the left by a stable object, and the
trace is compatible with the left partial trace. -/
theorem IsPairwiseAmbidextrous.presentedTrace_tensorLeft {P W : C} (hW : IsLeftStable A d W)
    (hP : IsPresented A P) :
    ∃ hWP : IsPresented A (W ⊗ P), ∀ f : W ⊗ P ⟶ W ⊗ P,
      h.presentedTrace hWP f = h.presentedTrace hP (Pivotal.leftPartialTrace W Wᘁ f) := by
  obtain ⟨σ, hσ⟩ := hW.exists_presentation_tensorLeft hP.some
  refine ⟨⟨σ⟩, fun f => ?_⟩
  rw [h.presentedTrace_eq _ σ, hσ]
  rfl

include h in
/-- The members are stable on the left: this is ambidexterity. -/
theorem IsPairwiseAmbidextrous.isLeftStable_of_mem {W : C} (hW : A W) : IsLeftStable A d W := by
  intro V hV
  refine ⟨(RightPresentation.single hW).tensorRight V, fun f => ?_⟩
  rw [RightPresentation.trace_tensorRight, ← h.presentedTrace_eq ⟨RightPresentation.single hW⟩,
    h.presentedTrace_of_mem hW, h.ambidextrous hW hV]

include h in
/-- The unit object is stable on the left. -/
theorem IsPairwiseAmbidextrous.isLeftStable_unit : IsLeftStable A d (𝟙_ C) := by
  intro V hV
  refine ⟨RightPresentation.sum (Q := fun _ : Unit => V) (fun _ => (λ_ V).hom)
    (fun _ => (λ_ V).inv) (by simp) fun _ => RightPresentation.single hV, fun f => ?_⟩
  rw [RightPresentation.trace_sum_eq, Fintype.sum_unique,
    ← h.presentedTrace_eq ⟨RightPresentation.single hV⟩, h.presentedTrace_of_mem hV,
    ← Pivotal.leftPartialTrace_eq_of_matesAgree (𝟙_ C) (𝟙_ C) _ matesAgree_id_unit]
  refine congrArg (fun t => d V * endScalar k t) ?_
  dsimp only [Pivotal.leftPartialTrace]
  change (λ_ V).inv ≫ f ≫ (λ_ V).hom = (λ_ V).inv ≫ (ρ_ (𝟙_ C)).inv ▷ V ≫
    (α_ (𝟙_ C) (𝟙_ C) V).hom ≫ 𝟙_ C ◁ f ≫ (α_ (𝟙_ C) (𝟙_ C) V).inv ≫
      (ρ_ (𝟙_ C)).hom ▷ V ≫ (λ_ V).hom
  monoidal

omit [MonoidalLinear k C] in
/-- A tensor product of stable objects is stable. -/
theorem IsLeftStable.tensor {W W' : C} (hW : IsLeftStable A d W)
    (hW' : IsLeftStable A d W') : IsLeftStable A d (W ⊗ W') := by
  intro V hV
  obtain ⟨π, hπ⟩ := hW' hV
  obtain ⟨σ, hσ⟩ := hW.exists_presentation_tensorLeft π
  refine ⟨RightPresentation.sum (Q := fun _ : Unit => W ⊗ (W' ⊗ V)) (fun _ => (α_ W W' V).hom)
    (fun _ => (α_ W W' V).inv) (by simp) fun _ => σ, fun f => ?_⟩
  rw [RightPresentation.trace_sum_eq, Fintype.sum_unique, hσ, hπ,
    ← Pivotal.leftPartialTrace_eq_of_matesAgree (W ⊗ W') ((W'ᘁ : C) ⊗ (Wᘁ : C)) _
      (matesAgree_id_tensor_rightDual W W'), Pivotal.leftPartialTrace_tensor]

end ModifiedTrace
