import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadArrows
import Canon.Lemmas.MainEquivalence.Families.Proofs.SheafValues

/-!
# Arrows that lift along comparisons

Comparisons of objects over tuples commute with two arrows over an operation with one output, if
they do so where the operation itself is read.  So an arrow of one family lifts to another one, if
the arrows there are given by their readings.

## Main results

* `SatakeTheory.MainEquivalence.Comparison.commutes_of_operation`
* `SatakeTheory.MainEquivalence.Comparison.existsUnique_lift`
-/

universe u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A square, seen from the ends of selections. -/
theorem comp_eq_comp_of_squares {C : Type*} [Category* C] {A A' B B' X X' Y Y' : C} {s : A ⟶ B}
    {s' : A' ⟶ B'} {t : X ⟶ Y} {t' : X' ⟶ Y'} {f : B ⟶ Y} {f' : B' ⟶ Y'} {a : A ⟶ X} {a' : A' ⟶ X'}
    {c : A ⟶ A'} {d : X ⟶ X'} {c' : B ⟶ B'} {d' : Y ⟶ Y'} (h : s ≫ f = a ≫ t)
    (h' : s' ≫ f' = a' ≫ t') (ha : a ≫ d = c ≫ a') (hc : s ≫ c' = c ≫ s') (hd : t ≫ d' = d ≫ t') :
    s ≫ f ≫ d' = s ≫ c' ≫ f' := by
  rw [reassoc_of% h, hd, reassoc_of% ha, ← h', reassoc_of% hc]

namespace Comparison

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ y₁ : 𝒴₁} {x₂ y₂ : 𝒴₂}

/-- There is one arrow to an empty tuple of sheaves. -/
theorem eq_of_index_eq_zero {ρ : Operation π}
    {a b : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory} (φ ψ : a ⟶ b)
    (h : (imagedIndex hlift hfac ρ).obj b = FinPtd.of 0) : φ = ψ :=
  IsOperatorTuple.hom_ext (x := fun i : Fin 0 => i.elim0) (π := fun i => i.elim0) (fun i => i.elim0)
    (Operators.isOperatorCategory_homotopyIndex
      (valueTensor (imagedPrestack q hlift hfac ρ).deRham)) h fun i => i.elim0

omit [CharZero k] in
/-- Equations between readings at an operation are carried along maps of operations. -/
theorem read_comp_app_along {c : Comparison R₁ R₂ Z x₁ x₂} {d : Comparison R₁ R₂ Z y₁ y₂}
    {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} {ρ σ : Operation π} (hρ : Z ρ) (hσ : Z σ) (u : ρ ⟶ σ)
    {Y Y' : RootTuple σ} (f : Y ⟶ Y') {h₁ h₂ h₁' h₂'}
    (e₁ : P₁.IsHomLift ((RootTuple.operator σ).map f) a₁)
    (e₂ : P₂.IsHomLift ((RootTuple.operator σ).map f) a₂)
    (h : (R₁.read σ).map (⟨f, a₁, e₁⟩ : (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨Y', y₁, h₁'⟩) ≫
        d.app hσ Y' h₁' h₂' =
      c.app hσ Y h₁ h₂ ≫ (R₂.read σ).map
        (⟨f, a₂, e₂⟩ : (⟨Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨Y', y₂, h₂'⟩)) :
    (R₁.read ρ).map (⟨(RootTuple.along u).map f, a₁, e₁⟩ :
        (⟨(RootTuple.along u).obj Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶
          ⟨(RootTuple.along u).obj Y', y₁, h₁'⟩) ≫ d.app hρ ((RootTuple.along u).obj Y') h₁' h₂' =
      c.app hρ ((RootTuple.along u).obj Y) h₁ h₂ ≫ (R₂.read ρ).map
        (⟨(RootTuple.along u).map f, a₂, e₂⟩ :
          (⟨(RootTuple.along u).obj Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶
            ⟨(RootTuple.along u).obj Y', y₂, h₂'⟩) := by
  have h' := congrArg (pullImaged u).map h
  rw [Functor.map_comp, Functor.map_comp] at h'
  refine eq_of_heq (HEq.trans ?_ ((heq_of_eq h').trans (HEq.symm ?_)))
  · exact heq_comp (Functor.congr_obj (R₁.moveBase_read u) ⟨Y, x₁, h₁⟩)
      (Functor.congr_obj (R₁.moveBase_read u) ⟨Y', y₁, h₁'⟩)
      (Functor.congr_obj (R₂.moveBase_read u) ⟨Y', y₂, h₂'⟩)
      (Functor.hcongr_hom (R₁.moveBase_read u)
        (⟨f, a₁, e₁⟩ : (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨Y', y₁, h₁'⟩))
      (d.along hρ hσ u Y' _ _)
  · exact heq_comp (Functor.congr_obj (R₁.moveBase_read u) ⟨Y, x₁, h₁⟩)
      (Functor.congr_obj (R₂.moveBase_read u) ⟨Y, x₂, h₂⟩)
      (Functor.congr_obj (R₂.moveBase_read u) ⟨Y', y₂, h₂'⟩)
      (c.along hρ hσ u Y _ _)
      (Functor.hcongr_hom (R₂.moveBase_read u)
        (⟨f, a₂, e₂⟩ : (⟨Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨Y', y₂, h₂'⟩))

/-- **Comparisons commute with two arrows** over an operation with one output if they do so where
the operation itself is read. -/
theorem commutes_of_operation (hR₁ : R₁.KeepsSelections) {ρ : Operation π} (hρ : Z ρ)
    (ht : ∀ i, i = ρ.root) {c : Comparison R₁ R₂ Z x₁ x₂} {d : Comparison R₁ R₂ Z y₁ y₂}
    {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} (ha₁ : P₁.IsHomLift ρ.hom a₁) (ha₂ : P₂.IsHomLift ρ.hom a₂)
    {h₁ h₂ h₁' h₂'}
    (h : (R₁.read ρ).map (⟨RootTuple.operation ρ, a₁, ha₁⟩ :
        (⟨RootTuple.inputs ρ, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨RootTuple.output ρ, y₁, h₁'⟩) ≫
          d.app hρ (RootTuple.output ρ) h₁' h₂' =
      c.app hρ (RootTuple.inputs ρ) h₁ h₂ ≫ (R₂.read ρ).map (⟨RootTuple.operation ρ, a₂, ha₂⟩ :
        (⟨RootTuple.inputs ρ, x₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨RootTuple.output ρ, y₂, h₂'⟩)) :
    c.Commutes d a₁ a₂ where
  map_eq := by
    have e₁ := IsHomLift.fac' P₁ ρ.hom a₁
    have e₂ := IsHomLift.fac' P₂ ρ.hom a₂
    rw [e₁, e₂]
    simp
  map_comp_app {σ} hσ Y Y' f k₁ k₂ k₁' k₂' e₁ e₂ := by
    obtain ⟨A, B, g, r⟩ := ρ
    obtain ⟨⟨A', part, sel, pos, hm, hs⟩, pre, post, fac, hpos⟩ := Y
    obtain ⟨⟨B', part', sel', pos', hm', hs'⟩, pre', post', fac', hpos'⟩ := Y'
    obtain rfl : P₁.obj x₁ = A' := k₁
    obtain rfl : P₁.obj y₁ = B' := k₁'
    obtain rfl : P₁.obj x₁ = A := h₁
    obtain rfl : P₁.obj y₁ = B := h₁'
    let Y : RootTuple σ := ⟨⟨P₁.obj x₁, part, sel, pos, hm, hs⟩, pre, post, fac, hpos⟩
    let Y' : RootTuple σ := ⟨⟨P₁.obj y₁, part', sel', pos', hm', hs'⟩, pre', post', fac', hpos'⟩
    let ρ : Operation π := ⟨P₁.obj x₁, P₁.obj y₁, g, r⟩
    have hf : (RootTuple.operator σ).map f = g :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ P₁ _ _ _ a₁ e₁).trans
        (@IsHomLift.eq_of_isHomLift _ _ _ _ P₁ _ _ _ a₁ ha₁).symm
    have hpre : pre ≫ g = pre' := hf ▸ RootTuple.Hom.pre_map f
    have hpost : g ≫ post' = post := hf ▸ RootTuple.Hom.map_post f
    obtain hj | ⟨⟨j⟩⟩ := isEmpty_or_nonempty (Fin part'.card)
    · exact eq_of_index_eq_zero _ _ ((Functor.congr_obj (R₂.read_index σ) ⟨Y', y₂, k₂'⟩).trans
        (ULift.ext part' _ (Nat.eq_zero_of_not_pos fun h => hj.false ⟨0, h⟩)))
    have hr : positionMap π post' r = some σ.root :=
      (congrArg (positionMap π post') (ht (pos' j))).symm.trans (hpos' j)
    let u : σ ⟶ ρ := ⟨pre, post', by rw [hpost, fac], hr⟩
    let s : (RootTuple.along u).obj (RootTuple.inputs ρ) ⟶ Y :=
      { map := PartTuple.homMk (𝟙 _) fun i hi => by
          refine (congrArg (Option.bind · _) (congrFun (positionMap_id π (P₁.obj x₁)) i)).trans
            (Option.eq_none_iff_forall_ne_some.2 fun l hl => PartTuple.select_ofSet.1 hi ?_)
          obtain ⟨i', hi', -⟩ := Option.bind_eq_some_iff.1
            ((positionMap_comp π g post' i).symm.trans ((congrArg (positionMap π · i) hpost).trans
              ((congrArg (positionMap π post) (hs.1 hl)).symm.trans (hpos l))))
          exact hi'.trans (congrArg some (ht i'))
        pre_map := (Category.comp_id _).trans (Category.comp_id _)
        map_post := (Category.id_comp _).trans hpost.symm }
    let t : (RootTuple.along u).obj (RootTuple.output ρ) ⟶ Y' :=
      { map := PartTuple.homMk (𝟙 _) fun i hi =>
          ((PartTuple.select_ofSet (s := {r})).1 hi (ht i)).elim
        pre_map := (Category.comp_id _).trans hpre
        map_post := rfl }
    have hst : s ≫ f = (RootTuple.along u).map (RootTuple.operation ρ) ≫ t :=
      RootTuple.hom_ext ((Category.id_comp _).trans (hf.trans (Category.comp_id _).symm))
    have hs₁ : P₁.IsHomLift ((RootTuple.operator σ).map s) (𝟙 x₁) := IsHomLift.id rfl
    have ht₁ : P₁.IsHomLift ((RootTuple.operator σ).map t) (𝟙 y₁) := IsHomLift.id rfl
    have hs₂ : P₂.IsHomLift ((RootTuple.operator σ).map s) (𝟙 x₂) := isHomLift_id hs₁ c.obj_eq
    have ht₂ : P₂.IsHomLift ((RootTuple.operator σ).map t) (𝟙 y₂) := isHomLift_id ht₁ d.obj_eq
    have key := read_comp_app_along hσ hρ u (RootTuple.operation ρ) ha₁ ha₂ h
    have l₁ := isHomLift_of_comp_eq (R₁.read_index σ)
      (⟨f, a₁, e₁⟩ : (⟨Y, x₁, rfl⟩ : BaseChange _ P₁) ⟶ ⟨Y', y₁, rfl⟩)
    have l₂ := isHomLift_of_comp_eq (R₂.read_index σ)
      (⟨f, a₂, e₂⟩ : (⟨Y, x₂, k₂⟩ : BaseChange _ P₂) ⟶ ⟨Y', y₂, k₂'⟩)
    have l₃ := c.isHomLift hσ Y rfl k₂
    have l₄ := d.isHomLift hσ Y' rfl k₂'
    refine @Functor.IsStronglyCocartesian.ext _ _ _ _ (imagedIndex hlift hfac σ) _ _ _ _
      ((RootTuple.part σ).map s) _ (hR₁ s rfl rfl hs₁) _ _ ((RootTuple.part σ).map f) _ _ ?_ ?_ ?_
    · exact @IsHomLift.comp_lift_id_right _ _ _ _ _ _ _ _ _ _ _ _ l₁ _ l₄
    · exact @IsHomLift.comp_lift_id_left _ _ _ _ _ _ _ _ _ _ _ _ l₂ _ l₃
    refine comp_eq_comp_of_squares ?_ ?_ key (c.naturality hσ s _ _ _ _ hs₁ hs₂)
      (d.naturality hσ t _ _ _ _ ht₁ ht₂)
    · exact ((R₁.read σ).map_comp _ _).symm.trans ((congrArg (R₁.read σ).map (BaseChange.Hom.ext hst
        ((Category.id_comp a₁).trans (Category.comp_id a₁).symm))).trans ((R₁.read σ).map_comp _ _))
    · exact ((R₂.read σ).map_comp _ _).symm.trans ((congrArg (R₂.read σ).map (BaseChange.Hom.ext hst
        ((Category.id_comp a₂).trans (Category.comp_id a₂).symm))).trans ((R₂.read σ).map_comp _ _))

/-- **Arrows lift along comparisons** to arrows that commute with them. -/
theorem existsUnique_lift (hR₁ : R₁.KeepsSelections) {ρ : Operation π} (hρ : Z ρ)
    (ht : ∀ i, i = ρ.root) (c : Comparison R₁ R₂ Z x₁ x₂) (d : Comparison R₁ R₂ Z y₁ y₂)
    (hd : ∀ h₁ h₂, IsIso (d.app hρ (RootTuple.output ρ) h₁ h₂)) (h : R₁.ReadsArrows ρ x₁ y₁)
    {a₂ : x₂ ⟶ y₂} (ha₂ : P₂.IsHomLift ρ.hom a₂) :
    ∃! a₁ : x₁ ⟶ y₁, P₁.IsHomLift ρ.hom a₁ ∧ c.Commutes d a₁ a₂ := by
  have hx₂ : P₂.obj x₂ = ρ.src := IsHomLift.domain_eq P₂ ρ.hom a₂
  have hy₂ : P₂.obj y₂ = ρ.tgt := IsHomLift.codomain_eq P₂ ρ.hom a₂
  have hx₁ := c.obj_eq.trans hx₂
  have hy₁ := d.obj_eq.trans hy₂
  let i := @asIso _ _ _ _ _ (hd hy₁ hy₂)
  let b₂ : (⟨RootTuple.inputs ρ, x₂, hx₂⟩ : BaseChange (RootTuple.operator ρ) P₂) ⟶
    ⟨RootTuple.output ρ, y₂, hy₂⟩ := ⟨RootTuple.operation ρ, a₂, ha₂⟩
  have l₁ := c.isHomLift hρ (RootTuple.inputs ρ) hx₁ hx₂
  have l₂ : (imagedIndex hlift hfac ρ).IsHomLift (𝟙 _) i.hom :=
    d.isHomLift hρ (RootTuple.output ρ) hy₁ hy₂
  have l₃ : (imagedIndex hlift hfac ρ).IsHomLift ((RootTuple.part ρ).map (RootTuple.operation ρ))
    ((R₂.read ρ).map b₂) := isHomLift_of_comp_eq (R₂.read_index ρ) b₂
  obtain ⟨a₁, ⟨ha₁, e⟩, huniq⟩ := h hx₁ hy₁
    ((c.app hρ (RootTuple.inputs ρ) hx₁ hx₂ ≫ (R₂.read ρ).map b₂) ≫ i.inv) inferInstance
  exact ⟨a₁, ⟨ha₁, commutes_of_operation hR₁ hρ ht ha₁ ha₂ (i.eq_comp_inv.1 e)⟩, fun b hb =>
    huniq b ⟨hb.1, i.eq_comp_inv.2
      (hb.2.map_comp_app hρ (RootTuple.operation ρ) hx₁ hx₂ hy₁ hy₂ hb.1 ha₂)⟩⟩

end Comparison

end SatakeTheory.MainEquivalence
