import Canon.Lemmas.MainEquivalence.Families.Proofs.LiftedComparisons
import Canon.Lemmas.MainEquivalence.Families.Proofs.OutputReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.SinglePositions

/-!
# Commuting comparisons at single positions

Comparisons of objects commute with two arrows if they do so at all operations with one position
(`Comparison.commutes_of_single`).  There the equation follows from the one at the operation of the
arrows, and this one may be tested after inverse images that are faithful.

## Main results

* `SatakeTheory.MainEquivalence.Comparison.commutes_of_single`: single positions suffice.
* `SatakeTheory.MainEquivalence.Comparison.map_comp_app_of_operation`: the operation suffices.
* `SatakeTheory.MainEquivalence.Comparison.read_comp_app_of_along`: inverse images suffice.
-/

universe u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Three commutative squares in a row. -/
theorem comp_eq_comp_of_three {C : Type*} [Category* C] {A A' B B' X X' Y Y' : C} {s : A ⟶ B}
    {s' : A' ⟶ B'} {p : B ⟶ X} {p' : B' ⟶ X'} {t : X ⟶ Y} {t' : X' ⟶ Y'} {a : A ⟶ A'} {b : B ⟶ B'}
    {x : X ⟶ X'} {y : Y ⟶ Y'} {f : A ⟶ Y} {f' : A' ⟶ Y'} (hf : s ≫ p ≫ t = f)
    (hf' : s' ≫ p' ≫ t' = f') (h : s ≫ b = a ≫ s') (h' : p ≫ x = b ≫ p') (h'' : t ≫ y = x ≫ t') :
    f ≫ y = a ≫ f' := by
  rw [← hf, ← hf', Category.assoc, Category.assoc, h'', reassoc_of% h', reassoc_of% h]

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ y₁ z₁ : 𝒴₁} {x₂ y₂ z₂ : 𝒴₂}

namespace Comparison

/-- **Comparisons commute with two arrows** if they do so at all single positions. -/
theorem commutes_of_single [CharZero k] (hR₂ : R₂.KeepsSelections) {c : Comparison R₁ R₂ Z x₁ x₂}
    {d : Comparison R₁ R₂ Z y₁ y₂} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} {S X : O} {α : S ⟶ X}
    (ha₁ : P₁.IsHomLift α a₁) (ha₂ : P₂.IsHomLift α a₂) (h₁ : P₁.obj y₁ = X) (h₂ : P₂.obj y₂ = X)
    (H : ∀ {ρ : Operation π} (hρ : Z ρ) {i : Fin (π.obj X).card} (u : ρ ⟶ Operation.identity X i)
      {Y : RootTuple ρ} (f : Y ⟶ RootTuple.single u) (k₁ k₂)
      (e₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) a₁)
      (e₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) a₂),
      (R₁.read ρ).map (⟨f, a₁, e₁⟩ : (⟨Y, x₁, k₁⟩ : BaseChange _ P₁) ⟶ ⟨.single u, y₁, h₁⟩) ≫
          d.app hρ (RootTuple.single u) h₁ h₂ =
        c.app hρ Y k₁ k₂ ≫ (R₂.read ρ).map
          (⟨f, a₂, e₂⟩ : (⟨Y, x₂, k₂⟩ : BaseChange _ P₂) ⟶ ⟨.single u, y₂, h₂⟩)) :
    c.Commutes d a₁ a₂ where
  map_eq := by
    have r₁ := IsHomLift.fac' P₁ α a₁
    have r₂ := IsHomLift.fac' P₂ α a₂
    rw [r₁, r₂]
    simp
  map_comp_app {ρ} hρ Y Y' f k₁ k₂ k₁' k₂' e₁ e₂ := by
    obtain rfl : X = Y'.tuple.whole := h₁.symm.trans k₁'
    refine ImagedReadings.hom_ext hR₂ fun j => ?_
    have i₁ : P₁.IsHomLift ((RootTuple.operator ρ).map (Y'.select j)) (𝟙 y₁) := IsHomLift.id k₁'
    have i₂ : P₂.IsHomLift ((RootTuple.operator ρ).map (Y'.select j)) (𝟙 y₂) := IsHomLift.id k₂'
    have e₁' : P₁.IsHomLift ((RootTuple.operator ρ).map (f ≫ Y'.select j)) a₁ :=
      inferInstanceAs (P₁.IsHomLift ((RootTuple.operator ρ).map f ≫ 𝟙 _) a₁)
    have e₂' : P₂.IsHomLift ((RootTuple.operator ρ).map (f ≫ Y'.select j)) a₂ :=
      inferInstanceAs (P₂.IsHomLift ((RootTuple.operator ρ).map f ≫ 𝟙 _) a₂)
    have r := H hρ (Y'.toPosition j) (f ≫ Y'.select j) k₁ k₂ e₁' e₂'
    have r' := d.naturality hρ (Y'.select j) k₁' k₂' k₁' k₂' i₁ i₂
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) r'.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (R₁.map_comp_map e₁ i₁ rfl
        (Category.comp_id _) e₁')).trans (r.trans ((congrArg (_ ≫ ·) (R₂.map_comp_map e₂ i₂ rfl
          (Category.comp_id _) e₂').symm).trans (Category.assoc _ _ _).symm)))))

/-- Equations at an operation give those at its output, wherever it is read. -/
theorem map_comp_app_of_operation {ρ σ : Operation π} (hρ : Z ρ) (hσ : Z σ)
    {c : Comparison R₁ R₂ Z x₁ x₂} {d : Comparison R₁ R₂ Z y₁ y₂} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂}
    (ha₁ : P₁.IsHomLift σ.hom a₁) (ha₂ : P₂.IsHomLift σ.hom a₂) {h₁ h₂ h₁' h₂'}
    (h : (R₁.read σ).map (⟨RootTuple.operation σ, a₁, ha₁⟩ :
        (⟨RootTuple.inputs σ, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨RootTuple.output σ, y₁, h₁'⟩) ≫
          d.app hσ (RootTuple.output σ) h₁' h₂' =
      c.app hσ (RootTuple.inputs σ) h₁ h₂ ≫ (R₂.read σ).map (⟨RootTuple.operation σ, a₂, ha₂⟩ :
        (⟨RootTuple.inputs σ, x₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨RootTuple.output σ, y₂, h₂'⟩))
    (u : ρ ⟶ Operation.identity σ.tgt σ.root) {Y : RootTuple ρ} (f : Y ⟶ RootTuple.single u) (k₁ k₂)
    (e₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) a₁)
    (e₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) a₂) :
    (R₁.read ρ).map (⟨f, a₁, e₁⟩ : (⟨Y, x₁, k₁⟩ : BaseChange _ P₁) ⟶ ⟨.single u, y₁, h₁'⟩) ≫
        d.app hρ (RootTuple.single u) h₁' h₂' =
      c.app hρ Y k₁ k₂ ≫ (R₂.read ρ).map
        (⟨f, a₂, e₂⟩ : (⟨Y, x₂, k₂⟩ : BaseChange _ P₂) ⟶ ⟨.single u, y₂, h₂'⟩) := by
  obtain ⟨A, B, g, r⟩ := σ
  obtain rfl : A = Y.tuple.whole := h₁.symm.trans k₁
  have hf : (RootTuple.operator ρ).map f = g :=
    (@IsHomLift.fac _ _ _ _ P₁ _ _ _ _ _ a₁ e₁).trans
      (@IsHomLift.fac _ _ _ _ P₁ _ _ _ _ g a₁ ha₁).symm
  have hpost : g ≫ u.post = Y.post := hf ▸ RootTuple.Hom.map_post f
  have hpre : Y.pre ≫ g = u.pre := hf ▸ RootTuple.Hom.pre_map f
  let w : ρ ⟶ operationAt g r :=
    ⟨Y.pre, u.post, (congrArg (Y.pre ≫ ·) hpost).trans Y.fac, u.map_root⟩
  let l : Fin (RootTuple.single u).tuple.part.card :=
    ⟨0, (PartTuple.card_ofSet_singleton r).symm ▸ Nat.one_pos⟩
  have hl : (RootTuple.single u).tuple.position l = r := PartTuple.position_mem_ofSet (s := {r}) l
  let s : Y ⟶ (RootTuple.along w).obj (RootTuple.inputs _) :=
    { map := PartTuple.homMk (𝟙 _) fun i hi =>
        (congrArg (Option.bind · _) (congrFun (positionMap_id π Y.tuple.whole) i)).trans
          (PartTuple.select_ofSet.2 fun h => PartTuple.positionMap_ne (RootTuple.Hom.map f) hi l
            ((congrArg (positionMap π · i) hf).trans (h.trans (congrArg some hl.symm))))
      pre_map := rfl
      map_post := (Category.id_comp _).trans hpost }
  let t : (RootTuple.along w).obj (RootTuple.output _) ⟶ RootTuple.single u :=
    { map := 𝟙 _
      pre_map := (Category.comp_id _).trans hpre
      map_post := rfl }
  have hst : s ≫ (RootTuple.along w).map (RootTuple.operation _) ≫ t = f := RootTuple.hom_ext
    ((Category.id_comp _).trans ((Category.comp_id _).trans hf.symm))
  have hs₁ : P₁.IsHomLift ((RootTuple.operator ρ).map s) (𝟙 x₁) := IsHomLift.id k₁
  have hs₂ : P₂.IsHomLift ((RootTuple.operator ρ).map s) (𝟙 x₂) := IsHomLift.id k₂
  have ht₁ : P₁.IsHomLift ((RootTuple.operator ρ).map t) (𝟙 y₁) := IsHomLift.id h₁'
  have ht₂ : P₂.IsHomLift ((RootTuple.operator ρ).map t) (𝟙 y₂) := IsHomLift.id h₂'
  have key := read_comp_app_along hρ hσ w (RootTuple.operation _) ha₁ ha₂ h
  refine comp_eq_comp_of_three ?_ ?_ (c.naturality hρ s _ _ _ _ hs₁ hs₂) key
    (d.naturality hρ t _ _ _ _ ht₁ ht₂)
  · exact (congrArg (_ ≫ ·) ((R₁.read ρ).map_comp _ _).symm).trans
      (((R₁.read ρ).map_comp _ _).symm.trans (congrArg (R₁.read ρ).map (BaseChange.Hom.ext hst
        ((Category.id_comp _).trans (Category.comp_id _)))))
  · exact (congrArg (_ ≫ ·) ((R₂.read ρ).map_comp _ _).symm).trans
      (((R₂.read ρ).map_comp _ _).symm.trans (congrArg (R₂.read ρ).map (BaseChange.Hom.ext hst
        ((Category.id_comp _).trans (Category.comp_id _)))))

/-- Equations between readings hold at an operation if they do so after inverse images that are
faithful. -/
theorem read_comp_app_of_along {c : Comparison R₁ R₂ Z x₁ x₂} {d : Comparison R₁ R₂ Z y₁ y₂}
    {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} {ρ σ : Operation π} (hρ : Z ρ) (hσ : Z σ) (u : ρ ⟶ σ)
    (hu : (pullImaged (hlift := hlift) (hfac := hfac) u).Faithful)
    {Y Y' : RootTuple σ} (f : Y ⟶ Y') {h₁ h₂ h₁' h₂'}
    (e₁ : P₁.IsHomLift ((RootTuple.operator σ).map f) a₁)
    (e₂ : P₂.IsHomLift ((RootTuple.operator σ).map f) a₂)
    (h : (R₁.read ρ).map (⟨(RootTuple.along u).map f, a₁, e₁⟩ :
          (⟨(RootTuple.along u).obj Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶
            ⟨(RootTuple.along u).obj Y', y₁, h₁'⟩) ≫ d.app hρ ((RootTuple.along u).obj Y') h₁' h₂' =
      c.app hρ ((RootTuple.along u).obj Y) h₁ h₂ ≫ (R₂.read ρ).map
        (⟨(RootTuple.along u).map f, a₂, e₂⟩ :
          (⟨(RootTuple.along u).obj Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶
            ⟨(RootTuple.along u).obj Y', y₂, h₂'⟩)) :
    (R₁.read σ).map (⟨f, a₁, e₁⟩ : (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨Y', y₁, h₁'⟩) ≫
        d.app hσ Y' h₁' h₂' =
      c.app hσ Y h₁ h₂ ≫ (R₂.read σ).map
        (⟨f, a₂, e₂⟩ : (⟨Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨Y', y₂, h₂'⟩) := by
  refine (pullImaged u).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp]
  refine eq_of_heq (HEq.trans (HEq.symm ?_) ((heq_of_eq h).trans ?_))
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

/-- If comparisons commute with two arrows and with their composites with two more, then the
readings of the first two commute, followed by that of the last one. -/
theorem Commutes.comp_read_eq {c : Comparison R₁ R₂ Z x₁ x₂} {b : Comparison R₁ R₂ Z y₁ y₂}
    {κ : Comparison R₁ R₂ Z z₁ z₂} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} {e₁ : y₁ ⟶ z₁} {e₂ : y₂ ⟶ z₂}
    (h : b.Commutes κ e₁ e₂) (h' : c.Commutes κ (a₁ ≫ e₁) (a₂ ≫ e₂)) {ρ : Operation π} (hρ : Z ρ)
    {Y Y' Y'' : RootTuple ρ} (f : Y ⟶ Y') (g : Y' ⟶ Y'') {h₁ h₂ h₁' h₂' h₂''}
    (i₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) a₁)
    (i₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) a₂)
    (j₁ : P₁.IsHomLift ((RootTuple.operator ρ).map g) e₁)
    (j₂ : P₂.IsHomLift ((RootTuple.operator ρ).map g) e₂) :
    ((R₁.read ρ).map (⟨f, a₁, i₁⟩ : (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨Y', y₁, h₁'⟩) ≫
        b.app hρ Y' h₁' h₂') ≫
          (R₂.read ρ).map (⟨g, e₂, j₂⟩ : (⟨Y', y₂, h₂'⟩ : BaseChange _ P₂) ⟶ ⟨Y'', z₂, h₂''⟩) =
      (c.app hρ Y h₁ h₂ ≫ (R₂.read ρ).map
        (⟨f, a₂, i₂⟩ : (⟨Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨Y', y₂, h₂'⟩)) ≫
          (R₂.read ρ).map (⟨g, e₂, j₂⟩ : (⟨Y', y₂, h₂'⟩ : BaseChange _ P₂) ⟶ ⟨Y'', z₂, h₂''⟩) := by
  have h₁'' : P₁.obj z₁ = Y''.tuple.whole := κ.obj_eq.trans h₂''
  have k₁ : P₁.IsHomLift ((RootTuple.operator ρ).map (f ≫ g)) (a₁ ≫ e₁) :=
    inferInstanceAs (P₁.IsHomLift ((RootTuple.operator ρ).map f ≫ (RootTuple.operator ρ).map g) _)
  have k₂ : P₂.IsHomLift ((RootTuple.operator ρ).map (f ≫ g)) (a₂ ≫ e₂) :=
    inferInstanceAs (P₂.IsHomLift ((RootTuple.operator ρ).map f ≫ (RootTuple.operator ρ).map g) _)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (h.map_comp_app hρ g h₁' h₂' h₁'' h₂'' j₁ j₂).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (R₁.map_comp_map i₁ j₁ rfl rfl k₁)).trans
        ((h'.map_comp_app hρ (f ≫ g) h₁ h₂ h₁'' h₂'' k₁ k₂).trans ((congrArg (_ ≫ ·)
          (R₂.map_comp_map i₂ j₂ rfl rfl k₂).symm).trans (Category.assoc _ _ _).symm)))))

/-- Equations between readings hold before selections. -/
theorem map_comp_app_of_select {c : Comparison R₁ R₂ Z x₁ x₂} {d : Comparison R₁ R₂ Z y₁ y₂}
    {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} {ρ : Operation π} (hρ : Z ρ) {Y Y' Y'' : RootTuple ρ} {s : Y ⟶ Y'}
    {g : Y' ⟶ Y''} {f : Y ⟶ Y''} (hf : s ≫ g = f) {h₁ h₂ h₁' h₂' h₁'' h₂''}
    (i₁ : P₁.IsHomLift ((RootTuple.operator ρ).map s) (𝟙 x₁))
    (i₂ : P₂.IsHomLift ((RootTuple.operator ρ).map s) (𝟙 x₂))
    {j₁ : P₁.IsHomLift ((RootTuple.operator ρ).map g) a₁}
    {j₂ : P₂.IsHomLift ((RootTuple.operator ρ).map g) a₂}
    (h : (R₁.read ρ).map (⟨g, a₁, j₁⟩ : (⟨Y', x₁, h₁'⟩ : BaseChange _ P₁) ⟶ ⟨Y'', y₁, h₁''⟩) ≫
        d.app hρ Y'' h₁'' h₂'' =
      c.app hρ Y' h₁' h₂' ≫ (R₂.read ρ).map
        (⟨g, a₂, j₂⟩ : (⟨Y', x₂, h₂'⟩ : BaseChange _ P₂) ⟶ ⟨Y'', y₂, h₂''⟩))
    (k₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) a₁)
    (k₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) a₂) :
    (R₁.read ρ).map (⟨f, a₁, k₁⟩ : (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨Y'', y₁, h₁''⟩) ≫
        d.app hρ Y'' h₁'' h₂'' =
      c.app hρ Y h₁ h₂ ≫ (R₂.read ρ).map
        (⟨f, a₂, k₂⟩ : (⟨Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨Y'', y₂, h₂''⟩) :=
  ((congrArg (· ≫ _) (R₁.map_comp_map i₁ j₁ hf (Category.id_comp _) k₁).symm).trans
    (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (c.naturality hρ s h₁ h₂ h₁' h₂' i₁ i₂)).trans
        ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (R₂.map_comp_map i₂ j₂ hf (Category.id_comp _) k₂))))))

/-- Comparisons that commute with identities are equal. -/
theorem Commutes.eq_of_id {c d : Comparison R₁ R₂ Z x₁ x₂} (h : c.Commutes d (𝟙 x₁) (𝟙 x₂)) :
    c = d := ext fun {ρ} hρ Y k₁ k₂ => by
  have e := h.map_comp_app hρ (𝟙 Y) k₁ k₂ k₁ k₂ (IsHomLift.id k₁) (IsHomLift.id k₂)
  exact ((Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) ((R₂.read ρ).map_id _).symm).trans
    (e.symm.trans ((congrArg (· ≫ _) ((R₁.read ρ).map_id _)).trans (Category.id_comp _)))))

end Comparison

end SatakeTheory.MainEquivalence
