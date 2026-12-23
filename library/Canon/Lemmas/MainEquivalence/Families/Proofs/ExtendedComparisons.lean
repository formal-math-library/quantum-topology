import Canon.Lemmas.MainEquivalence.Families.Proofs.LiftedComparisons
import Canon.Lemmas.MainEquivalence.Families.Proofs.OnePosition
import Canon.Lemmas.MainEquivalence.Families.Proofs.OutputReadings

/-!
# Comparisons that extend along universal arrows

An arrow over an operation with one output may have a universal reading.  Then comparisons of its
source with another object extend to its target, for each arrow of that object over the operation.

## Main results

* `SatakeTheory.MainEquivalence.Comparison.app_output`: comparisons at the output of an operation.
* `SatakeTheory.MainEquivalence.Comparison.existsUnique_extend`
-/

universe u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence.Comparison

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

omit [CharZero k] in
/-- **Comparisons at the output of an operation** are inverse images of those at the identity. -/
theorem app_output (d : Comparison R₁ R₂ Z y₁ y₂) {ρ : Operation π} (hρ : Z ρ)
    (hr : Z (Operation.identity ρ.tgt ρ.root)) (h₁ : P₁.obj y₁ = ρ.tgt) (h₂ : P₂.obj y₂ = ρ.tgt) :
    d.app hρ (RootTuple.output ρ) h₁ h₂ ≫ eqToHom (R₂.read_output ρ h₂) =
      eqToHom (R₁.read_output ρ h₁) ≫ (pullImaged (toOutput ρ.hom ρ.root)).map
        (d.app hr (RootTuple.output _) h₁ h₂) := by
  have key : ∀ {Y : RootTuple ρ} (_ : (RootTuple.along (toOutput ρ.hom ρ.root)).obj
      (RootTuple.output (Operation.identity ρ.tgt ρ.root)) = Y) (k₁ : P₁.obj y₁ = Y.tuple.whole)
      (k₂ : P₂.obj y₂ = Y.tuple.whole) e e',
      d.app hρ Y k₁ k₂ ≫ eqToHom e = eqToHom e' ≫ (pullImaged (toOutput ρ.hom ρ.root)).map
        (d.app hr (RootTuple.output _) h₁ h₂) := by
    rintro _ rfl k₁ k₂ e e'
    rw [comp_eqToHom_iff, Category.assoc]
    exact (conj_eqToHom_iff_heq _ _ e' e).2 (d.along hρ hr _ _ _ _)
  exact key (RootTuple.along_output ρ) h₁ h₂ _ _

/-- **Comparisons extend along universal arrows**, for each arrow over the same operation. -/
theorem existsUnique_extend (hR₁ : R₁.KeepsSelections) (hR₂ : R₂.KeepsSelections) {ρ : Operation π}
    (hρ : Z ρ) (hr : Z (Operation.identity ρ.tgt ρ.root)) (ht : ∀ i, i = ρ.root)
    (c : Comparison R₁ R₂ Z x₁ x₂) {a₁ : x₁ ⟶ y₁} (ha₁ : P₁.IsHomLift ρ.hom a₁)
    (hu : R₁.ReadsUniversally ρ a₁) {a₂ : x₂ ⟶ y₂} (ha₂ : P₂.IsHomLift ρ.hom a₂) :
    ∃! d : Comparison R₁ R₂ Z y₁ y₂, c.Commutes d a₁ a₂ := by
  have hx₁ : P₁.obj x₁ = ρ.src := IsHomLift.domain_eq P₁ ρ.hom a₁
  have hy₁ : P₁.obj y₁ = ρ.tgt := IsHomLift.codomain_eq P₁ ρ.hom a₁
  have hx₂ : P₂.obj x₂ = ρ.src := IsHomLift.domain_eq P₂ ρ.hom a₂
  have hy₂ : P₂.obj y₂ = ρ.tgt := IsHomLift.codomain_eq P₂ ρ.hom a₂
  let b₁ : (⟨RootTuple.inputs ρ, x₁, hx₁⟩ : BaseChange (RootTuple.operator ρ) P₁) ⟶
    ⟨RootTuple.output ρ, y₁, hy₁⟩ := ⟨RootTuple.operation ρ, a₁, ha₁⟩
  let b₂ : (⟨RootTuple.inputs ρ, x₂, hx₂⟩ : BaseChange (RootTuple.operator ρ) P₂) ⟶
    ⟨RootTuple.output ρ, y₂, hy₂⟩ := ⟨RootTuple.operation ρ, a₂, ha₂⟩
  have l₁ := c.isHomLift hρ (RootTuple.inputs ρ) hx₁ hx₂
  have l₂ : (imagedIndex hlift hfac ρ).IsHomLift ((RootTuple.part ρ).map (RootTuple.operation ρ))
    ((R₂.read ρ).map b₂) := isHomLift_of_comp_eq (R₂.read_index ρ) b₂
  have l₃ : (imagedIndex hlift hfac ρ).IsHomLift
      ((RootTuple.part ρ).map (RootTuple.operation ρ) ≫ 𝟙 _)
      ((c.app hρ (RootTuple.inputs ρ) hx₁ hx₂ ≫ (R₂.read ρ).map b₂) ≫
        eqToHom (R₂.read_output ρ hy₂)) := by
    rw [Category.comp_id]
    infer_instance
  obtain ⟨f, ⟨hf, ef⟩, uf⟩ := hu hx₁ hy₁ ha₁ (W := (R₂.read _).obj ⟨RootTuple.output _, y₂, hy₂⟩)
    _ l₃
  -- comparisons commute if and only if their maps at the identity do
  have key (d : Comparison R₁ R₂ Z y₁ y₂) : (R₁.read ρ).map b₁ ≫
        d.app hρ (RootTuple.output ρ) hy₁ hy₂ =
      c.app hρ (RootTuple.inputs ρ) hx₁ hx₂ ≫ (R₂.read ρ).map b₂ ↔
      ((R₁.read ρ).map b₁ ≫ eqToHom (R₁.read_output ρ hy₁)) ≫
        (pullImaged (toOutput ρ.hom ρ.root)).map (d.app hr (RootTuple.output _) hy₁ hy₂) =
      (c.app hρ (RootTuple.inputs ρ) hx₁ hx₂ ≫ (R₂.read ρ).map b₂) ≫
        eqToHom (R₂.read_output ρ hy₂) := by
    rw [← cancel_mono (eqToHom (R₂.read_output ρ hy₂)), Category.assoc, Category.assoc,
      d.app_output hρ hr hy₁ hy₂, Category.assoc]
  obtain ⟨d, rfl, ud⟩ := existsUnique_of_identity hR₁ hR₂ ht hr hy₁ hy₂ hf
  refine ⟨d, commutes_of_operation hR₁ hρ ht ha₁ ha₂ ((key d).2 ef), fun d' hd' => ud d' ?_⟩
  exact uf _ ⟨d'.isHomLift hr (RootTuple.output _) hy₁ hy₂, (key d').1
    (hd'.map_comp_app hρ (RootTuple.operation ρ) hx₁ hx₂ hy₁ hy₂ ha₁ ha₂)⟩

end SatakeTheory.MainEquivalence.Comparison

end
