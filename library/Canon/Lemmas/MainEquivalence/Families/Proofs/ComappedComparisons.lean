import Canon.Lemmas.LanglandsTheory.Family.AdjointPush
import Canon.Lemmas.MainEquivalence.Families.Proofs.ComappedReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.Comparisons

/-!
# Comparisons of the objects of other categories

A functor over the tuples gives readings of the objects of its source.  Comparisons of these are
comparisons of their images.

## Main definitions and results

* `SatakeTheory.MainEquivalence.Comparison.ofComap`: the comparison of the images.
* `SatakeTheory.MainEquivalence.Comparison.Commutes.ofComap`: it commutes with images of arrows.
-/

universe u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A functor that keeps lifts lies over the base. -/
theorem comp_eq_of_isHomLift {O 𝒴 𝒴' : Type*} [Category* O] [Category* 𝒴] [Category* 𝒴']
    {P : 𝒴 ⥤ O} {P' : 𝒴' ⥤ O} {F : 𝒴' ⥤ 𝒴} (hF : ∀ {a b : 𝒴'} {S T : O} {f : S ⟶ T} {φ : a ⟶ b},
      P'.IsHomLift f φ → P.IsHomLift f (F.map φ)) : F ⋙ P = P' :=
  CategoryTheory.Functor.ext (fun x =>
    have := hF (IsHomLift.id (p := P') (rfl : P'.obj x = _))
    IsHomLift.domain_eq P (𝟙 _) (F.map (𝟙 x))) fun _ _ φ =>
      have := hF (IsHomLift.map P' φ)
      IsHomLift.fac' P (P'.map φ) (F.map φ)

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₁' 𝒴₂ 𝒴₂' : Type*} [Category* 𝒴₁] [Category* 𝒴₁'] [Category* 𝒴₂] [Category* 𝒴₂']
  {P₁ : 𝒴₁ ⥤ O} {P₁' : 𝒴₁' ⥤ O} {P₂ : 𝒴₂ ⥤ O} {P₂' : 𝒴₂' ⥤ O} {F₁ : 𝒴₁' ⥤ 𝒴₁} {F₂ : 𝒴₂' ⥤ 𝒴₂}
  {hF₁ : ∀ {a b : 𝒴₁'} {S T : O} {f : S ⟶ T} {φ : a ⟶ b}, P₁'.IsHomLift f φ →
    P₁.IsHomLift f (F₁.map φ)}
  {hF₂ : ∀ {a b : 𝒴₂'} {S T : O} {f : S ⟶ T} {φ : a ⟶ b}, P₂'.IsHomLift f φ →
    P₂.IsHomLift f (F₂.map φ)}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)}

/-- The reading of the image of an arrow. -/
theorem ImagedReadings.comap_map_eq {ρ : Operation π} {Y Y' : RootTuple ρ} (f : Y ⟶ Y')
    {a b : 𝒴₁'} {φ : a ⟶ b} {ψ : F₁.obj a ⟶ F₁.obj b} (h : F₁.map φ = ψ) {h₁ h₂ e h₁' h₂' e'} :
    ((R₁.comap F₁ hF₁).read ρ).map (⟨f, φ, e⟩ : (⟨Y, a, h₁⟩ : BaseChange _ P₁') ⟶ ⟨Y', b, h₂⟩) =
      (R₁.read ρ).map (⟨f, ψ, e'⟩ : (⟨Y, _, h₁'⟩ : BaseChange _ P₁) ⟶ ⟨Y', _, h₂'⟩) := by
  subst h
  rfl

namespace Comparison

/-- **Comparisons of objects of other categories** compare their images. -/
def ofComap {x₁ : 𝒴₁'} {x₂ : 𝒴₂'} (c : Comparison (R₁.comap F₁ hF₁) (R₂.comap F₂ hF₂) Z x₁ x₂) :
    Comparison R₁ R₂ Z (F₁.obj x₁) (F₂.obj x₂) :=
  have e₁ := Functor.congr_obj (comp_eq_of_isHomLift hF₁) x₁
  have e₂ := Functor.congr_obj (comp_eq_of_isHomLift hF₂) x₂
  { obj_eq := e₁.trans (c.obj_eq.trans e₂.symm)
    app hρ Y h₁ h₂ := c.app hρ Y (e₁.symm.trans h₁) (e₂.symm.trans h₂)
    isHomLift hρ Y _ _ := c.isHomLift hρ Y _ _
    naturality hρ _ _ f h₁ h₂ h₁' h₂' i₁ i₂ :=
      (congrArg (· ≫ _) (ImagedReadings.comap_map_eq f (F₁.map_id x₁)).symm).trans
        ((c.naturality hρ f (e₁.symm.trans h₁) (e₂.symm.trans h₂) (e₁.symm.trans h₁')
          (e₂.symm.trans h₂') (isHomLift_id i₁ e₁) (isHomLift_id i₂ e₂)).trans
            (congrArg (_ ≫ ·) (ImagedReadings.comap_map_eq f (F₂.map_id x₂))))
    along hρ hσ u Y _ _ := c.along hρ hσ u Y _ _ }

/-- They commute with the images of arrows. -/
theorem Commutes.ofComap {x₁ y₁ : 𝒴₁'} {x₂ y₂ : 𝒴₂'}
    {c : Comparison (R₁.comap F₁ hF₁) (R₂.comap F₂ hF₂) Z x₁ x₂}
    {d : Comparison (R₁.comap F₁ hF₁) (R₂.comap F₂ hF₂) Z y₁ y₂} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂}
    (h : c.Commutes d a₁ a₂) : c.ofComap.Commutes d.ofComap (F₁.map a₁) (F₂.map a₂) where
  map_eq := by
    have e₁ := Functor.congr_hom (comp_eq_of_isHomLift hF₁) a₁
    have e₂ := Functor.congr_hom (comp_eq_of_isHomLift hF₂) a₂
    simp only [Functor.comp_map] at e₁ e₂
    rw [e₁, e₂, h.map_eq]
    simp
  map_comp_app hρ _ _ f _ _ _ _ i₁ i₂ :=
    h.map_comp_app hρ f _ _ _ _ (LanglandsTheory.isHomLift_of_map (comp_eq_of_isHomLift hF₁) i₁)
      (LanglandsTheory.isHomLift_of_map (comp_eq_of_isHomLift hF₂) i₂)

end Comparison

end SatakeTheory.MainEquivalence

end
