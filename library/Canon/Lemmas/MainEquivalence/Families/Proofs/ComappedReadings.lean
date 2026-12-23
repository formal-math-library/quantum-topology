import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadArrows

/-!
# Readings of the objects of another category

A functor over the tuples takes the objects of its source to objects with readings.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ImagedReadings.comap`: the readings of the source.
* `SatakeTheory.MainEquivalence.ImagedReadings.KeepsSelections.comap`
* `SatakeTheory.MainEquivalence.ImagedReadings.ReadsArrows.comap`
-/

universe u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence.ImagedReadings

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴 𝒴' : Type*} [Category* 𝒴] [Category* 𝒴'] {P : 𝒴 ⥤ O} {P' : 𝒴' ⥤ O}
  (R : ImagedReadings hlift hfac P) (F : 𝒴' ⥤ 𝒴)
  (hF : ∀ {a b : 𝒴'} {S T : O} {f : S ⟶ T} {φ : a ⟶ b}, P'.IsHomLift f φ →
    P.IsHomLift f (F.map φ))

/-- **Readings of the objects of another category** over the same tuples. -/
def comap : ImagedReadings hlift hfac P' where
  read ρ := BaseChange.lift _ _ (BaseChange.toBase _ _) (BaseChange.toTotal _ _ ⋙ F)
    (fun f => hF f.isHomLift) ⋙ R.read ρ
  read_index ρ := congrArg (BaseChange.lift _ _ _ _ _ ⋙ ·) (R.read_index ρ)
  moveBase_read {_ σ} u := congrArg (BaseChange.lift (RootTuple.operator σ) P
    (BaseChange.toBase _ P') (BaseChange.toTotal _ P' ⋙ F) (fun f => hF f.isHomLift) ⋙ ·)
      (R.moveBase_read u)

variable {R}

/-- They keep selections. -/
theorem KeepsSelections.comap (h : R.KeepsSelections) : (R.comap F hF).KeepsSelections := by
  intro ρ x Y Y' f h₁ h₂ e
  have key : ∀ {φ : F.obj x ⟶ F.obj x} (_ : φ = 𝟙 _)
      (e' : P.IsHomLift ((RootTuple.operator ρ).map f) φ) (h₁' h₂'),
      (imagedIndex hlift hfac ρ).IsStronglyCocartesian ((RootTuple.part ρ).map f)
        ((R.read ρ).map (⟨f, φ, e'⟩ : (⟨Y, _, h₁'⟩ : BaseChange _ P) ⟶ ⟨Y', _, h₂'⟩)) := by
    rintro _ rfl e' h₁' h₂'
    exact h f h₁' h₂' e'
  exact key (F.map_id x) (hF e) _ _

/-- Arrows are given by their readings if they are given by their values. -/
theorem ReadsArrows.comap {ρ : Operation π} {x y : 𝒴'} (h : R.ReadsArrows ρ (F.obj x) (F.obj y))
    (hu : ∀ {a : F.obj x ⟶ F.obj y}, P.IsHomLift ρ.hom a →
      ∃! b : x ⟶ y, P'.IsHomLift ρ.hom b ∧ F.map b = a) :
    (R.comap F hF).ReadsArrows ρ x y := by
  intro hx hy g hg
  have key : ∀ {z : 𝒴'} {S : O}, P'.obj z = S → P.obj (F.obj z) = S := fun hz =>
    have := hF (IsHomLift.id (p := P') hz)
    IsHomLift.domain_eq P (𝟙 _) (F.map (𝟙 _))
  obtain ⟨a, ⟨ha, rfl⟩, ha'⟩ := h (key hx) (key hy) g hg
  obtain ⟨b, ⟨hb, rfl⟩, hb'⟩ := hu ha
  exact ⟨b, ⟨hb, rfl⟩, fun b' ⟨h₁, h₂⟩ => hb' b' ⟨h₁, ha' _ ⟨hF h₁, h₂⟩⟩⟩

end SatakeTheory.MainEquivalence.ImagedReadings

end
