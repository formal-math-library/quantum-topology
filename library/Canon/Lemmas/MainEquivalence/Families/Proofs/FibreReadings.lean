import Canon.Lemmas.MainEquivalence.Families.Proofs.OutputReadings

/-!
# Maps that are given by their readings

Objects over one tuple are read at the identity of a position.  If this reading is a fully faithful
functor between the fibres, then the maps of objects over the tuple are the same as their readings.

## Main definitions and results

* `SatakeTheory.MainEquivalence.RootTuple.atOutput`: objects over a tuple, at the output of an
  identity.
* `SatakeTheory.MainEquivalence.ImagedReadings.readsMaps_of_isFibreModel`: maps are the same as their
  readings.
-/

universe u

open CategoryTheory InfinityCat SSet
open CategoryTheory.Functor (BaseChange)

noncomputable section

/-- A functor to a fibre that is fully faithful gives each map over the identity once. -/
theorem CategoryTheory.Functor.IsFibreModel.existsUnique_map_eq {𝒮 𝒵 ℬ 𝒱 : Type*} [Category* 𝒮]
    [Category* 𝒵] [Category* ℬ] [Category* 𝒱] {T : 𝒵 ⥤ 𝒮} {s : 𝒮} {ι : ℬ ⥤ 𝒵}
    (hι : T.IsFibreModel s ι) (F : 𝒱 ⥤ ℬ) [F.Full] [F.Faithful] {G : 𝒱 ⥤ 𝒵} (h : G = F ⋙ ι)
    {v w : 𝒱} (g : G.obj v ⟶ G.obj w) (hg : T.IsHomLift (𝟙 s) g) : ∃! b : v ⟶ w, G.map b = g := by
  subst h
  obtain ⟨m, rfl⟩ := hι.exists_map_eq g hg
  exact ⟨F.preimage m, congrArg ι.map (F.map_preimage m), fun b hb =>
    F.map_injective ((hι.map_injective hb).trans (F.map_preimage m).symm)⟩

namespace SatakeTheory.MainEquivalence

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {𝒴 : Type*} [Category* 𝒴]
  {P : 𝒴 ⥤ O} {t : O} (r : Fin (π.obj t).card) {𝒱 : Type*} [Category* 𝒱] {ι : 𝒱 ⥤ 𝒴}

/-- **The objects over a tuple**, at the output of the identity of a position. -/
def RootTuple.atOutput (hι : P.IsFibreModel t ι) :
    𝒱 ⥤ BaseChange (RootTuple.operator (Operation.identity t r)) P :=
  BaseChange.lift _ P ((Functor.const 𝒱).obj (RootTuple.output _)) ι fun f => hι.isHomLift f

namespace ImagedReadings

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  (R : ImagedReadings hlift hfac P)

/-- **Maps of objects over a tuple are the same as their readings** if the readings of these objects
are a fully faithful functor to the fibre of the readings. -/
theorem readsMaps_of_isFibreModel (hι : P.IsFibreModel t ι) {ℬ : Type*} [Category* ℬ]
    {ι' : ℬ ⥤ ((truncation 2).obj
      (ImagedTuples hlift hfac (Operation.identity t r))).HomotopyCategory}
    (hι' : (imagedIndex hlift hfac _).IsFibreModel
      ((RootTuple.part (Operation.identity t r)).obj (RootTuple.output _)) ι')
    (F : 𝒱 ⥤ ℬ) [F.Full] [F.Faithful]
    (h : RootTuple.atOutput r hι ⋙ R.read (Operation.identity t r) = F ⋙ ι') (z y : 𝒴) :
    R.ReadsMaps r z y := by
  intro hz hy g hg
  obtain ⟨v, rfl⟩ := hι.exists_obj_eq z hz
  obtain ⟨w, rfl⟩ := hι.exists_obj_eq y hy
  obtain ⟨b, hb, huniq⟩ := hι'.existsUnique_map_eq F h (v := v) (w := w) g hg
  refine ⟨ι.map b, ⟨hι.isHomLift b, hb⟩, ?_⟩
  rintro b' ⟨hb', e⟩
  obtain ⟨b', rfl⟩ := hι.exists_map_eq b' hb'
  exact congrArg ι.map (huniq b' e)

end ImagedReadings

end SatakeTheory.MainEquivalence

end
