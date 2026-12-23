import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadArrows

/-!
# Universal readings along maps of operations

A map of operations moves the objects over the second one to the first one.  An arrow to such an
object may be read as an arrow that is universal for inverse images along the map.

## Main definition

* `SatakeTheory.MainEquivalence.ImagedReadings.ReadsUniversallyAlong`
-/

universe u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

namespace SatakeTheory.MainEquivalence.ImagedReadings

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ O} (R : ImagedReadings hlift hfac P)

/-- **An arrow `a` has a universal reading along a map `u` of operations**, for a map `f` of tuples
to one that `u` moves: it is universal for inverse images along `u`. -/
def ReadsUniversallyAlong {ρ σ : Operation π} (u : ρ ⟶ σ) {Y : RootTuple ρ} {Y' : RootTuple σ}
    (f : Y ⟶ (RootTuple.along u).obj Y') {x y : 𝒴} (a : x ⟶ y) : Prop :=
  ∀ (hx : P.obj x = Y.tuple.whole) (hy : P.obj y = Y'.tuple.whole)
    (h : P.IsHomLift ((RootTuple.operator ρ).map f) a),
    LanglandsSpectral.IsUniversalOver (imagedIndex hlift hfac ρ) (imagedIndex hlift hfac σ)
      (pullImaged u) ((RootTuple.part ρ).map f) (𝟙 _)
      ((R.read ρ).map (⟨f, a, h⟩ : (⟨Y, x, hx⟩ : BaseChange _ P) ⟶ ⟨_, y, hy⟩) ≫
        eqToHom (Functor.congr_obj (R.moveBase_read u) ⟨Y', y, hy⟩))

end SatakeTheory.MainEquivalence.ImagedReadings
