import Canon.Lemmas.InfinityCat.Segal.PullbackEdges
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ReadFamily
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ScalarReading

/-!
# Sheaves on spectral spaces with a label at a rational point

Replacing the scalars of an operator by base colours adds a label to the module.  Sheaves on the
spectral spaces of the new operator restrict to those of the old one: the new label is put at a
rational point of the curve.

## Main definitions and results

* `SatakeTheory.atRationalPoint`: the restriction, with `atRationalPoint_proj`.
* `SatakeTheory.isCoCartesianEdge_atRationalPoint`: it keeps coCartesian edges.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  LanglandsStatement LanglandsSpectral SSet

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {W : Prestack k} {B' B₁ : SSet.{u + 1}}
  {a' : B' ⟶ spectralFamily X W} {qB : B' ⟶ nerve PlainOperator.{u + 1}} {b' : B₁ ⟶ B'}
  {q₁ : B₁ ⟶ nerve HeckeActionOperad.{u + 1}}

section

variable (hB : a' ≫ spectralFamily.proj X W = qB ≫ nerveMap PlainOperator.toHecke)
  (h₁ : b' ≫ qB = q₁ ≫ nerveMap scalarsAsColours)

include hB h₁ in
/-- The operators whose scalars are base colours are those in which the old ones are read. -/
lemma comp_proj_eq_readings : (b' ≫ a') ≫ spectralFamily.proj X W =
    (q₁ ≫ nerveMap scalarReading) ≫ nerveMap RationalReading.source := by
  rw [Category.assoc, hB, reassoc_of% h₁]
  rfl

/-- Sheaves over the operators whose scalars are base colours, with the old operators read in
them. -/
def toReadings : B₁ ⟶ pullback (nerveMap RationalReading.source.{u}) (spectralFamily.proj X W) :=
  pullback.lift (q₁ ≫ nerveMap scalarReading) (b' ≫ a') (comp_proj_eq_readings hB h₁).symm

/-- **Sheaves with the new label at a rational point.** -/
def atRationalPoint : B₁ ⟶ spectralFamily X W :=
  toReadings hB h₁ ≫ readSheaves x₀ W

/-- The restriction lies over the old operators. -/
theorem atRationalPoint_proj : atRationalPoint x₀ hB h₁ ≫ spectralFamily.proj X W = q₁ := by
  rw [atRationalPoint, Category.assoc, readSheaves_proj, ← Category.assoc, toReadings,
    pullback.lift_fst]
  exact Category.comp_id q₁

end

variable (sB : IsPullback a' qB (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke))
  (s₁ : IsPullback b' q₁ qB (nerveMap scalarsAsColours))

theorem isPullback_toReadings : IsPullback (toReadings sB.w s₁.w) q₁
    (pullback.fst (nerveMap RationalReading.source.{u}) (spectralFamily.proj X W))
    (nerveMap scalarReading) :=
  IsPullback.of_right (t := (IsPullback.of_hasPullback _ _).flip)
    (by rw [toReadings, pullback.lift_snd]; exact s₁.paste_horiz sB) (pullback.lift_fst _ _ _)

/-- **The restriction keeps coCartesian edges.** -/
theorem isCoCartesianEdge_atRationalPoint [CharZero k] {e : B₁ _⦋1⦌} (he : IsCoCartesianEdge q₁ e) :
    IsCoCartesianEdge (spectralFamily.proj X W) ((atRationalPoint x₀ sB.w s₁.w).app _ e) :=
  isCoCartesianEdge_readSheaves x₀ (IsCoCartesianFibration.isCoCartesianEdge_app_of_isPullback
    (.of_isPullback (IsPullback.of_hasPullback _ _).flip
      (LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X W))
    (isPullback_toReadings sB s₁) he)

end SatakeTheory
