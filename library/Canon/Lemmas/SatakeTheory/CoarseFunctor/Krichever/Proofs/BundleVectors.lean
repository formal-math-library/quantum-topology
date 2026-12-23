import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableDetection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.OperatorPowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TensorVectors
import Canon.Lemmas.SatakeTheory.Tori.Characters.Entries

/-!
# Vectors of the powers of a bundle

The tensor product of a crystal with the exterior power of a bundle has maps from the fibre of the
crystal at a constant tuple, one for each list of vectors of the bundle.

## Main definitions

* `SatakeTheory.CoarseFunctor.bundleVector`: the map of a list of vectors.
-/

universe u

open CategoryTheory MonoidalCategory SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne AlgebraicGeometry SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
  {x : point k ⟶ tuplesDeRham X (Labels.{u} 0)} {o : point k ⟶ spreadPrestack X B (Labels.{u} 0)}
  {g : point k ⟶ B} (b : ℕ)

/-- The constant tuple of a point with a bundle. -/
theorem diagonal_proj (ho : o ≫ spreadProj X B _ = x) :
    (o ≫ spreadDiagonal X B fun _ : Labels.{u} b => default) ≫ spreadProj X B _ =
      x ≫ tuplesDiagonal X fun _ => default := by
  have h : (spreadDiagonal X B fun _ : Labels.{u} b => default) ≫ spreadProj X B _ =
      spreadProj X B (Labels.{u} 0) ≫ tuplesDiagonal X fun _ => default :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w (mappingFibration.pushBase
      (isDiscreteLeftFibration_tuplesDiagonal X _) (incidenceRestrict X _) (targetRestrict X B _))))
  rw [Category.assoc, h, ← Category.assoc, ho]

/-- The values of a bundle at a constant tuple. -/
theorem diagonal_entryValue (hg : o ≫ entryValue X B default = g) (i : Labels.{u} b) :
    (o ≫ spreadDiagonal X B fun _ : Labels.{u} b => default) ≫ entryValue X B i = g := by
  rw [Category.assoc, spreadDiagonal_entryValue, hg]

variable [CharZero k] [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  (ho : o ≫ spreadProj X B _ = x) (hg : o ≫ entryValue X B default = g) {c₀ : SheafClasses B}
  {O : ColoursQCoh hm B} {b} (θ : spreadFunctor X (fun _ : Labels.{u} b => c₀) ⋙ toColours hm _ ≅
    (sheafPullback (spreadProj X B (Labels.{u} b)) ⋙ toColours hm _) ⋙
      tensorLeft (exteriorPower (colourPullbacks hm) (entryValue X B) O
        ((List.finRange (b + 1)).map ULift.up)))
  {d : ℕ} (u : Fin d → (𝟙_ _ ⟶ (pullbackColourMap hm g).obj O))

/-- The natural maps of the vectors of the exterior power of a bundle. -/
abbrev bundleVector (v : Fin (b + 1) → Fin d) :
    hoPull (x ≫ tuplesDiagonal X fun _ : Labels.{u} b => default) ⟶
      spreadFunctor X (fun _ : Labels.{u} b => c₀) ⋙
        hoPull (o ≫ spreadDiagonal X B fun _ : Labels.{u} b => default) :=
  tensorVector (hoPullComp (diagonal_proj b ho)) (toColoursPull hm _) θ
    (exteriorPowerVector (colourPullbacks hm) (diagonal_entryValue b hg) fun i => u (v i.down))

/-- **Maps from the fibre of a tensor product** are determined by the vectors. -/
theorem eq_of_bundleVector_comp [NeZero d] {u : Fin d → (𝟙_ _ ⟶ (pullbackColourMap hm g).obj O)}
    (hu : IsSpanning u) {A : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b)))}
    {Q : StableHomotopy (isStableCategory_qcoh (point k))}
    {q q' : ((spreadFunctor X fun _ : Labels.{u} b => c₀) ⋙
      hoPull (o ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)).obj A ⟶ Q}
    (h : ∀ v, (bundleVector ho hg θ u v).app A ≫ q = (bundleVector ho hg θ u v).app A ≫ q') :
    q = q' := by
  let c (v : Labels.{u} b → Fin d) := exteriorPowerVector (colourPullbacks hm)
    (l := (List.finRange (b + 1)).map ULift.up) (diagonal_entryValue b hg) fun i => u (v i)
  have hc : IsSpanning c := isSpanning_exteriorPowerVector (colourPullbacks hm)
    (diagonal_entryValue b hg) hu ((List.nodup_finRange _).map ULift.up_injective)
  refine eq_of_tensorVector_comp (hoPullComp (diagonal_proj b ho)) (toColoursPull hm _) θ hc
    fun v => ?_
  have e : bundleVector ho hg θ u (fun a => v ⟨a⟩) = tensorVector (hoPullComp (diagonal_proj b ho))
    (toColoursPull hm _) θ (c v) := rfl
  rw [← e]
  exact h _

end SatakeTheory.CoarseFunctor

end
