import Canon.Lemmas.MainEquivalence.Irregular.VersalJets
import Canon.Lemmas.MainEquivalence.Levels.ConjugateArcs
import Canon.Lemmas.MainEquivalence.Levels.RootLifting
import Canon.Lemmas.MainEquivalence.Uniformisation.LoopForm
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledAt
import Canon.Lemmas.SatakeTheory.PointWindow.LoopWindows

/-!
# Bundles with jets of sections, changed by a loop

Bundles with all jets of their sections on the disc, changed by a loop with bounded poles, are
versal relative to the parameters of the loop.

## Main results

* `SatakeTheory.MainEquivalence.RegluedRoot.hasRelativeLifting`: this.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry.ClassicalPrestack
  HopfAlgebra LanglandsStatement SatakeTheory.OneLabel Opposite
open LaurentSeries (mapCoeffAlgHom)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {P : OffPoint (hopfGroup k H) (pointCover ht)} {m : ℕ}
  (hP : ∀ E : Glueing P, HasInfinitesimalLifting (X := bunStack X (hopfGroup k H)) E.toBun)
  {B C : CommAlgCat.{u} k} {ρ : MatrixRealisation k H} {N₀ : ℕ} {g : LoopGroup k H B}
  (hg : OneLabel.HasLevel ρ N₀ g) (hm : 2 * N₀ ≤ m) (r : B ⟶ C) (s : jetBase H P.algebra m ⟶ C)
  {f : P.algebra ⟶ C} (hf : ofBase H P.algebra m ≫ s = f) {l : LoopGroup k H C}
  (hl : jetLoop s * pointsMap k H (mapCoeffAlgHom r.hom) g = l)

omit [IsAlgClosed k] [CharZero k] in
/-- The loops of jets are natural in the algebra. -/
theorem map_jetLoop {R S T : CommAlgCat.{u} k} (s : jetBase H R m ⟶ S) (φ : S ⟶ T) :
    pointsMap k H (mapCoeffAlgHom φ.hom) (jetLoop s) = jetLoop (s ≫ φ) :=
  (loopGroupFunctor_map_toLoopGroup k H φ _).trans
    (congrArg (ArcGroup.toLoopGroup k H T) (map_jetArc _ φ.hom))

include hP hg hm hf hl in
/-- **Bundles with all jets of a section, changed by a loop**, are versal relative to the loop. -/
theorem RegluedRoot.hasRelativeLifting
    (hrs : (Algebra.TensorProduct.productMap r.hom s.hom).toRingHom.FormallySmooth)
    (c : RegluedRoot L P f (loopSection k H C l)) :
    HasRelativeLifting (W := squareRootGerbe L) (w := c.point) (r ≫ c.hom.map) := by
  have := c.isIso
  have : IsIso ((bunStack X (hopfGroup k H)).p.map c.hom) := c.isIso
  refine HasRelativeLifting.squareRootGerbe (isUnit_iff_ne_zero.2 two_ne_zero) (P := c.point)
    (HasRelativeLifting.of_hom (W := bunStack X (hopfGroup k H)) (w := c.glueing.toBun) ?_ c.hom)
  subst hf hl
  let v := ofBase H P.algebra m
  let rg : LoopGroup k H C := pointsMap k H (mapCoeffAlgHom r.hom) g
  let q : P.push v ⟶ P.push (v ≫ s) := OffPoint.factor (P.toPush v) (P.toPush (v ≫ s)) s rfl
  have w : (pointCover ht).meet.map q.map.op ≫ loopSection k H _ (jetLoop (𝟙 _)) =
      loopSection k H C (jetLoop s * rg) * loopSection k H C rg⁻¹ := by
    refine (puncturedDiscOverMap_loopSection k H s _).trans ?_
    rw [← loopSection_mul, mul_inv_cancel_right]
    exact congrArg (loopSection k H C) (map_jetLoop (𝟙 _) s)
  let e := OffPoint.moveHom q w ≫ OffPoint.moveMul (P.push (v ≫ s)) _ _
  have he : e.map = s := Category.comp_id s
  refine c.glueing.hasRelativeLifting_of_isVersal (isVersal_jetLoop hP) e r (by rwa [he])
    (loopSection k H B g⁻¹) ?_ fun A b h hh => ?_
  · exact (puncturedDiscOverMap_loopSection k H r _).trans
      (congrArg (loopSection k H C) (map_inv (pointsMap k H (mapCoeffAlgHom r.hom)) g))
  · obtain ⟨h', hh'⟩ := exists_conj_levelArcs (g := pointsMap k H (mapCoeffAlgHom b.hom) g⁻¹)
      (HasLevel.map ⟨hg.2, by rw [inv_inv]; exact hg.1⟩ b.hom) hm hh
    exact ⟨h', hh'.trans (congrArg (fun z => z * (puncturedDiscInclusion k A ≫ h) * z⁻¹)
      (puncturedDiscOverMap_loopSection k H b g⁻¹).symm)⟩

end SatakeTheory.MainEquivalence

end
