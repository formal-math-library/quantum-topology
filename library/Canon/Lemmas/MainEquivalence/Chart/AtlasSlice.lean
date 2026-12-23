import Canon.Lemmas.MainEquivalence.Chart.GluedSections
import Canon.Lemmas.MainEquivalence.Chart.PositiveSlice
import Canon.Lemmas.MainEquivalence.Chart.RootedChart
import Canon.Lemmas.MainEquivalence.Connected.GluedTorsor

/-!
# The atlas of bundles along cocycles as a slice of a chart

A chart of the stack of bundles along exponentials has coordinates of weight zero, of positive and
of negative weight.  If the exponentials of positive weight glue the bundles along cocycles of the
positive roots, then these bundles are those of the chart where the other coordinates vanish.

## Main results

* `LanglandsStatement.TorusFrame.RootCocycles.exists_hom_groupPoint`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open HopfAlgebra TensorProduct ClassicalLanglands ClassicalLanglands.BunG
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation

namespace LanglandsStatement.TorusFrame.RootCocycles

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F} {ι Y : Type u} [AddCommGroup Y]
  {D : CellDatum k H ι Λ Y} (c : w.RootCocycles D)

/-- **The chart of the stack where the coordinates of weight zero and of negative weight vanish is
the atlas.** -/
theorem exists_hom_groupPoint {a : BunUnipotentPoint P X F} {x : Fin c.number → a.borel.algebra}
    (hx : Function.Bijective (MvPolynomial.aeval (R := k) x))
    (ha : w.IsGluedBy a (w.gluing D c.index c.value x)) {T₀ : TwoChartTorsor H w.curve k}
    {η : Fin c.number → nilpotentDerivations T₀.P}
    (hη : ∀ (R : Type u) [CommRing R] [Algebra k R] (T₁ : TwoChartTorsor H w.curve R)
      (q : TwoChartTorsor.Hom (Algebra.ofId k R) T₀ T₁) (x : Fin c.number → R),
      (T₁.twist (paramExp q η x)).IsGluedBy (w.gluing D c.index c.value x))
    {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
    {R : Type u} [CommRing R] [Algebra k R] {d n : ℕ} (V : RootedChart L T₀ R d (c.number + n))
    (hV : ∀ i a, V.toPoint.map ((V.derivation (i.castAdd n)).1 a) = (η i).1 (V.toPoint.map a))
    (hw : ∀ i, 0 < V.weight (Fin.castAdd n i)) :
    ∃ g : (⟨.of k V.functions, V.torsor⟩ : BunPoint X _) ⟶ a.groupPoint,
      Function.Surjective g.map ∧ (∀ i, g.map (V.x (Fin.castAdd n i)) = x i) ∧
      RingHom.ker g.map.hom = Ideal.span (Set.range (fun i ↦ algebraMap R _ (V.base.coord i)) ∪
        Set.range fun i ↦ V.x (Fin.natAdd _ i)) := by
  obtain ⟨φ, hφ₀, hφ₁, hφ₂⟩ := V.toExponentialChart.exists_slice hw x
  obtain ⟨T₁, ⟨q⟩⟩ := TwoChartTorsor.exists_hom (f := Algebra.ofId k a.borel.algebra) T₀
  let η' : Fin (c.number + n) → nilpotentDerivations T₀.P := Fin.append η fun j ↦
    pushNilpotent V.toPoint.homOverlap (V.derivation (Fin.natAdd _ j))
  have hl (i) : η' (Fin.castAdd n i) = η i := Fin.append_left ..
  have hr (j) : η' (Fin.natAdd _ j) =
    pushNilpotent V.toPoint.homOverlap (V.derivation (Fin.natAdd _ j)) := Fin.append_right ..
  have hη' (i) (b) : V.toPoint.map ((V.derivation i).1 b) = (η' i).1 (V.toPoint.map b) := by
    induction i using Fin.addCases with
    | left i => rw [hl, hV]
    | right j =>
      rw [hr]
      exact (pushNilpotent_apply V.toPoint.homOverlap _ b).symm
  obtain ⟨m⟩ := V.nonempty_hom_twist hφ₀ hη' q
  have e : paramExp q η' (fun i ↦ φ (V.x i)) = paramExp q η x := by
    rw [funext hφ₁, paramExp_append_zero, funext hl]
  rw [e] at m
  let r := restriction w.cover a.groupPoint
  obtain ⟨m'⟩ := (hη _ T₁ q x).nonempty_hom_of_eq (ha.isGluedBy_family r)
    (f := AlgHom.id k a.borel.algebra) (by
      rw [Algebra.TensorProduct.map_id]
      exact Units.ext (WithConv.ext (AlgHom.id_comp _)))
  obtain ⟨t, ht⟩ := V.restriction.exists_hom_eq r (f := CommAlgCat.ofHom φ) (m'.comp m)
  exact ⟨⟨CommAlgCat.ofHom φ, t⟩, (hφ₂ hx).1, fun i ↦ (hφ₁ _).trans (Fin.append_left ..),
    (hφ₂ hx).2⟩

end LanglandsStatement.TorusFrame.RootCocycles
