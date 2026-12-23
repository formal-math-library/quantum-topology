/-
Coordinates along rigid currents.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TamedFrame
import Canon.Lemmas.EmbeddedContact.Nearby.SimpleParts
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChartExists
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPath

/-!
# Coordinates along rigid currents

Near its points of multiplicity one a rigid current is an embedded holomorphic disc. So there are
coordinates along it.

## Main result

* `SeibergWitten.VortexPosition.exists_isAxisChart_simplePart`
-/

open EmbeddedContact FarFloer.Taubes Filter Manifold Metric Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold

namespace SeibergWitten.VortexPosition

open VortexSurface (IsFlatPath leftMul)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ : ℝ} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : OrientationData α J} (hP : IsFlatPath P o α α' v L₁ T)
  (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) (k : Fin R.card)

include hP

/-- **Coordinates along rigid currents** exist near each simple point. -/
theorem exists_isAxisChart_simplePart {p : ℝ × Y} (hp : p ∈ simplePart (R.current k).toCurrent) :
    ∃ K Ψ J, Ψ 0 = p ∧
      IsAxisChart (P.isLocalFrameOn 0) v K (simplePart (R.current k).toCurrent) Ψ J := by
  have h := hP.isReebFrame
  obtain ⟨φ, hφ, rfl, h0, h1⟩ := (R.current k).exists_eventually_currentWeight_eq_one_iff
    h.isContactForm (isTamedStructure_leftMul h) hp
  obtain ⟨-, Ψ, hΨ, K, -, J, hJ, -⟩ := exists_tendstoAxisChart h.contMDiff h.dotProduct_self
    (φ := fun _ => φ) (Z := fun _ => simplePart (R.current k).toCurrent) (.of_forall fun _ => hφ)
    hφ h0 (fun z hz => (hφ.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp
      tendsto_snd) (fun s hs => (h1 s hs).prod_inr _) h1
  exact ⟨K, Ψ, J, hΨ, hJ⟩

end SeibergWitten.VortexPosition
