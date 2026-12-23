/-
Coordinates along the simple ends of rigid currents.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TamedFrame
import Canon.Lemmas.EmbeddedContact.Nearby.Subsequences
import Canon.Lemmas.EmbeddedContact.SheetedEnd.LoweredEnd
import Canon.Lemmas.SeibergWitten.VortexLine.TubePull
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChartExists
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatChart
import Canon.Lemmas.SeibergWitten.VortexSurface.ShortOrbits
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Coordinates along simple ends

The end of a rigid current at a closed orbit of multiplicity one is near the cylinder over the
orbit. So coordinates along the end, moved down, converge to coordinates along the cylinder.

## Main result

* `SeibergWitten.VortexPosition.exists_tendstoAxisChart_simplePart`
-/

open EmbeddedContact FarFloer.Taubes Filter Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ : ℝ} {ι : Type}
  {T : ι → LinearTube (P.frame 0)} {d : OrientationData α J}

/-- **Coordinates along simple ends** converge to coordinates along the cylinder, moved down. -/
theorem exists_tendstoAxisChart_simplePart (hα : Manifold3.IsContactForm o α)
    (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁)
    (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) (k : Fin R.card) {σ : ℤˣ}
    {i : ι} (hi : (if σ = 1 then (R.upper k).1.1 else (R.lower k).1.1) (T i).orbit = 1) {t : ℕ → ℝ}
    (ht : Tendsto (fun n => ((σ : ℤ) : ℝ) * t n) atTop atTop) {p : ℝ × Y}
    (hp : p.2 ∈ (T i).orbit) : ∃ Ψ Ψ', Ψ' 0 = p ∧ TendstoAxisChart (P.isLocalFrameOn 0) v
      (fun n => {p | raise (t n) p ∈ simplePart (R.current k).toCurrent}) (univ ×ˢ (T i).orbit) Ψ
        Ψ' := by
  have hR := hP.isReebFrame
  let q (τ : ℤˣ) : Set Y →₀ ℕ := if τ = 1 then (R.upper k).1.1 else (R.lower k).1.1
  have h := HasTamedIndex.isTamedCurrent (R.current k).hasTamedIndex
  by_contra hG
  obtain ⟨r, hr, hr'⟩ := exists_between (T i).radius_pos
  obtain ⟨K, Φ, hΦ, hK, -, hΦT⟩ := exists_isFibredChart_tube hR hP.isFlatBelow i σ hr hr'
  -- the closed tube does not meet the other orbits
  have hΦU (x : ℝ × ℝ × ℂ) (hx : ‖x.2.2‖ < 1) : (Φ x).2 ∈ T i '' {x | ‖x.2‖ ≤ r} := by
    refine hΦT _ _ _ hx ▸ ⟨_, ?_, rfl⟩
    simpa [abs_of_pos hr] using mul_le_of_le_one_right hr.le hx.le
  have hU (C : Set Y) (hC : C ∈ (q 1 + q (-1)).support) (hne : C ≠ (T i).orbit) :
      Disjoint (closure (T i '' {x | ‖x.2‖ ≤ r})) C := by
    have h1 {m : GeneratorBelow α Γ L} (hC : C ∈ m.1.1.support) : ∃ j, (T j).orbit = C :=
      hP.exists_orbit_eq_of_mem hα m.1.2.1.1 (m.2.trans hL) hC
    obtain ⟨j, rfl⟩ : ∃ j, (T j).orbit = C := by
      rcases Finset.mem_union.1 (Finsupp.support_add hC) with hC | hC
      exacts [h1 (m := R.upper k) (by simpa [q] using hC),
        h1 (m := R.lower k) (by simpa [q] using hC)]
    rw [((T i).isClosed_image_le hr').closure_eq]
    refine (hP.isFlatBelow.disjoint (i := i) (j := j) fun h => hne (h ▸ rfl)).mono
      (image_mono fun x hx => lt_of_le_of_lt hx hr') (image_mono fun x hx => ?_)
    simpa [show x.2 = 0 from hx] using (T j).radius_pos
  obtain ⟨S, u, hu, h1, h2⟩ := IsTamedCurrent.exists_halfCylinder (p := q) hR.isContactForm
    (P.isLocalFrameOn 0) (isTamedStructure_leftMul hR) (by simpa [q] using h) hi hΦ (hK 1) hΦU hU
  obtain ⟨φ, φ', h3, h4, h5, h6, h7, h8, h9⟩ := hΦ.exists_tendsto_discs (hK 1) hu
    (Z := simplePart (R.current k).toCurrent) h1
    (fun s => (h2 s).mono fun x hx v hv h => hx v hv (ne_of_eq_of_ne h one_ne_zero)) ht hp
  refine hG ?_
  subst h3
  exact exists_tendstoAxisChart hR.contMDiff hR.dotProduct_self h4 h5 h6 h7 h8 h9

end SeibergWitten.VortexPosition
