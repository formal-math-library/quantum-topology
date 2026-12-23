/-
The moves of marked diagrams lift to ambient isotopies of the framed links over them.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.LayeredArcs
import Canon.Lemmas.Skein.MarkedReidemeister.LayeredHeights
import Canon.Lemmas.Skein.MarkedReidemeister.Framed
import Canon.Lemmas.Skein.SignedHeight.Disc
import Canon.Lemmas.Skein.SignedHeight.Exists
import Canon.Lemmas.Diagram.MarkedRealization.Exists
import Canon.Lemmas.Diagram.MarkedRealization.BandType
import Canon.Lemmas.Brouwer.InvarianceOfDimension

/-!
# The moves of marked diagrams lift to ambient isotopies

Let `M` be an oriented three-manifold which is a smooth `I`-bundle with zero section over the
surface `F`, and let the marked diagram `D'` arise from the marked diagram `D` by one of the
three moves.  If the cores of a family of bands `g` are the cores of bands realising `D`, with
the same types of bands, then an ambient isotopy carries `g` to a family of bands with the same
property for `D'`.

The move changes the diagram on layered arcs in a disc of the surface
(`Diagram.MarkedDiagram.exists_isLayeredMove_of_isMove`).  Over the disc there is a fibre chart
in which the disc is round (`Skein.SignedHeight.IsSqHeight.exists_isFlatChart_round`), the arcs
get heights compatible with the marks of both diagrams
(`Diagram.MarkedDiagram.IsLayeredMove.exists_heights`), and the cores are first lifted to these
heights and then moved horizontally (`Diagram.MarkedDiagram.exists_diffeomorph_isMarkedShadow`).
The new cores carry bands realising `D'`
(`Diagram.MarkedDiagram.IsMarkedShadow.exists_isRealizationBand`), of the same types as before
(`Diagram.MarkedDiagram.IsRealizationBand.sameType_of_chart`).

## Main results

* `Diagram.MarkedDiagram.isInteriorPoint_of_mem_disc`: the closed disc of a disc chart consists
  of interior points of the surface.
* `Diagram.MarkedDiagram.exists_framedOver_of_isMove`: the moves lift to ambient isotopies.
-/

open scoped ContDiff Manifold Topology

open Set

noncomputable section

namespace Diagram.MarkedDiagram

open Skein Skein.Fibred

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}

/-- The closed disc of a chart of a surface onto an open subset of the plane is compact. -/
theorem isCompact_disc {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : IsDiscChart J e) : IsCompact (disc e) :=
  (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono he.2.2)

/-- The closed disc of a chart of a surface onto an open subset of the plane consists of interior
points of the surface. -/
theorem isInteriorPoint_of_mem_disc (hE' : Module.finrank ℝ E' = 2)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsDiscChart J e) {y : F}
    (hy : y ∈ disc e) : J.IsInteriorPoint y := by
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by rw [hE']; norm_num)
  have hys : y ∈ e.source := by
    obtain ⟨v, hv, rfl⟩ := hy
    exact e.map_target (he.2.2 hv)
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E' :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hE'])
  refine (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph J y).2
    ⟨e.trans L.toHomeomorph.toOpenPartialHomeomorph, ?_⟩
  simp [hys]

variable [T2Space M] [IsManifold I ∞ M] [T2Space F] [IsManifold J ∞ F]

/-- **The moves of marked diagrams lift to ambient isotopies.**  Let `M` be an oriented
three-manifold which is a smooth `I`-bundle with zero section over the surface `F`, and let the
marked diagram `D'` arise from the marked diagram `D` by a first, second or third move.  If `g`
is a family of bands whose cores are the cores of bands realising `D`, with the same types of
bands, then a compactly supported diffeotopy of `M` carries `g` to a family of bands whose cores
are the cores of bands realising `D'`, with the same types of bands. -/
theorem exists_framedOver_of_isMove (hE : Module.finrank ℝ E = 3)
    (hE' : Module.finrank ℝ E' = 2) (o : Manifold.Orientation I M) {p : M → F} {s : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I J p s) {D D' : MarkedDiagram J F n}
    (h : D.IsMove1 D' ∨ D.IsMove2 D' ∨ D.IsMove3 D')
    {g : Fin n → ℝ × ℝ → M} (hg : FramedOver D o p g) :
    ∃ g', FramedOver D' o p g' ∧ BandCarries I g g' := by
  obtain ⟨q, e, comp, lo, hi, down, hL⟩ := exists_isLayeredMove_of_isMove h
  obtain ⟨hgband, b, hb, hcore, htyp⟩ := hg
  -- a fibre chart over the disc in which the disc is round
  obtain ⟨W, Q, hKW, hQ, -⟩ := SignedHeight.exists_isSqHeight hE hE' o hps
    (isCompact_disc hL.isDiscChart) fun y hy => isInteriorPoint_of_mem_disc hE' hL.isDiscChart hy
  obtain ⟨e₁, χ, ρ, hflat, hρ, -, hdisc, hover⟩ := hQ.exists_isFlatChart_round hL.isDiscChart hKW
  have hsub : disc e ⊆ e₁.source := fun y hy => ((hdisc y).1 hy).1
  -- heights on the arcs
  obtain ⟨A, B, hB, hlayer, hmarks, hmarks'⟩ := hL.exists_heights hflat.contMDiffOn
    hflat.contMDiff_symm.contMDiffOn hsub (hover n)
  -- the cores of `g` are carried to cores over `D'`
  have hsh : D.IsMarkedShadow o p fun i s => g i (s, 0) := by
    have h1 : (fun i s => g i (s, 0)) = fun i s => b i (s, 0) :=
      funext fun i => funext fun s => hcore i s
    rw [h1]
    exact hb.isMarkedShadow
  have hC : ∀ (X : MarkedDiagram J F n), (∀ l u, X l u ∈ disc e ↔
      ∃ κ, PlaneDiagram.OnArc (comp κ) (lo κ) (hi κ) l u) → ∀ l u,
      (X l u ∈ e₁.source ∧ ‖e₁ (X l u)‖ ≤ ρ) ↔
        ∃ κ, comp κ = l ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc (lo κ) (hi κ) := by
    intro X hX l u
    rw [← hdisc, hX]
    exact ⟨fun ⟨κ, hl, hk⟩ => ⟨κ, hl.symm, hk⟩, fun ⟨κ, hl, hk⟩ => ⟨κ, hl.symm, hk⟩⟩
  obtain ⟨Θ, hΘ, hsh'⟩ := exists_diffeomorph_isMarkedShadow (D' := D') hE hps.isSectioned
    (isFibred_of_isIBundleWithZeroSection hE hE' hps o) hgband hsh hflat.isFibreChart hρ comp lo
    hi A B (fun κ => (hL.lo_lt_hi κ).le) (fun κ => by linarith [hL.hi_lt κ])
    (fun κ μ hne hcomp u hu k hmem => hL.not_onArc κ μ hne (comp κ) u
      (PlaneDiagram.onArc_of_mem hu) ⟨hcomp, k, hmem⟩)
    (fun l u hlu => hL.eq_off l u fun κ hin => hlu κ hin.1.symm hin.2.choose hin.2.choose_spec)
    (hC D hL.mem_disc_iff) (hC D' hL.mem_disc_iff') hB hlayer hmarks hmarks'
  -- bands around the new cores
  have hgband' : IsTwistedBandFamily I fun i q => Θ (g i q) := hgband.comp_diffeomorph Θ
  have hcs := isCoreSystem_of_isTwistedBandFamily hgband'
  obtain ⟨b', hb', hcore'⟩ := hsh'.exists_isRealizationBand hE hE' hps
    (fun i => hcs.contMDiff_of_two_pi (c := fun i s => Θ (g i (s, 0))) i)
    (fun i => hcs.periodic_of_two_pi (c := fun i s => Θ (g i (s, 0))) i)
    (fun i u => hcs.isInteriorPoint_of_two_pi (c := fun i s => Θ (g i (s, 0))) i u)
    (fun i j u t huv => hcs.sameParam_of_eq (c := fun i s => Θ (g i (s, 0))) huv)
  refine ⟨fun i q => Θ (g i q), ⟨hgband', b', hb', fun i s => (hcore' i s).symm, fun i => ?_⟩,
    DiscShear.isotopyCarries_comp_of_id hΘ (strips n) fun x => g x.1 x.2⟩
  have h1 : (∀ s u, Θ (g i (s + 2 * Real.pi, u)) = Θ (g i (s, u))) ↔
      ∀ s u, g i (s + 2 * Real.pi, u) = g i (s, u) :=
    ⟨fun h s u => Θ.injective (h s u), fun h s u => congrArg Θ (h s u)⟩
  exact h1.trans ((htyp i).trans (hb.sameType_of_chart hb' hps.contMDiff_proj hE'
    hL.isDiscChart.1 hL.isDiscChart.2.1 hL.eventually_eq_or_mem_source i))

end Diagram.MarkedDiagram
