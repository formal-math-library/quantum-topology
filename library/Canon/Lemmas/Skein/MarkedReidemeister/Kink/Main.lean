/-
Full twists of the bands of a framed link are traded for kinks of its diagram.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Glue
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.End
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Windows
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Family
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Blackboard
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Twist
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Diagram
import Canon.Lemmas.Skein.MarkedReidemeister.Carried
import Canon.Lemmas.Skein.RelTwist.Main
import Canon.Lemmas.Skein.RelTwist.Period

/-!
# Trading full twists for kinks

Let `M` be an oriented three-manifold which is a smooth `I`-bundle with zero section over a
Hausdorff surface `F`, let the family of bands `b` realise the marked diagram `D` on `F`, and
let `g` be a family of bands in `M` with the cores and the types of `b`.

* `Diagram.MarkedDiagram.exists_kinked`: there are integers `κ i` such that `g` is carried by
  an ambient isotopy to `b` if all `κ i` vanish, and in any case to a family of bands which
  realises a marked diagram whose Tait numbers are those of `D` plus the `κ i`.

The integer `κ i` is the number of full turns which the `i`-th band of `g` makes about its core
relative to the `i`-th band of `b` (`Skein.exists_hasRelTwist`); bands with the same cores, the
same types and the same numbers of turns have isotopic thin bands
(`Skein.HasRelTwist.thinCarries`).  Put `|κ i|` windows into the `i`-th band of `b`
(`Skein.FramedKink.exists_isWindowSystem`) and a family of kinks with the sign of `κ i` into
these windows (`Skein.FramedKink.exists_kinkFamily`).  The bands with the kinks of the size `0`
have the cores of `b` and make `κ i` turns relative to `b`
(`Skein.FramedKink.IsKinkFamily.exists_angle`); the kinks grow in a family of germs of bands;
and the bands with the full kinks have immersed shadows along their cores
(`Skein.FramedKink.IsKinkFamily.injective_mfderiv_proj`), so that their thin bands realise the
kinked diagram (`Diagram.MarkedDiagram.IsMarkedShadow.exists_isRealizationBand_thinCarries`),
whose Tait numbers count the kinks (`Skein.FramedKink.exists_isMarkedShadow_kinked`).
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram

namespace MarkedDiagram

open Skein Skein.FramedKink

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H' F] [IsManifold J ∞ F] {n : ℕ}

/-- **Trading full twists for kinks.**  Let `M` be an oriented three-manifold which is a smooth
`I`-bundle with zero section over a Hausdorff surface `F`, with projection `p`, let the family
of bands `b` realise the marked diagram `D` on `F`, and let `g` be a family of pairwise disjoint
embedded annuli and Möbius bands in `M` with the cores and the types of `b`.  Then there are
integers `κ i`, the numbers of full turns of the bands of `g` about their cores relative to the
bands of `b`, such that: if all `κ i` vanish, an ambient isotopy carries `g` to `b`; and in any
case an ambient isotopy carries `g` to a family of bands which realises a marked diagram `D'`,
the diagram `D` with `|κ i|` kinks of the sign of `κ i` in its `i`-th curve, whose Tait numbers
are those of `D` plus the `κ i`. -/
theorem exists_kinked (hE : Module.finrank ℝ E = 3) (hE' : Module.finrank ℝ E' = 2)
    (o : Manifold.Orientation I M) {p : M → F} {s : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I J p s) {D : MarkedDiagram J F n}
    {g b : Fin n → ℝ × ℝ → M} (hg : Skein.IsTwistedBandFamily I g)
    (hb : IsRealizationBand D o p b) (hcore : ∀ i s, g i (s, 0) = b i (s, 0))
    (htype : SameType g b) :
    ∃ κ : Fin n → ℤ, ((∀ i, κ i = 0) → BandCarries I g b) ∧
      ∃ (D' : MarkedDiagram J F n) (b' : Fin n → ℝ × ℝ → M), IsRealizationBand D' o p b' ∧
        BandCarries I g b' ∧ ∀ i, D'.tait i = D.tait i + κ i := by
  have hbg : IsTwistedBandGerm I b := hb.1.isTwistedBandGerm
  have hgg : IsTwistedBandGerm I g := hg.isTwistedBandGerm
  have hcarries : ∀ {b' : Fin n → ℝ × ℝ → M}, ThinCarries I g b' → IsTwistedBandFamily I b' →
      BandCarries I g b' := fun h hb' => by
    unfold BandCarries
    rw [strips_eq]
    exact h.isotopyCarries hE hg hb'
  obtain ⟨κ, hκ⟩ := exists_hasRelTwist hE o hbg hgg hcore htype
  refine ⟨κ, fun h0 => ?_, ?_⟩
  · -- no turns: the framings agree
    obtain rfl : κ = 0 := funext h0
    exact hcarries (hκ.thinCarries hE hbg hgg hbg hcore (fun _ _ => rfl) htype
      (fun _ => Iff.rfl) (hasRelTwist_self o hbg)) hb.1
  -- one window for each turn, with the sign of the turns of the band
  obtain ⟨win, hw, hcomp⟩ := exists_isWindowSystem hE hE' o hps hb fun i => (κ i).natAbs
  set h : (Σ i, Fin (κ i).natAbs) → ℤ := fun w => (κ w.1).sign with hh_def
  have hh : ∀ w, h w = 1 ∨ h w = -1 := by
    intro w
    have hne : κ w.1 ≠ 0 := by
      intro h0
      have h1 := w.2.pos
      simp only [h0, Int.natAbs_zero, lt_self_iff_false] at h1
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact Or.inr (Int.sign_eq_neg_one_of_neg h1)
    · exact Or.inl (Int.sign_eq_one_of_pos h1)
  have hsum : ∀ i, (∑ w, if (win w).comp = i then h w else 0) = κ i := fun i => by
    simp only [hcomp]
    exact sum_sign_sigma_natAbs κ i
  obtain ⟨Ξ, hΞ⟩ := exists_kinkFamily hw hbg h hh
  -- from `g` to the bands with kinks of the size `0`: the same number of turns
  have hG0 : IsTwistedBandGerm I fun i q => Ξ 0 (b i q) := hΞ.isTwistedBandGerm 0 (by simp)
  have hG1 : IsTwistedBandGerm I fun i q => Ξ 1 (b i q) := hΞ.isTwistedBandGerm 1 (by simp)
  have htype0 : SameType (fun i q => Ξ 0 (b i q)) b := hΞ.sameType hbg (by simp)
  have hTW : HasRelTwist o b (fun i q => Ξ 0 (b i q)) κ := by
    refine hasRelTwist_of_period o hbg hG0 htype0 fun i => ?_
    obtain ⟨θ, hθc, hθ0, hθ1, hθ⟩ := hΞ.exists_angle hw hbg hh i
    exact ⟨θ, hθc.continuousOn, by rw [hθ1, hθ0, zero_add, hsum i], hθ⟩
  have hc1 : ThinCarries I g fun i q => Ξ 0 (b i q) :=
    hκ.thinCarries hE hbg hgg hG0 hcore (hΞ.apply_zero_core hw hbg) htype htype0 hTW
  -- from the size `0` to the size `1`: a family of germs
  have hc2 : ThinCarries I (fun i q => Ξ 0 (b i q)) fun i q => Ξ 1 (b i q) :=
    thinCarries_of_germ_family hE (G := fun u i q => Ξ u (b i q)) (hΞ.contMDiff_comp hbg)
      hΞ.isTwistedBandGerm
  -- the kinked diagram
  have hk := hΞ.isKinked hw hbg hh
  obtain ⟨D', hsh, htait⟩ := exists_isMarkedShadow_kinked hE hE' o hps hb hw h hh
    (c' := fun i u => Ξ 1 (b i (u, 0)))
    (fun i => (hG1.1 i).comp (contDiff_id.prodMk contDiff_const).contMDiff) hk.periodic
    (fun i u => hG1.2.2.2.2 i u)
    (fun i j u t h => by
      obtain ⟨hij, k, hk⟩ := hG1.eq_of_core_eq h
      exact ⟨hij, k, by rw [hk]; ring⟩)
    hk.inside hk.outside
  -- thin bands of the kinked bands realise it
  obtain ⟨b', hb', hc3⟩ := hsh.exists_isRealizationBand_thinCarries hE hE' hps hG1
    (hΞ.injective_mfderiv_proj hE' hps hb hw hh)
  exact ⟨D', b', hb', hcarries ((hc1.trans hc2).trans hc3) hb'.1,
    fun i => by rw [htait i, hsum i]⟩

end MarkedDiagram

end Diagram
