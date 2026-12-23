/-
Every Seifert surface can be capped off in the zero surgery.
-/
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.General.SeifertFraming
import Canon.Lemmas.DehnSurgery.ConjugateTube
import Canon.Lemmas.Manifold3.CappedSurfaceType
import Canon.Lemmas.Manifold3.DehnSurgeryTube

/-!
# Every Seifert surface can be capped off

A Seifert surface `F` of a knot in a closed oriented 3-manifold has a tube which it meets exactly in
the annulus between the knot and the parallel.  The parallel is then null-homologous in the
complement of the knot, so the surgery along the tube is the zero surgery on the knot, and `F` is
capped off in it, in the sense of `Manifold3.IsCappedOff`.  So the position that this notion asks
for is no condition on `F`.

## Main results

* `Manifold3.exists_tube_inter_closedTube_eq`: the tube.
* `Manifold3.IsDehnSurgery.exists_isCappedOff_of_isSeifertSurface`: every Seifert surface is capped
  off in every zero surgery.
-/

open Set Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {K : Knot.Link (𝓡 3) M 1} {F : Set M}

/-- **The position of a Seifert surface.**  Every Seifert surface of a knot in a closed oriented
3-manifold meets the solid torus of some zero-framed tube exactly in the annulus between the knot
and the parallel. -/
theorem exists_tube_inter_closedTube_eq (o : Manifold.Orientation (𝓡 3) M)
    (hF : Knot.IsSeifertSurface K F) :
    ∃ T : Knot.Tube K, T.PreservesOrientation o ∧ T.IsZeroFramed ∧
      F ∩ T.closedTube = (fun p : ℝ × ℝ => T 0 (p.1, (p.2 : ℂ))) '' (univ ×ˢ Icc 0 1) := by
  obtain ⟨T, δ, θ, hT, hδ, hδ1, -, -, hθF, -, hθT⟩ :=
    Supplements.SeifertMap.exists_seifertMap o hF
  have h0 (t : ℝ) (w : ℂ) (hw : w ≠ 0) : T 0 (t, w) ∉ K.carrier := fun h => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    rw [← T.core] at hs
    exact hw (T.injective hs).2.1.symm
  have hmem (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1) : T 0 (t, w) ∈ F ↔ w.im = 0 ∧ 0 ≤ w.re := by
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [T.core]
      simpa using hF.carrier_subset (mem_iUnion.2 ⟨0, mem_range_self t⟩)
    · have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0)
      rw [← hθF _ (h0 t w hw0), hθT t w hw0 (hw.trans one_le_two),
        GaugeAnalysis.collapse_eq_one_iff hδ hδ1 (by simp [hw0]), div_eq_one_iff_eq hn]
      constructor
      · intro h
        rw [h]
        simp
      · rintro ⟨h1, h2⟩
        have h3 : w = (w.re : ℂ) := Complex.ext rfl h1
        conv_rhs => rw [h3, Complex.norm_real, Real.norm_of_nonneg h2]
        exact h3
  refine ⟨T, hT, ComplementaryLemmas.PreferredClosure.isZeroFramed_of_isSeifertSurface hF fun t h => ?_,
    inter_closedTube_eq_iff.2 hmem⟩
  have h1 := ((hmem t (-1) (by simp)).1 h).2
  norm_num at h1

/-- **Every Seifert surface is capped off in the zero surgery.**  Let `F` be a Seifert surface of a
knot in a closed oriented 3-manifold and let `W` be the zero surgery on the knot.  Then `W` contains
the surface `F` capped off. -/
theorem IsDehnSurgery.exists_isCappedOff_of_isSeifertSurface {T : Knot.Tube K} {W : Type*}
    [TopologicalSpace W] (hW : IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) (hT : T.IsZeroFramed)
    (o : Manifold.Orientation (𝓡 3) M) (hF : Knot.IsSeifertSurface K F) :
    ∃ (T' : Knot.Tube K) (S : Set W), T'.PreservesOrientation o ∧ T'.IsZeroFramed ∧
      IsCappedOff T' F S := by
  obtain ⟨A, hA, hA0, hAF⟩ := exists_tube_inter_closedTube_eq o hF
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves o
  have hc0 : (T.conjOn c).IsZeroFramed := fun i =>
    FundamentalGroup.abelianization_fromPath_eq_one_of_map (.id _) (p := T.parallelLoop i)
      (q := (T.conjOn c).parallelLoop i) (fun s => Subtype.ext (T.conjOn_apply_one c i _)) (hT i)
  have hWc := hW.conjOn c
  obtain ⟨Ξ, -, hΞ⟩ := Knot.Tube.exists_diffeomorph_of_hasFraming hc hA
    (fun i => Fin.eq_zero i ▸
      ComplementaryLemmas.PreferredClosure.zpow_meridianHomology_injective hF hA) (f := fun _ => 0)
    ((T.conjOn c).isZeroFramed_iff_forall_hasFraming_zero.1 hc0)
    (A.isZeroFramed_iff_forall_hasFraming_zero.1 hA0)
  have himage (i : Fin 1) (S : Set (ℝ × ℂ)) (hS : ∀ p ∈ S, ‖p.2‖ ≤ 1) (x : M) :
      Ξ x ∈ A i '' S ↔ x ∈ T.conjOn c i '' S := by
    constructor
    · rintro ⟨p, hp, h⟩
      exact ⟨p, hp, Ξ.injective ((hΞ i p.1 p.2 (hS p hp)).trans h)⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (hΞ i p.1 p.2 (hS p hp)).symm⟩
  have hWA : IsDehnSurgery A (fun _ => 0) (fun _ => 1) W := by
    refine hWc.of_ambient_homeomorph Ξ.toHomeomorph (fun x => ?_)
      (fun i x => himage i _ (fun p hp => (mem_sphere_zero_iff_norm.1 hp.2).le) x) fun i u =>
        (hΞ i _ _ (by simp)).symm
    simp only [Knot.Tube.openTube, mem_iUnion]
    exact exists_congr fun i => himage i _ (fun p hp => (mem_ball_zero_iff.1 hp.2).le) x
  obtain ⟨j, g, hjg⟩ := hWA.exists_via
  exact ⟨A, _, hA, hA0, hF, hAF, j, g 0,
    (funext fun i => congrArg g (Subsingleton.elim 0 i) : (fun _ => g 0) = g) ▸ hjg, rfl⟩

end Manifold3
