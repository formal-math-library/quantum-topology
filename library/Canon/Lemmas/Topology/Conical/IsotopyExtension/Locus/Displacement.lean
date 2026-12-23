/-
Short isotopies near a cone-locus.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.LocusMap
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Patches
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.SmallShift

/-!
# Short isotopies near a cone-locus

For a short time an isotopy keeps the points of a compact box around part of the cone-locus of a
chart in the chart, moves the cone-locus along itself by a smooth displacement and takes no other
point of a smaller box to it.

## Main results

* `Topology.BasicChart.exists_displacement`.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology

open PartialFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : ConicallySmoothStratifiedSpace}
  {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace}

/-- **Short isotopies near a cone-locus.** -/
theorem BasicChart.exists_displacement (hφ : φ ∈ Y.charts) {H : PartialFamily (ℝ × E) Y}
    (hH : H.StartsAtId) {K₄ K₅ : Set E} (hK₅ : IsCompact K₅) (hK₄ : IsCompact K₄)
    (hK : K₄ ⊆ interior K₅) (q₀ : EuclideanSpace ℝ (Fin φ.dim)) {ρ : ℝ} (hρ : 0 < ρ)
    {r₀ : ℝ≥0} {W : Set (E × Y.carrier)} (hW : IsOpen W)
    (hbox : ∀ e ∈ K₅, ∀ x : φ.Basic, x.1 ∈ Metric.closedBall q₀ (6 * ρ) →
      OpenCone.radius x.2 ≤ r₀ → (e, φ.map x) ∈ W ∩ H.sourceAtZero) :
    ∃ a > 0, ∃ v : (ℝ × E) × EuclideanSpace ℝ (Fin φ.dim) → EuclideanSpace ℝ (Fin φ.dim),
      ContDiff ℝ (⊤ : ℕ∞) v ∧
      (∀ t e q, (e, q) ∉ K₅ ×ˢ Metric.closedBall q₀ (6 * ρ) → v ((t, e), q) = 0) ∧
      (∀ e q, v ((0, e), q) = 0) ∧
      (∀ t ∈ Icc (-a) a, ∀ e ∈ K₄, ∀ q ∈ Metric.closedBall q₀ (5 * ρ),
        H.fn ((t, e), φ.map (q, OpenCone.apex)) = φ.map (q + v ((t, e), q), OpenCone.apex)) ∧
      (∀ t ∈ Icc (-a) a, ∀ e ∈ K₅, ∀ x : φ.Basic, x.1 ∈ Metric.closedBall q₀ (6 * ρ) →
        OpenCone.radius x.2 ≤ r₀ → (((t, e), φ.map x) ∈ H.source ∧
          H.fn ((t, e), φ.map x) ∈ range φ.map ∧ (e, H.fn ((t, e), φ.map x)) ∈ W) ∧
          ((t, e), φ.map x) ∈ H.target ∧ H.symm.fn ((t, e), φ.map x) ∈ range φ.map) ∧
      ∀ t ∈ Icc (-a) a, ∀ e ∈ K₄, ∀ x : φ.Basic, x.1 ∈ Metric.closedBall q₀ ρ →
        OpenCone.radius x.2 ≤ r₀ → x.2 ≠ OpenCone.apex →
          H.fn ((t, e), φ.map x) ∈ φ.map '' {x | x.2 ≠ OpenCone.apex} := by
  have := Y.str.compactSpace_link hφ
  have hemb := Y.str.isOpenEmbedding_map hφ
  set X : Set φ.Basic := Metric.closedBall q₀ (6 * ρ) ×ˢ {c | OpenCone.radius c ≤ r₀}
  have hX : IsCompact X := (isCompact_closedBall _ _).prod (OpenCone.isCompact_radius_le r₀)
  set X₁ : Set φ.Basic := Metric.closedBall q₀ ρ ×ˢ {c | OpenCone.radius c ≤ r₀}
  have hX₁ : IsCompact X₁ := (isCompact_closedBall _ _).prod (OpenCone.isCompact_radius_le r₀)
  set W' := W ∩ univ ×ˢ range φ.map
  have hW' : IsOpen W' := hW.inter (isOpen_univ.prod hemb.isOpen_range)
  set O₆ : Set (E × Y.carrier) :=
    univ ×ˢ (φ.map '' (Metric.ball q₀ (6 * ρ) ×ˢ univ))
  have hO₆ : IsOpen O₆ := isOpen_univ.prod (hemb.isOpenMap _ (Metric.isOpen_ball.prod isOpen_univ))
  have hto : ∀ (G : PartialFamily (ℝ × E) Y) (O : Set (E × Y.carrier)) (w : E × φ.Basic),
      G.StartsAtId → IsOpen O → ((0, w.1), φ.map w.2) ∈ G.source → (w.1, φ.map w.2) ∈ O →
      ∀ᶠ p : ℝ × (E × φ.Basic) in 𝓝 (0, w), ((p.1, p.2.1), φ.map p.2.2) ∈ G.source ∧
        (p.2.1, G.fn ((p.1, p.2.1), φ.map p.2.2)) ∈ O := by
    intro G O w hG hO hs hw
    have hc : Tendsto (fun p : ℝ × (E × φ.Basic) => ((p.1, p.2.1), φ.map p.2.2)) (𝓝 (0, w))
        (𝓝 ((0, w.1), φ.map w.2)) :=
      ((continuous_fst.prodMk continuous_snd.fst).prodMk
        (hemb.continuous.comp continuous_snd.snd)).tendsto' _ _ rfl
    refine hc (((continuousOn_fst.snd.prodMk G.continuousOn_fn).isOpen_inter_preimage
      G.open_source hO).mem_nhds ⟨hs, ?_⟩)
    show (w.1, G.fn ((0, w.1), φ.map w.2)) ∈ O
    rwa [hG _ _ hs]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w ∈ K₅ ×ˢ X,
      (((t, w.1), φ.map w.2) ∈ H.source ∧ (w.1, H.fn ((t, w.1), φ.map w.2)) ∈ W') ∧
        ((t, w.1), φ.map w.2) ∈ H.symm.source ∧
          (w.1, H.symm.fn ((t, w.1), φ.map w.2)) ∈ W' := by
    refine (hK₅.prod hX).eventually_forall_of_forall_eventually fun w hw => ?_
    obtain ⟨hwW, hws⟩ := hbox _ hw.1 _ hw.2.1 hw.2.2
    have ht : ((0, w.1), φ.map w.2) ∈ H.symm.source := by
      have := H.mk_fn_mem_target (z := ((0, w.1), φ.map w.2)) hws
      rwa [hH _ _ hws] at this
    exact (hto H W' w hH hW' hws ⟨hwW, trivial, w.2, rfl⟩).and
      (hto H.symm W' w hH.symm hW' ht ⟨hwW, trivial, w.2, rfl⟩)
  have hev₁ : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w ∈ K₅ ×ˢ X₁,
      (w.1, H.fn ((t, w.1), φ.map w.2)) ∈ O₆ := by
    refine (hK₅.prod hX₁).eventually_forall_of_forall_eventually fun w hw => ?_
    have hw6 : w.2.1 ∈ Metric.ball q₀ (6 * ρ) :=
      Metric.closedBall_subset_ball (by linarith) hw.2.1
    exact (hto H O₆ w hH hO₆ (hbox _ hw.1 _ (Metric.ball_subset_closedBall hw6) hw.2.2).2
      ⟨trivial, w.2, ⟨hw6, trivial⟩, rfl⟩).mono fun _ h => h.2
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 (hev.and hev₁)
  have hin : ∀ t ∈ Ioo (-ε) ε, t ∈ Metric.ball (0 : ℝ) ε := fun t ht => by
    rw [Real.ball_eq_Ioo]
    simpa using ht
  have hap : ∀ q : EuclideanSpace ℝ (Fin φ.dim),
      OpenCone.radius ((q, OpenCone.apex) : φ.Basic).2 ≤ r₀ := fun q => by simp
  obtain ⟨u, hu, huH, hu0⟩ := hH.exists_locusMotion hφ hε (V := interior K₅)
    (B := Metric.ball q₀ (6 * ρ)) fun t ht e he q hq => by
      obtain ⟨⟨h1, -, h2⟩, -⟩ := (hεsub (hin t ht)).1 (e, (q, OpenCone.apex))
        ⟨interior_subset he, Metric.ball_subset_closedBall hq, hap q⟩
      exact ⟨h1, h2.2⟩
  obtain ⟨u', -, huH', -⟩ := hH.symm.exists_locusMotion hφ hε (V := interior K₅)
    (B := Metric.ball q₀ (6 * ρ)) fun t ht e he q hq => by
      obtain ⟨-, h1, -, h2⟩ := (hεsub (hin t ht)).1 (e, (q, OpenCone.apex))
        ⟨interior_subset he, Metric.ball_subset_closedBall hq, hap q⟩
      exact ⟨h1, h2.2⟩
  have hsub : Icc (-(ε / 2)) (ε / 2) ⊆ Ioo (-ε) ε := Icc_subset_Ioo (by linarith) (by linarith)
  obtain ⟨v, hv, hvu, hvout, hv0⟩ := Conical.exists_cutoff_motion
    ((isOpen_Ioo.prod isOpen_interior).prod Metric.isOpen_ball) hu
    (fun x hx ht => by
      obtain ⟨⟨t, e⟩, q⟩ := x
      obtain rfl : t = 0 := ht
      exact hu0 e hx.1.2 q hx.2)
    ((isCompact_Icc.prod hK₄).prod (isCompact_closedBall q₀ (5 * ρ)))
    (prod_mono (prod_mono hsub hK) (Metric.closedBall_subset_ball (by linarith)))
  refine ⟨ε / 2, half_pos hε, v, hv, fun t e q h => hvout _ fun hmem =>
      h ⟨interior_subset hmem.1.2, Metric.ball_subset_closedBall hmem.2⟩,
    hv0, fun t ht e he q hq => ?_, fun t ht e he x hx hx' => ?_,
    fun t ht e he x hx hx' hx0 => ?_⟩
  · rw [hvu ((t, e), q) ⟨⟨ht, he⟩, hq⟩]
    exact huH t (hsub ht) e (hK he) q (Metric.closedBall_subset_ball (by linarith) hq)
  · obtain ⟨⟨h1, h2, -, h3⟩, h4, -, -, h5⟩ :=
      (hεsub (hin t (hsub ht))).1 (e, x) ⟨he, hx, hx'⟩
    exact ⟨⟨h1, h3, h2⟩, h4, h5⟩
  · have he5 := interior_subset (hK he)
    obtain ⟨-, w, ⟨hw, -⟩, hwv⟩ :=
      (hεsub (hin t (hsub ht))).2 (e, x) ⟨he5, hx, hx'⟩
    refine ⟨w, fun h0 => hx0 ?_, hwv⟩
    have hsrc := ((hεsub (hin t (hsub ht))).1 (e, x)
      ⟨he5, Metric.closedBall_subset_closedBall (by linarith) hx, hx'⟩).1.1
    have hwa : φ.map w = φ.map (w.1, OpenCone.apex) := congrArg φ.map (Prod.ext rfl h0)
    have h1 : H.symm.fn ((t, e), H.fn ((t, e), φ.map x)) = φ.map x := H.symm_fn_fn hsrc
    rw [show H.fn ((t, e), φ.map x) = φ.map w from hwv.symm, hwa,
      huH' t (hsub ht) e (hK he) w.1 hw] at h1
    exact (congrArg Prod.snd (hemb.injective h1)).symm

end Topology
