/-
Short isotopies extend at a cone-locus.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Straighten
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.TubeFlow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Short isotopies extend at a cone-locus

If extensions off the cone-locus of a chart exist and are controlled, short isotopies extend near
every point of the cone-locus: near the locus by a move of a tube which is the isotopy run to
varying times, and further off by isotopy extension for what is left over.

## Main results

* `Topology.BasicChart.exists_short_solution_at_locus`.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology

open PartialFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : ConicallySmoothStratifiedSpace}

/-- An isotopy with bent time which is trivial after bending again is trivial. -/
theorem PartialFamily.TrivialAt.of_clamp_clamp {H : PartialFamily (ℝ × E) Y} {e : E}
    (h : H.clamp.clamp.TrivialAt e) : H.clamp.TrivialAt e := fun τ y hy => by
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc zero_le_one
    (Real.smoothTransition.continuous.comp Real.smoothTransition.continuous).continuousOn
    (show Real.smoothTransition τ ∈ Icc ((Real.smoothTransition ∘ Real.smoothTransition) 0)
      ((Real.smoothTransition ∘ Real.smoothTransition) 1) by
      simp [Real.smoothTransition.nonneg, Real.smoothTransition.le_one])
  have h' := h s y (by
    simp only [mem_clamp_source] at hy ⊢
    rwa [show Real.smoothTransition (Real.smoothTransition s) = Real.smoothTransition τ from hs])
  simp only [clamp_fn] at h' ⊢
  rwa [show Real.smoothTransition (Real.smoothTransition s) = Real.smoothTransition τ from hs] at h'

variable [FiniteDimensional ℝ E]
  {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace}

/-- **Short isotopies extend at a cone-locus.** -/
theorem BasicChart.exists_short_solution_at_locus (hφ : φ ∈ Y.charts)
    (hCE : ControlledExtensionIn Y (φ.map '' {x | x.2 ≠ OpenCone.apex}))
    (hIE : IsotopyExtensionIn Y (φ.map '' {x | x.2 ≠ OpenCone.apex})) {K : Set E}
    {q₀ : EuclideanSpace ℝ (Fin φ.dim)} {W S : Set (E × Y.carrier)} (hK : IsCompact K)
    (hW : IsOpen W) (hS : IsOpen S) (h : ∀ e ∈ K, (e, φ.map (q₀, OpenCone.apex)) ∈ W ∩ S) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∃ N ∈ 𝓝 (φ.map (q₀, OpenCone.apex)),
      ∀ (H : PartialFamily (ℝ × E) Y) (C A : Set (E × Y.carrier)), H.StartsAtId →
        S ⊆ H.sourceAtZero → IsCompact C → C ⊆ U ×ˢ N → IsClosed A → H.FixedNear A →
          ∃ T ∈ Ioc (0 : ℝ) 1, ∃ Ψ, (H.scale T).Solves Ψ C W A := by
  have := Y.str.compactSpace_link hφ
  have hemb := Y.str.isOpenEmbedding_map hφ
  set punct : Set Y.carrier := φ.map '' {x | x.2 ≠ OpenCone.apex}
  have hpunct : IsOpen punct := hemb.isOpenMap _ (isOpen_ne.preimage continuous_snd)
  -- a box in `W ∩ S`
  have hc₀ : Continuous fun z : E × EuclideanSpace ℝ (Fin φ.dim) =>
      (z.1, φ.map (z.2, OpenCone.apex)) :=
    continuous_fst.prodMk (hemb.continuous.comp (continuous_snd.prodMk continuous_const))
  obtain ⟨K₅, hK₅, hKK₅, hK₅O⟩ := exists_compact_between hK
    ((hW.inter hS).preimage (hc₀.comp (continuous_id.prodMk (continuous_const (y := q₀))))) h
  obtain ⟨δ, hδ, hδO⟩ := (hK₅.prod (isCompact_singleton (x := q₀))).exists_cthickening_subset_open
    ((hW.inter hS).preimage hc₀) (by rintro ⟨e, q⟩ ⟨he, rfl : q = q₀⟩; exact hK₅O he)
  have hball : ∀ z ∈ K₅ ×ˢ Metric.closedBall q₀ δ,
      (z.1, φ.map (z.2, OpenCone.apex)) ∈ W ∩ S := fun z hz => by
    refine hδO (Metric.mem_cthickening_of_dist_le z (z.1, q₀) δ _ ⟨hz.1, rfl⟩ ?_)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hz.2
  obtain ⟨r₀, hr₀, hbox⟩ := φ.exists_tube_subset hφ (hK₅.prod (isCompact_closedBall q₀ δ))
    (hW.inter hS) hball
  obtain ⟨K₁, hK₁, hKK₁, hK₁₅⟩ := exists_compact_between hK isOpen_interior hKK₅
  set ρ := δ / 6
  have hρ : 0 < ρ := by positivity
  refine ⟨interior K₁, isOpen_interior, hKK₁,
    φ.map '' (Metric.ball q₀ ρ ×ˢ {c | OpenCone.radius c < r₀}),
    (hemb.isOpenMap _ (Metric.isOpen_ball.prod
      (isOpen_Iio.preimage OpenCone.continuous_radius))).mem_nhds
        ⟨(q₀, OpenCone.apex), ⟨Metric.mem_ball_self hρ, by simpa using hr₀⟩, rfl⟩,
    fun H C A hH hSH hC hCU hA hHA => ?_⟩
  obtain ⟨T, hT, G, S₁, hS₁, hS₁c, hKS, hG, hloc, hdom, hstill, htriv, hexact, htracks⟩ :=
    φ.exists_straightened hφ hCE hH hK₁ hK₅ hK₁₅ q₀ hρ hr₀ hW
      (fun e he x hx hr =>
        have hx' := hbox (e, x.1) ⟨he, Metric.closedBall_subset_closedBall (le_of_eq (by ring)) hx⟩
          x.2 hr
        ⟨hx'.1, hSH hx'.2⟩) hHA
  obtain ⟨r, hr, Φ, hΦm, hΦ0, hΦG, hΦW, hΦA, hΦP, hΦp⟩ := φ.exists_move_tube hφ hIE hG hS₁ hS₁c
    hW hA hloc hdom hstill (P := fun e => (H.scale T).clamp.TrivialAt e) htriv
  -- the move follows the isotopy with its time bent three times
  set H₂ := (H.scale T).clamp.clamp.clamp
  have hst : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hCx : ∀ v ∈ C, ∃ x : φ.Basic, v = (v.1, φ.map x) ∧ v.1 ∈ interior K₁ ∧
      x.1 ∈ Metric.ball q₀ ρ ∧ OpenCone.radius x.2 < r₀ := fun v hv => by
    obtain ⟨x, hx, hxv⟩ := (hCU hv).2
    exact ⟨x, Prod.ext rfl hxv.symm, (hCU hv).1, hx.1, hx.2⟩
  have htr : ∀ e ∈ K₁, ∀ x : φ.Basic, x.1 ∈ Metric.closedBall q₀ ρ → OpenCone.radius x.2 ≤ r₀ →
      ∀ σ : ℝ, ((σ, e), φ.map x) ∈ H₂.source ∧ (e, H₂.fn ((σ, e), φ.map x)) ∈ W ∧
        (x.2 ≠ OpenCone.apex → H₂.fn ((σ, e), φ.map x) ∈ punct) := fun e he x hx hx' σ => by
    have h := htracks e he x hx hx' _ (hst (Real.smoothTransition (Real.smoothTransition σ)))
    simp only [H₂, clamp_fn, mem_clamp_source, scale_fn, mem_scale_source]
    exact h
  -- the tube on which the move is exact
  set Oex := interior {v : E × Y.carrier | ∀ σ : ℝ, G.fn ((Real.smoothTransition σ, v.1), v.2) =
    (H.scale T).clamp.fn ((Real.smoothTransition σ, v.1), v.2)}
  obtain ⟨r', hr', hr'O⟩ := φ.exists_tube_subset hφ
    (hK₁.prod (isCompact_closedBall q₀ ρ)) (isOpen_interior : IsOpen Oex) fun z hz => by
      refine mem_interior_iff_mem_nhds.2 ?_
      rw [show (z.1, φ.map (z.2, OpenCone.apex)) =
          Prod.map id φ.map (z.1, (z.2, OpenCone.apex)) from rfl,
        ← ((IsOpenEmbedding.id (X := E)).prodMap hemb).map_nhds_eq (z.1, (z.2, OpenCone.apex))]
      exact (hexact z hz).mono fun w hw σ => hw _ (hst σ)
  set R := min r' r / 2
  have hR : 0 < R := half_pos (lt_min hr' hr)
  have hRr : R < r := (half_lt_self (lt_min hr' hr)).trans_le (min_le_right _ _)
  have hRr' : R ≤ r' := (half_lt_self (lt_min hr' hr)).le.trans (min_le_left _ _)
  set C₁ := C ∩ univ ×ˢ (φ.map '' (Metric.closedBall q₀ ρ ×ˢ {c | OpenCone.radius c ≤ R}))
  have hC₁ : IsCompact C₁ := hC.inter_right (isClosed_univ.prod (((isCompact_closedBall _ _).prod
    (OpenCone.isCompact_radius_le R)).image hemb.continuous).isClosed)
  have hflow : H₂.Flows Φ C₁ W A := by
    refine ⟨hΦm, hΦ0, fun v hv => ?_, hΦW, hΦA, fun e he => hΦP e he.of_clamp_clamp.of_clamp_clamp⟩
    obtain ⟨x, hxv, hxe, hx, hx'⟩ := hCx v hv.1
    obtain ⟨x', ⟨-, hxR⟩, hxx⟩ := hv.2.2
    obtain rfl : x' = x := hemb.injective (hxx.trans (congrArg Prod.snd hxv))
    rw [hxv]
    have hz : (v.1, x'.1) ∈ K₁ ×ˢ Metric.closedBall q₀ ρ :=
      ⟨interior_subset hxe, Metric.ball_subset_closedBall hx⟩
    have hsrc : ∀ᶠ w in 𝓝 (v.1, φ.map x'), ∀ σ ∈ Icc (0 : ℝ) 1, ((σ, w.1), w.2) ∈ H₂.source := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun σ _ => ?_
      have hc : Tendsto (fun p : (E × Y.carrier) × ℝ => ((p.2, p.1.1), p.1.2))
          (𝓝 ((v.1, φ.map x'), σ)) (𝓝 ((σ, v.1), φ.map x')) :=
        (by fun_prop : Continuous _).tendsto' _ _ rfl
      exact hc (H₂.open_source.mem_nhds (htr _ hz.1 x' hz.2 hx'.le σ).1)
    have hD : (fun z : (E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier =>
        (z.1.1, φ.map (z.1.2, z.2))) '' (S₁ ×ˢ {c | OpenCone.radius c < r}) ∈
          𝓝 (v.1, φ.map x') :=
      ((isOpenEmbedding_prodMap (E := E) hφ).isOpenMap _
        (hS₁.prod (isOpen_Iio.preimage OpenCone.continuous_radius))).mem_nhds
          ⟨((v.1, x'.1), x'.2), ⟨hKS hz, (mem_ofPred.1 hxR).trans_lt hRr⟩, rfl⟩
    filter_upwards [hsrc, hD, (isOpen_interior : IsOpen Oex).mem_nhds
      (hr'O _ hz x'.2 ((mem_ofPred.1 hxR).trans hRr'))] with w hw hwD hwO σ hσ
    obtain ⟨⟨z, c⟩, ⟨hz, hc⟩, rfl⟩ := hwD
    exact ⟨hw σ hσ, (hΦG z hz c hc σ).2.trans (interior_subset hwO (Real.smoothTransition σ))⟩
  -- what is left over
  set C₂ := C \ univ ×ˢ (φ.map '' (univ ×ˢ {c | OpenCone.radius c < R}))
  have hC₂ : IsCompact C₂ := hC.diff (isOpen_univ.prod (hemb.isOpenMap _
    (isOpen_univ.prod (isOpen_Iio.preimage OpenCone.continuous_radius))))
  have hH₂A : H₂.FixedNear A := (hHA.scale T).clamp.clamp.clamp
  obtain ⟨Ψ, hΨ⟩ := hIE E (H₂.trans Φ.symm).clamp C₂ (W ∩ univ ×ˢ punct) (A ∪ C₁)
    (((hH.scale T).clamp.clamp.clamp.trans_symm hΦ0 hΦm).clamp) hC₂
    (hW.inter (isOpen_univ.prod hpunct)) inter_subset_right (hA.union hC₁.isClosed)
    (hflow.fixedNear_remainder hH₂A) (fun v hv τ _ => by
      obtain ⟨x, hxv, hxe, hx, hx'⟩ := hCx v hv.1
      have hx0 : x.2 ≠ OpenCone.apex := fun h0 => hv.2
        ⟨trivial, x, ⟨trivial, by simpa [h0] using hR⟩, (congrArg Prod.snd hxv).symm⟩
      obtain ⟨h1, h2, h3⟩ := htr v.1 (interior_subset hxe) x (Metric.ball_subset_closedBall hx)
        hx'.le (Real.smoothTransition τ)
      rw [hxv]
      refine ⟨mem_trans_source.2 ⟨h1, hΦm.mem_target _⟩, ?_⟩
      rw [clamp_fn, fn_trans h1]
      set y := H₂.fn ((Real.smoothTransition τ, v.1), φ.map x)
      set p := Φ.symm.fn ((Real.smoothTransition τ, v.1), y)
      have hp : Φ.fn ((Real.smoothTransition τ, v.1), p) = y :=
        hΦm.fn_symm_fn ((Real.smoothTransition τ, v.1), y)
      refine ⟨?_, trivial, ?_⟩
      · by_contra hpW
        have heq : Φ.fn ((Real.smoothTransition τ, v.1), p) = p := hΦW _ (v.1, p) hpW
        exact hpW (show (v.1, p) ∈ W by rw [← heq, hp]; exact h2)
      · by_contra hpp
        exact hΦp ((Real.smoothTransition τ, v.1), p) hpp (hp.symm ▸ h3 hx0))
  have hsol := Solves.union hflow (hΨ.of_clamp.mono subset_rfl inter_subset_left subset_rfl)
  refine ⟨T, hT, _, (hsol.of_clamp.of_clamp.of_clamp).mono (fun v hv => ?_) subset_rfl subset_rfl⟩
  by_cases hv' : v ∈ univ ×ˢ (φ.map '' (univ ×ˢ {c | OpenCone.radius c < R}))
  · obtain ⟨x, hxv, -, hx, -⟩ := hCx v hv
    obtain ⟨x', ⟨-, hxR⟩, hxx⟩ := hv'.2
    obtain rfl : x' = x := hemb.injective (hxx.trans (congrArg Prod.snd hxv))
    exact Or.inl ⟨hv, trivial, x', ⟨Metric.ball_subset_closedBall hx,
      (mem_ofPred.1 hxR).le⟩, hxx⟩
  · exact Or.inr ⟨hv, hv'⟩

end Topology
