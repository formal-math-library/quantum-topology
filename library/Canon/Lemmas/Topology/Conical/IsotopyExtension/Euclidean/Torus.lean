/-
The torus trick along a Euclidean factor.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Fill
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Fragment
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Torus.Branch
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Torus.Cutoff

/-!
# The torus trick

Given a torus chart and a compression of the coordinates into a ball, short isotopies over the
ball are solved shortly over a smaller one, once isotopies extend on the part.  The isotopy lifts
to the punctured coordinates, is filled at the punctures to a periodic isotopy short in the size
of the punctures, is cut to compact support by fragmentation, with a displacement bounded far
away, and is pushed into the ball by the compression, which makes that displacement small.

## Main results

* `Topology.EuclideanFactor.exists_torus_solution`.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace Topology.EuclideanFactor

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : ConicallySmoothStratifiedSpace}
  {P : EuclideanFactor V Y} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Lift

variable [FiniteDimensional ℝ V] {q : V → V} {D : Set V} {ρ : ℝ}
  (hq : IsLocalDiffeoCoordinate q D ρ) (hρ : 0 < ρ)

include hρ

/-- Where a family fixes the point below, the lift fixes the point. -/
theorem lift_eq_self {F : PartialFamily E Y} {z : E × Y.carrier} (hy : z.2 ∈ P.over D)
    (hs : (z.1, P.down q z.2) ∈ F.source) (hfix : F.fn (z.1, P.down q z.2) = P.down q z.2) :
    z ∈ (P.lift hq F).source ∧ (P.lift hq F).fn z = z.2 := by
  obtain ⟨h1, h2⟩ := lift_eq hq hy hs (by rw [hfix]; exact down_mem hy.1) (w := P.coord z.2) hy.2
    (by rw [dist_self]; linarith) (by rw [hfix, coord_down hy.1])
  refine ⟨h1, h2.trans ?_⟩
  rw [hfix, coord_down hy.1, down, P.shift_shift _ _ hy.1]
  simpa using P.shift_zero hy.1

end Lift

/-- **The torus trick**: short isotopies over a ball are solved shortly over a smaller one. -/
theorem exists_torus_solution [FiniteDimensional ℝ V] {O : Set Y.carrier}
    (hIE : IsotopyExtensionIn Y O) (hO : P.domain ⊆ O) {q : V → V} {Γ : AddSubgroup V} {a : V}
    {ρ R : ℝ} (hq : IsTorusChart q Γ a ρ R) {ψ : V → V} {r R₂ : ℝ}
    (hψ : IsBallCompression ψ a r R₂) (hr : r ≤ ρ) (hR : R < R₂) {r₂ : ℝ} (hr₂ : r₂ < r)
    {h h₂ : ℝ} (hh : h < h₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (H : PartialFamily (ℝ × E) Y) (U K : Set E), IsOpen U → IsCompact K → K ⊆ U →
        P.IsShortIsotopy H U (ball a R₂) ∅ h 1 δ →
          ∃ Ψ, H.Solves Ψ (K ×ˢ P.over (closedBall a r₂))
              (univ ×ˢ (P.over (ball a R₂) ∩ P.height ⁻¹' Iio h₂)) ∅ ∧
            ∀ e, ∀ y ∈ P.domain, dist (P.coord (Ψ.fn (e, y))) (P.coord y) < ε := by
  classical
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨p, hp, hΓ⟩ := hq.separated
  obtain ⟨p₁, hcov⟩ := hq.cocompact
  obtain ⟨ε₁, hε₁, hεψ⟩ := Metric.uniformContinuous_iff.1 hψ.uniformContinuous ε hε
  set r' := (r₂ + r) / 2 with r'_def
  set h₁ := h + (h₂ - h) / 3 with h₁_def
  set h₁' := h + 2 * (h₂ - h) / 3 with h₁'_def
  obtain ⟨a₀, ha₀, ha₀ε, ha₀p, ha₀ρ⟩ :
      ∃ a₀ > 0, 6 * a₀ ≤ ε₁ ∧ 8 * a₀ ≤ p ∧ 2 * a₀ ≤ ρ - r' :=
    ⟨min (ε₁ / 6) (min (p / 8) ((ρ - r') / 2)),
      lt_min (by linarith) (lt_min (by linarith) (by rw [r'_def]; linarith)),
      by linarith [min_le_left (ε₁ / 6) (min (p / 8) ((ρ - r') / 2))],
      by linarith [min_le_right (ε₁ / 6) (min (p / 8) ((ρ - r') / 2)),
        min_le_left (p / 8) ((ρ - r') / 2)],
      by linarith [min_le_right (ε₁ / 6) (min (p / 8) ((ρ - r') / 2)),
        min_le_right (p / 8) ((ρ - r') / 2)]⟩
  obtain ⟨ρ₁, hρ₁, hq₁⟩ :=
    hq.exists_isLocalDiffeoCoordinate hΓ (half_pos ha₀) (by linarith)
  obtain ⟨η₀, hη₀, hη₀ρ, hη₀a⟩ : ∃ η₀ > 0, η₀ ≤ ρ₁ / 2 ∧ η₀ ≤ a₀ / 2 :=
    ⟨min (ρ₁ / 2) (a₀ / 2), lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ₁, hδ₁, hnear⟩ :=
    hq.exists_near_preimage (half_pos ha₀).le (by linarith : a₀ / 2 < a₀) hη₀
  obtain ⟨δ, hδ, hδ₁', hδR, hδr, hδη⟩ :
      ∃ δ > 0, δ < δ₁ ∧ R + δ < R₂ ∧ r' + δ ≤ r ∧ δ ≤ η₀ :=
    ⟨min (min (δ₁ / 2) ((R₂ - R) / 2)) (min (r - r') η₀),
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by rw [r'_def]; linarith) hη₀),
      by linarith [min_le_left (min (δ₁ / 2) ((R₂ - R) / 2)) (min (r - r') η₀),
        min_le_left (δ₁ / 2) ((R₂ - R) / 2)],
      by linarith [min_le_left (min (δ₁ / 2) ((R₂ - R) / 2)) (min (r - r') η₀),
        min_le_right (δ₁ / 2) ((R₂ - R) / 2)],
      by linarith [min_le_right (min (δ₁ / 2) ((R₂ - R) / 2)) (min (r - r') η₀),
        min_le_left (r - r') η₀],
      by linarith [min_le_right (min (δ₁ / 2) ((R₂ - R) / 2)) (min (r - r') η₀),
        min_le_right (r - r') η₀]⟩
  refine ⟨δ, hδ, fun E _ _ _ H U K hU hK hKU hs => ?_⟩
  obtain ⟨H', K₂, hH', hK₂, hH'K, hH'triv, hH'eq⟩ :=
    hs.exists_isGlobalShort hδ isOpen_ball hU hK hKU
  have hBsrc : ∀ z : (ℝ × E) × Y.carrier, z.2 ∈ P.over (ball a R₂) → z ∈ H'.source :=
    fun z hz => hH'.source_eq ▸ ⟨trivial, hz⟩
  -- the points below the punctured coordinates lie well inside the ball
  have hdown : ∀ y ∈ P.over (punctured Γ a₀),
      P.down q y ∈ P.over (ball a R₂) ∧ closedBall (P.coord (P.down q y)) δ ⊆ ball a R₂ := by
    intro y hy
    have hd : dist (q (P.coord y)) a ≤ R := hq.dist_le _ (punctured_mono ha₀.le hy.2)
    refine ⟨⟨down_mem hy.1, mem_ball.2 (by rw [coord_down hy.1]; linarith)⟩, ?_⟩
    · rw [coord_down hy.1]
      intro u hu
      exact mem_ball.2 ((dist_triangle u (q (P.coord y)) a).trans_lt
        (by linarith [mem_closedBall.1 hu]))
  let J := P.lift hq₁ H'
  have hinD : ∀ y ∈ P.over (punctured Γ a₀), y ∈ P.over (punctured Γ (a₀ / 2)) :=
    fun y hy => over_mono (punctured_mono (by linarith)) hy
  -- the lift over the punctured coordinates
  have hJ : ∀ σ e, ∀ y ∈ P.over (punctured Γ a₀),
      ((σ, e), y) ∈ J.source ∧ J.fn ((σ, e), y) ∈ P.domain ∧
        dist (P.coord (J.fn ((σ, e), y))) (P.coord y) < η₀ := by
    intro σ e y hy
    obtain ⟨hyB, -⟩ := hdown y hy
    have hm := hH'.mem_domain ((σ, e), P.down q y) hyB
    have hd := hH'.dist_lt ((σ, e), P.down q y) hyB
    simp only [coord_down hy.1] at hd
    obtain ⟨w, hw, hwd, hwq⟩ := hnear _ hy.2 _ (hd.trans hδ₁')
    obtain ⟨h1, h2⟩ := lift_eq hq₁ (z := ((σ, e), y)) (F := H') (hinD y hy)
      (hBsrc _ hyB) hm hw (hwd.trans_le hη₀ρ) hwq
    refine ⟨h1, ?_⟩
    rw [h2, P.coord_shift _ hm, add_sub_cancel]
    exact ⟨P.shift_mem _ hm, hwd⟩
  have hJ' : ∀ σ e, ∀ y ∈ P.over (punctured Γ a₀),
      ((σ, e), y) ∈ J.target ∧ J.symm.fn ((σ, e), y) ∈ P.domain ∧
        dist (P.coord (J.symm.fn ((σ, e), y))) (P.coord y) < η₀ := by
    intro σ e y hy
    obtain ⟨hyB, hball⟩ := hdown y hy
    obtain ⟨ht, hm, hd⟩ := hH'.mem_target hδ.le σ e hyB.1 hball
    simp only [coord_down hy.1] at hd
    obtain ⟨w, hw, hwd, hwq⟩ := hnear _ hy.2 _ (hd.trans_lt hδ₁')
    obtain ⟨h1, h2⟩ := lift_eq hq₁ (z := ((σ, e), y)) (F := H'.symm) (hinD y hy) ht hm.1 hw
      (hwd.trans_le hη₀ρ) hwq
    refine ⟨h1, ?_⟩
    rw [show J.symm.fn ((σ, e), y) = (P.lift hq₁ H'.symm).fn ((σ, e), y) from rfl, h2,
      P.coord_shift _ hm.1, add_sub_cancel]
    exact ⟨P.shift_mem _ hm.1, hwd⟩
  have hJper : P.IsPeriodicShort J Γ a₀ η₀ h := by
    refine ⟨fun e y hy => ?_, fun σ e y hy => (hJ σ e y hy).1, fun σ e y hy => (hJ' σ e y hy).1,
      fun σ e y hy => (hJ σ e y hy).2.1, fun σ e y hy => (hJ' σ e y hy).2.1,
      fun σ e y hy => (hJ σ e y hy).2.2, fun σ e y hy => (hJ' σ e y hy).2.2,
      fun σ e y hy hyh => ?_, fun σ e γ hγ y hy => ?_⟩
    · obtain ⟨hyD, hs', -, -⟩ := hy
      exact (lift_eq_self hq₁ hρ₁ (z := ((0, e), y)) hyD hs'
        (hH'.startsAtId e _ hs')).2
    · obtain ⟨hyB, -⟩ := hdown y hy
      exact (lift_eq_self hq₁ hρ₁ (z := ((σ, e), y)) (hinD y hy) (hBsrc _ hyB)
        (hH'.eq_of_le_height ((σ, e), P.down q y) hyB (by rwa [height_down hy.1]))).2
    · exact lift_fn_shift hq₁ (fun v hv => add_mem_punctured hγ hv)
        (fun v _ => hq.periodic γ hγ v) (hJ σ e y hy).1
  have hJtriv : ∀ e, H'.TrivialAt e → J.TrivialAt e := fun e he σ y hy => by
    obtain ⟨hyD, hs', -, -⟩ := hy
    exact (lift_eq_self hq₁ hρ₁ (z := ((σ, e), y)) hyD hs' (he σ _ hs')).2
  -- the filled periodic isotopy and its truncations
  obtain ⟨G, hGs, hGt, hG0, hGd, hGh, hGtriv, hGγ, hGJ⟩ := hJper.exists_fill hIE hO hΓ hη₀a ha₀
    (by linarith) (show h < h₁ by rw [h₁_def]; linarith) hK₂ fun e he => hJtriv e (hH'K e he)
  obtain ⟨L, hL, htrunc⟩ :=
    (⟨hGs, hGt, hG0, hGh, hGγ⟩ : P.IsPeriodicIsotopy G Γ h₁).isTruncatable_end hIE hO hp hΓ hcov
      (show h₁ < h₁' by rw [h₁_def, h₁'_def]; linarith) hK₂
      fun e he => hGtriv e (hJtriv e (hH'K e he))
  obtain ⟨M₀, hM₀⟩ := hψ.contracts L ε hε
  obtain ⟨F, hF, hFout, hFd, hFeq, hFtriv⟩ := htrunc (max M₀ (‖a‖ + r))
  -- the compression as a family
  let χ := Function.invFun ψ
  have hχψ : ∀ v, χ (ψ v) = v := Function.leftInverse_invFun hψ.injective
  have hψχ : ∀ v ∈ range ψ, ψ (χ v) = v := fun v hv => Function.invFun_eq hv
  have hcf : ∀ z : E × Y.carrier, z.2 ∈ P.domain →
      P.coord (P.shift (ψ (P.coord z.2) - P.coord z.2) z.2) = ψ (P.coord z.2) := fun z hz => by
    rw [P.coord_shift _ hz, add_sub_cancel]
  have hcg : ∀ z : E × Y.carrier, z.2 ∈ P.domain →
      P.coord (P.shift (χ (P.coord z.2) - P.coord z.2) z.2) = χ (P.coord z.2) := fun z hz => by
    rw [P.coord_shift _ hz, add_sub_cancel]
  let Sψ : PartialFamily E Y := PartialFamily.ofMaps
    (fun z => P.shift (ψ (P.coord z.2) - P.coord z.2) z.2)
    (fun z => P.shift (χ (P.coord z.2) - P.coord z.2) z.2)
    (univ ×ˢ P.domain) (univ ×ˢ P.over (range ψ))
    (isOpen_univ.prod P.isOpen_domain) (isOpen_univ.prod (isOpen_over hψ.isOpen_range))
    (fun z hz => ⟨⟨trivial, P.shift_mem _ hz.2, by rw [mem_preimage, hcf z hz.2]; exact mem_range_self _⟩, by
      simp only [hcf z hz.2, hχψ]
      rw [P.shift_shift _ _ hz.2]
      simpa using P.shift_zero hz.2⟩)
    (fun z hz => ⟨⟨trivial, P.shift_mem _ hz.2.1⟩, by
      simp only [hcg z hz.2.1, hψχ _ hz.2.2]
      rw [P.shift_shift _ _ hz.2.1]
      simpa using P.shift_zero hz.2.1⟩)
    (P.continuousOn_shift.comp (((hψ.contDiff.continuous.comp_continuousOn
      (P.continuousOn_coord.comp continuousOn_snd fun z hz => hz.2)).sub
        (P.continuousOn_coord.comp continuousOn_snd fun z hz => hz.2)).prodMk continuousOn_snd)
      fun z hz => ⟨trivial, hz.2⟩)
    (P.continuousOn_shift.comp (((hψ.contDiffOn_invFun.continuousOn.comp
      (P.continuousOn_coord.comp continuousOn_snd fun z hz => hz.2.1) fun z hz => hz.2.2).sub
        (P.continuousOn_coord.comp continuousOn_snd fun z hz => hz.2.1)).prodMk continuousOn_snd)
      fun z hz => ⟨trivial, hz.2.1⟩)
    ((P.smooth_shift E univ (fun p => ψ p.2 - p.2) isOpen_univ
      ((hψ.contDiff.comp contDiff_snd).sub contDiff_snd).contDiffOn).mono
        fun z hz => ⟨hz.2, trivial⟩)
    ((P.smooth_shift E (univ ×ˢ range ψ) (fun p => χ p.2 - p.2)
      (isOpen_univ.prod hψ.isOpen_range)
      ((hψ.contDiffOn_invFun.comp contDiff_snd.contDiffOn fun p hp => hp.2).sub
        contDiff_snd.contDiffOn)).mono fun z hz => ⟨hz.2.1, trivial, hz.2.2⟩)
  let G' := Sψ.symm.trans (F.trans Sψ)
  have hFdom : ∀ z : E × Y.carrier, z.2 ∈ P.domain → F.symm.fn z ∈ P.domain := fun z hz => by
    by_contra hcon
    have h1 := hFout (z.1, F.symm.fn z) fun hb => hcon hb.1
    rw [hF.fn_symm_fn] at h1
    exact hcon (by rwa [← show z.2 = F.symm.fn z from h1])
  have hG's : G'.source = univ ×ˢ P.over (range ψ) := by
    ext z
    rw [PartialFamily.mem_trans_source, PartialFamily.mem_trans_source]
    exact ⟨fun hz => hz.1, fun hz => ⟨hz, hF.mem_source _, trivial,
      (hFd _ (P.shift_mem _ hz.2.1)).1⟩⟩
  have hG't : G'.target = univ ×ˢ P.over (range ψ) := by
    ext z
    change z ∈ ((Sψ.symm.trans F.symm).trans Sψ).source ↔ _
    rw [PartialFamily.mem_trans_source, PartialFamily.mem_trans_source]
    refine ⟨fun hz => hz.1.1, fun hz => ⟨⟨hz, hF.mem_target _⟩, trivial, ?_⟩⟩
    rw [PartialFamily.fn_trans (show z ∈ Sψ.symm.source from hz)]
    exact hFdom _ (P.shift_mem _ hz.2.1)
  have hG'fn : ∀ z : E × Y.carrier, z.2 ∈ P.over (range ψ) →
      G'.fn z = Sψ.fn (z.1, F.fn (z.1, Sψ.symm.fn z)) := fun z hz => by
    rw [PartialFamily.fn_trans (show z ∈ Sψ.symm.source from ⟨trivial, hz⟩),
      PartialFamily.fn_trans (hF.mem_source _)]
  obtain ⟨Ψ, hΨ, hΨin, hΨout⟩ := G'.exists_extendRefl (isOpen_over hψ.isOpen_range) hG's hG't
    (C := P.block (ψ '' closedBall 0 (max M₀ (‖a‖ + r) + L)) h₁')
    (isClosed_block ((isCompact_closedBall (0 : V) _).image hψ.contDiff.continuous) _)
    (fun y hy => ⟨hy.1, image_subset_range _ _ hy.2.1⟩) fun z hz hzC => by
      have hz' : z.2 ∈ P.over (range ψ) := (hG's ▸ hz).2
      rw [hG'fn z hz', hFout (z.1, Sψ.symm.fn z) fun hb => hzC ⟨hz'.1, ?_, ?_⟩]
      · exact Sψ.fn_symm_fn (z := z) ⟨trivial, hz'⟩
      · have h1 : χ (P.coord z.2) ∈ closedBall (0 : V) (max M₀ (‖a‖ + r) + L) := by
          have := hb.2.1
          rwa [show P.coord (Sψ.symm.fn z) = χ (P.coord z.2) from hcg z hz'.1] at this
        exact ⟨_, h1, hψχ _ hz'.2⟩
      · exact (P.height_shift _ hz'.1).symm.le.trans hb.2.2
  refine ⟨Ψ, ⟨hΨ, ?_, fun z hz => hΨout z fun hb => hz ⟨trivial, ⟨hb.1, ?_⟩, ?_⟩,
    fun _ hz => hz.elim, fun e he y => ?_⟩, fun e y hy => ?_⟩
  · -- exactness near the smaller ball
    rintro ⟨e, y⟩ ⟨he, hy⟩
    have hN : P.over (ball a r') ∈ 𝓝 y := (isOpen_over isOpen_ball).mem_nhds
      ⟨hy.1, mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy.2) (by rw [r'_def]; linarith))⟩
    filter_upwards [(continuous_snd.tendsto (e, y)).eventually hN,
      (continuous_fst.tendsto (e, y)).eventually (hH'eq e he)] with ⟨e', x⟩ hx he'
    simp only at hx he'
    have hv := mem_ball.1 hx.2
    have hvr : P.coord x ∈ ball a r := mem_ball.2 (lt_of_lt_of_le hv (by linarith))
    have hvρ : P.coord x ∈ ball a ρ := ball_subset_ball hr hvr
    have hxr : P.coord x ∈ range ψ := ⟨P.coord x, hψ.eqOn hvr⟩
    have hfar : ∀ γ ∈ Γ, 2 * a₀ ≤ dist (P.coord x) γ := fun γ hγ => by
      have h1 : ρ ≤ dist γ a := le_of_not_gt fun hlt => by
        have h2 := hq.ball_subset (mem_ball.2 hlt) γ hγ
        simp at h2
      linarith [dist_triangle γ (P.coord x) a, dist_comm γ (P.coord x)]
    have hx₀ : x ∈ P.over (punctured Γ a₀) := ⟨hx.1, fun γ hγ => by linarith [hfar γ hγ]⟩
    have hsame : P.down q x = x := by
      rw [down, hq.eq_self _ hvρ, sub_self, P.shift_zero hx.1]
    have hxB : x ∈ P.over (ball a R₂) := hsame ▸ (hdown x hx₀).1
    obtain ⟨hs1, hH1⟩ := he' x hxB
    refine ⟨hs1, ?_⟩
    have hm := hH'.mem_domain ((1, e'), x) hxB
    have hd := hH'.dist_lt ((1, e'), x) hxB
    set u := H'.fn ((1, e'), x) with hu_def
    have hur : P.coord u ∈ ball a r :=
      mem_ball.2 ((dist_triangle _ (P.coord x) a).trans_lt (by linarith))
    have huD : P.coord u ∈ punctured Γ (a₀ / 2) := fun γ hγ => by
      have h1 := hfar γ hγ
      have h2 : dist (P.coord u) (P.coord x) < δ := hd
      linarith [dist_triangle_left (P.coord x) γ (P.coord u)]
    have hJeq : J.fn ((1, e'), x) = u := by
      have h1 := (lift_eq hq₁ (F := H') (z := ((1, e'), x)) (hinD x hx₀)
        (by simp only [hsame]; exact hBsrc _ hxB) (by simp only [hsame]; exact hm) huD
        (hd.trans_le (by linarith)) (by simp only [hsame]; exact hq.eq_self _ (ball_subset_ball hr hur))).2
      simp only [hsame] at h1
      rw [h1, ← hu_def, sub_self, P.shift_zero hm]
    have hFx : F.fn (e', x) = u := by
      rw [hFeq (e', x) hx.1]
      · show G.fn ((1, e'), x) = u
        rw [hGJ 1 e' x hx.1 hfar, Real.smoothTransition.one]
        exact hJeq
      · show ‖P.coord x‖ ≤ _
        have h1 := norm_sub_norm_le (P.coord x) a
        rw [← dist_eq_norm] at h1
        linarith [le_max_right M₀ (‖a‖ + r)]
    rw [hΨin (e', x) ⟨hx.1, hxr⟩, hG'fn (e', x) ⟨hx.1, hxr⟩]
    have hsymm : Sψ.symm.fn (e', x) = x := by
      show P.shift (χ (P.coord x) - P.coord x) x = x
      rw [show χ (P.coord x) = P.coord x from
        (congrArg χ (hψ.eqOn hvr).symm).trans (hχψ _), sub_self, P.shift_zero hx.1]
    rw [hsymm, hFx, ← hH1]
    show P.shift (ψ (P.coord u) - P.coord u) u = u
    rw [show ψ (P.coord u) = P.coord u from hψ.eqOn hur, sub_self, P.shift_zero hm]
  · obtain ⟨v, -, hv⟩ := hb.2.1
    exact hψ.range_subset (hv ▸ mem_range_self v)
  · exact lt_of_le_of_lt hb.2.2 (by rw [h₁'_def]; linarith)
  · -- fibres which the isotopy does not move
    by_cases hy : y ∈ P.over (range ψ)
    · rw [hΨin (e, y) hy, hG'fn (e, y) hy,
        hFtriv e (hGtriv e (hJtriv e (hH'triv e he)))]
      exact Sψ.fn_symm_fn (z := (e, y)) ⟨trivial, hy⟩
    · exact hΨout (e, y) fun hb => hy ⟨hb.1, image_subset_range _ _ hb.2.1⟩
  · -- the displacement
    by_cases hyr : y ∈ P.over (range ψ)
    · rw [hΨin (e, y) hyr, hG'fn (e, y) hyr]
      have hy₀ : Sψ.symm.fn (e, y) ∈ P.domain := P.shift_mem _ hy
      obtain ⟨hd1, hd2⟩ := hFd (e, Sψ.symm.fn (e, y)) hy₀
      have hc : P.coord y = ψ (P.coord (Sψ.symm.fn (e, y))) := by
        rw [show P.coord (Sψ.symm.fn (e, y)) = χ (P.coord y) from hcg (e, y) hy, hψχ _ hyr.2]
      rw [show P.coord (Sψ.fn (e, F.fn (e, Sψ.symm.fn (e, y)))) =
        ψ (P.coord (F.fn (e, Sψ.symm.fn (e, y)))) from hcf (e, _) hd1, hc, dist_comm]
      rcases le_or_gt ‖P.coord (Sψ.symm.fn (e, y))‖ (max M₀ (‖a‖ + r)) with hle | hgt
      · refine hεψ ?_
        rw [dist_comm, hFeq (e, Sψ.symm.fn (e, y)) hy₀ hle]
        exact ((hGd ((1, e), Sψ.symm.fn (e, y)) hy₀).2).trans_le ha₀ε
      · exact hM₀ _ _ ((le_max_left _ _).trans hgt.le) (by rw [dist_comm]; exact hd2)
    · rw [hΨout (e, y) fun hb => hyr ⟨hb.1, image_subset_range _ _ hb.2.1⟩, dist_self]
      exact hε

end Topology.EuclideanFactor
