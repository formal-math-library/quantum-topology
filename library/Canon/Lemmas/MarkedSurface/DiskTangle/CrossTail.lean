/-
The tail of a tangle beyond a crossing end of an arc in a disc.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Outermost

/-!
# The tail at a crossing end

Let `σ` be an arc of a set `K₀` inside a disc `B` with open interior, ending at a point `u` of the
boundary circle at which `K₀` crosses the circle.  In the chart of the crossing the disc lies,
near `u`, on one side of the circle, the side of `σ`; the half-axis on the other side is a *tail*
of `K₀`: an arc from `u` which meets the disc only in `u`, and near `u` the set `K₀` is the union
of `σ` and the tail.

## Main results

* `MarkedSurface.IsDisk.exists_tail_of_crossesAt`: the tail at a crossing end.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- **The tail at a crossing end.**  Where an arc `σ` of `K₀` in a disc `B` with open interior
ends at a point `u` at which `K₀` crosses the boundary circle, `K₀` continues beyond `u` in an
arc `t` (inside any given neighbourhood `V` of `u`) that meets the disc only in `u`, and near
`u` the set `K₀` is the union of `σ` and `t`. -/
theorem IsDisk.exists_tail_of_crossesAt {B Γ K₀ σ V : Set S} {u v : S} (hB : IsDisk B Γ)
    (hBo : IsOpen (B \ Γ)) (hσ : Jordan.IsArc σ u v) (hσK : σ ⊆ K₀ ∩ B)
    (hσΓ : σ ∩ Γ = {u, v}) (hcross : CrossesAt K₀ Γ u) (hV : IsOpen V) (huV : u ∈ V) :
    ∃ (U t : Set S) (q : S), IsOpen U ∧ u ∈ U ∧ Jordan.IsArc t u q ∧ t ⊆ K₀ ∩ V ∧
      t ∩ B = {u} ∧ K₀ ∩ U ⊆ σ ∪ t := by
  obtain ⟨U₀, hU₀, huU₀, hU₀σ⟩ := hB.exists_isOpen_inter_subset_arc hBo hσ hσK hσΓ hcross
  obtain ⟨e, hue, hu0, hKe, hΓe⟩ := hcross
  rw [image_inter_source_eq_iff] at hKe hΓe
  obtain ⟨γ, hγc, hγi, rfl, rfl, rfl⟩ := hσ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have huΓ : γ 0 ∈ Γ := (hσΓ ▸ mem_insert _ _ : γ 0 ∈ γ '' Icc 0 1 ∩ Γ).2
  -- a ball in the chart whose points lie over `V`
  have h0T : (0 : ℂ) ∈ e.target ∩ e.symm ⁻¹' V :=
    ⟨hu0 ▸ e.map_source hue, by rw [mem_preimage, ← hu0, e.left_inv hue]; exact huV⟩
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hV) 0 h0T
  have hrt : ball (0 : ℂ) r ⊆ e.target := fun z hz => (hrT hz).1
  have hN : IsOpen (e.source ∩ e ⁻¹' ball 0 r) := e.isOpen_inter_preimage isOpen_ball
  have h0N : γ 0 ∈ e.source ∩ e ⁻¹' ball 0 r := ⟨hue, by simp [hu0, hr]⟩
  -- a point of the arc in the ball, off the boundary circle
  have hnhds : γ ⁻¹' (e.source ∩ e ⁻¹' ball 0 r) ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
    (hγc 0 h0).preimage_mem_nhdsWithin (hN.mem_nhds h0N)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
  obtain ⟨δ, hδ, hδρ, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧ δ < 1 :=
    ⟨min (ρ / 2) (1 / 2), lt_min (by linarith) (by norm_num),
      (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.le, hδ1.le⟩
  have hδsrc : γ δ ∈ e.source ∧ e (γ δ) ∈ ball (0 : ℂ) r := hρsub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith, hδI⟩
  have ha0 : (e (γ δ)).re ≠ 0 := by
    intro h
    have hΓδ : γ δ ∈ Γ := (hΓe _ hδsrc.1).2 h
    have h2 : γ δ ∈ ({γ 0, γ 1} : Set S) := hσΓ ▸ ⟨mem_image_of_mem γ hδI, hΓδ⟩
    rcases h2 with h2 | h2
    · exact hδ.ne' (hγi hδI h0 h2)
    · exact hδ1.ne (hγi hδI h1 h2)
  set a : ℝ := (e (γ δ)).re with ha
  -- the two open half-discs of the chart
  have hside : ∀ c : ℝ,
      IsPreconnected (e.symm '' {z | z ∈ ball (0 : ℂ) r ∧ 0 < c * z.re}) ∧
        Disjoint (e.symm '' {z | z ∈ ball (0 : ℂ) r ∧ 0 < c * z.re}) Γ := by
    intro c
    constructor
    · refine IsPreconnected.image ?_ _ (e.continuousOn_symm.mono fun z hz => hrt hz.1)
      have hlin : IsLinearMap ℝ (fun z : ℂ => c * z.re) :=
        ⟨fun x y => by simp [mul_add], fun t x => by simp; ring⟩
      exact ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_gt hlin 0)).isPreconnected
    · rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hzΓ
      have h2 : (e (e.symm z)).re = 0 := (hΓe _ (e.map_target (hrt hz.1))).1 hzΓ
      rw [e.right_inv (hrt hz.1)] at h2
      have h3 : 0 < c * z.re := hz.2
      rw [h2, mul_zero] at h3
      exact lt_irrefl _ h3
  -- a connected set off the boundary circle that meets the disc lies in its interior
  have hclopen : ∀ Q : Set S, IsPreconnected Q → Disjoint Q Γ → (Q ∩ B).Nonempty →
      Q ⊆ B \ Γ := by
    intro Q hQ hQΓ hQB
    refine hQ.subset_left_of_subset_union hBo hB.isClosed_disc.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' hx.1) (fun x hx => ?_) ?_
    · by_cases hxB : x ∈ B
      · exact Or.inl ⟨hxB, fun h => disjoint_left.1 hQΓ hx h⟩
      · exact Or.inr hxB
    · obtain ⟨x, hxQ, hxB⟩ := hQB
      exact ⟨x, hxQ, hxB, fun h => disjoint_left.1 hQΓ hxQ h⟩
  -- the side of the arc lies in the disc
  have hpos : e.symm '' {z | z ∈ ball (0 : ℂ) r ∧ 0 < a * z.re} ⊆ B \ Γ :=
    hclopen _ (hside a).1 (hside a).2 ⟨γ δ, ⟨e (γ δ), ⟨hδsrc.2, mul_self_pos.2 ha0⟩,
      e.left_inv hδsrc.1⟩, (hσK (mem_image_of_mem γ hδI)).2⟩
  -- the other side does not meet the disc
  have hneg : Disjoint (e.symm '' {z | z ∈ ball (0 : ℂ) r ∧ 0 < -a * z.re}) B := by
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne
    have hneg' := hclopen _ (hside (-a)).1 (hside (-a)).2 (nonempty_iff_ne_empty.2 hne)
    have hball : e.source ∩ e ⁻¹' ball 0 r ⊆ B := by
      rintro x ⟨hxs, hxr⟩
      rcases lt_trichotomy (a * (e x).re) 0 with h | h | h
      · exact (hneg' ⟨e x, ⟨hxr, by linarith [neg_mul a (e x).re]⟩, e.left_inv hxs⟩).1
      · have h2 : (e x).re = 0 := (mul_eq_zero.1 h).resolve_left ha0
        exact hB.circle_subset_disc ((hΓe x hxs).2 h2)
      · exact (hpos ⟨e x, ⟨hxr, h⟩, e.left_inv hxs⟩).1
    exact hB.notMem_interior_of_mem_circle huΓ e hue (interior_maximal hball hN h0N)
  -- the tail: the half-axis on the other side, up to the distance `r / 2`
  have ha' : 0 < |a| := abs_pos.2 ha0
  set κ : ℝ := a * (r / (2 * |a|)) with hκ
  have hκabs : |κ| = r / 2 := by
    rw [hκ, abs_mul, abs_of_pos (div_pos hr (by positivity))]
    field_simp
  have hκ0 : κ ≠ 0 := abs_pos.1 (by rw [hκabs]; linarith)
  have haκ : 0 < a * κ := by
    have h2 : a * κ = a * a * (r / (2 * |a|)) := by rw [hκ]; ring
    rw [h2]
    exact mul_pos (mul_self_pos.2 ha0) (div_pos hr (by positivity))
  have hball : ∀ s ∈ Icc (0 : ℝ) 1, ((-(κ * s) : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    intro s hs
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, hκabs,
      abs_of_nonneg hs.1]
    nlinarith [hs.2]
  have hτ0 : e.symm ((-(κ * 0) : ℝ) : ℂ) = γ 0 := by
    rw [mul_zero, neg_zero, Complex.ofReal_zero, ← hu0, e.left_inv hue]
  refine ⟨U₀ ∩ (e.source ∩ e ⁻¹' ball 0 (r / 2)),
    (fun s : ℝ => e.symm ((-(κ * s) : ℝ) : ℂ)) '' Icc 0 1, e.symm ((-(κ * 1) : ℝ) : ℂ),
    hU₀.inter (e.isOpen_inter_preimage isOpen_ball),
    ⟨huU₀, hue, by simp [hu0, hr]⟩, ⟨_, ?_, ?_, rfl, hτ0, rfl⟩, ?_, ?_, ?_⟩
  · exact e.continuousOn_symm.comp (by fun_prop) fun s hs => hrt (hball s hs)
  · intro s hs s' hs' hss'
    have h2 := e.symm.injOn (hrt (hball s hs)) (hrt (hball s' hs')) hss'
    have h3 : -(κ * s) = -(κ * s') := Complex.ofReal_injective h2
    exact mul_left_cancel₀ hκ0 (neg_injective h3)
  · rintro _ ⟨s, hs, rfl⟩
    have h2 : (e (e.symm ((-(κ * s) : ℝ) : ℂ))).im = 0 := by
      rw [e.right_inv (hrt (hball s hs)), Complex.ofReal_im]
    exact ⟨(hKe _ (e.map_target (hrt (hball s hs)))).2 h2, (hrT (hball s hs)).2⟩
  · ext x
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hxB⟩
      rcases hs.1.eq_or_lt with hs0 | hs0
      · rw [← hs0]
        exact hτ0
      · refine absurd hxB (disjoint_left.1 hneg ⟨_, ⟨hball s hs, ?_⟩, rfl⟩)
        rw [Complex.ofReal_re]
        nlinarith
    · rintro rfl
      exact ⟨⟨0, h0, hτ0⟩, hB.circle_subset_disc huΓ⟩
  · rintro x ⟨hxK, hxU₀, hxs, hxr⟩
    have hxim : (e x).im = 0 := (hKe x hxs).1 hxK
    have hxn : ‖e x‖ < r / 2 := by simpa using hxr
    have hxr' : e x ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]
      linarith
    have hξ : |(e x).re| < r / 2 := (Complex.abs_re_le_norm _).trans_lt hxn
    rcases lt_trichotomy (a * (e x).re) 0 with h | h | h
    · -- on the other side: a point of the tail
      refine Or.inr ⟨|(e x).re| / |κ|, ⟨by positivity, ?_⟩, ?_⟩
      · rw [hκabs, div_le_one (by linarith)]
        exact hξ.le
      · have h3 : -(κ * (|(e x).re| / |κ|)) = (e x).re := by
          rcases lt_or_gt_of_ne ha0 with han | hap
          · have hκn : κ < 0 := by nlinarith
            have hξp : 0 < (e x).re := by nlinarith
            rw [abs_of_neg hκn, abs_of_pos hξp]
            field_simp
          · have hκp : 0 < κ := by nlinarith
            have hξn : (e x).re < 0 := by nlinarith
            rw [abs_of_pos hκp, abs_of_neg hξn]
            field_simp
        have h4 : ((-(κ * (|(e x).re| / |κ|)) : ℝ) : ℂ) = e x :=
          Complex.ext (by rw [Complex.ofReal_re, h3]) (by rw [Complex.ofReal_im, hxim])
        show e.symm ((-(κ * (|(e x).re| / |κ|)) : ℝ) : ℂ) = x
        rw [h4, e.left_inv hxs]
    · -- on the boundary circle: the end point
      have h2 : (e x).re = 0 := (mul_eq_zero.1 h).resolve_left ha0
      have h3 : e x = e (γ 0) := by
        rw [hu0]
        exact Complex.ext h2 hxim
      rw [e.injOn hxs hue h3]
      exact Or.inl (mem_image_of_mem γ h0)
    · -- on the side of the arc: a point of the disc, hence of the arc
      have hxB : x ∈ B := (hpos ⟨e x, ⟨hxr', h⟩, e.left_inv hxs⟩).1
      exact Or.inl (hU₀σ ⟨⟨hxK, hxB⟩, hxU₀⟩)

end MarkedSurface
