import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.SaddleBoxes
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.KindCrossing
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Stability

/-!
# Turning about one of the two saddles of a kind crossing

A path that turns a corner of a small square about a kind crossing from one half axis to the next
meets only one of the two graphs. So an arc trivial on one level follows it, unless the component
of one of its ends meets a given neighbourhood of the tangency with that graph. As there are no
such arcs at the other end of the path, that component does; in particular neither tangency is a
centre.

## Main definitions

* `Canon.GordonLuecke.turnPath`

## Main results

* `Canon.GordonLuecke.LevelWindow.IsKindCrossing.not_disjoint_component_knot`
* `Canon.GordonLuecke.LevelWindow.IsKindCrossing.not_disjoint_component_dual`
* `Canon.GordonLuecke.LevelWindow.IsKindCrossing.hasSaddleCharts`
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

/-- The path that turns a corner of the square of half width `t` about `p`, between a horizontal
and a vertical half axis with the signs `σ` and `τ`. -/
def turnPath (p : ℝ × ℝ) (t σ τ : ℝ) : Set (ℝ × ℝ) :=
  segment ℝ (p.1 + σ * t, p.2) (p.1 + σ * t, p.2 + τ * t) ∪
    segment ℝ (p.1 + σ * t, p.2 + τ * t) (p.1, p.2 + τ * t)

variable {p : ℝ × ℝ} {t σ τ : ℝ}

theorem left_mem_turnPath : (p.1 + σ * t, p.2) ∈ turnPath p t σ τ :=
  Or.inl (left_mem_segment ℝ _ _)

theorem right_mem_turnPath : (p.1, p.2 + τ * t) ∈ turnPath p t σ τ :=
  Or.inr (right_mem_segment ℝ _ _)

/-- A corner path is on the boundary of the square, in the closed quadrant of its signs. -/
theorem mem_turnPath_imp {r : ℝ × ℝ} (hr : r ∈ turnPath p t σ τ) (ht : 0 ≤ t)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    r ∈ closedBall p t ∧ 0 ≤ σ * (r.1 - p.1) ∧ 0 ≤ τ * (r.2 - p.2) ∧
      (σ * (r.1 - p.1) = t ∨ τ * (r.2 - p.2) = t) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have habs : ∀ {s u : ℝ}, (s = 1 ∨ s = -1) → 0 ≤ u → |s * u| = u := by
    rintro s u (rfl | rfl) hu <;> simp [abs_of_nonneg hu]
  rcases hr with hr | hr <;> rw [segment_eq_image'] at hr <;> obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hr
  · have hθ : 0 ≤ θ * t ∧ θ * t ≤ t := ⟨mul_nonneg h0 ht, mul_le_of_le_one_left ht h1⟩
    simp only [mem_closedBall, Prod.dist_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, sub_self, smul_eq_mul, mul_zero, add_zero,
      add_sub_cancel_left, Real.dist_eq, max_le_iff]
    rw [← mul_assoc, mul_comm θ τ, mul_assoc, habs hσ ht, habs hτ hθ.1, ← mul_assoc, hσ2,
      ← mul_assoc, hτ2, one_mul, one_mul]
    exact ⟨⟨le_rfl, hθ.2⟩, ht, hθ.1, Or.inl rfl⟩
  · have hθ : 0 ≤ (1 - θ) * t ∧ (1 - θ) * t ≤ t :=
      ⟨mul_nonneg (by linarith) ht, mul_le_of_le_one_left ht (by linarith)⟩
    simp only [mem_closedBall, Prod.dist_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, sub_self, smul_eq_mul, mul_zero, add_zero,
      add_sub_cancel_left, Real.dist_eq, max_le_iff]
    rw [show p.1 + σ * t + θ * (p.1 - (p.1 + σ * t)) - p.1 = σ * ((1 - θ) * t) by ring,
      habs hσ hθ.1, habs hτ ht, ← mul_assoc σ σ, hσ2, ← mul_assoc τ τ, hτ2, one_mul, one_mul]
    exact ⟨⟨hθ.2, le_rfl⟩, hθ.1, ht, Or.inr rfl⟩

/-- The sign of the vertical half axis next to the horizontal one of sign `σ`, the two joined by
a corner path that misses the graph of the other saddle than `s`. -/
def avoidingSign (s : Bool) (σ : ℝ) : ℝ := bif s then -σ else σ

theorem avoidingSign_avoidingSign (s : Bool) (σ : ℝ) : avoidingSign s (avoidingSign s σ) = σ := by
  cases s <;> simp [avoidingSign]

theorem avoidingSign_eq (s : Bool) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    avoidingSign s σ = 1 ∨ avoidingSign s σ = -1 := by
  rcases hσ with rfl | rfl <;> cases s <;> simp [avoidingSign]

/-- A corner path is strictly on one side of the graph that it avoids. -/
theorem SurgeryPair.IsCrossing.pos_of_mem_turnPath {S : SurgeryPair} {p : ℝ × ℝ}
    {x y : SphereThree} {ψ χ : ℝ → ℝ} {δ : ℝ} (h : S.IsCrossing p x y ψ χ δ) {t σ : ℝ}
    (ht : t ∈ Ioc 0 δ) (hσ : σ = 1 ∨ σ = -1) (s : Bool) {r : ℝ × ℝ}
    (hr : r ∈ turnPath p t σ (avoidingSign s σ)) :
    0 < avoidingSign s σ * (r.2 - (bif s then ψ else χ) r.1) := by
  obtain ⟨hball, hu, hv, he⟩ := mem_turnPath_imp hr ht.1.le hσ (avoidingSign_eq s hσ)
  set g := bif s then ψ else χ
  set τ := avoidingSign s σ
  have hu' : r.1 ∈ closedBall p.1 δ := by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hball
    exact hball.1.trans ht.2
  have h0 : p.1 ∈ closedBall p.1 δ := mem_closedBall_self h.pos.le
  have hg : τ * (g r.1 - p.2) ≤ 0 ∧ (0 < σ * (r.1 - p.1) → τ * (g r.1 - p.2) < 0) := by
    cases s
    · have hτ : τ = σ := rfl
      have hg' : g = χ := rfl
      rw [hτ, hg', ← h.falling_self]
      rcases hσ with rfl | rfl <;> constructor
      · linarith [h.falling.antitoneOn h0 hu' (by linarith)]
      · exact fun hlt => by linarith [h.falling h0 hu' (by linarith)]
      · linarith [h.falling.antitoneOn hu' h0 (by linarith)]
      · exact fun hlt => by linarith [h.falling hu' h0 (by linarith)]
    · have hτ : τ = -σ := rfl
      have hg' : g = ψ := rfl
      rw [hτ, hg', ← h.rising_self]
      rcases hσ with rfl | rfl <;> constructor
      · linarith [h.rising.monotoneOn h0 hu' (by linarith)]
      · exact fun hlt => by linarith [h.rising h0 hu' (by linarith)]
      · linarith [h.rising.monotoneOn hu' h0 (by linarith)]
      · exact fun hlt => by linarith [h.rising hu' h0 (by linarith)]
  rcases he with he | he
  · linarith [hg.2 (he ▸ ht.1)]
  · linarith [hg.1, ht.1]

namespace LevelWindow

variable {S : SurgeryPair} {W : LevelWindow S} {q₀ q₁ q₂ : ℝ × ℝ} {e e' : SphereThree}

theorem IsKnotArcEnds.hasKnotArc (h : W.IsKnotArcEnds q₀ e e') : W.HasKnotArc q₀ :=
  let ⟨_, _, ha, hb, D, hD, _⟩ := h; ⟨ha, hb, D, hD⟩

theorem IsDualArcEnds.hasDualArc (h : W.IsDualArcEnds q₀ e e') : W.HasDualArc q₀ :=
  let ⟨ha, hb, D, hD, _⟩ := h; ⟨ha, hb, D, hD⟩

/-- An arc trivial on the dual level follows a path of two segments over which the component of
its end is free of tangencies. -/
theorem IsKnotArcEnds.hasKnotArc_of_segments (h : W.IsKnotArcEnds q₀ e e')
    (hsub : segment ℝ q₀ q₁ ∪ segment ℝ q₁ q₂ ⊆ W.pairs)
    (hfree : Disjoint (connectedComponentIn
      (S.outside ∩ S.heights ⁻¹' (segment ℝ q₀ q₁ ∪ segment ℝ q₁ q₂)) e) S.tangencies) :
    W.HasKnotArc q₂ := by
  have h₁ := connectedComponentIn_mono e (inter_subset_inter_right S.outside
    (preimage_mono (f := S.heights) (subset_union_left (s := segment ℝ q₀ q₁)
      (t := segment ℝ q₁ q₂))))
  obtain ⟨y, y', hy, hye⟩ := h.exists_along_segment (subset_union_left.trans hsub)
    (hfree.mono_left h₁)
  have h₂ := connectedComponentIn_mono y (inter_subset_inter_right S.outside
    (preimage_mono (f := S.heights) (subset_union_right (s := segment ℝ q₀ q₁)
      (t := segment ℝ q₁ q₂))))
  rw [← connectedComponentIn_eq (h₁ hye)] at h₂
  obtain ⟨z, z', hz, -⟩ := hy.exists_along_segment (subset_union_right.trans hsub)
    (hfree.mono_left h₂)
  exact hz.hasKnotArc

/-- An arc trivial on the level of the knot follows a path of two segments over which the
component of its end is free of tangencies. -/
theorem IsDualArcEnds.hasDualArc_of_segments (h : W.IsDualArcEnds q₀ e e')
    (hsub : segment ℝ q₀ q₁ ∪ segment ℝ q₁ q₂ ⊆ W.pairs)
    (hfree : Disjoint (connectedComponentIn
      (S.outside ∩ S.heights ⁻¹' (segment ℝ q₀ q₁ ∪ segment ℝ q₁ q₂)) e) S.tangencies) :
    W.HasDualArc q₂ := by
  have h₁ := connectedComponentIn_mono e (inter_subset_inter_right S.outside
    (preimage_mono (f := S.heights) (subset_union_left (s := segment ℝ q₀ q₁)
      (t := segment ℝ q₁ q₂))))
  obtain ⟨y, y', hy, hye⟩ := h.exists_along_segment (subset_union_left.trans hsub)
    (hfree.mono_left h₁)
  have h₂ := connectedComponentIn_mono y (inter_subset_inter_right S.outside
    (preimage_mono (f := S.heights) (subset_union_right (s := segment ℝ q₀ q₁)
      (t := segment ℝ q₁ q₂))))
  rw [← connectedComponentIn_eq (h₁ hye)] at h₂
  obtain ⟨z, z', hz, -⟩ := hy.exists_along_segment (subset_union_right.trans hsub)
    (hfree.mono_left h₂)
  exact hz.hasDualArc

namespace IsKindCrossing

variable {p : ℝ × ℝ} {x y : SphereThree} {ψ χ : ℝ → ℝ} {δ t σ : ℝ}

/-- The horizontal half axes have arcs trivial on the dual level only. -/
theorem horizontal (h : W.IsKindCrossing p x y ψ χ δ) (ht : t ∈ Ioc 0 δ) (hσ : σ = 1 ∨ σ = -1) :
    W.HasKnotArc (p.1 + σ * t, p.2) ∧ ¬W.HasDualArc (p.1 + σ * t, p.2) := by
  obtain ⟨-, -, hr, hl⟩ := mem_crossingRegion_axes h.crossing.rising h.crossing.falling
    h.crossing.rising_self h.crossing.falling_self ht
  rcases hσ with rfl | rfl
  · rw [one_mul]
    exact ⟨(h.right _ hr).1, (h.right _ hr).2.1⟩
  · rw [neg_one_mul, ← sub_eq_add_neg]
    exact ⟨(h.left _ hl).1, (h.left _ hl).2.1⟩

/-- The vertical half axes have arcs trivial on the level of the knot only. -/
theorem vertical (h : W.IsKindCrossing p x y ψ χ δ) (ht : t ∈ Ioc 0 δ) (hσ : σ = 1 ∨ σ = -1) :
    W.HasDualArc (p.1, p.2 + σ * t) ∧ ¬W.HasKnotArc (p.1, p.2 + σ * t) := by
  obtain ⟨hu, hl, -, -⟩ := mem_crossingRegion_axes h.crossing.rising h.crossing.falling
    h.crossing.rising_self h.crossing.falling_self ht
  rcases hσ with rfl | rfl
  · rw [one_mul]
    exact ⟨(h.upper _ hu).1, (h.upper _ hu).2.1⟩
  · rw [neg_one_mul, ← sub_eq_add_neg]
    exact ⟨(h.lower _ hl).1, (h.lower _ hl).2.1⟩

/-- Over a corner path a component that misses a neighbourhood of the tangency with the graph
that the path meets has no tangencies. -/
theorem disjoint_tangencies (h : W.IsKindCrossing p x y ψ χ δ) (ht : t ∈ Ioc 0 δ)
    (hσ : σ = 1 ∨ σ = -1) {O : Bool → Set SphereThree}
    (htan : ∀ r ∈ closedBall p t, ∀ z ∈ S.tangencies, S.heights z = r →
      z ∈ O false ∧ r.2 = ψ r.1 ∨ z ∈ O true ∧ r.2 = χ r.1) (s : Bool)
    (hd : Disjoint (connectedComponentIn
      (S.outside ∩ S.heights ⁻¹' turnPath p t σ (avoidingSign s σ)) e) (O s)) :
    Disjoint (connectedComponentIn
      (S.outside ∩ S.heights ⁻¹' turnPath p t σ (avoidingSign s σ)) e) S.tangencies := by
  refine disjoint_left.2 fun z hz hzt => ?_
  have hzT := (connectedComponentIn_subset _ _ hz).2
  have hpos := h.crossing.pos_of_mem_turnPath ht hσ s hzT
  have hball := (mem_turnPath_imp hzT ht.1.le hσ (avoidingSign_eq s hσ)).1
  rcases htan _ hball z hzt rfl with ⟨hO, e'⟩ | ⟨hO, e'⟩ <;> cases s
  · exact disjoint_left.1 hd hz hO
  · simp [e'] at hpos
  · simp [e'] at hpos
  · exact disjoint_left.1 hd hz hO

/-- From a horizontal half axis the component of an end meets each tangency's neighbourhood over
the corner path that avoids the other graph. -/
theorem not_disjoint_component_knot (h : W.IsKindCrossing p x y ψ χ δ) (ht : t ∈ Ioc 0 δ)
    (hσ : σ = 1 ∨ σ = -1) {O : Bool → Set SphereThree}
    (htan : ∀ r ∈ closedBall p t, ∀ z ∈ S.tangencies, S.heights z = r →
      z ∈ O false ∧ r.2 = ψ r.1 ∨ z ∈ O true ∧ r.2 = χ r.1)
    (he : W.IsKnotArcEnds (p.1 + σ * t, p.2) e e') (s : Bool) :
    ¬Disjoint (connectedComponentIn
      (S.outside ∩ S.heights ⁻¹' turnPath p t σ (avoidingSign s σ)) e) (O s) := fun hd =>
  (h.vertical ht (avoidingSign_eq s hσ)).2 <| he.hasKnotArc_of_segments
    (fun _ hr => h.subset (closedBall_subset_closedBall ht.2
      (mem_turnPath_imp hr ht.1.le hσ (avoidingSign_eq s hσ)).1))
    (h.disjoint_tangencies ht hσ htan s hd)

/-- From a vertical half axis the component of an end meets each tangency's neighbourhood over
the corner path that avoids the other graph. -/
theorem not_disjoint_component_dual (h : W.IsKindCrossing p x y ψ χ δ) (ht : t ∈ Ioc 0 δ)
    (hσ : σ = 1 ∨ σ = -1) {O : Bool → Set SphereThree}
    (htan : ∀ r ∈ closedBall p t, ∀ z ∈ S.tangencies, S.heights z = r →
      z ∈ O false ∧ r.2 = ψ r.1 ∨ z ∈ O true ∧ r.2 = χ r.1) (s : Bool)
    (he : W.IsDualArcEnds (p.1, p.2 + avoidingSign s σ * t) e e') :
    ¬Disjoint (connectedComponentIn
      (S.outside ∩ S.heights ⁻¹' turnPath p t σ (avoidingSign s σ)) e) (O s) := fun hd => by
  have hfree := h.disjoint_tangencies ht hσ htan s hd
  have hsub : turnPath p t σ (avoidingSign s σ) ⊆ W.pairs := fun _ hr =>
    h.subset (closedBall_subset_closedBall ht.2
      (mem_turnPath_imp hr ht.1.le hσ (avoidingSign_eq s hσ)).1)
  rw [turnPath, union_comm, segment_symm ℝ (p.1 + σ * t, p.2 + avoidingSign s σ * t),
    segment_symm ℝ (p.1 + σ * t, p.2)] at hfree hsub
  exact (h.horizontal ht hσ).2 (he.hasDualArc_of_segments hsub hfree)

/-- Both tangencies of a kind crossing are saddles. -/
theorem hasSaddleCharts (h : W.IsKindCrossing p x y ψ χ δ) :
    S.HasSaddleCharts p ψ x ∧ S.HasSaddleCharts p χ y := by
  have hp : p ∈ W.pairs := h.subset (mem_closedBall_self h.crossing.pos.le)
  have key : ∀ s : Bool, S.HasCentreChart p (bif s then χ else ψ) (bif s then y else x) →
      False := by
    intro s hc
    obtain ⟨O, hO, V, hV, hdisj⟩ := hc.exists_nhds_disjoint_component
      (by cases s <;> simp [h.crossing.rising_self, h.crossing.falling_self])
      (by cases s
          exacts [W.mem_interior_outside h.crossing.mem_x (h.crossing.heights_x ▸ hp),
            W.mem_interior_outside h.crossing.mem_y (h.crossing.heights_y ▸ hp)])
    have htanV := h.crossing.eventually_tangency_mem W h.subset
      (show (bif s then univ else O) ∈ 𝓝 x by cases s; exacts [hO, univ_mem])
      (show (bif s then O else univ) ∈ 𝓝 y by cases s; exacts [univ_mem, hO])
    obtain ⟨ρ, hρ, hρV⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hV htanV)
    set t := min ρ δ
    have ht : t ∈ Ioc 0 δ := ⟨lt_min hρ h.crossing.pos, min_le_right _ _⟩
    have htV : closedBall p t ⊆ _ := (closedBall_subset_closedBall (min_le_left _ _)).trans hρV
    obtain ⟨e, e', he⟩ := (h.horizontal ht (σ := 1) (.inl rfl)).1.exists_ends
    refine h.not_disjoint_component_knot ht (.inl rfl)
      (O := fun c => bif c then (bif s then O else univ) else (bif s then univ else O))
      (fun r hr => (htV hr).2) he s ?_
    have hs : (bif s then (bif s then O else univ) else (bif s then univ else O)) = O := by
      cases s <;> rfl
    simp only [hs]
    exact hdisj _ (fun r hr => (htV (mem_turnPath_imp hr ht.1.le (.inl rfl)
      (avoidingSign_eq s (.inl rfl))).1).1) e he.coreOf_eq.1
  obtain ⟨hx, hy⟩ := h.crossing.exists_charts
  exact ⟨hx.resolve_right (key false), hy.resolve_right (key true)⟩

end IsKindCrossing

end LevelWindow

end Canon.GordonLuecke

end
