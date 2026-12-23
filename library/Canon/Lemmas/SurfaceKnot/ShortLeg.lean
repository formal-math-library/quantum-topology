/-
Short pieces of legs near a point of the surface.
-/
import Canon.Lemmas.SurfaceKnot.Straighten
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Short starts of legs

Every point of the surface has a neighbourhood in which the surface is a coordinate plane, in
coordinates whose domain is a ball.  Off the surface it is then path connected, and legs that
differ only there are homotopic, whether or not the projection is an immersion at the point.

## Main definitions

* `SurfaceKnot.Family.IsShortDomain`: a neighbourhood with this property.

## Main results

* `SurfaceKnot.Family.exists_isShortDomain`: every point of the surface has one.
-/

noncomputable section

open Set Filter Topology unitInterval

namespace SurfaceKnot

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} (e : Family A) (t : ℝ)

/-- An open set in which all starts of legs with one end are alike. -/
structure IsShortDomain (a : M) (W : Set E4) : Prop where
  /-- It is open. -/
  isOpen : IsOpen W
  /-- It contains the point of the surface. -/
  mem : e.toFun t a ∈ W
  /-- Off the surface it is path connected. -/
  isPathConnected : IsPathConnected (W \ e.surface t)
  /-- Legs that differ only in a start inside it are joined. -/
  joined : ∀ ⦃p p' y q : E4⦄ (α : Path p y) (α' : Path p' y) (β : Path y q) {R : ℝ}
    (h : IsLeg (e.surface t) R (α.trans β).toContinuousMap)
    (h' : IsLeg (e.surface t) R (α'.trans β).toContinuousMap),
    (∀ s, α s ∈ W) → (∀ s, α' s ∈ W) → Joined (⟨_, h⟩ : Leg (e.surface t) R) ⟨_, h'⟩

variable {e t}

/-- A ball without its centre is path connected in dimension at least two. -/
theorem isPathConnected_ball_diff_center {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hV : 1 < Module.rank ℝ V) (p : V) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball p r \ {p}) := by
  have h0 := isPathConnected_compl_singleton_of_one_lt_rank hV (0 : V)
  let u : V → V := fun x => p + (r / (1 + ‖x‖)) • x
  have hu : Continuous u := continuous_const.add ((continuous_const.div
    (continuous_const.add continuous_norm) fun x : V => (by positivity : (1 : ℝ) + ‖x‖ ≠ 0)).smul continuous_id)
  convert h0.image hu using 1
  ext y
  simp only [Set.mem_sdiff, Metric.mem_ball, dist_eq_norm, Set.mem_singleton_iff, Set.mem_image,
    Set.mem_compl_iff, u]
  constructor
  · rintro ⟨hy, hne⟩
    have hpos : 0 < r - ‖y - p‖ := sub_pos.2 hy
    refine ⟨(r - ‖y - p‖)⁻¹ • (y - p), smul_ne_zero (inv_ne_zero hpos.ne') (sub_ne_zero.2 hne), ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), smul_smul,
      show r / (1 + (r - ‖y - p‖)⁻¹ * ‖y - p‖) * (r - ‖y - p‖)⁻¹ = 1 by
        field_simp
        ring]
    simp
  · rintro ⟨x, hx, rfl⟩
    have hpos : 0 < r / (1 + ‖x‖) := div_pos hr (by positivity)
    refine ⟨?_, fun h => hx ?_⟩
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hpos.le, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg x]
    · exact (smul_eq_zero.1 (add_eq_left.1 h)).resolve_left hpos.ne'

variable [CompactSpace M] [T2Space M]

/-- **Every point of the surface has a neighbourhood in which short starts are alike**, as small
as wanted. -/
theorem exists_isShortDomain (a : M) {N : Set E4} (hN : N ∈ 𝓝 (e.toFun t a)) :
    ∃ W, W ⊆ N ∧ e.IsShortDomain t a W := by
  obtain ⟨V, hV, hjoin⟩ := e.exists_nhds_joined t a
  obtain ⟨G, ψ, U, c, r, hUo, hUa, hGc, hψc, -, hUq, hG, hiff⟩ := e.exists_straight t a
  have hin : Continuous fun y : E4 => (t, y) := Continuous.prodMk_right t
  set y₀ := e.toFun t a
  set z₀ := ψ (t, y₀)
  obtain ⟨hz₀, hGz₀, hsurf⟩ := hUq _ hUa
  have hz₂ : z₀.2 = 0 := hsurf ⟨a, rfl⟩
  -- a small ball of coordinates
  have hG₀ : ContinuousAt (fun z => G (t, z)) z₀ :=
    (hGc.continuousAt (Metric.isOpen_ball.mem_nhds hz₀)).comp (x := z₀)
      (Continuous.prodMk_right t).continuousAt
  have hNV : ∀ᶠ y in 𝓝 (G (t, z₀)), y ∈ N ∧ (t, y) ∈ V := by
    rw [show G (t, z₀) = y₀ from hGz₀]
    exact Filter.Eventually.and hN (hin.continuousAt.preimage_mem_nhds hV)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((Continuous.prodMk_right t).tendsto z₀).eventually (Metric.isOpen_ball.mem_nhds hz₀) |>.and
      (hG₀.eventually hNV))
  set W := (fun y : E4 => (t, y)) ⁻¹' (U ∩ ψ ⁻¹' Metric.ball z₀ ρ) with hWdef
  have himg : ∀ {y}, y ∈ W → ψ (t, y) ∈ Metric.ball z₀ ρ ∧ G (t, ψ (t, y)) = y :=
    fun hy => ⟨hy.2, (hUq _ hy.1).2.1⟩
  refine ⟨W, fun y hy => (himg hy).2 ▸ (hball _ (himg hy).1).2.1,
    ⟨(hψc.isOpen_inter_preimage hUo Metric.isOpen_ball).preimage hin,
      ⟨hUa, Metric.mem_ball_self hρ⟩, ?_, ?_⟩⟩
  · have hset : W \ e.surface t = (fun z => G (t, z)) ''
        (Metric.ball z₀.1 ρ ×ˢ (Metric.ball z₀.2 ρ \ {z₀.2})) := by
      ext y
      constructor
      · rintro ⟨hy, hys⟩
        obtain ⟨hz, hGz⟩ := himg hy
        rw [← ball_prod_same] at hz
        refine ⟨ψ (t, y), ⟨hz.1, hz.2, fun h0 => hys ?_⟩, hGz⟩
        rw [← hGz]
        exact (hiff _ (hUq _ hy.1).1).2 (h0.trans hz₂)
      · rintro ⟨z, ⟨hz₁, hz₂', hz0⟩, rfl⟩
        have hz : z ∈ Metric.ball z₀ ρ := by rw [← ball_prod_same]; exact ⟨hz₁, hz₂'⟩
        obtain ⟨hU, hψ⟩ := hG _ (hball z hz).1
        refine ⟨⟨hU, show ψ (t, G (t, z)) ∈ _ by rw [hψ]; exact hz⟩, fun hs => hz0 ?_⟩
        exact ((hiff _ (hball z hz).1).1 hs).trans hz₂.symm
    rw [hset]
    refine IsPathConnected.image' (((convex_ball _ _).isPathConnected
      ⟨_, Metric.mem_ball_self hρ⟩).prod ?_) ?_
    · have hrank : 1 < Module.rank ℝ (ℝ × ℝ) := by rw [← Module.finrank_eq_rank]; norm_num
      exact isPathConnected_ball_diff_center hrank _ hρ
    · refine hGc.comp (Continuous.prodMk_right t).continuousOn fun z hz => (hball z ?_).1
      rw [← ball_prod_same]; exact ⟨hz.1, hz.2.1⟩
  · intro p p' y q α α' β R h h' hα hα'
    obtain ⟨hp, hq, hαoff, hβ⟩ := h.trans_parts
    obtain ⟨hp', -, hαoff', -⟩ := h'.trans_parts
    have hV' : ∀ {x}, x ∈ W → (t, x) ∈ V := fun hx =>
      (himg hx).2 ▸ (hball _ (himg hx).1).2.2
    exact hjoin α α' β hp hp' hq hαoff hαoff' hβ (fun s => hV' (hα s)) fun s => hV' (hα' s)

end Family

end SurfaceKnot
