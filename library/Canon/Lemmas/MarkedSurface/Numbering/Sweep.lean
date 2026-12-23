/-
Gluing local solutions along segments in a convex subset of the plane.
-/
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Convex.Segment

/-!
# Gluing local solutions along segments

Let `X` be a convex subset of the plane and `Ω` an open subset of `X` that is star-shaped about
a point `b`.  Let `P F z` be a condition on functions `F` on `X` at points `z` that depends only
on `F` near `z`, such that solutions exist near each point of `Ω` and two solutions on a convex
open piece of `Ω` differ by the action of a constant, which is determined by the values at `b`.
Then there is a solution on all of `Ω`
(`MarkedSurface.exists_forall_of_forall_exists_nhds_of_star`).  A solution is transported from
`b` along each segment in `Ω`, on a tube around the segment, and the transports to nearby end
points agree, because the intersection of two tubes is convex.

The file also shows that a convex subset of the plane in which midpoints of distinct points are
interior points stays preconnected when finitely many points are removed
(`MarkedSurface.isPreconnected_diff_finite`), in particular the convex open pieces of the closed
unit disc (`MarkedSurface.isPreconnected_disc_diff_finite`).
-/

open Topology Filter Set

namespace MarkedSurface

/-- **Gluing along segments.**  On an open subset `Ω` of a convex subset `X` of the plane that is
star-shaped about `b`, a local condition `P` has a global solution, if it has solutions near
each point of `Ω`, if two solutions over a convex open set differ by the action `act c` of a
constant `c`, and if `act c F` and `F` agree everywhere as soon as they agree at `b`. -/
theorem exists_forall_of_forall_exists_nhds_of_star {X : Set ℂ} (hX : Convex ℝ X) {α C : Type*}
    {Ω : Set X} (hΩ : IsOpen Ω) {b : X} (hb : b ∈ Ω)
    (hstar : ∀ z ∈ Ω, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ w : X,
      (w : ℂ) = AffineMap.lineMap (b : ℂ) (z : ℂ) θ → w ∈ Ω)
    (P : (X → α) → X → Prop)
    (hloc : ∀ (F G : X → α) (z : X), P F z → (∀ᶠ w in 𝓝 z, G w = F w) → P G z)
    (act : C → (X → α) → X → α) (hact : ∀ (c : C) (F : X → α) (z : X), P F z → P (act c F) z)
    (hnorm : ∀ (c : C) (F : X → α), act c F b = F b → act c F = F)
    (hrigid : ∀ V : Set ℂ, IsOpen V → Convex ℝ V → (∀ w : X, (w : ℂ) ∈ V → w ∈ Ω) →
      ∀ F G : X → α, (∀ w : X, (w : ℂ) ∈ V → P F w) → (∀ w : X, (w : ℂ) ∈ V → P G w) →
        ∃ c, ∀ w : X, (w : ℂ) ∈ V → G w = act c F w)
    (hex : ∀ z ∈ Ω, ∃ U ∈ 𝓝 z, ∃ F, ∀ w ∈ U, P F w) : ∃ F, ∀ z ∈ Ω, P F z := by
  classical
  obtain ⟨U₀, hU₀, F₀, hF₀⟩ := hex b hb
  have hne : Nonempty (X → α) := ⟨F₀⟩
  -- tubes around the initial pieces of the segments from `b`
  let T : X → ℝ → ℝ → Set ℂ := fun z t ε =>
    Metric.thickening ε (AffineMap.lineMap (b : ℂ) (z : ℂ) '' Icc (0 : ℝ) t)
  have hTo : ∀ z t ε, IsOpen (T z t ε) := fun _ _ _ => Metric.isOpen_thickening
  have hTc : ∀ z t ε, Convex ℝ (T z t ε) := fun z t ε =>
    ((convex_Icc (0 : ℝ) t).affine_image _).thickening ε
  have hnhds : ∀ (z : X) (U : Set X), U ∈ 𝓝 z →
      ∃ ρ > 0, ∀ w : X, dist (w : ℂ) (z : ℂ) < ρ → w ∈ U := by
    intro z U hU
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨ρ, hρ, fun w hw => hball hw⟩
  have hev : ∀ (z : X) (V : Set ℂ), IsOpen V → (z : ℂ) ∈ V → ∀ᶠ w : X in 𝓝 z, (w : ℂ) ∈ V :=
    fun z V hV hz => continuous_subtype_val.continuousAt.eventually (hV.mem_nhds hz)
  have hbT : ∀ (z : X) (t ε : ℝ), 0 ≤ t → 0 < ε → (b : ℂ) ∈ T z t ε := fun z t ε ht hε =>
    Metric.self_subset_thickening hε _ ⟨0, ⟨le_rfl, ht⟩, AffineMap.lineMap_apply_zero _ _⟩
  -- transport along a segment
  have htube : ∀ z ∈ Ω, ∃ ε > 0, (∀ w : X, (w : ℂ) ∈ T z 1 ε → w ∈ Ω) ∧
      ∃ F, (∀ w : X, (w : ℂ) ∈ T z 1 ε → P F w) ∧ F b = F₀ b := by
    intro z hz
    let Good : ℝ → Prop := fun t => ∃ ε > 0, (∀ w : X, (w : ℂ) ∈ T z t ε → w ∈ Ω) ∧
      ∃ F, (∀ w : X, (w : ℂ) ∈ T z t ε → P F w) ∧ F b = F₀ b
    have h0 : Good 0 := by
      obtain ⟨ρ, hρ, hball⟩ := hnhds b (U₀ ∩ Ω) (inter_mem hU₀ (hΩ.mem_nhds hb))
      have hT0 : ∀ w : ℂ, w ∈ T z 0 ρ → dist w (b : ℂ) < ρ := by
        intro w hw
        obtain ⟨q, ⟨θ, hθ, rfl⟩, hwq⟩ := Metric.mem_thickening_iff.1 hw
        have hθ0 : θ = 0 := le_antisymm hθ.2 hθ.1
        rwa [hθ0, AffineMap.lineMap_apply_zero] at hwq
      exact ⟨ρ, hρ, fun w hw => (hball w (hT0 _ hw)).2, F₀,
        fun w hw => hF₀ w (hball w (hT0 _ hw)).1, rfl⟩
    have hmono : ∀ t t' ε, t ≤ t' → T z t ε ⊆ T z t' ε := fun t t' ε h =>
      Metric.thickening_subset_of_subset ε (image_mono (Icc_subset_Icc_right h))
    have hstep : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∃ η > 0, ∀ t₁, 0 ≤ t₁ → Good t₁ → |t₁ - t₀| < η →
        ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < η → Good t := by
      intro t₀ ht₀
      have hγX : AffineMap.lineMap (b : ℂ) (z : ℂ) t₀ ∈ X := hX.lineMap_mem b.2 z.2 ht₀
      set g₀ : X := ⟨AffineMap.lineMap (b : ℂ) (z : ℂ) t₀, hγX⟩ with hg₀
      have hg₀Ω : g₀ ∈ Ω := hstar z hz t₀ ht₀ g₀ rfl
      obtain ⟨Uc, hUc, Fc, hFc⟩ := hex g₀ hg₀Ω
      obtain ⟨ρ, hρ, hball⟩ := hnhds g₀ (Uc ∩ Ω) (inter_mem hUc (hΩ.mem_nhds hg₀Ω))
      set L : ℝ := dist (b : ℂ) (z : ℂ) + 1 with hL
      have hL0 : 0 < L := by positivity
      refine ⟨ρ / (2 * L), by positivity, ?_⟩
      rintro t₁ ht₁0 ⟨ε₁, hε₁, hΩ₁, F₁, hF₁, hβ₁⟩ ht₁ t ht htt
      by_cases hle : t ≤ t₁
      · exact ⟨ε₁, hε₁, fun w hw => hΩ₁ w (hmono t t₁ ε₁ hle hw), F₁,
          fun w hw => hF₁ w (hmono t t₁ ε₁ hle hw), hβ₁⟩
      rw [not_le] at hle
      set ε : ℝ := min ε₁ (ρ / 2) with hεdef
      have hε : 0 < ε := lt_min hε₁ (by positivity)
      have hnear : ∀ s : ℝ, |s - t₀| < ρ / (2 * L) →
          dist (AffineMap.lineMap (b : ℂ) (z : ℂ) s) (g₀ : ℂ) < ρ / 2 := by
        intro s hs
        change dist (AffineMap.lineMap (b : ℂ) (z : ℂ) s)
          (AffineMap.lineMap (b : ℂ) (z : ℂ) t₀) < ρ / 2
        rw [dist_lineMap_lineMap, Real.dist_eq]
        have h1 : dist (b : ℂ) (z : ℂ) ≤ L := by rw [hL]; linarith
        calc |s - t₀| * dist (b : ℂ) (z : ℂ) ≤ |s - t₀| * L :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ < ρ / (2 * L) * L := mul_lt_mul_of_pos_right hs hL0
          _ = ρ / 2 := by field_simp
      have hsub : T z t ε ⊆ T z t₁ ε₁ ∪ Metric.ball (g₀ : ℂ) ρ := by
        intro w hw
        obtain ⟨q, ⟨θ, hθ, rfl⟩, hwq⟩ := Metric.mem_thickening_iff.1 hw
        by_cases hθ1 : θ ≤ t₁
        · exact Or.inl (Metric.mem_thickening_iff.2
            ⟨_, ⟨θ, ⟨hθ.1, hθ1⟩, rfl⟩, hwq.trans_le (min_le_left _ _)⟩)
        · rw [not_le] at hθ1
          refine Or.inr ?_
          have h1 : |θ - t₀| < ρ / (2 * L) := by
            rw [abs_lt] at ht₁ htt ⊢
            constructor <;> linarith [hθ.2]
          have h2 := hnear θ h1
          rw [Metric.mem_ball]
          calc dist w (g₀ : ℂ) ≤ dist w (AffineMap.lineMap (b : ℂ) (z : ℂ) θ) +
                dist (AffineMap.lineMap (b : ℂ) (z : ℂ) θ) (g₀ : ℂ) := dist_triangle _ _ _
            _ < ε + ρ / 2 := add_lt_add hwq h2
            _ ≤ ρ := by linarith [min_le_right ε₁ (ρ / 2)]
      obtain ⟨c, hc⟩ := hrigid (T z t₁ ε₁ ∩ Metric.ball (g₀ : ℂ) ρ)
        ((hTo _ _ _).inter Metric.isOpen_ball) ((hTc _ _ _).inter (convex_ball _ _))
        (fun w hw => hΩ₁ w hw.1) Fc F₁ (fun w hw => hFc w (hball w hw.2).1)
        (fun w hw => hF₁ w hw.1)
      let F : X → α := fun w => if (w : ℂ) ∈ T z t₁ ε₁ then F₁ w else act c Fc w
      have hF1 : ∀ w : X, (w : ℂ) ∈ T z t₁ ε₁ → P F w := by
        intro w hw
        refine hloc F₁ F w (hF₁ w hw) ?_
        filter_upwards [hev w _ (hTo z t₁ ε₁) hw] with w' hw'
        exact if_pos hw'
      have hF2 : ∀ w : X, (w : ℂ) ∈ Metric.ball (g₀ : ℂ) ρ → P F w := by
        intro w hw
        refine hloc (act c Fc) F w (hact c Fc w (hFc w (hball w hw).1)) ?_
        filter_upwards [hev w _ Metric.isOpen_ball hw] with w' hw'
        by_cases h : (w' : ℂ) ∈ T z t₁ ε₁
        · exact (if_pos h).trans (hc w' ⟨h, hw'⟩)
        · exact if_neg h
      refine ⟨ε, hε, fun w hw => ?_, F, fun w hw => ?_, ?_⟩
      · rcases hsub hw with h | h
        · exact hΩ₁ w h
        · exact (hball w h).2
      · rcases hsub hw with h | h
        · exact hF1 w h
        · exact hF2 w h
      · exact (if_pos (hbT z t₁ ε₁ ht₁0 hε₁)).trans hβ₁
    set Sset : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ Good t} with hSset
    have hS0 : (0 : ℝ) ∈ Sset := ⟨⟨le_rfl, zero_le_one⟩, h0⟩
    have hbdd : BddAbove Sset := ⟨1, fun t ht => ht.1.2⟩
    set s : ℝ := sSup Sset with hs
    have hs1 : s ≤ 1 := csSup_le ⟨0, hS0⟩ fun t ht => ht.1.2
    have hs0 : 0 ≤ s := le_csSup hbdd hS0
    obtain ⟨η, hη, hstep'⟩ := hstep s ⟨hs0, hs1⟩
    obtain ⟨t₁, ht₁S, ht₁⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ (sub_lt_self s hη)
    have ht₁s : t₁ ≤ s := le_csSup hbdd ht₁S
    have hclose : |t₁ - s| < η := abs_lt.2 ⟨by linarith, by linarith⟩
    have key : ∀ t ∈ Icc (0 : ℝ) 1, |t - s| < η → t ∈ Sset := fun t ht htt =>
      ⟨ht, hstep' t₁ ht₁S.1.1 ht₁S.2 hclose t ht htt⟩
    have hs_eq : s = 1 := by
      by_contra hne
      have hlt : s < 1 := lt_of_le_of_ne hs1 hne
      have h3 : s < min 1 (s + η / 2) := lt_min hlt (by linarith)
      have h1 : min 1 (s + η / 2) ∈ Sset :=
        key _ ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
          (abs_lt.2 ⟨by linarith, by linarith [min_le_right 1 (s + η / 2)]⟩)
      have h2 := le_csSup hbdd h1
      linarith
    exact (key 1 ⟨zero_le_one, le_rfl⟩ (by rw [hs_eq, sub_self, abs_zero]; exact hη)).2
  -- the transports agree near the end points
  choose! ε hε hΩε F hF hFb using htube
  have hself : ∀ z : X, ∀ δ > 0, (z : ℂ) ∈ T z 1 δ := fun z δ hδ =>
    Metric.self_subset_thickening hδ _ ⟨1, ⟨zero_le_one, le_rfl⟩, AffineMap.lineMap_apply_one _ _⟩
  have hcons : ∀ z ∈ Ω, ∀ z' ∈ Ω, dist (z' : ℂ) (z : ℂ) < ε z → F z' z' = F z z' := by
    intro z hz z' hz' hd
    obtain ⟨c, hc⟩ := hrigid (T z 1 (ε z) ∩ T z' 1 (ε z')) ((hTo _ _ _).inter (hTo _ _ _))
      ((hTc _ _ _).inter (hTc _ _ _)) (fun w hw => hΩε z hz w hw.1) (F z) (F z')
      (fun w hw => hF z hz w hw.1) (fun w hw => hF z' hz' w hw.2)
    have hb' := hc b ⟨hbT z 1 _ zero_le_one (hε z hz), hbT z' 1 _ zero_le_one (hε z' hz')⟩
    rw [hFb z' hz', ← hFb z hz] at hb'
    rw [hnorm c (F z) hb'.symm] at hc
    exact hc z' ⟨Metric.mem_thickening_iff.2
      ⟨z, ⟨1, ⟨zero_le_one, le_rfl⟩, AffineMap.lineMap_apply_one _ _⟩, hd⟩,
      hself z' _ (hε z' hz')⟩
  refine ⟨fun w => F w w, fun z hz => ?_⟩
  refine hloc (F z) _ z (hF z hz z (hself z _ (hε z hz))) ?_
  filter_upwards [Metric.ball_mem_nhds z (hε z hz), hΩ.mem_nhds hz] with w hw hwΩ
  exact hcons z hz w hwΩ hw

/-- A convex subset of the plane in which the midpoint of two distinct points is an interior point
stays preconnected when finitely many points are removed: two points are joined by a broken line
through a point near their midpoint, and each removed point excludes at most two such lines. -/
theorem isPreconnected_diff_finite {C : Set ℂ} (hC : Convex ℝ C)
    (hmid : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → midpoint ℝ x y ∈ interior C) {F : Set ℂ} (hF : F.Finite) :
    IsPreconnected (C \ F) := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  by_cases hxy : x = y
  · subst hxy
    exact ⟨{x}, singleton_subset_iff.2 hx, rfl, rfl, isPreconnected_singleton⟩
  set d : ℂ := x - y with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hxy
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 (hmid x hx.1 y hy.1 hxy))
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd0
  set m : ℝ → ℂ := fun s => midpoint ℝ x y + (s : ℂ) * (Complex.I * d) with hm
  have hmC : ∀ s : ℝ, |s| < ε / ‖d‖ → m s ∈ C := by
    intro s hs
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, hm]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, one_mul,
      Real.norm_eq_abs]
    exact (lt_div_iff₀ hdn).1 hs
  -- the values of `s` excluded by the removed points
  let s₁ : ℂ → ℝ := fun p => -((p - x) / d).im / (2 * ((p - x) / d).re)
  let s₂ : ℂ → ℝ := fun p => ((p - y) / d).im / (2 * ((p - y) / d).re)
  have hB : (s₁ '' F ∪ s₂ '' F).Finite := (hF.image _).union (hF.image _)
  have hδ : 0 < ε / ‖d‖ := div_pos hε hdn
  obtain ⟨s, hsI, hsB⟩ := (Ioo_infinite (neg_lt_self hδ)).exists_notMem_finite hB
  have hs : |s| < ε / ‖d‖ := abs_lt.2 hsI
  have hcx : midpoint ℝ x y - x = -(d / 2) := by
    rw [hd, midpoint_eq_smul_add, Complex.real_smul, invOf_eq_inv]
    push_cast
    ring
  have hcy : midpoint ℝ x y - y = d / 2 := by
    rw [hd, midpoint_eq_smul_add, Complex.real_smul, invOf_eq_inv]
    push_cast
    ring
  refine ⟨segment ℝ x (m s) ∪ segment ℝ (m s) y, ?_, Or.inl (left_mem_segment ℝ _ _),
    Or.inr (right_mem_segment ℝ _ _),
    IsPreconnected.union (m s) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
      (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected⟩
  rintro p (hp | hp)
  · refine ⟨hC.segment_subset hx.1 (hmC s hs) hp, fun hpF => hsB (Or.inl ⟨p, hpF, ?_⟩)⟩
    rw [segment_eq_image_lineMap] at hp
    obtain ⟨θ, hθ, rfl⟩ := hp
    have hθ0 : θ ≠ 0 := by
      rintro rfl
      rw [AffineMap.lineMap_apply_zero] at hpF
      exact hx.2 hpF
    have h1 : (AffineMap.lineMap x (m s) θ - x) / d = (θ : ℂ) * (-(1 / 2) + (s : ℂ) * Complex.I) := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
        Complex.real_smul, hm]
      have : midpoint ℝ x y + (s : ℂ) * (Complex.I * d) - x =
          (midpoint ℝ x y - x) + (s : ℂ) * (Complex.I * d) := by ring
      rw [this, hcx]
      field_simp
    have hre : ((AffineMap.lineMap x (m s) θ - x) / d).re = -(θ / 2) := by
      rw [h1]; simp; ring
    have him : ((AffineMap.lineMap x (m s) θ - x) / d).im = θ * s := by
      rw [h1]; simp
    simp only [s₁]
    rw [hre, him]
    field_simp
  · refine ⟨hC.segment_subset (hmC s hs) hy.1 hp, fun hpF => hsB (Or.inr ⟨p, hpF, ?_⟩)⟩
    rw [segment_symm, segment_eq_image_lineMap] at hp
    obtain ⟨θ, hθ, rfl⟩ := hp
    have hθ0 : θ ≠ 0 := by
      rintro rfl
      rw [AffineMap.lineMap_apply_zero] at hpF
      exact hy.2 hpF
    have h1 : (AffineMap.lineMap y (m s) θ - y) / d = (θ : ℂ) * (1 / 2 + (s : ℂ) * Complex.I) := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
        Complex.real_smul, hm]
      have : midpoint ℝ x y + (s : ℂ) * (Complex.I * d) - y =
          (midpoint ℝ x y - y) + (s : ℂ) * (Complex.I * d) := by ring
      rw [this, hcy]
      field_simp
    have hre : ((AffineMap.lineMap y (m s) θ - y) / d).re = θ / 2 := by
      rw [h1]; simp; ring
    have him : ((AffineMap.lineMap y (m s) θ - y) / d).im = θ * s := by
      rw [h1]; simp
    simp only [s₂]
    rw [hre, him]
    field_simp

/-- A convex open piece of the closed unit disc stays preconnected when finitely many points are
removed. -/
theorem isPreconnected_disc_diff_finite {V : Set ℂ} (hV : IsOpen V) (hVc : Convex ℝ V)
    {F : Set (Metric.closedBall (0 : ℂ) 1)} (hF : F.Finite) :
    IsPreconnected ({w : Metric.closedBall (0 : ℂ) 1 | (w : ℂ) ∈ V} \ F) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have himg : (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) ''
      ({w : Metric.closedBall (0 : ℂ) 1 | (w : ℂ) ∈ V} \ F) =
      (V ∩ Metric.closedBall (0 : ℂ) 1) \ (Subtype.val '' F) := by
    ext u
    constructor
    · rintro ⟨w, ⟨hwV, hwF⟩, rfl⟩
      exact ⟨⟨hwV, w.2⟩, fun ⟨w', hw', h⟩ => hwF (Subtype.ext h ▸ hw')⟩
    · rintro ⟨⟨huV, huD⟩, huF⟩
      exact ⟨⟨u, huD⟩, ⟨huV, fun h => huF ⟨_, h, rfl⟩⟩, rfl⟩
  rw [himg]
  refine isPreconnected_diff_finite (hVc.inter (convex_closedBall _ _)) ?_ (hF.image _)
  intro x hx y hy hxy
  have h1 : midpoint ℝ x y ∈ V := hVc.midpoint_mem hx.1 hy.1
  have h2 : midpoint ℝ x y ∈ Metric.ball (0 : ℂ) 1 := by
    rw [midpoint_eq_smul_add, smul_add]
    exact combo_mem_ball_of_ne hx.2 hy.2 hxy (by norm_num) (by norm_num) (by norm_num)
  exact mem_interior.2 ⟨V ∩ Metric.ball (0 : ℂ) 1,
    inter_subset_inter_right _ Metric.ball_subset_closedBall, hV.inter Metric.isOpen_ball, h1, h2⟩

end MarkedSurface
