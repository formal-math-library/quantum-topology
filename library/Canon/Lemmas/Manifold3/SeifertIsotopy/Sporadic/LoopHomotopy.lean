/-
A smooth simple loop from a homotopy of two feet to a simple one, with the turns at its corner.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LoopArc
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LoopEnd
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.RadialHomotopy

/-!
# Smoothing the loop of two feet

Two smooth arcs of a level follow one another from a point back to it, and deform with fixed ends,
off that point, to a simple loop. Then there is a smooth simple loop of period `4` and a family of
curves that joins to it a curve with the germs of the arcs at the point, to which the arcs deform
off the point with fixed germs: the family turns the germs, as often as the homotopy does.

## Main results

* `Manifold3.SeifertIsotopy.exists_loop_family_of_homotopy`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {h : M → ℝ} {T δ : ℝ} {Θ : ℝ → M → M}

omit [T2Space M] in
/-- Radial discs for two germs at one point, the first disc inside the second. -/
theorem exists_nested_radial_levelDiscs (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {V₀ V₂ : ℝ → M}
    (hV₀ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ V₀) (hV₂ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ V₂)
    (hV₀t : ∀ u ∈ Icc (0 : ℝ) 1, h (V₀ u) = T) (hV₂t : ∀ u ∈ Icc (0 : ℝ) 1, h (V₂ u) = T)
    (hV₀v : curveVelocity V₀ 0 ≠ 0) (hV₂v : curveVelocity V₂ 0 ≠ 0) (he : V₂ 0 = V₀ 0)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (V₀ 0) ≠ 0) :
    ∃ (q₀ q₂ : ℂ → M) (Q₀ Q₂ : M → ℂ) (O₀ O₂ : Set M) (R₀ R₂ η : ℝ),
      IsLevelDisc h T q₀ Q₀ O₀ R₀ ∧ IsLevelDisc h T q₂ Q₂ O₂ R₂ ∧ q₀ 0 = V₀ 0 ∧ q₂ 0 = V₀ 0 ∧
      0 < η ∧ η < R₀ ∧ η < R₂ ∧ (∀ u ∈ Icc 0 η, q₀ (u : ℂ) = V₀ u) ∧
      (∀ u ∈ Icc 0 η, q₂ (u : ℂ) = V₂ u) ∧ q₀ '' ball 0 R₀ ⊆ q₂ '' ball 0 R₂ := by
  obtain ⟨q₀, Q₀, O₀, R₀, η₀, hq₀, hc₀, hη₀, -, hW₀⟩ :=
    exists_radial_levelDisc hh hV₀ one_pos hV₀t hV₀v hreg
  obtain ⟨q₂, Q₂, O₂, R₂, η₂, hq₂, hc₂, hη₂, hη₂R, hW₂⟩ :=
    exists_radial_levelDisc hh hV₂ one_pos hV₂t hV₂v (he ▸ hreg)
  obtain ⟨r₀, hr₀, hr₀le, hr₀U⟩ := hq₀.exists_image_ball_subset hq₂.isOpen
    (by rw [hc₀, ← he, ← hc₂]; exact (hq₂.mem 0 (mem_ball_self hq₂.pos)).2)
  refine ⟨q₀, q₂, Q₀, Q₂, _, _, r₀, R₂, min (min η₀ η₂) (r₀ / 2), hq₀.shrink hr₀ hr₀le, hq₂, hc₀,
    hc₂.trans he, lt_min (lt_min hη₀ hη₂) (half_pos hr₀),
    (min_le_right _ _).trans_lt (half_lt_self hr₀),
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt hη₂R,
    fun u hu => hW₀ u ⟨hu.1, (hu.2.trans (min_le_left _ _)).trans (min_le_left _ _)⟩,
    fun u hu => hW₂ u ⟨hu.1, (hu.2.trans (min_le_left _ _)).trans (min_le_right _ _)⟩,
    fun y hy => ?_⟩
  obtain ⟨hb, hy'⟩ := hq₂.right_inv y (hr₀U hy) ((hq₀.mem_image_iff hr₀le).1 hy).1
  exact ⟨_, hb, hy'⟩

variable [CompactSpace M]

/-- **A smooth loop with the turns of two arcs.** The arcs `W` and `W'` deform by `G`, with fixed
ends and off their common end, to a simple loop. So there are a smooth simple loop `D` and a family
`Tw` that ends at `D`, passes the point at the times `-1` and `3` only, embedded there, and begins
with a curve to which the arcs deform off the point, keeping their germs at it. -/
theorem exists_loop_family_of_homotopy (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ y, h y = T → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0)
    (hΘs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hΘ : IsBandFlow h Θ T δ) {W W' : ℝ → M} {p : M}
    (hW : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W) (hW' : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W')
    (hWt : ∀ r ∈ Icc (-1 : ℝ) 1, h (W r) = T) (hWt' : ∀ r ∈ Icc (-1 : ℝ) 1, h (W' r) = T)
    (hWv : curveVelocity W (-1) ≠ 0) (hWv' : curveVelocity W' 1 ≠ 0)
    (hWp : W (-1) = p) (hWp' : W' 1 = p)
    {G : ℝ × ℝ → M} (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc (-1) 3))
    (hGt : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 3, h (G z) = T)
    (hGl : ∀ r ∈ Icc (-1 : ℝ) 1, G (0, r) = W r)
    (hGr : ∀ r ∈ Icc (-1 : ℝ) 1, G (0, 2 + r) = W' r)
    (hGend : ∀ s ∈ Icc (0 : ℝ) 1, G (s, -1) = p ∧ G (s, 3) = p)
    (hGoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (-1 : ℝ) 3, G (s, r) ≠ p)
    (hGinj : InjOn (fun r => G (1, r)) (Ico (-1) 3)) :
    ∃ (D : ℝ → M) (Tw : ℝ × ℝ → M) (ζ : ℝ) (H : ℝ × ℝ → M), 0 < ζ ∧ ζ < 1 ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ D ∧ Periodic D 4 ∧ (∀ u, h (D u) = T) ∧
      (∀ u, curveVelocity D u ≠ 0) ∧ (∀ u v, D u = D v → ∃ k : ℤ, v = u + 4 * k) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ Tw ∧ (∀ z, h (Tw z) = T) ∧ (∀ r, Tw (1, r) = D r) ∧
      (∀ s, Tw (s, -1) = p ∧ Tw (s, 3) = p) ∧ (∀ s, ∀ r ∈ Ioo (-1 : ℝ) 3, Tw (s, r) ≠ p) ∧
      (∀ s, InjOn (fun r => Tw (s, r)) (Icc (-1) (-1 + ζ)) ∧
        InjOn (fun r => Tw (s, r)) (Icc (3 - ζ) 3)) ∧
      (∀ s, ∀ r ∈ Icc (-1 : ℝ) (-1 + ζ) ∪ Icc (3 - ζ) 3,
        curveVelocity (fun t => Tw (s, t)) r ≠ 0) ∧
      (∀ r ∈ Icc (-1 : ℝ) (-1 + ζ), Tw (0, r) = W r) ∧
      (∀ r ∈ Icc (1 - ζ) 1, Tw (0, 2 + r) = W' r) ∧
      ContinuousOn H (Icc 0 1 ×ˢ Icc (-1) 3) ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 3, h (H z) = T) ∧
      (∀ r ∈ Icc (-1 : ℝ) 1, H (0, r) = W r) ∧ (∀ r ∈ Icc (-1 : ℝ) 1, H (0, 2 + r) = W' r) ∧
      (∀ r ∈ Icc (-1 : ℝ) 3, H (1, r) = Tw (0, r)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 3, r ≤ -1 + ζ ∨ 3 - ζ ≤ r →
        H (s, r) = Tw (0, r)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (-1 : ℝ) 3, H (s, r) ≠ p := by
  classical
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the two radial discs
  have hrev : curveVelocity (fun u => W' (1 - u)) 0 ≠ 0 := by
    rw [curveVelocity_comp (hW'.mdifferentiableAt (by simp)) ((hasDerivAt_id' (0 : ℝ)).const_sub 1),
      show (-1 : ℝ) = (-1 : ℝ) • (1 : ℝ) by simp, sub_zero]
    exact ne_of_eq_of_ne (map_smul _ _ _) (smul_ne_zero (by norm_num) hWv')
  have hfwd : curveVelocity (fun u => W (-1 + u)) 0 ≠ 0 := by
    rw [curveVelocity_comp (hW.mdifferentiableAt (by simp))
      ((hasDerivAt_id' (0 : ℝ)).const_add (-1)), add_zero]
    exact hWv
  obtain ⟨q₀, q₂, Q₀, Q₂, O₀, O₂, R₀, R₂, η, hq₀, hq₂, hc₀, hc₂, hη, hηR₀, hηR₂, hq₀W, hq₂W,
    hsub⟩ := exists_nested_radial_levelDiscs hh
      (V₀ := fun u => W (-1 + u)) (V₂ := fun u => W' (1 - u))
      (hW.comp (contDiff_const.add contDiff_id).contMDiff)
      (hW'.comp (contDiff_const.sub contDiff_id).contMDiff)
      (fun u hu => hWt _ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (fun u hu => hWt' _ ⟨by linarith [hu.2], by linarith [hu.1]⟩) hfwd hrev
      (by simp [hWp, hWp']) (hreg _ (hWt _ ⟨by norm_num, by norm_num⟩))
  simp only [add_zero, hWp] at hc₀ hc₂
  have hp₀ : p ∈ O₀ := hc₀ ▸ (hq₀.mem 0 (mem_ball_self hq₀.pos)).2
  have hp₂ : p ∈ O₂ := hc₂ ▸ (hq₂.mem 0 (mem_ball_self hq₂.pos)).2
  -- the tubes
  obtain ⟨ε₀, hε₀, hG₀⟩ := exists_tube_of_const hG (r₀ := -1) (left_mem_Icc.2 (by norm_num))
    hq₀.isOpen fun s hs => (hGend s hs).1.symm ▸ hp₀
  obtain ⟨ε₂, hε₂, hG₂⟩ := exists_tube_of_const hG (r₀ := 3) (right_mem_Icc.2 (by norm_num))
    hq₂.isOpen fun s hs => (hGend s hs).2.symm ▸ hp₂
  obtain ⟨ε, hε, hεη, hε1, hεε₀, hεε₂⟩ : ∃ ε > 0, ε ≤ η ∧ ε ≤ 1 / 2 ∧ ε ≤ ε₀ ∧ ε ≤ ε₂ :=
    ⟨min (min η (1 / 2)) (min ε₀ ε₂), lt_min (lt_min hη one_half_pos) (lt_min hε₀ hε₂),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have htube₀ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) (-1 + ε),
      G (s, u) ∈ q₀ '' ball 0 R₀ := fun s hs u hu => by
    have huI : u ∈ Icc (-1 : ℝ) 3 := ⟨hu.1, by linarith [hu.2]⟩
    obtain ⟨hb, he⟩ := hq₀.right_inv _ (hG₀ s hs u huI
      (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)) (hGt _ ⟨hs, huI⟩)
    exact ⟨_, hb, he⟩
  have htube₂ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (3 - ε) 3,
      G (s, u) ∈ q₂ '' ball 0 R₂ := fun s hs u hu => by
    have huI : u ∈ Icc (-1 : ℝ) 3 := ⟨by linarith [hu.1], hu.2⟩
    obtain ⟨hb, he⟩ := hq₂.right_inv _ (hG₂ s hs u huI
      (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)) (hGt _ ⟨hs, huI⟩)
    exact ⟨_, hb, he⟩
  -- the simple loop misses a small disc away from its ends
  set x : ℝ → M := fun r => G (1, r)
  have hx : ContinuousOn x (Icc (-1) 3) := hG.comp (by fun_prop) fun r hr => ⟨h1I, hr⟩
  have hmid : Icc (-1 + ε) (3 - ε) ⊆ Ioo (-1 : ℝ) 3 := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨r₁, hr₁, hr₁le, hr₁U⟩ := hq₀.exists_image_ball_subset
    (isCompact_Icc.image_of_continuousOn
      (hx.mono (hmid.trans Ioo_subset_Icc_self))).isClosed.isOpen_compl (by
      rintro ⟨u, hu, hue⟩
      exact hGoff 1 h1I u (hmid hu) (hue.trans hc₀))
  set r := r₁ / 2
  have hr : 0 < r := half_pos hr₁
  have hrr : r < r₁ := half_lt_self hr₁
  have hrR : r < R₀ := hrr.trans_le hr₁le
  have hxr : ∀ u ∈ Icc (-1 + ε) (3 - ε), x u ∉ q₀ '' closedBall 0 r := fun u hu hm =>
    hr₁U (image_mono (closedBall_subset_ball hrr) hm) (mem_image_of_mem x hu)
  obtain ⟨hUo, hU0, hU, -⟩ := hq₀.preimage_ball_spec (show 0 < r / 4 by linarith)
  rw [hc₀] at hU0
  obtain ⟨e₀, he₀, hxe₀⟩ : ∃ e₀ ∈ Ioc (-1 : ℝ) (-1 + ε), x e₀ ∈ q₀ '' closedBall 0 (r / 4) := by
    obtain ⟨d, hd, hdU⟩ := exists_tube_of_const hG (r₀ := -1) (left_mem_Icc.2 (by norm_num))
      hUo fun s hs => (hGend s hs).1.symm ▸ hU0
    have hd' : 0 < min d ε := lt_min hd hε
    have hI : -1 + min d ε ∈ Icc (-1 : ℝ) 3 := ⟨by linarith, by linarith [min_le_right d ε]⟩
    refine ⟨-1 + min d ε, ⟨by linarith, by linarith [min_le_right d ε]⟩,
      image_mono ball_subset_closedBall (hU _ (hGt _ ⟨h1I, hI⟩) (hdU 1 h1I _ hI
        (abs_le.2 ⟨by linarith, by linarith [min_le_left d ε]⟩)))⟩
  obtain ⟨e₂, he₂, hxe₂⟩ : ∃ e₂ ∈ Ico (3 - ε) 3, x e₂ ∈ q₀ '' closedBall 0 (r / 4) := by
    obtain ⟨d, hd, hdU⟩ := exists_tube_of_const hG (r₀ := 3) (right_mem_Icc.2 (by norm_num))
      hUo fun s hs => (hGend s hs).2.symm ▸ hU0
    have hd' : 0 < min d ε := lt_min hd hε
    have hI : 3 - min d ε ∈ Icc (-1 : ℝ) 3 := ⟨by linarith [min_le_right d ε], by linarith⟩
    refine ⟨3 - min d ε, ⟨by linarith [min_le_right d ε], by linarith⟩,
      image_mono ball_subset_closedBall (hU _ (hGt _ ⟨h1I, hI⟩) (hdU 1 h1I _ hI
        (abs_le.2 ⟨by linarith [min_le_left d ε], by linarith⟩)))⟩
  have he : e₀ < e₂ := by linarith [he₀.2, he₂.1]
  have heI : Icc e₀ e₂ ⊆ Ioo (-1 : ℝ) 3 := fun u hu =>
    ⟨by linarith [he₀.1, hu.1], by linarith [he₂.2, hu.2]⟩
  have hxI := hx.mono (heI.trans Ioo_subset_Icc_self)
  have hxt : ∀ u ∈ Icc e₀ e₂, h (x u) = T := fun u hu =>
    hGt _ ⟨h1I, Ioo_subset_Icc_self (heI hu)⟩
  have hxinj : InjOn x (Icc e₀ e₂) := hGinj.mono (heI.trans Ioo_subset_Ico_self)
  -- the neighbourhood of the loop
  obtain ⟨hWo, -, hWm, hWm'⟩ := hq₀.preimage_ball_spec hr
  set V : Set (M × M) := {z | z.2 ≠ p ∧
    (z.1 ∉ q₀ '' closedBall 0 (r / 2) ∨ z.2 ∈ O₀ ∩ Q₀ ⁻¹' ball 0 r)}
  have hV : IsOpen V := (isOpen_ne.preimage continuous_snd).inter
    (((hq₀.isCompact_image (by linarith)).isClosed.isOpen_compl.preimage continuous_fst).union
      (hWo.preimage continuous_snd))
  obtain ⟨N, τ, F, hN, hxN, hτ, hτI, hτx, hF, hF0, hF1, hFt, hFV⟩ :=
    exists_pullback_to_path hh hΘs hΘ he.le hxI hxt hxinj hV fun u hu => by
      refine ⟨hGoff 1 h1I u (heI hu), ?_⟩
      rw [or_iff_not_imp_left, not_not]
      rintro ⟨z, hz, hze⟩
      show x u ∈ _
      rw [← show q₀ z = x u from hze]
      exact hWm' z (closedBall_subset_ball (by linarith) hz)
        (closedBall_subset_ball (half_lt_self hr) hz)
  -- the foot of a point near the corner is near an end
  have hnear : ∀ y ∈ N, y ∈ q₀ '' closedBall 0 (r / 2) → τ y < -1 + ε ∨ 3 - ε < τ y := by
    intro y hy hyB
    by_contra! hn
    refine hxr _ hn (image_mono ball_subset_closedBall ?_)
    show x (τ y) ∈ _
    rw [show x (τ y) = F (1, y) from (hF1 y hy).symm]
    exact hWm _ (hFt 1 h1I y hy) ((hFV 1 h1I y hy).2.resolve_left fun hn' => hn' hyB)
  obtain ⟨D, i₀, i₂, hDs, hper, hDt, hDv, hDinj, hD1, hi₀, hi, hi₂, hDN, hDB₀, hDB₂, hτ₀, hτ₂⟩ :=
    exists_levelLoop hh hreg hq₀ he hxI hxt hxinj hN hxN hr hrR hxe₀ hxe₂ hτ (m := 1)
      (by rw [hτx _ (left_mem_Icc.2 he.le)]; linarith [he₀.2])
      (by rw [hτx _ (right_mem_Icc.2 he.le)]; linarith [he₂.1])
      (fun y hy hyB h1 => by rcases hnear y hy hyB with h | h <;> linarith)
  have hDp : D (-1) = p := hD1.trans hc₀
  have hD3 : D 3 = p := by rw [show (3 : ℝ) = -1 + 4 by norm_num, hper, hDp]
  have hDne : ∀ u ∈ Ioo (-1 : ℝ) 3, D u ≠ p := fun u hu hue => by
    obtain ⟨k, hk⟩ := hDinj _ _ (hue.trans hDp.symm)
    have h1 : ((0 : ℤ) : ℝ) < -k ∧ (((-k : ℤ) : ℝ)) < ((1 : ℤ) : ℝ) := by
      push_cast
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨h2, h3⟩ : (0 : ℤ) < -k ∧ -k < (1 : ℤ) := ⟨by exact_mod_cast h1.1,
      by exact_mod_cast h1.2⟩
    omega
  -- the tracks
  set S : Set M := {y | h y = T ∧ y ≠ p}
  have hGS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc e₀ e₂, G (s, u) ∈ S := fun s hs u hu =>
    ⟨hGt _ ⟨hs, Ioo_subset_Icc_self (heI hu)⟩, hGoff s hs u (heI hu)⟩
  have hFS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ N, F (s, y) ∈ S := fun s hs y hy =>
    ⟨hFt s hs y hy, (hFV s hs y hy).1⟩
  have hES : ∀ {R : ℝ} {q : ℂ → M} {Q : M → ℂ} {O : Set M}, IsLevelDisc h T q Q O R →
      q 0 = p → ∀ z : ℂ, z.re < Real.log R → q (Complex.exp z) ∈ S := fun {R q Q O} hd hc z hz =>
    ⟨(hd.mem _ (hd.exp_mem hz)).1, fun hm => Complex.exp_ne_zero z
      (hd.injOn (hd.exp_mem hz) (mem_ball_self hd.pos) (hm.trans hc.symm))⟩
  have hYc : ∀ y ∈ N, ∀ e ∈ Icc e₀ e₂,
      ContinuousOn (fun s => pullTrack G τ F s e y) (Icc 0 3) := fun y hy e he' =>
    (continuousOn_pullTrack hG hτ (heI.trans Ioo_subset_Icc_self) hτI hF hF1
      (isClosed_Icc.prod (isClosed_singleton (x := (0 : ℝ)))) continuous_fst continuous_const
      continuousOn_const fun p hp => ⟨hp.1, he', hy⟩).comp (f := fun s : ℝ => (s, (0 : ℝ)))
      (by fun_prop) fun s hs => ⟨hs, rfl⟩
  have hYS : ∀ y ∈ N, ∀ e ∈ Icc e₀ e₂, ∀ s ∈ Icc (0 : ℝ) 3, pullTrack G τ F s e y ∈ S :=
    fun y hy e he' s hs =>
      pullTrack_spec (P := fun z => z ∈ S) hGS hτI (fun s hs => hFS s hs y hy) hs he'
  have hY₀ : ∀ y ∈ N, y ∈ q₀ '' closedBall 0 (r / 2) → τ y < 1 → ∀ s ∈ Icc (0 : ℝ) 3,
      pullTrack G τ F s e₀ y ∈ q₀ '' ball 0 R₀ := fun y hy hyB hty s hs => by
    have hty' : τ y < -1 + ε := (hnear y hy hyB).resolve_right fun h' => by linarith
    rw [pullTrack]
    split_ifs with h1 h2
    · exact htube₀ _ ⟨hs.1, h1⟩ _ ⟨he₀.1.le, he₀.2⟩
    · exact htube₀ _ h1I _ (middle_mem_Icc ⟨(not_le.1 h1).le, h2⟩ ⟨he₀.1.le, he₀.2⟩
        ⟨by linarith [(hτI y).1, he₀.1], hty'.le⟩)
    · have hs' : 3 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [not_le.1 h2]⟩
      exact image_mono (ball_subset_ball hrR.le)
        (hWm _ (hFt _ hs' y hy) ((hFV _ hs' y hy).2.resolve_left fun hn => hn hyB))
  have hY₂ : ∀ y ∈ N, y ∈ q₀ '' closedBall 0 (r / 2) → 1 < τ y → ∀ s ∈ Icc (0 : ℝ) 3,
      pullTrack G τ F s e₂ y ∈ q₂ '' ball 0 R₂ := fun y hy hyB hty s hs => by
    have hty' : 3 - ε < τ y := (hnear y hy hyB).resolve_left fun h' => by linarith
    rw [pullTrack]
    split_ifs with h1 h2
    · exact htube₂ _ ⟨hs.1, h1⟩ _ ⟨he₂.1, he₂.2.le⟩
    · exact htube₂ _ h1I _ (middle_mem_Icc ⟨(not_le.1 h1).le, h2⟩ ⟨he₂.1, he₂.2.le⟩
        ⟨hty'.le, by linarith [(hτI y).2, he₂.2]⟩)
    · have hs' : 3 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [not_le.1 h2]⟩
      exact hsub (image_mono (ball_subset_ball hrR.le)
        (hWm _ (hFt _ hs' y hy) ((hFV _ hs' y hy).2.resolve_left fun hn => hn hyB)))
  have hlog : ∀ {R d : ℝ}, 0 < d → d < R → (Real.log d : ℂ).re < Real.log R ∧
      Complex.exp (Real.log d : ℂ) = (d : ℂ) := fun hd hlt =>
    ⟨by rw [Complex.ofReal_re]; exact Real.log_lt_log hd hlt,
      by rw [← Complex.ofReal_exp, Real.exp_log hd]⟩
  have hd₀ : 0 < e₀ + 1 ∧ e₀ + 1 ≤ η := ⟨by linarith [he₀.1], by linarith [he₀.2]⟩
  have hd₂ : 0 < 3 - e₂ ∧ 3 - e₂ ≤ η := ⟨by linarith [he₂.2], by linarith [he₂.1]⟩
  have hy₀N : D i₀ ∈ N := hDN _ (left_mem_Icc.2 hi.le)
  have hy₂N : D i₂ ∈ N := hDN _ (right_mem_Icc.2 hi.le)
  have hy₀B : D i₀ ∈ q₀ '' closedBall 0 (r / 2) :=
    image_mono ball_subset_closedBall (hDB₀ _ (right_mem_Icc.2 hi₀.le))
  have hy₂B : D i₂ ∈ q₀ '' closedBall 0 (r / 2) :=
    image_mono ball_subset_closedBall (hDB₂ _ (left_mem_Icc.2 hi₂.le))
  obtain ⟨L₀, hL₀, hL₀0, hL₀P⟩ := hq₀.exists_log_track three_pos
    (hYc _ hy₀N _ (left_mem_Icc.2 he.le))
    (fun s hs => ⟨hY₀ _ hy₀N hy₀B hτ₀ s hs,
      hc₀.symm ▸ (hYS _ hy₀N _ (left_mem_Icc.2 he.le) s hs).2⟩)
    (L₀ := (Real.log (e₀ + 1) : ℂ)) (hlog hd₀.1 (hd₀.2.trans_lt hηR₀)).1 (by
      rw [pullTrack_zero, (hlog hd₀.1 (hd₀.2.trans_lt hηR₀)).2, hq₀W _ ⟨hd₀.1.le, hd₀.2⟩,
        ← hGl _ ⟨by linarith [he₀.1], by linarith [he₀.2]⟩]
      congr 2
      ring)
  obtain ⟨L₂, hL₂, hL₂0, hL₂P⟩ := hq₂.exists_log_track three_pos
    (hYc _ hy₂N _ (right_mem_Icc.2 he.le))
    (fun s hs => ⟨hY₂ _ hy₂N hy₂B hτ₂ s hs,
      hc₂.symm ▸ (hYS _ hy₂N _ (right_mem_Icc.2 he.le) s hs).2⟩)
    (L₀ := (Real.log (3 - e₂) : ℂ)) (hlog hd₂.1 (hd₂.2.trans_lt hηR₂)).1 (by
      rw [pullTrack_zero, (hlog hd₂.1 (hd₂.2.trans_lt hηR₂)).2, hq₂W _ ⟨hd₂.1.le, hd₂.2⟩,
        ← hGr _ ⟨by linarith [he₂.1], by linarith [he₂.2]⟩]
      congr 2
      ring)
  have h3 : (3 : ℝ) ∈ Icc (0 : ℝ) 3 := right_mem_Icc.2 zero_le_three
  -- the turned ends
  have hDs' : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun x => D (f x) :=
    fun hf => hDs.comp hf.contMDiff
  obtain ⟨E₀, ζ₀, Λa, hE₀s, hζ₀, hζ₀i, -, hE₀t, hE₀1, hE₀D, hE₀z, hE₀p, hE₀l, hE₀inj, hE₀v,
    hΛa, hΛai, hΛav, hΛaim⟩ := hq₀.exists_turned_end (D := fun x => D (-1 + x))
      (hDs' (contDiff_const.add contDiff_id)) (fun x => hDt _)
      (by
        rw [curveVelocity_comp (hDs.mdifferentiableAt (by simp))
          ((hasDerivAt_id' (0 : ℝ)).const_add (-1))]
        exact hDv _)
      (by simp [hD1]) (i := i₀ + 1) (by linarith)
      (fun x hx => image_mono (ball_subset_ball (by linarith))
        (hDB₀ _ ⟨by linarith [hx.1], by linarith [hx.2]⟩))
      (fun x hx => hc₀.symm ▸ hDne _ ⟨by linarith [hx.1], by linarith [hx.2]⟩) (L := L₀ 3) (by
        obtain ⟨hre, hP⟩ := hL₀P 3 h3
        rw [pullTrack_three, hF0 _ hy₀N (hDt _)] at hP
        rw [show -1 + (i₀ + 1) = i₀ by ring, hP, hq₀.left_inv _ (hq₀.exp_mem hre)])
  obtain ⟨E₂, ζ₂, Λb, hE₂s, hζ₂, hζ₂i, -, hE₂t, hE₂1, hE₂D, hE₂z, hE₂p, hE₂l, hE₂inj, hE₂v,
    hΛb, hΛbi, hΛbv, hΛbim⟩ := hq₂.exists_turned_end (D := fun x => D (3 - x))
      (hDs' (contDiff_const.sub contDiff_id)) (fun x => hDt _)
      (by
        rw [curveVelocity_comp (hDs.mdifferentiableAt (by simp))
          ((hasDerivAt_id' (0 : ℝ)).const_sub 3), show (-1 : ℝ) = (-1 : ℝ) • (1 : ℝ) by simp]
        exact ne_of_eq_of_ne (map_smul _ _ _) (smul_ne_zero (by norm_num) (hDv _)))
      (by simp [hD3, hc₂]) (i := 3 - i₂) (by linarith)
      (fun x hx => hsub (image_mono (ball_subset_ball (by linarith))
        (hDB₂ _ ⟨by linarith [hx.2], by linarith [hx.1]⟩)))
      (fun x hx => hc₂.symm ▸ hDne _ ⟨by linarith [hx.2], by linarith [hx.1]⟩) (L := L₂ 3) (by
        obtain ⟨hre, hP⟩ := hL₂P 3 h3
        rw [pullTrack_three, hF0 _ hy₂N (hDt _)] at hP
        rw [show 3 - (3 - i₂) = i₂ by ring, hP, hq₂.left_inv _ (hq₂.exp_mem hre)])
  set μ := (i₀ + i₂) / 2
  set Tw : ℝ × ℝ → M := fun z => if z.2 < μ then E₀ (z.1, z.2 + 1) else E₂ (z.1, 3 - z.2)
  have hTwm : ∀ s u, u ∈ Icc i₀ i₂ → E₀ (s, u + 1) = D u ∧ E₂ (s, 3 - u) = D u := fun s u hu =>
    ⟨by rw [hE₀D s _ (le_abs.2 (Or.inl (by linarith [hu.1])))]; congr 1; ring,
      by rw [hE₂D s _ (le_abs.2 (Or.inl (by linarith [hu.2])))]; congr 1; ring⟩
  have hTw₀ : ∀ s u, u ≤ i₂ → Tw (s, u) = E₀ (s, u + 1) := fun s u hu => by
    simp only [Tw]
    split_ifs with h1
    · rfl
    · have hu' : u ∈ Icc i₀ i₂ := ⟨by simp only [μ] at h1; linarith [not_lt.1 h1], hu⟩
      rw [(hTwm s u hu').1, (hTwm s u hu').2]
  have hTw₂ : ∀ s u, i₀ ≤ u → Tw (s, u) = E₂ (s, 3 - u) := fun s u hu => by
    simp only [Tw]
    split_ifs with h1
    · have hu' : u ∈ Icc i₀ i₂ := ⟨hu, by simp only [μ] at h1; linarith⟩
      rw [(hTwm s u hu').1, (hTwm s u hu').2]
    · rfl
  have hTwD : ∀ s, ∀ u ∈ Icc i₀ i₂, Tw (s, u) = D u := fun s u hu =>
    (hTw₀ s u hu.2).trans (hTwm s u hu).1
  have hTws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ Tw := fun z => by
    rcases lt_or_ge z.2 i₂ with h1 | h1
    · refine ((hE₀s.comp (contDiff_fst.prodMk
        (contDiff_snd.add (contDiff_const (c := (1 : ℝ))))).contMDiff)
        z).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
        (show z ∈ {z : ℝ × ℝ | z.2 < i₂} from h1)] with w hw
      exact hTw₀ w.1 w.2 (le_of_lt hw)
    · refine ((hE₂s.comp (contDiff_fst.prodMk
        ((contDiff_const (c := (3 : ℝ))).sub contDiff_snd)).contMDiff)
        z).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (show z ∈ {z : ℝ × ℝ | i₀ < z.2} from hi.trans_le h1)] with w hw
      exact hTw₂ w.1 w.2 (le_of_lt hw)
  obtain ⟨ℓ, hℓ, hℓ1, hℓη, hℓ₀, hℓ₂, hℓe₀, hℓe₂⟩ : ∃ ℓ > 0, ℓ < 1 ∧ ℓ ≤ η ∧ ℓ ≤ ζ₀ ∧ ℓ ≤ ζ₂ ∧
      ℓ ≤ e₀ + 1 ∧ ℓ ≤ 3 - e₂ :=
    ⟨min (min ζ₀ ζ₂) (min (e₀ + 1) (3 - e₂)), lt_min (lt_min hζ₀ hζ₂) (lt_min hd₀.1 hd₂.1),
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith [he₀.2]),
      ((min_le_right _ _).trans (min_le_left _ _)).trans hd₀.2,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hℓi₀ : -1 + ℓ ≤ i₀ := by linarith
  have hℓi₂ : i₂ ≤ 3 - ℓ := by linarith
  set C : ℝ → M := fun u => Tw (0, u)
  have hCp : ∀ s, ∀ u ∈ Ioo (-1 : ℝ) 3, Tw (s, u) ≠ p := fun s u hu => by
    rcases le_or_gt u i₀ with h1 | h1
    · rw [hTw₀ s u (by linarith)]
      exact hc₀ ▸ hE₀p s _ ⟨by linarith [hu.1], by linarith⟩
    rcases le_or_gt i₂ u with h2 | h2
    · rw [hTw₂ s u h1.le]
      exact hc₂ ▸ hE₂p s _ ⟨by linarith [hu.2], by linarith⟩
    · rw [hTwD s u ⟨h1.le, h2.le⟩]
      exact hDne u hu
  have hC₀ : ∀ u ∈ Icc (-1 : ℝ) (-1 + ℓ), C u = q₀ ((u + 1 : ℝ) : ℂ) := fun u hu => by
    show Tw (0, u) = _
    rw [hTw₀ 0 u (by linarith [hu.2]), hE₀l _ ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  have hC₂ : ∀ u ∈ Icc (3 - ℓ) 3, C u = q₂ ((3 - u : ℝ) : ℂ) := fun u hu => by
    show Tw (0, u) = _
    rw [hTw₂ 0 u (by linarith [hu.1]), hE₂l _ ⟨by linarith [hu.2], by linarith [hu.1]⟩]
  have hCW : ∀ u ∈ Icc (-1 : ℝ) (-1 + ℓ), C u = W u := fun u hu => by
    rw [hC₀ u hu, hq₀W _ ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    simp
  have hCW' : ∀ u ∈ Icc (1 - ℓ) 1, C (2 + u) = W' u := fun u hu => by
    rw [hC₂ _ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      hq₂W _ ⟨by linarith [hu.2], by linarith [hu.1]⟩]
    congr 1
    ring
  -- the moving middle
  set m : ℝ → ℝ := fun s => 3 * min (2 * s) 1
  have hmI : ∀ s ∈ Icc (0 : ℝ) 1, m s ∈ Icc (0 : ℝ) 3 := fun s hs => by
    constructor <;> simp only [m]
    · have := le_min (by linarith [hs.1] : (0 : ℝ) ≤ 2 * s) zero_le_one
      linarith
    · linarith [min_le_right (2 * s) 1]
  have hiI : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) * i₀ + u * i₂ ∈ Icc i₀ i₂ := fun u hu =>
    segment_mem_Icc hi.le hu
  set g : ℝ × ℝ → M := fun z =>
    pullTrack G τ F (m z.1) ((1 - z.2) * e₀ + z.2 * e₂) (D ((1 - z.2) * i₀ + z.2 * i₂))
  have hgc : ContinuousOn g (Icc 0 1 ×ˢ Icc 0 1) :=
    continuousOn_pullTrack hG hτ (heI.trans Ioo_subset_Icc_self) hτI hF hF1
      (isClosed_Icc.prod isClosed_Icc) (by fun_prop) (by fun_prop)
      (hDs.continuous.comp_continuousOn (by fun_prop))
      fun z hz => ⟨hmI _ hz.1, segment_mem_Icc he.le hz.2, hDN _ (hiI _ hz.2)⟩
  obtain ⟨H, hH, hHS, hH0, hH1, hHend⟩ :=
    homotopicWithin_radial hq₀ hq₂ (S := S) (hES hq₀ hc₀) (hES hq₂ hc₂)
      (P := fun r => G (0, r)) (C := C) (c₀ := -1) (c₂ := 3) (w₀ := i₀) (w₂ := i₂) (κ := ℓ)
      (g := g) (χ := fun u => u) (Λ₀ := fun u => Λa (u + 1)) (Λ₂ := fun u => Λb (3 - u))
      hℓ le_rfl he hi.le hℓe₀ hℓe₂ (hd₀.2.trans_lt hηR₀) (hd₂.2.trans_lt hηR₂) hℓi₀ hℓi₂
      (hG.comp (by fun_prop) fun r hr => ⟨h0I, by linarith [hr.1], by linarith [hr.2]⟩)
      (fun r hr => ⟨hGt _ ⟨h0I, by linarith [hr.1], by linarith [hr.2]⟩,
        hGoff 0 h0I r ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩)
      (fun r hr => by
        rw [hq₀W _ ⟨by linarith [hr.1], by linarith [hr.2]⟩,
          ← hGl _ ⟨by linarith [hr.1], by linarith [hr.2, he₀.2]⟩]
        simp)
      (fun r hr => by
        rw [hq₂W _ ⟨by linarith [hr.2], by linarith [hr.1]⟩,
          ← hGr _ ⟨by linarith [hr.1, he₂.1], by linarith [hr.2]⟩]
        congr 2
        ring)
      (hTws.continuous.comp (by fun_prop)).continuousOn
      (fun u hu => ⟨(show h (Tw (0, u)) = T by
        rcases le_or_gt u i₂ with h1 | h1
        · rw [hTw₀ 0 u h1]; exact hE₀t _
        · rw [hTw₂ 0 u (by linarith)]; exact hE₂t _),
        hCp 0 u ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩)
      hL₀ (fun s hs => (hL₀P s hs).1) hL₀0 hΛai.symm
      hL₂ (fun s hs => (hL₂P s hs).1) hL₂0 hΛbi.symm
      (hΛa.comp (by fun_prop) fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (fun u hu => by
        show Tw (0, u) = _ ∧ _
        rw [hTw₀ 0 u (by linarith [hu.2])]
        exact hΛav _ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (fun u hu => by rw [hC₀ u hu, sub_neg_eq_add])
      (fun u hu => hΛaim _ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (hΛb.comp (by fun_prop) fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      (fun u hu => by
        show Tw (0, u) = _ ∧ _
        rw [hTw₂ 0 u (by linarith [hu.1])]
        exact hΛbv _ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      hC₂ (fun u hu => hΛbim _ ⟨by linarith [hu.2], by linarith [hu.1]⟩) hgc
      (fun z hz => pullTrack_spec (P := fun z => z ∈ S) hGS hτI
        (fun s hs => hFS s hs _ (hDN _ (hiI _ hz.2))) (hmI _ hz.1) (segment_mem_Icc he.le hz.2))
      (fun u _ => by norm_num [g, m, pullTrack_zero])
      (fun u hu => by
        simp only [g]
        rw [show m 1 = 3 by norm_num [m], pullTrack_three, hF0 _ (hDN _ (hiI _ hu)) (hDt _)]
        exact (hTwD 0 _ (hiI u hu)).symm)
      (fun s hs => by rw [← (hL₀P _ (hmI s hs)).2]; simp [g, m])
      (fun s hs => by rw [← (hL₂P _ (hmI s hs)).2]; simp [g, m])
      continuousOn_id (fun u hu => hu) rfl rfl
  have hGC : ∀ u ∈ Icc (-1 : ℝ) 3, u ≤ -1 + ℓ ∨ 3 - ℓ ≤ u → G (0, u) = C u := by
    rintro u hu (h1 | h1)
    · rw [hCW u ⟨hu.1, h1⟩, hGl u ⟨hu.1, by linarith⟩]
    · have := hCW' (u - 2) ⟨by linarith, by linarith [hu.2]⟩
      rw [add_sub_cancel] at this
      rw [this, ← hGr (u - 2) ⟨by linarith, by linarith [hu.2]⟩, add_sub_cancel]
  set H' : ℝ × ℝ → M := fun z => if z.2 ∈ Icc (-1 + ℓ) (3 - ℓ) then H z else C z.2
  have hend' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 3, u ≤ -1 + ℓ ∨ 3 - ℓ ≤ u →
      H' (s, u) = C u := by
    intro s hs u hu hor
    by_cases hm : u ∈ Icc (-1 + ℓ) (3 - ℓ)
    · have h2 : u = -1 + ℓ ∨ u = 3 - ℓ := hor.imp (fun h1 => le_antisymm h1 hm.1) fun h1 =>
        le_antisymm hm.2 h1
      simp only [H', if_pos hm]
      rw [← hGC u hu hor]
      rcases h2 with rfl | rfl
      exacts [(hHend s hs).1, (hHend s hs).2]
    · simp only [H', if_neg hm]
  have h0eq : ∀ u ∈ Icc (-1 : ℝ) 3, H' (0, u) = G (0, u) := fun u hu => by
    by_cases hm : u ∈ Icc (-1 + ℓ) (3 - ℓ)
    · simp only [H', if_pos hm, hH0 u hm]
    · simp only [H', if_neg hm]
      refine (hGC u hu ?_).symm
      rw [mem_Icc, not_and_or, not_le, not_le] at hm
      exact hm.imp le_of_lt le_of_lt
  have hvel : ∀ {E : ℝ × ℝ → M} {f : ℝ → ℝ} {f' u s : ℝ}, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ E →
      HasDerivAt f f' u → f' ≠ 0 → (fun t => Tw (s, t)) =ᶠ[𝓝 u] (fun t => E (s, f t)) →
      curveVelocity (fun r => E (s, r)) (f u) ≠ 0 → curveVelocity (fun t => Tw (s, t)) u ≠ 0 :=
    fun {E f f' u s} hE hf hf' hev h0 => by
      rw [curveVelocity_congr hev, curveVelocity_comp (Φ := fun r => E (s, r)) (k := f)
        ((hE.comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp)) hf,
        show f' = f' • (1 : ℝ) by simp]
      exact ne_of_eq_of_ne (map_smul _ _ _) (smul_ne_zero hf' h0)
  refine ⟨D, Tw, ℓ, H', hℓ, hℓ1, hDs, hper, hDt, hDv, hDinj, hTws, fun z => ?_, fun u => ?_,
    fun s => ?_, hCp, fun s => ⟨?_, ?_⟩, fun s u hu => ?_, hCW, hCW', ?_, fun z hz => ?_,
    fun u hu => (h0eq u ⟨hu.1, by linarith [hu.2]⟩).trans (hGl u hu),
    fun u hu => (h0eq _ ⟨by linarith [hu.1], by linarith [hu.2]⟩).trans (hGr u hu),
    fun u hu => ?_, fun s hs u hu hor => hend' s hs u hu hor, fun s hs u hu => ?_⟩
  · rcases le_or_gt z.2 i₂ with h1 | h1
    · rw [show Tw z = _ from hTw₀ z.1 z.2 h1]; exact hE₀t _
    · rw [show Tw z = _ from hTw₂ z.1 z.2 (by linarith)]; exact hE₂t _
  · rcases le_or_gt u i₂ with h1 | h1
    · rw [hTw₀ 1 u h1, hE₀1]; congr 1; ring
    · rw [hTw₂ 1 u (by linarith), hE₂1]; congr 1; ring
  · constructor
    · rw [hTw₀ s _ (by linarith), neg_add_cancel, hE₀z, hc₀]
    · rw [hTw₂ s _ (by linarith), sub_self, hE₂z, hc₂]
  · intro u hu v hv he'
    simp only [hTw₀ s u (by linarith [hu.2]), hTw₀ s v (by linarith [hv.2])] at he'
    exact add_right_cancel (hE₀inj s ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [hv.1], by linarith [hv.2]⟩ he')
  · intro u hu v hv he'
    simp only [hTw₂ s u (by linarith [hu.1]), hTw₂ s v (by linarith [hv.1])] at he'
    exact sub_right_injective (hE₂inj s ⟨by linarith [hu.2], by linarith [hu.1]⟩
      ⟨by linarith [hv.2], by linarith [hv.1]⟩ he')
  · rcases hu with hu | hu
    · refine hvel (f := fun t => t + 1) hE₀s ((hasDerivAt_id' u).add_const 1) one_ne_zero
        (eventually_of_mem (Iio_mem_nhds (show u < i₂ by linarith [hu.2]))
          fun v hv => hTw₀ s v (le_of_lt hv))
        (hE₀v s _ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    · refine hvel (f := fun t => 3 - t) hE₂s ((hasDerivAt_id' u).const_sub 3) (by norm_num)
        (eventually_of_mem (Ioi_mem_nhds (show i₀ < u by linarith [hu.1]))
          fun v hv => hTw₂ s v (le_of_lt hv))
        (hE₂v s _ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  · set B₀ := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) (-1 + ℓ)
    set B₁ := Icc (0 : ℝ) 1 ×ˢ Icc (-1 + ℓ) (3 - ℓ)
    set B₂ := Icc (0 : ℝ) 1 ×ˢ Icc (3 - ℓ) 3
    have hC2 : ContinuousOn (fun z : ℝ × ℝ => C z.2) univ :=
      (hTws.continuous.comp (continuous_const.prodMk continuous_snd)).continuousOn
    have hcov : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 3 ⊆ B₀ ∪ B₁ ∪ B₂ := by
      rintro ⟨s, u⟩ ⟨hs, hu⟩
      rcases le_total u (-1 + ℓ) with h1 | h1
      · exact Or.inl (Or.inl ⟨hs, hu.1, h1⟩)
      rcases le_total u (3 - ℓ) with h2 | h2
      · exact Or.inl (Or.inr ⟨hs, h1, h2⟩)
      · exact Or.inr ⟨hs, h2, hu.2⟩
    have hc0 : IsClosed B₀ := isClosed_Icc.prod isClosed_Icc
    have hc1 : IsClosed B₁ := isClosed_Icc.prod isClosed_Icc
    refine ContinuousOn.mono ((ContinuousOn.union_of_isClosed ?_ ?_ hc0 hc1).union_of_isClosed
      ?_ (hc0.union hc1) (isClosed_Icc.prod isClosed_Icc)) hcov
    · exact (hC2.mono (subset_univ _)).congr fun z hz =>
        hend' z.1 hz.1 z.2 ⟨hz.2.1, by linarith [hz.2.2]⟩ (Or.inl hz.2.2)
    · exact hH.congr fun z hz => by simp only [H', if_pos hz.2]
    · exact (hC2.mono (subset_univ _)).congr fun z hz =>
        hend' z.1 hz.1 z.2 ⟨by linarith [hz.2.1], hz.2.2⟩ (Or.inr hz.2.1)
  · by_cases hm : z.2 ∈ Icc (-1 + ℓ) (3 - ℓ)
    · simp only [H', if_pos hm]
      exact (hHS (x := z) ⟨hz.1, hm⟩).1
    · simp only [H', if_neg hm, C]
      rcases le_or_gt z.2 i₂ with h1 | h1
      · rw [hTw₀ 0 z.2 h1]; exact hE₀t _
      · rw [hTw₂ 0 z.2 (by linarith)]; exact hE₂t _
  · by_cases hm : u ∈ Icc (-1 + ℓ) (3 - ℓ)
    · simpa only [H', if_pos hm, comp_apply] using hH1 u hm
    · simp only [H', if_neg hm, C]
  · by_cases hm : u ∈ Icc (-1 + ℓ) (3 - ℓ)
    · simp only [H', if_pos hm]
      exact (hHS (x := (s, u)) ⟨hs, hm⟩).2
    · simp only [H', if_neg hm]
      exact hCp 0 u hu

end Manifold3.SeifertIsotopy
