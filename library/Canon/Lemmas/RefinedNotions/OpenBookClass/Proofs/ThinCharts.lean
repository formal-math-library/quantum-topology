/-
Charts of the surface of a book in which thin circles are lines.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.BandCharts
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinBook
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.SmoothFamily

/-!
# Charts at thin circles

Thin arcs over the tunnels of a book make circles with their mirror images.  Where the arcs pass
other tunnels and at their ends these circles are lines in charts of the surface.

## Main results

* `RefinedNotions.OpenBookClass.exists_chart_of_leg`: charts on the sides of tunnels.
* `RefinedNotions.OpenBookClass.exists_chart_of_end`: charts at the ends of the arcs.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis HeegaardFloer
open FloerAnalysis.Surgery hiding endHeight
open FarFloer.LensSpace
open FurtherProofs.ContactClass FurtherProofs.ContactClass.BookFrame
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

section Arcs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {T : Knot.Tube K} {θ : M → ℂ} {H : ℝ → M ≃ₜ M}
  {G : Fin d → ℝ × ℝ → M} {b δ R : ℝ} {a : Fin d × Bool → ℝ → ℝ} {g : Fin d → ℝ → ℝ}
  (h : IsPageTunnels θ H T G)
  (ha : ∀ (k : Fin d × Bool) x, G k.1 (x, endHeight k.2) = rimPoint T (a k x, 0))
  (hD : IsLegData b δ R a g)
include h ha hD

/-- The points of a leg on the side of a tunnel that it passes. -/
theorem thinArc_eq_of_mem {i j : Fin d} {k k' : Bool} {r y : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hy : y ∈ Icc (1 : ℝ) 2) {u : Circle} (h1 : r * (u : ℂ).re = R * Real.cos (g i (endHeight k)))
    (h2 : a (j, k') (r * (u : ℂ).im) = a (i, k) (R * Real.sin (g i (endHeight k))) +
      (hairpinEnd b δ (a (i, k) 0) - a (i, k) (R * Real.sin (g i (endHeight k)))) * (y - 1)) :
    thinArc T H G b δ R a g i (endHeight k * y) =
      pageTunnel H G j (sidePoint (endHeight k' * r) u) := by
  have h3 : thinLeg b δ R a g (i, k) y = (a (j, k') (r * (u : ℂ).im),
      Real.arctan (r * (u : ℂ).re)) := by
    rw [thinLeg, unitClamp_of_one_le hy.1, unitClamp_of_mem ⟨by linarith [hy.1],
      by linarith [hy.2]⟩, unitClamp_of_nonpos (by linarith [hy.2]), sub_zero, mul_one, h1, h2]
    simp only [footPoint, mul_one]
  rw [thinArc_eq h ha hD (i, k) (one_pos.trans_le hy.1), h3, rimPoint_arctan h ha (j, k'),
    foldFeet_pageTunnel h j (by cases k' <;> simp [endHeight]),
    foldFoot_eq_sidePoint hr u (by simp) (by simp) (by cases k' <;> simp [endHeight])]
  simp only [Matrix.cons_val, mul_comm r]

/-- **Near the end of a leg the arcs are a line** across the page. -/
theorem eventually_exists_thinArc_eq_iff (hfeet : ∀ p : ℝ × ℝ, |p.1 - b| ≤ 2 * δ →
      rimPoint T p ∉ ⋃ i, pageTunnel H G i '' closedFeet) (k : Fin d × Bool) :
    ∀ᶠ q in 𝓝 (hairpinEnd b δ (a k 0), (0 : ℝ)), (∃ i, ∃ t ∈ Icc (-3 : ℝ) 3,
      thinArc T H G b δ R a g i t = rimPoint T (q.1, |q.2|)) ↔ q.1 = hairpinEnd b δ (a k 0) := by
  have hδ := hD.pos
  have hE := hD.hairpinEnd_mem
  have hu : ∀ k, 0 < (footPoint R a g k 1).2 := fun k => hD.footPoint_snd_pos k (by simp)
  have c1 : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) (hairpinEnd b δ (a k 0), 0) := continuousAt_fst
  have c2 : ContinuousAt (fun q : ℝ × ℝ => |q.2|) (hairpinEnd b δ (a k 0), 0) :=
    continuousAt_snd.abs
  have f3 : ∀ k', ∀ᶠ q in 𝓝 (hairpinEnd b δ (a k 0), (0 : ℝ)),
      q.1 = hairpinEnd b δ (a k' 0) → q.1 = hairpinEnd b δ (a k 0) := fun k' => by
    by_cases he : hairpinEnd b δ (a k 0) = hairpinEnd b δ (a k' 0)
    · exact .of_forall fun q hq => hq.trans he.symm
    · filter_upwards [c1.eventually_ne he] with q hq hq' using absurd hq' hq
  filter_upwards [c1.eventually (isOpen_Ioo.mem_nhds (hE k)), eventually_all.2 f3,
    eventually_all.2 fun k => c2.eventually (gt_mem_nhds (abs_zero.trans_lt (hu k)))]
    with q h1 h3 h2
  have hoff := hfeet (q.1, |q.2|) (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩)
  constructor
  · rintro ⟨i, t, ht, e⟩
    obtain ⟨κ, y, hy, rfl⟩ := exists_endHeight_mul (by
      rintro rfl
      rw [thinArc, if_pos (by simp), mul_zero] at e
      simpa [sidePoint_two] using abs_eq_one_of_eq_rimPoint h e) ht
    rw [thinArc_eq h ha hD (i, κ) hy.1, ← foldFeet_of_notMem hoff] at e
    have h4 := foldFeet_injective h (snd_thinLeg_mem hD hfeet (i, κ) hy) (absurd · hoff) e
    obtain ⟨h5, ⟨x, hx, h6⟩, h7, h8⟩ := hD.thinLeg_mem (k := (i, κ)) (Ioc_subset_Icc_self hy)
    have h9 := h2 (i, κ)
    have h10 : (footPoint R a g (i, κ) 1).2 ≤ π :=
      (Real.arctan_lt_pi_div_two _).le.trans (half_le_self Real.pi_pos.le)
    have hp := neg_lt_zero.2 Real.pi_pos
    have h11 := rimPoint_injective (b := b) (p' := (q.1, |q.2|))
      ⟨(hE _).1.le.trans h5, h6.trans_lt ((hD.mem _ x hx).2.trans (by linarith))⟩
      ⟨h1.1.le, h1.2.trans (by linarith [(hD.mem k 0 (by simp)).1, (hD.mem k 0 (by simp)).2])⟩
      ⟨hp.trans_le h8, h7.trans h10⟩ ⟨hp.trans_le (abs_nonneg q.2), h9.le.trans h10⟩ h4
    rcases thinLeg_cases (b := b) (δ := δ) (R := R) (a := a) (g := g) (k := (i, κ))
      (Ioc_subset_Icc_self hy) with ⟨h12, e'⟩ | ⟨-, -, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at h11
    · have h13 := (hD.mem (i, κ) _ (hD.mul_sin_mem (i, κ) ⟨hy.1.le, h12⟩)).1
      exact absurd (h13.trans ((congrArg Prod.fst h11).trans_lt h1.2)) (not_lt.2 (by linarith))
    · exact absurd (congrArg Prod.snd h11) h9.ne'
    · exact h3 (i, κ) (congrArg Prod.fst h11).symm
  · intro e
    have h4 := div_nonneg (abs_nonneg q.2) (hu k).le
    have h5 := (div_lt_one (hu k)).2 (h2 k)
    obtain ⟨y, hy⟩ : ∃ y, y = 3 - |q.2| / (footPoint R a g k 1).2 := ⟨_, rfl⟩
    have h6 : y ∈ Ioc (2 : ℝ) 3 := ⟨by linarith, by linarith⟩
    have hk : |endHeight k.2| = 1 := by cases k.2 <;> simp [endHeight]
    have hy0 : 0 < y := two_pos.trans h6.1
    refine ⟨k.1, endHeight k.2 * y, abs_le.1 ?_, ?_⟩
    · rw [abs_mul, hk, one_mul, abs_of_pos hy0]
      exact h6.2
    · rw [thinArc_eq h ha hD k hy0, ← foldFeet_of_notMem hoff]
      rcases thinLeg_cases (b := b) (δ := δ) (R := R) (a := a) (g := g) (k := k)
        ⟨hy0.le, h6.2⟩ with ⟨h7, -⟩ | ⟨-, h7, -⟩ | ⟨-, e'⟩
      · linarith [h6.1]
      · linarith [h6.1]
      · rw [e', e, hy, sub_sub_cancel, mul_div_cancel₀ _ (hu k).ne']

end Arcs

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {δ : ℝ} {σ : ℝ × ℝ → ℝ} (hT : IsTubeFrame (backTube B.tube) B.tunnel B.inclusion F B.place δ σ)
  {R : ℝ} {a : Fin B.number × Bool → ℝ → ℝ} {g : Fin B.number → ℝ → ℝ}
  (ha : ∀ (k : Fin B.number × Bool) x, B.strip k.1 (x, endHeight k.2) = rimPoint B.tube (a k x, 0))
  (hD : IsLegData (B.place + δ / 32) (15 / 32 * δ) R a g)
  {c : Fin B.number → Circle → B.Surface} {γ : Fin B.number → ℝ → B.Surface}
  (hγ : ∀ j, ∀ t ∈ Icc (-3 : ℝ) 3, B.inclusion (γ j t) =
    thinArc B.tube B.turn B.strip (B.place + δ / 32) (15 / 32 * δ) R a g j t)
  (hc : ∀ j p, p ∈ range (c j) ↔ p ∈ γ j '' Icc (-3) 3 ∨
    ∃ t ∈ Icc (-3 : ℝ) 3, B.inclusion p = mirror ρ B.turn (B.inclusion (γ j t)))
include hT ha hD hγ hc

/-- A point of the surface is on a thin circle if its copy over the page is on an arc. -/
theorem mem_iUnion_iff_of_pageAngle {p : B.Surface} {x : X.carrier}
    (hp : pageAngle ρ (B.inclusion p) ≠ π)
    (hx : x = B.inclusion p ∨ x = mirror ρ B.turn (B.inclusion p)) (h0 : 0 ≤ pageAngle ρ x) :
    p ∈ ⋃ i, range (c i) ↔ ∃ i, ∃ t ∈ Icc (-3 : ℝ) 3,
      thinArc B.tube B.turn B.strip (B.place + δ / 32) (15 / 32 * δ) R a g i t = x := by
  have h := B.isPageTunnels
  have hm := fun q => pageAngle_mirror h (x := B.inclusion q) (B.isCollar.mem_complement _)
  have hang : ∀ j, ∀ t ∈ Icc (-3 : ℝ) 3, pageAngle ρ (B.inclusion (γ j t)) ∈ Ico 0 π :=
    fun j t ht => by
      have h1 := pageAngle_thinArc h ha hD (notMem_feet_of_abs_le hT) j
      rw [hγ j t ht]
      rcases (abs_le.2 ht).lt_or_eq with h2 | h2
      · exact Ioo_subset_Ico_self (h1.1 t (abs_lt.1 h2))
      · rw [h1.2 t h2]
        exact ⟨le_rfl, Real.pi_pos⟩
  have hflat : ∀ j, ∀ t ∈ Icc (-3 : ℝ) 3, pageAngle ρ (B.inclusion (γ j t)) ≤ 0 →
      mirror ρ B.turn (B.inclusion (γ j t)) = B.inclusion (γ j t) := fun j t ht h1 => by
    rw [mirror, h1.antisymm (hang j t ht).1, mul_zero]
    exact h.isPageTurn.2.1 _
  simp only [mem_iUnion, hc]
  constructor
  · rintro ⟨i, ⟨t, ht, rfl⟩ | ⟨t, ht, e⟩⟩ <;> refine ⟨i, t, ht, ?_⟩ <;> rw [← hγ i t ht]
    · rcases hx with rfl | rfl
      · rfl
      · rw [(hm _ (hang i t ht).2.ne).1] at h0
        rw [hflat i t ht (by linarith)]
    · have h1 := hm _ (hang i t ht).2.ne
      rcases hx with rfl | rfl
      · rw [e, h1.1] at h0
        rw [e, hflat i t ht (by linarith)]
      · rw [e, h1.2]
  · rintro ⟨i, t, ht, e⟩
    rw [← hγ i t ht] at e
    refine ⟨i, hx.imp (fun hx => ⟨t, ht, B.injective_inclusion (e.trans hx)⟩) fun hx => ⟨t, ht, ?_⟩⟩
    rw [e, hx, (hm p hp).2]

/-- **Charts at the ends of the arcs**, in which the last lower circle is a line across. -/
theorem exists_chart_of_end (hF : B.IsFrame F) {i : Fin B.number} {t : ℝ} (ht : |t| = 3) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B.Surface ℂ ∞, γ i t ∈ φ.source ∧
      (∀ᶠ y in 𝓝 (γ i t), y ∈ (⋃ i, range (c i)) ↔ (φ y).im = 0) ∧
      ∀ᶠ y in 𝓝 (γ i t), y ∈ range (F.lower (Fin.last B.number)) →
        (φ y).re = (φ (γ i t)).re := by
  have h := B.isPageTunnels
  have hfeet := notMem_feet_of_abs_le hT
  have hδ := hT.pos
  have hmem := abs_le.1 ht.le
  obtain ⟨k, y, hy, rfl⟩ := exists_endHeight_mul (by
    rintro rfl
    norm_num at ht) hmem
  have hk : |endHeight k| = 1 := by cases k <;> simp [endHeight]
  obtain rfl : y = 3 := by rwa [abs_mul, hk, one_mul, abs_of_pos hy.1] at ht
  have hE := hD.hairpinEnd_mem (i, k)
  have hnear := eventually_exists_thinArc_eq_iff h ha hD hfeet (i, k)
  have hγk := hγ i _ hmem
  rw [thinArc_eq h ha hD (i, k) hy.1, IsLegData.thinLeg_three, foldFeet_of_notMem (hfeet _ (abs_le.2
    ⟨by linarith [hE.1], by linarith [hE.2]⟩))] at hγk
  generalize hairpinEnd (B.place + δ / 32) (15 / 32 * δ) (a (i, k) 0) = E at hE hnear hγk
  -- the point in the band
  obtain ⟨τ, rfl⟩ : ∃ τ, B.place - δ * τ = E := ⟨(B.place - E) / δ, by field_simp; ring⟩
  have hτ : |τ| < 1 := abs_lt.2 ⟨by nlinarith [hE.2], by nlinarith [hE.1]⟩
  have hσ : Circle.exp (σ (0, τ)) = 1 := by
    have h1 := (hF.band_mem_last_iff hτ).2 Circle.exp_zero
    rwa [hF.mem_last_iff, hT.level_band _ hτ, B.backTube_eq_rimPoint, B.angle_rimPoint, neg_inj,
      Circle.coe_eq_one, Circle.exp_neg, inv_eq_one] at h1
  have hband : ∀ q : ℝ × ℝ, |q.2| < 1 → B.inclusion (F.band F.μ q) =
      rimPoint B.tube (B.place - δ * q.2, σ (0, τ) - σ q) := fun q hq => by
    rw [hT.level_band q hq, B.backTube_eq_rimPoint, rimPoint, rimPoint]
    simp only [sub_eq_add_neg (σ (0, τ)), Circle.exp_add, hσ, one_mul]
  have hx : F.band F.μ (0, τ) = γ i (endHeight k * 3) := B.injective_inclusion (by
    rw [hband _ hτ, hγk, sub_self])
  have hcont : Continuous fun q : ℝ × ℝ => (B.place - δ * q.2, σ (0, τ) - σ q) := by
    have := hT.contDiff_angle.continuous
    fun_prop
  have hlt : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, τ), |q.2| < 1 :=
    (continuous_snd.abs.tendsto (0, τ)).eventually (gt_mem_nhds hτ)
  obtain ⟨φ, hφ, hchart⟩ := exists_complexChart ((F.isBand F.μ).isLocalDiffeomorphAt (0, τ) hτ)
  rw [hx] at hφ hchart
  have h1 := hchart (⋃ i, range (c i)) (fun q => q.2 = τ) (by
    filter_upwards [hlt, (hcont.tendsto' (0, τ) _ (by simp)).eventually hnear,
      ((continuous_snd.comp hcont).abs.tendsto' (0, τ) 0 (by simp)).eventually
        (gt_mem_nhds Real.pi_pos)] with q h1 h2 h3
    have h4 := abs_lt.1 h3
    have h5 := pageAngle_rimPoint h (p := (B.place - δ * q.2, σ (0, τ) - σ q)) ⟨h4.1, h4.2.le⟩
    refine (mem_iUnion_iff_of_pageAngle hT ha hD hγ hc ?_ ?_ ?_).trans (h2.trans ?_)
    · rw [hband q h1, h5]
      exact h4.2.ne
    · rw [hband q h1, mirror_rimPoint h ⟨h4.1, h4.2.le⟩]
      rcases le_total 0 (σ (0, τ) - σ q) with h6 | h6
      exacts [Or.inl (by rw [abs_of_nonneg h6]), Or.inr (by rw [abs_of_nonpos h6])]
    · rw [pageAngle_rimPoint h ⟨(neg_lt_zero.2 Real.pi_pos).trans_le (abs_nonneg _), h3.le⟩]
      exact abs_nonneg _
    · rw [sub_right_inj, mul_right_inj' hδ.ne'])
  have h2 := hchart (range (F.lower (Fin.last B.number))) (fun q => q.1 = 0) (by
    filter_upwards [hlt, (continuous_fst.abs.tendsto' ((0 : ℝ), τ) 0 (by simp)).eventually
      (gt_mem_nhds Real.pi_pos)] with q h1 h2
    rw [show q = (q.1, q.2) from rfl, hF.band_mem_last_iff h1]
    refine ⟨fun h3 => ?_, fun h3 => by rw [h3, Circle.exp_zero]⟩
    rw [← Circle.arg_exp (abs_lt.1 h2).1 (abs_lt.1 h2).2.le, h3, Circle.coe_one, Complex.arg_one])
  refine ⟨φ, hφ, ?_, ?_⟩
  · filter_upwards [h1] with y hy
    rw [hy, add_eq_left]
  · filter_upwards [h2] with y hy hm
    have h3 := h2.self_of_nhds.1 (hx ▸ (hF.band_mem_last_iff hτ).2 Circle.exp_zero)
    exact add_left_cancel ((hy.1 hm).trans h3.symm)

/-- **Charts where an arc passes a tunnel.** -/
theorem exists_chart_of_leg {i j : Fin B.number} {t z s : ℝ} (ht : |t| ∈ Ioo (1 : ℝ) 3)
    (hz : |z| < 1) (hs : |s| < π / 2)
    (he : B.inclusion (γ i t) = B.tunnel j (sidePoint z (Circle.exp s))) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B.Surface ℂ ∞, γ i t ∈ φ.source ∧
      ∀ᶠ y in 𝓝 (γ i t), y ∈ (⋃ i, range (c i)) ↔ (φ y).im = 0 := by
  have := X.t2Space
  have h := B.isPageTunnels
  have hfeet := notMem_feet_of_abs_le hT
  have ht3 := abs_le.1 ht.2.le
  obtain ⟨r, hr⟩ : ∃ r, r = (1 - |z|) / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨N, hN, hNι⟩ := exists_sideBand_about B.isCollar B.isTunnelCharts B.toLevel j
    (c := z) hr0 (by linarith)
  have hx : N (s, 0) = γ i t := B.injective_inclusion ((hNι (s, 0) (by simp)).trans (by
    rw [he]
    simp))
  have he' := (hγ i t ht3).symm.trans he
  obtain ⟨-, h1, -⟩ | ⟨k, k', hk, ρ₀, hρ, rfl, h1, h2⟩ := eq_or_of_thinArc_eq h ha hD hfeet ht3 he'
  · exact absurd h1 ht.1.not_ge
  have hκ : ∀ k, endHeight k * endHeight k = 1 := fun k => by cases k <;> simp [endHeight]
  have hκ1 : ∀ k, |endHeight k| = 1 := fun k => by cases k <;> simp [endHeight]
  have hmem : ∀ k, ∀ y ∈ Icc (1 : ℝ) 2, endHeight k * y ∈ Icc (-3 : ℝ) 3 := fun k y hy =>
    abs_le.1 (by
      rw [abs_mul, hκ1, one_mul, abs_of_pos (one_pos.trans_le hy.1)]
      linarith [hy.2])
  have h3 := h2.lt_of_ne fun h3 => by
    have h4 := thinArc_eq_of_mem h ha hD hρ (y := 1) (by simp) h1 (by rw [h3]; ring)
    have h5 := (thinArc_injective h ha hD hfeet ht3 (hmem k 1 (by simp)) (he'.trans h4.symm)).2
    rw [h5, mul_one, hκ1] at ht
    exact ht.1.false
  rw [← hx]
  refine exists_cosineChart (hN.isLocalDiffeomorphAt (s, 0) (by simp)) (Real.cos_pos_of_mem_Ioo
    (abs_lt.1 hs)).ne' (c := endHeight k' * ρ₀) hr0.ne' ?_
  -- the distance from the middle of the foot
  obtain ⟨w, hw, hwp⟩ : ∃ w : ℝ × ℝ → ℝ, Continuous w ∧
      ∀ p, endHeight k' * ρ₀ + r * p.2 = endHeight k' * w p :=
    ⟨fun p => endHeight k' * (endHeight k' * ρ₀ + r * p.2), by fun_prop, fun p => by
      rw [← mul_assoc, hκ, one_mul]⟩
  have hκ0 : endHeight k' ≠ 0 := left_ne_zero_of_mul_eq_one (hκ k')
  have hw0 : w (s, 0) = ρ₀ := mul_left_cancel₀ hκ0 (by rw [← hwp, mul_zero, add_zero])
  have hwi : Continuous fun p => w p * (Circle.exp p.1 : ℂ).im := by fun_prop
  have hwr : Continuous fun p => w p * (Circle.exp p.1 : ℂ).re := by fun_prop
  have f4 : ∀ᶠ p in 𝓝 (s, (0 : ℝ)), a (j, k') (w p * (Circle.exp p.1 : ℂ).im) <
      a (i, k) (R * Real.sin (g i (endHeight k))) :=
    (((hD.continuous_position (j, k')).comp hwi).tendsto' (s, 0) _ (by
      simp only [comp_apply, hw0])).eventually (gt_mem_nhds h3)
  have f5 : ∀ᶠ p in 𝓝 (s, (0 : ℝ)), B.inclusion (N p) ∉
      thinArc B.tube B.turn B.strip (B.place + δ / 32) (15 / 32 * δ) R a g j '' Icc (-1) 1 := by
    refine ((B.isEmbedding_inclusion.continuous.comp hN.contMDiff.continuous).tendsto
      (s, (0 : ℝ))).eventually ((isCompact_Icc.image_of_continuousOn ((continuousOn_thinArc h ha hD
        hfeet j).mono (Icc_subset_Icc (by norm_num) (by norm_num)))).isClosed.isOpen_compl.mem_nhds
          fun ⟨t', ht', e⟩ => ht.1.not_ge ?_)
    rw [comp_apply, hx, hγ i t ht3] at e
    rw [← (thinArc_injective h ha hD hfeet ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ ht3 e).2]
    exact abs_le.2 ht'
  have f6 : ∀ l k₁, ∀ᶠ p in 𝓝 (s, (0 : ℝ)),
      w p * (Circle.exp p.1 : ℂ).re = R * Real.cos (g l (endHeight k₁)) →
        w p * (Circle.exp p.1 : ℂ).re = ρ₀ * (Circle.exp s : ℂ).re := fun l k₁ => by
    by_cases e : ρ₀ * (Circle.exp s : ℂ).re = R * Real.cos (g l (endHeight k₁))
    · exact .of_forall fun p hp => hp.trans e.symm
    · filter_upwards [(hwr.tendsto' (s, 0) _ (by rw [hw0])).eventually_ne e] with p hp hp'
        using absurd hp' hp
  filter_upwards [f4, f5, eventually_all.2 fun l => eventually_all.2 (f6 l),
    (continuous_snd.abs.tendsto' (s, (0 : ℝ)) 0 (by simp)).eventually (gt_mem_nhds one_pos),
    (continuous_fst.abs.tendsto (s, (0 : ℝ))).eventually (gt_mem_nhds hs),
    (hw.tendsto' (s, 0) ρ₀ hw0).eventually (lt_mem_nhds hρ.1)] with p f4 f5 f6 hp2 hp1 hw1
  have hNp : B.inclusion (N p) = B.tunnel j (sidePoint (endHeight k' * w p) (Circle.exp p.1)) := by
    rw [← hwp]
    exact hNι p hp2
  have hwle : w p ≤ 1 := by
    have h5 : |endHeight k' * ρ₀ + r * p.2| ≤ |endHeight k' * ρ₀| + r * 1 := by
      refine (abs_add_le _ _).trans (by rw [abs_mul r, abs_of_pos hr0]; gcongr)
    rw [hwp, abs_mul, hκ1, one_mul, abs_of_pos hw1] at h5
    linarith
  have hang : pageAngle ρ (B.inclusion (N p)) ∈ Ioo 0 π := by
    have h5 : 0 < √(sideSq (endHeight k' * w p)) := Real.sqrt_pos.2 (sideSq_pos (by
      rwa [abs_mul, hκ1, one_mul, abs_of_pos hw1]))
    rw [hNp, pageAngle_pageTunnel h]
    refine ⟨Real.arctan_pos.2 ?_, (Real.arctan_lt_pi_div_two _).trans (half_lt_self Real.pi_pos)⟩
    simpa [Surgery.sidePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using
      mul_pos h5 (Real.cos_pos_of_mem_Ioo (abs_lt.1 hp1))
  have hiff : w p * (Circle.exp p.1 : ℂ).re = ρ₀ * (Circle.exp s : ℂ).re ↔
      (endHeight k' * ρ₀ + r * p.2) * Real.cos p.1 =
        (endHeight k' * ρ₀ + r * (s, (0 : ℝ)).2) * Real.cos (s, (0 : ℝ)).1 := by
    rw [hwp, hwp, hw0, mul_assoc, mul_assoc, mul_right_inj' hκ0, Circle.coe_exp, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
  rw [← hiff]
  refine (mem_iUnion_iff_of_pageAngle hT ha hD hγ hc hang.2.ne (Or.inl rfl) hang.1.le).trans
    ⟨fun ⟨l, t', ht', e⟩ => ?_, fun e => ?_⟩
  · rw [hNp] at e
    obtain ⟨rfl, h5, -⟩ | ⟨k₁, k₁', -, ρ₁, hρ₁, h5, h6, -⟩ :=
      eq_or_of_thinArc_eq h ha hD hfeet ht' e
    · exact absurd ⟨t', abs_le.1 h5, e.trans hNp.symm⟩ f5
    · have h7 := congrArg abs h5
      rw [abs_mul, abs_mul, hκ1, hκ1, one_mul, one_mul, abs_of_pos hw1, abs_of_pos hρ₁.1] at h7
      exact f6 l k₁ (by rw [h7, h6])
  · have hE := hD.hairpinEnd_mem (i, k)
    have hP := hD.mem (j, k') (w p * (Circle.exp p.1 : ℂ).im) (abs_le.1 (by
      rw [abs_mul, abs_of_pos hw1]
      exact mul_le_one₀ hwle (abs_nonneg _)
        ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe _))))
    have hδ := hD.pos
    have key := fun y hy => thinArc_eq_of_mem h ha hD (j := j) (k' := k') ⟨hw1, hwle⟩ (y := y) hy
      (e.trans h1)
    generalize a (j, k') (w p * (Circle.exp p.1 : ℂ).im) = P at f4 hP key
    generalize a (i, k) (R * Real.sin (g i (endHeight k))) = Q at f4 key
    generalize hairpinEnd (B.place + δ / 32) (15 / 32 * δ) (a (i, k) 0) = E at hE key
    have hQ : 0 < Q - E := by linarith [hP.1, hE.2]
    have hy : 1 + (Q - P) / (Q - E) ∈ Icc (1 : ℝ) 2 :=
      ⟨by linarith [div_nonneg (sub_nonneg.2 f4.le) hQ.le],
        by linarith [(div_le_one hQ).2 (by linarith [hP.1, hE.2] : Q - P ≤ Q - E)]⟩
    exact ⟨i, _, hmem k _ hy, (key _ hy (by field_simp; ring)).trans hNp.symm⟩

end RefinedNotions.OpenBookClass

end
