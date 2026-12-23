import Canon.Other.Proofs.Lemmas.Analysis.DecreasingZeros
import Canon.Other.Proofs.Lemmas.Manifold.ProductBox
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.EdgeLines
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.LevelRetraction

/-!
# The levels of a swapped angle in the band

An angle `θ` is swapped for `t + (1 - ρ ∘ k) (θ - t)`, the gap value `t` inside `0 ≤ k` and `θ`
itself below the band. With lines across the band along which this decreases through each whole
turn `c`, the level `c` of the new angle in `-δ ≤ k` is a graph over the part of `k = 0` beyond
`c`, seen from `t`, and the level `c` of `θ` there retracts onto its part in `0 ≤ k`.

## Main definitions

* `Canon.Sutured.swapAngle`

## Main results

* `Canon.Sutured.IsEdgeLines.exists_homeomorph_foot`
* `Canon.Sutured.IsEdgeLines.nonempty_homotopyEquiv_level`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The angle `θ` swapped for the gap value `t` as the cutoff `ρ` of `k` rises. -/
def swapAngle (ρ : ℝ → ℝ) (k θ : N → ℝ) (t : ℝ) (x : N) : ℝ := t + (1 - ρ (k x)) * (θ x - t)

/-- The differential of a function of two functions. -/
theorem mfderiv_comp_pair_apply {F : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {g f : N → ℝ} {x : N}
    (hF : HasFDerivAt F L (g x, f x)) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (v : TangentSpace (𝓡 3) x) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => F (g y, f y)) x v) =
      L ((show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x v),
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v)) :=
  (DFunLike.congr_fun
    (hF.hasMFDerivAt.comp x (hg.prodMk_space hf).hasMFDerivAt).mfderiv v).trans
    (congrArg L (mfderiv_pair_apply hg hf v))

variable {k θ : N → ℝ} {ρ : ℝ → ℝ} {t : ℝ}

theorem contMDiff_swapAngle (hρ : ContDiff ℝ ∞ ρ) (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (t : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (swapAngle ρ k θ t) :=
  contMDiff_const.add ((contMDiff_const.sub (hρ.contMDiff.comp hk)).mul (hθ.sub contMDiff_const))

/-- The differential of the swapped angle. -/
theorem mfderiv_swapAngle_apply (hρ : ContDiff ℝ ∞ ρ) {x : N}
    (hk : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x) (hθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) θ x)
    (v : TangentSpace (𝓡 3) x) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (swapAngle ρ k θ t) x v) =
      (1 - ρ (k x)) * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x v) -
        deriv ρ (k x) * (θ x - t) * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x v) := by
  have hd : HasDerivAt ρ (deriv ρ (k x)) (k x) :=
    (hρ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hF := (((hd.comp_hasFDerivAt (k x, θ x) hasFDerivAt_fst).const_sub 1).mul
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := (k x, θ x))).sub_const t)).const_add t
  have hL : ∀ a b : ℝ, ((1 - (ρ ∘ Prod.fst) (k x, θ x)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
      ((k x, θ x).2 - t) • -(deriv ρ (k x) • ContinuousLinearMap.fst ℝ ℝ ℝ)) (a, b) =
      (1 - ρ (k x)) * b - deriv ρ (k x) * (θ x - t) * a := fun a b => by simp; ring
  exact (mfderiv_comp_pair_apply hF hk hθ v).trans (hL _ _)

namespace IsEdgeLines

variable {δ₀ η M δ c sg : ℝ} {Φ : ℝ → N → N} {X : (x : N) → TangentSpace (𝓡 3) x}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
private theorem abs_le_of_mem {s : ℝ} (hδ : δ ≤ δ₀) (hs : s ∈ Icc (-δ) 0) : |s| ≤ δ₀ :=
  abs_le.2 ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩

/-- Along a line `θ` stays on either side of a whole turn. -/
theorem sign_eq (h : IsEdgeLines k θ δ₀ η M Φ X) (hθ : Continuous θ) {p : N} (hp : k p = 0)
    (hδ : δ ≤ δ₀) {n : ℤ} (hc : c = 2 * π * n) (hsg : sg ≠ 0) {s s' : ℝ} (hs : s ∈ Icc (-δ) 0)
    (hs' : s' ∈ Icc (-δ) 0) :
    (θ (Φ s p) = c → θ (Φ s' p) = c) ∧ (0 < sg * (θ (Φ s p) - c) → 0 < sg * (θ (Φ s' p) - c)) := by
  have hzero : ∀ {r r'}, r ∈ Icc (-δ) 0 → r' ∈ Icc (-δ) 0 → θ (Φ r p) = c → θ (Φ r' p) = c := by
    intro r r' hr hr' he
    have hk : k (Φ r p) = r := by
      have := h.height p r (by simpa [hp] using (abs_nonneg r).trans (abs_le_of_mem hδ hr))
        (by simpa [hp] using abs_le_of_mem hδ hr)
      simpa [hp] using this
    have := h.turn (Φ r p) (r' - r) n (by rw [hk]; exact abs_le_of_mem hδ hr)
      (by rw [hk, add_sub_cancel]; exact abs_le_of_mem hδ hr') (he.trans hc)
    rwa [← h.map_add, sub_add_cancel, ← hc] at this
  refine ⟨hzero hs hs', fun hpos => ?_⟩
  by_contra! hle
  obtain ⟨r, hr, he⟩ := intermediate_value_uIcc (f := fun r => sg * (θ (Φ r p) - c))
    (((continuous_const.mul ((hθ.comp (h.continuous.comp
      (continuous_id.prodMk continuous_const))).sub continuous_const))).continuousOn)
    (mem_uIcc_of_ge hle hpos.le : (0 : ℝ) ∈ uIcc (sg * (θ (Φ s p) - c)) (sg * (θ (Φ s' p) - c)))
  have hr' : θ (Φ r p) = c := sub_eq_zero.1 ((mul_eq_zero.1 he).resolve_left hsg)
  rw [hzero (uIcc_subset_Icc hs hs' hr) hs hr'] at hpos
  simp at hpos

variable {d B : ℝ}

/-- Along the lines the swapped angle runs through a whole turn in one direction. -/
theorem slope_neg (h : IsEdgeLines k θ δ₀ η M Φ X) (hρ : ContDiff ℝ ∞ ρ)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ)
    (hρ01 : ∀ s, ρ s ∈ Icc (0 : ℝ) 1)
    (hkey : ∀ s u w D : ℝ, 0 < ρ s → (1 - ρ s) * u = w → d ≤ w → u ≤ B → |D| ≤ M →
      (D ≠ 0 → η ≤ u - w) → (1 - ρ s) * D - deriv ρ s * u < 0)
    {n : ℤ} (hc : c = 2 * π * n) (hsg : |sg| = 1) (hd : 0 < d) (hw : d ≤ sg * (c - t))
    {x : N} (hx : |k x| ≤ δ₀) (hB : |θ x - t| ≤ B) (h0 : 0 < ρ (k x))
    (he : swapAngle ρ k θ t x = c) :
    sg * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (swapAngle ρ k θ t) x (X x)) < 0 ∧
      0 < sg * (θ x - c) := by
  have hu : (1 - ρ (k x)) * (sg * (θ x - t)) = sg * (c - t) := by
    rw [← he]
    simp only [swapAngle]
    ring
  have h1 : 0 < 1 - ρ (k x) := lt_of_le_of_ne (by linarith [(hρ01 (k x)).2]) fun h' => by
    rw [← h', zero_mul] at hu
    linarith
  have hu0 : 0 < sg * (θ x - t) := pos_of_mul_pos_right (hu ▸ hd.trans_le hw) h1.le
  have hsub : 0 < sg * (θ x - c) := by nlinarith [mul_pos h0 hu0]
  refine ⟨?_, hsub⟩
  rw [mfderiv_swapAngle_apply hρ ((hk x).mdifferentiableAt (by simp))
    ((hθ x).mdifferentiableAt (by simp)), show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x (X x)) = 1
    from h.speed x hx]
  have := hkey (k x) (sg * (θ x - t)) (sg * (c - t))
    (sg * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x (X x))) h0 hu hw
    ((le_abs_self _).trans (by rw [abs_mul, hsg, one_mul]; exact hB))
    (by rw [abs_mul, hsg, one_mul]; exact h.bound x hx) fun hD => by
      by_contra! hlt
      refine hD (mul_eq_zero.2 (Or.inr (h.still x hx ?_)))
      have hs : |sin (θ x / 2)| = |sin ((θ x - c) / 2)| := by
        rw [hc, show (θ x - 2 * π * n) / 2 = θ x / 2 - n * π by ring, sin_sub_int_mul_pi,
          abs_mul, abs_neg_one_zpow, one_mul]
      have habs : |θ x - c| = sg * (θ x - c) := by
        rw [← abs_of_pos hsub, abs_mul, hsg, one_mul]
      have h2 : |sin ((θ x - c) / 2)| ≤ |(θ x - c) / 2| := abs_sin_le_abs
      rw [abs_div, abs_two, habs] at h2
      linarith
  nlinarith [this]

variable [T2Space N]

/-- The level `c` of the swapped angle in the band is a graph over the part of `k = 0` beyond
`c`. -/
theorem exists_homeomorph_foot (h : IsEdgeLines k θ δ₀ η M Φ X) (hρ : ContDiff ℝ ∞ ρ)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ)
    (hρ01 : ∀ s, ρ s ∈ Icc (0 : ℝ) 1) (hδ₀ : δ ≤ δ₀) (hδ : 0 ≤ δ)
    (hlow : ∀ s, s ≤ -δ → ρ s = 0) (hhigh : ∀ s, 0 ≤ s → ρ s = 1)
    (hpos : ∀ s, -δ < s → 0 < ρ s)
    (hkey : ∀ s u w D : ℝ, 0 < ρ s → (1 - ρ s) * u = w → d ≤ w → u ≤ B → |D| ≤ M →
      (D ≠ 0 → η ≤ u - w) → (1 - ρ s) * D - deriv ρ s * u < 0)
    (hB : ∀ x, |k x| ≤ δ₀ → |θ x - t| ≤ B) (hK : IsCompact {x | -δ ≤ k x})
    {n : ℤ} (hc : c = 2 * π * n) (hsg : |sg| = 1) (hd : 0 < d) (hw : d ≤ sg * (c - t)) :
    ∃ e : ↥{x | -δ ≤ k x ∧ swapAngle ρ k θ t x = c} ≃ₜ
        ↥({x | k x = 0} ∩ {x | -sg * θ x ≤ -sg * c}),
      ∀ x, (e x : N) = Φ (-k x) x ∧ (-δ < k x → 0 < sg * (θ (e x : N) - c)) := by
  set T := {x | -δ ≤ k x ∧ swapAngle ρ k θ t x = c}
  have hsg0 : sg ≠ 0 := fun h' => by simp [h'] at hsg
  have hneg : ∀ x ∈ T, k x < 0 := fun x hx => lt_of_not_ge fun h' => by
    have h2 := hx.2
    simp only [swapAngle, hhigh _ h', sub_self, zero_mul, add_zero] at h2
    rw [h2, sub_self, mul_zero] at hw
    linarith
  have hband : ∀ x ∈ T, k x ∈ Icc (-δ) 0 ∧ |k x| ≤ δ₀ := fun x hx =>
    ⟨⟨hx.1, (hneg x hx).le⟩, abs_le_of_mem hδ₀ ⟨hx.1, (hneg x hx).le⟩⟩
  have hfoot : ∀ x ∈ T, k (Φ (-k x) x) = 0 ∧ Φ (k x) (Φ (-k x) x) = x := fun x hx => by
    refine ⟨(h.height x _ (hband x hx).2 (by simp [hδ.trans hδ₀])).trans (add_neg_cancel _), ?_⟩
    rw [← h.map_add, add_neg_cancel, h.map_zero]
  have h0δ : (0 : ℝ) ∈ Icc (-δ) 0 := ⟨by linarith, le_rfl⟩
  have hlδ : -δ ∈ Icc (-δ) 0 := ⟨le_rfl, by linarith⟩
  have hval : ∀ x ∈ T, (k x = -δ → θ (Φ (-k x) x) = c) ∧
      (-δ < k x → 0 < sg * (θ (Φ (-k x) x) - c)) := by
    intro x hx
    obtain ⟨hp, hxp⟩ := hfoot x hx
    obtain ⟨h1, h2⟩ := h.sign_eq hθ.continuous hp hδ₀ hc hsg0 (hband x hx).1 h0δ
    rw [hxp, h.map_zero] at h1 h2
    refine ⟨fun he => h1 ?_, fun hlt => h2 (h.slope_neg hρ hk hθ hρ01 hkey hc hsg hd hw
      (hband x hx).2 (hB x (hband x hx).2) (hpos _ hlt) hx.2).2⟩
    have := hx.2
    simp only [swapAngle, hlow _ he.le, sub_zero, one_mul, add_sub_cancel] at this
    exact this
  let f : T → ↥({x | k x = 0} ∩ {x | -sg * θ x ≤ -sg * c}) := fun x =>
    ⟨Φ (-k x) x, (hfoot x x.2).1, show -sg * _ ≤ -sg * c by
      rcases (x.2.1 : -δ ≤ k x).eq_or_lt with he | hlt
      · rw [(hval x x.2).1 he.symm]
      · linarith [(hval x x.2).2 hlt]⟩
  -- the value of the swapped angle along a line
  have hline : ∀ p, k p = 0 → ∀ s ∈ Icc (-δ) 0, k (Φ s p) = s := fun p hp s hs => by
    simpa [hp] using h.height p s (by simp [hp, hδ.trans hδ₀])
      (by simpa [hp] using abs_le_of_mem hδ₀ hs)
  have hder : ∀ p, k p = 0 → ∀ s ∈ Ioc (-δ) 0, swapAngle ρ k θ t (Φ s p) = c →
      ∃ D, D < 0 ∧ HasDerivAt (fun r => sg * (swapAngle ρ k θ t (Φ r p) - c)) D s := by
    intro p hp s hs he
    have hks := hline p hp s ⟨hs.1.le, hs.2⟩
    have hx : |k (Φ s p)| ≤ δ₀ := hks.symm ▸ abs_le_of_mem hδ₀ ⟨hs.1.le, hs.2⟩
    refine ⟨_, (h.slope_neg hρ hk hθ hρ01 hkey hc hsg hd hw hx (hB _ hx)
      (hks.symm ▸ hpos _ hs.1) he).1, ?_⟩
    exact ((hasDerivAt_comp_integralCurve (h.integral p)
      ((contMDiff_swapAngle hρ hk hθ t _).mdifferentiableAt (by simp))).sub_const c).const_mul sg
  have hcont : ∀ p, Continuous fun r => sg * (swapAngle ρ k θ t (Φ r p) - c) := fun p =>
    continuous_const.mul (((contMDiff_swapAngle hρ hk hθ t).continuous.comp
      (h.continuous.comp (continuous_id.prodMk continuous_const))).sub continuous_const)
  have hinj : Injective f := by
    intro x y hxy
    have hp : Φ (-k x) x = Φ (-k y) y := congrArg Subtype.val hxy
    obtain ⟨hp0, hxp⟩ := hfoot x x.2
    have hyp : Φ (k y) (Φ (-k x) x) = y := hp.symm ▸ (hfoot y y.2).2
    have key : ∀ r r', r ≤ r' → -δ ≤ r → r' ≤ 0 → swapAngle ρ k θ t (Φ r (Φ (-k x) x)) = c →
        swapAngle ρ k θ t (Φ r' (Φ (-k x) x)) = c → r = r' := by
      intro r r' hle hr hr' e e'
      rcases hle.eq_or_lt with rfl | hlt
      · rfl
      have hlt' : -δ < r := hr.lt_of_ne fun he => by
        obtain ⟨h1, -⟩ := h.sign_eq hθ.continuous hp0 hδ₀ hc hsg0 hlδ ⟨hr.trans hle, hr'⟩
        rw [← he] at e
        simp only [swapAngle, hline _ hp0 _ hlδ, hlow _ le_rfl, sub_zero, one_mul,
          add_sub_cancel] at e
        have hk' : k (Φ r' (Φ (-k x) x)) = r' := hline _ hp0 _ ⟨hr.trans hle, hr'⟩
        have h2 := (h.slope_neg hρ hk hθ hρ01 hkey hc hsg hd hw
          (hk'.symm ▸ abs_le_of_mem hδ₀ ⟨hr.trans hle, hr'⟩)
          (hB _ (hk'.symm ▸ abs_le_of_mem hδ₀ ⟨hr.trans hle, hr'⟩))
          (hk'.symm ▸ hpos _ (hr.trans_lt hlt)) e').2
        rw [h1 e, sub_self, mul_zero] at h2
        exact lt_irrefl _ h2
      exact eq_of_zero_of_deriv_neg hle (by simp [e]) (by simp [e']) (hcont _).continuousOn
        fun z hz hz0 => hder _ hp0 z ⟨hlt'.trans_le hz.1, hz.2.trans hr'⟩
          (sub_eq_zero.1 ((mul_eq_zero.1 hz0).resolve_left hsg0))
    refine Subtype.ext (hxp.symm.trans ((congrArg (Φ · _) ?_).trans hyp))
    have ex : swapAngle ρ k θ t (Φ (k x) (Φ (-k x) x)) = c := hxp.symm ▸ x.2.2
    have ey : swapAngle ρ k θ t (Φ (k y) (Φ (-k x) x)) = c := hyp.symm ▸ y.2.2
    rcases le_total (k x : ℝ) (k y) with hle | hle
    · exact key _ _ hle x.2.1 (hneg y y.2).le ex ey
    · exact (key _ _ hle y.2.1 (hneg x x.2).le ey ex).symm
  have hsurj : Surjective f := by
    rintro ⟨p, hp : k p = 0, hpc : -sg * θ p ≤ -sg * c⟩
    have hge : 0 ≤ sg * (θ (Φ (-δ) p) - c) := by
      by_contra! hlt
      obtain ⟨-, h2⟩ := h.sign_eq hθ.continuous hp hδ₀ hc (neg_ne_zero.2 hsg0) hlδ h0δ
      have := h2 (by linarith)
      rw [h.map_zero] at this
      linarith
    have ha : 0 ≤ sg * (swapAngle ρ k θ t (Φ (-δ) p) - c) := by
      simpa [swapAngle, hline p hp _ hlδ, hlow _ le_rfl] using hge
    have hb : sg * (swapAngle ρ k θ t (Φ 0 p) - c) ≤ 0 := by
      simp only [h.map_zero, swapAngle, hp, hhigh 0 le_rfl, sub_self, zero_mul, add_zero]
      linarith
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc' (by linarith : -δ ≤ 0) (hcont p).continuousOn
      ⟨hb, ha⟩
    have hks := hline p hp s hs
    refine ⟨⟨Φ s p, hks.symm ▸ hs.1, sub_eq_zero.1 ((mul_eq_zero.1 he).resolve_left hsg0)⟩,
      Subtype.ext ?_⟩
    show Φ (-k (Φ s p)) (Φ s p) = p
    rw [hks, ← h.map_add, neg_add_cancel, h.map_zero]
  have hfc : Continuous f := ((h.continuous.comp
    (((hk.continuous.comp continuous_subtype_val).neg).prodMk continuous_subtype_val))).subtype_mk _
  have : CompactSpace T := isCompact_iff_compactSpace.1 (hK.inter_right
    (isClosed_eq (contMDiff_swapAngle hρ hk hθ t).continuous continuous_const))
  exact ⟨hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩),
    fun x => ⟨rfl, fun hlt => (hval x x.2).2 hlt⟩⟩

omit [T2Space N] in
/-- The level `c` of the angle in the band retracts onto its part in `0 ≤ k`. -/
theorem nonempty_homotopyEquiv_level (h : IsEdgeLines k θ δ₀ η M Φ X) (hk : Continuous k)
    (hδ₀ : δ ≤ δ₀) (hδ : 0 ≤ δ) {n : ℤ} (hc : c = 2 * π * n) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥({x | 0 ≤ k x} ∩ {x | θ x = c})
      ↥{x | -δ ≤ k x ∧ θ x = c}) := by
  refine ⟨homotopyEquivOfRetraction (fun x hx => ⟨le_trans (by linarith) hx.1, hx.2⟩)
    (fun p => Φ (p.1 * max 0 (-k p.2)) p.2)
    (h.continuous.comp ((continuous_fst.mul (continuous_const.max
      (hk.comp continuous_snd).neg)).prodMk continuous_snd))
    (fun x _ => by simp [h.map_zero]) (fun x hx s hs => ?_) (fun x hx => ?_) fun x hx => ?_⟩
  · rcases le_total 0 (k x) with hp | hp
    · simpa [max_eq_left (neg_nonpos.2 hp), h.map_zero] using hx
    have hk0 : |k x| ≤ δ₀ := abs_le_of_mem hδ₀ ⟨hx.1, hp⟩
    have hk1 : |k x + s * -k x| ≤ δ₀ :=
      abs_le_of_mem hδ₀ ⟨by nlinarith [hs.1, hx.1], by nlinarith [hs.2]⟩
    simp only [max_eq_right (neg_nonneg.2 hp)]
    refine ⟨?_, (h.turn x _ n hk0 hk1 (hx.2.trans hc)).trans hc.symm⟩
    rw [h.height x _ hk0 hk1]
    nlinarith [hs.1, hx.1]
  · rcases le_total 0 (k x) with hp | hp
    · simpa [max_eq_left (neg_nonpos.2 hp), h.map_zero, hp] using hx.2
    have hk0 : |k x| ≤ δ₀ := abs_le_of_mem hδ₀ ⟨hx.1, hp⟩
    have hk1 : |k x + 1 * -k x| ≤ δ₀ := by simp [hδ.trans hδ₀]
    simp only [max_eq_right (neg_nonneg.2 hp)]
    exact ⟨show 0 ≤ k _ by rw [h.height x _ hk0 hk1]; linarith,
      (h.turn x _ n hk0 hk1 (hx.2.trans hc)).trans hc.symm⟩
  · simp [max_eq_left (neg_nonpos.2 (show 0 ≤ k x from hx.1)), h.map_zero]

end IsEdgeLines

end Canon.Sutured
