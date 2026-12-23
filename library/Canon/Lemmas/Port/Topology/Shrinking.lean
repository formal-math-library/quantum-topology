import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Squeezing and crushing by homeomorphisms

Radial squeezes of a normed space, the extension of a compactly supported homeomorphism of an open
piece, and Bing's shrinking argument: a compact set that homeomorphisms supported near it make
arbitrarily small is the only non-trivial fibre of a surjection equal to the identity away from it.
-/

noncomputable section

open Set Metric Filter Topology

namespace Port

/-- A self-homeomorphism of an open piece of a space, equal to the identity outside a compact set,
extends by the identity to the whole space. -/
theorem exists_homeomorph_extend {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {j : X → Y} (hj : IsOpenEmbedding j) (r : X ≃ₜ X) {K : Set X} (hK : IsCompact K)
    (hr : ∀ x ∉ K, r x = x) :
    ∃ ψ : Y ≃ₜ Y, (∀ x, ψ (j x) = j (r x)) ∧ ∀ y ∉ j '' K, ψ y = y := by
  classical
  have hc : ∀ r : X ≃ₜ X, (∀ x ∉ K, r x = x) →
      Continuous (Function.extend j (j ∘ r) id) := by
    intro r hr
    have h₁ : EqOn (Function.extend j (j ∘ r) id) id (j '' K)ᶜ := fun y hy ↦ by
      by_cases hy' : ∃ x, j x = y
      · obtain ⟨x, rfl⟩ := hy'
        rw [hj.injective.extend_apply, Function.comp_apply,
          hr x fun h ↦ hy (mem_image_of_mem j h), id]
      · rw [Function.extend_apply' _ _ _ hy']
    refine continuous_iff_continuousAt.2 fun y ↦ ?_
    by_cases hy : y ∈ range j
    · obtain ⟨x, rfl⟩ := hy
      have : Function.extend j (j ∘ r) id ∘ j = j ∘ r :=
        funext fun x ↦ hj.injective.extend_apply _ _ _
      rw [← hj.continuousAt_iff, this]
      exact (hj.continuous.comp r.continuous).continuousAt
    · exact continuousAt_id.congr (Filter.eventuallyEq_of_mem
        ((hK.image hj.continuous).isClosed.isOpen_compl.mem_nhds fun h ↦ hy (image_subset_range j K h))
        fun z hz ↦ (h₁ hz).symm)
  have hr' : ∀ x ∉ K, r.symm x = x := fun x hx ↦ r.injective (by rw [r.apply_symm_apply, hr x hx])
  have hinv : ∀ r : X ≃ₜ X, ∀ y,
      Function.extend j (j ∘ r.symm) id (Function.extend j (j ∘ r) id y) = y := fun r y ↦ by
    by_cases hy : ∃ x, j x = y
    · obtain ⟨x, rfl⟩ := hy
      simp [hj.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ hy]
  refine ⟨⟨⟨Function.extend j (j ∘ r) id, Function.extend j (j ∘ r.symm) id, hinv r,
    fun y ↦ by simpa using hinv r.symm y⟩, hc r hr, hc r.symm hr'⟩,
    fun x ↦ hj.injective.extend_apply _ _ _, fun y hy ↦ ?_⟩
  change Function.extend j (j ∘ r) id y = y
  by_cases hy' : ∃ x, j x = y
  · obtain ⟨x, rfl⟩ := hy'
    rw [hj.injective.extend_apply, Function.comp_apply, hr x fun h ↦ hy (mem_image_of_mem j h)]
  · rw [Function.extend_apply' _ _ _ hy', id]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial map about `p` with a given profile. -/
def radial (θ : ℝ → ℝ) (p x : E) : E :=
  p + (θ ‖x - p‖ / ‖x - p‖) • (x - p)

/-- A radial map changes the distance to the centre by its profile. -/
theorem norm_radial_sub {θ : ℝ → ℝ} {δ : ℝ} (hθ : StrictMono θ) (hδ : 0 < δ)
    (hid : ∀ t ≤ δ, θ t = t) (p x : E) : ‖radial θ p x - p‖ = θ ‖x - p‖ := by
  rcases eq_or_ne x p with rfl | hne
  · simp [radial, hid 0 hδ.le]
  have h0 : 0 ≤ θ ‖x - p‖ := by
    rw [← hid 0 hδ.le]
    exact hθ.monotone (norm_nonneg _)
  have hpos : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [radial, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg h0,
    abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']

/-- A radial map fixes the points where its profile does. -/
theorem radial_eq_self {θ : ℝ → ℝ} {p x : E} (h : θ ‖x - p‖ = ‖x - p‖) :
    radial θ p x = x := by
  rcases eq_or_ne x p with rfl | hne
  · simp [radial]
  · rw [radial, h, div_self (norm_ne_zero_iff.2 (sub_ne_zero.2 hne)), one_smul, add_sub_cancel]

/-- A radial map with continuous profile is continuous. -/
theorem continuous_radial {θ : ℝ → ℝ} {δ : ℝ} (hc : Continuous θ) (hδ : 0 < δ)
    (hid : ∀ t ≤ δ, θ t = t) (p : E) : Continuous (radial θ p) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases eq_or_ne x p with rfl | hne
  · refine continuousAt_id.congr (Filter.eventuallyEq_of_mem (ball_mem_nhds x hδ) fun y hy ↦ ?_)
    exact (radial_eq_self (hid _ (by rw [← dist_eq_norm]; exact (mem_ball.1 hy).le))).symm
  · have h : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
    have hn : ContinuousAt (fun x : E ↦ ‖x - p‖) x := by fun_prop
    exact continuousAt_const.add (((hc.continuousAt.comp hn).div hn h).smul
      (continuousAt_id.sub continuousAt_const))

/-- A homeomorphism of a normed space equal to the identity near `p` and far from `p` that
squeezes the ball of radius `M` into the ball of radius `ρ`. -/
theorem exists_squeeze (p : E) {ρ M : ℝ} (hρ : 0 < ρ) (hρM : ρ < M) :
    ∃ h : E ≃ₜ E, (∀ x ∈ ball p (ρ / 2), h x = x) ∧ (∀ x, 2 * M ≤ ‖x - p‖ → h x = x) ∧
      ∀ x ∈ closedBall p M, h x ∈ closedBall p ρ := by
  set κ : ℝ := (ρ / 2) / (M - ρ / 2) with hκ
  set μ : ℝ := (2 * M - ρ) / M with hμ
  have hM : 0 < M := hρ.trans hρM
  have hd : 0 < M - ρ / 2 := by linarith
  have hκ0 : 0 < κ := div_pos (by linarith) hd
  have hκ1 : κ < 1 := (div_lt_one hd).2 (by linarith)
  have hμ1 : 1 < μ := (one_lt_div hM).2 (by linarith)
  let θ : ℝ → ℝ := fun t ↦ max (min t (ρ / 2 + κ * (t - ρ / 2))) (min t (ρ + μ * (t - M)))
  have hmono : StrictMono θ := by
    intro s t hst
    refine max_lt_max (min_lt_min hst ?_) (min_lt_min hst ?_) <;>
      nlinarith [hst, hκ0, hμ1]
  have hlow : ∀ t ≤ ρ / 2, θ t = t := fun t ht ↦ by
    have : t ≤ ρ / 2 + κ * (t - ρ / 2) := by nlinarith
    simp [θ, min_eq_left this]
  have hhigh : ∀ t, 2 * M ≤ t → θ t = t := fun t ht ↦ by
    have : t ≤ ρ + μ * (t - M) := by
      have hμM : μ * M = 2 * M - ρ := div_mul_cancel₀ _ hM.ne'
      nlinarith
    simp [θ, min_eq_left this]
  have hc : Continuous θ := by fun_prop
  have hsurj : Function.Surjective θ := hc.surjective
    (Filter.tendsto_id.congr' ((eventually_ge_atTop (2 * M)).mono fun t ht ↦ (hhigh t ht).symm))
    (Filter.tendsto_id.congr' ((eventually_le_atBot (ρ / 2)).mono fun t ht ↦ (hlow t ht).symm))
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective θ hmono hsurj
  have hθe : ∀ t, e t = θ t := fun t ↦ rfl
  have hlow' : ∀ t ≤ ρ / 2, e.symm t = t := fun t ht ↦ by
    rw [e.symm_apply_eq, hθe, hlow t ht]
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have hcomp : ∀ (a b : ℝ → ℝ), StrictMono a → (∀ t ≤ ρ / 2, a t = t) → (∀ t, b (a t) = t) →
      ∀ x : E, radial b p (radial a p x) = x := by
    intro a b ha ha' hab x
    rcases eq_or_ne x p with rfl | hne
    · simp [radial]
    have hpos : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hapos : 0 < a ‖x - p‖ := ha' 0 hρ2.le ▸ ha hpos
    conv_lhs => unfold radial
    rw [show p + (a ‖x - p‖ / ‖x - p‖) • (x - p) = radial a p x from rfl,
      norm_radial_sub ha hρ2 ha', hab, radial, add_sub_cancel_left, smul_smul]
    rw [div_mul_div_cancel₀ hapos.ne', div_self hpos.ne', one_smul, add_sub_cancel]
  refine ⟨⟨⟨radial θ p, radial e.symm p, hcomp θ e.symm hmono hlow fun t ↦ e.symm_apply_apply t,
      hcomp e.symm θ e.symm.strictMono hlow' fun t ↦ e.apply_symm_apply t⟩,
      continuous_radial hc hρ2 hlow p, continuous_radial e.symm.continuous hρ2 hlow' p⟩,
    fun x hx ↦ radial_eq_self (hlow _ ?_), fun x hx ↦ radial_eq_self (hhigh _ hx), fun x hx ↦ ?_⟩
  · rw [← dist_eq_norm]
    exact (mem_ball.1 hx).le
  · rw [mem_closedBall, dist_eq_norm] at hx ⊢
    change ‖radial θ p x - p‖ ≤ ρ
    rw [norm_radial_sub hmono hρ2 hlow]
    have hκM : κ * (M - ρ / 2) = ρ / 2 := div_mul_cancel₀ _ hd.ne'
    exact max_le ((min_le_right _ _).trans (by nlinarith))
      ((min_le_right _ _).trans (by nlinarith))

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- A stage of the shrinking process: a homeomorphism and a neighbourhood of `A` that it makes
small. -/
private def IsStage (A W : Set X) (n : ℕ) (p : (X ≃ₜ X) × Set X) : Prop :=
  IsOpen p.2 ∧ A ⊆ p.2 ∧ p.2 ⊆ W ∧ (∀ x ∉ W, p.1 x = x) ∧
    (0 < n → p.2 ⊆ thickening (1 / n : ℝ) A ∧
      ∀ x ∈ p.2, ∀ y ∈ p.2, dist (p.1 x) (p.1 y) ≤ (1 / 2 : ℝ) ^ n)

private theorem exists_next {A W : Set X} (hWb : Bornology.IsBounded W)
    (hshrink : ∀ U, IsOpen U → A ⊆ U → ∀ ε > 0,
      ∃ ψ : X ≃ₜ X, (∀ x ∉ U, ψ x = x) ∧ ∀ a ∈ A, ∀ b ∈ A, dist (ψ a) (ψ b) < ε)
    (n : ℕ) (p : (X ≃ₜ X) × Set X) (hp : IsStage A W n p) :
    ∃ q : (X ≃ₜ X) × Set X, IsStage A W (n + 1) q ∧ q.2 ⊆ p.2 ∧ (∀ x ∉ p.2, q.1 x = p.1 x) ∧
      ∀ x ∈ p.2, q.1 x ∈ p.1 '' p.2 := by
  obtain ⟨hU, hAU, hUW, hid, -⟩ := hp
  have hη : (0 : ℝ) < (1 / 2) ^ (n + 1) / 3 := by positivity
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((hWb.subset hUW).isCompact_closure.uniformContinuousOn_of_continuous
      p.1.continuous.continuousOn) _ hη
  obtain ⟨ψ, hψ, hψA⟩ := hshrink p.2 hU hAU δ hδ
  have hmem : ∀ x ∈ p.2, ψ x ∈ p.2 := fun x hx ↦ by_contra fun h ↦
    h (by rwa [ψ.injective (hψ _ h)])
  let φ : X ≃ₜ X := ψ.trans p.1
  have hsmall : ∀ a ∈ A, ∀ b ∈ A, dist (φ a) (φ b) < (1 / 2) ^ (n + 1) / 3 := fun a ha b hb ↦
    hunif _ (subset_closure (hmem a (hAU ha))) _ (subset_closure (hmem b (hAU hb))) (hψA a ha b hb)
  refine ⟨(φ, p.2 ∩ thickening (1 / (n + 1 : ℕ) : ℝ) A ∩
    φ ⁻¹' thickening ((1 / 2) ^ (n + 1) / 3) (φ '' A)), ⟨(hU.inter isOpen_thickening).inter
      (isOpen_thickening.preimage φ.continuous), ?_, fun x hx ↦ hUW hx.1.1, ?_, fun _ ↦
      ⟨fun x hx ↦ hx.1.2, ?_⟩⟩, fun x hx ↦ hx.1.1, ?_, ?_⟩
  · exact fun a ha ↦ ⟨⟨hAU ha, self_subset_thickening (by positivity) A ha⟩,
      self_subset_thickening hη _ (mem_image_of_mem φ ha)⟩
  · intro x hx
    change p.1 (ψ x) = x
    rw [hψ x fun h ↦ hx (hUW h), hid x hx]
  · rintro x ⟨-, hx⟩ y ⟨-, hy⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, hxa⟩ := mem_thickening_iff.1 hx
    obtain ⟨_, ⟨b, hb, rfl⟩, hyb⟩ := mem_thickening_iff.1 hy
    have h₁ := dist_triangle4 (φ x) (φ a) (φ b) (φ y)
    have h₂ := hsmall a ha b hb
    rw [dist_comm (φ b) (φ y)] at h₁
    linarith
  · intro x hx
    change p.1 (ψ x) = p.1 x
    rw [hψ x hx]
  · exact fun x hx ↦ ⟨ψ x, hmem x hx, rfl⟩

/-- Bing's shrinking argument: if homeomorphisms supported in arbitrary neighbourhoods of a compact
set `A` make it arbitrarily small, then some surjection, the identity outside a given bounded
neighbourhood, has `A` as its only fibre with more than one point. -/
theorem exists_crush {A : Set X} (hA : IsCompact A)
    (hshrink : ∀ U, IsOpen U → A ⊆ U → ∀ ε > 0,
      ∃ ψ : X ≃ₜ X, (∀ x ∉ U, ψ x = x) ∧ ∀ a ∈ A, ∀ b ∈ A, dist (ψ a) (ψ b) < ε)
    {W : Set X} (hW : IsOpen W) (hAW : A ⊆ W) (hWb : Bornology.IsBounded W) :
    ∃ Q : X → X, Continuous Q ∧ Function.Surjective Q ∧ (∀ x ∉ W, Q x = x) ∧
      (∀ a ∈ A, ∀ b ∈ A, Q a = Q b) ∧ ∀ x y, Q x = Q y → x = y ∨ x ∈ A ∧ y ∈ A := by
  have h₀ : IsStage A W 0 (Homeomorph.refl X, W) :=
    ⟨hW, hAW, subset_rfl, fun _ _ ↦ rfl, fun h ↦ absurd h (lt_irrefl 0)⟩
  choose next hnext using exists_next hWb hshrink
  let stage : ∀ n, {p : (X ≃ₜ X) × Set X // IsStage A W n p} :=
    Nat.rec ⟨_, h₀⟩ fun n p ↦ ⟨next n p.1 p.2, (hnext n p.1 p.2).1⟩
  let φ : ℕ → X ≃ₜ X := fun n ↦ (stage n).1.1
  let U : ℕ → Set X := fun n ↦ (stage n).1.2
  have hs : ∀ n, IsStage A W n (φ n, U n) := fun n ↦ (stage n).2
  have hrel : ∀ n, U (n + 1) ⊆ U n ∧ (∀ x ∉ U n, φ (n + 1) x = φ n x) ∧
      ∀ x ∈ U n, φ (n + 1) x ∈ φ n '' U n := fun n ↦ (hnext n (stage n).1 (stage n).2).2
  have hanti : Antitone U := antitone_nat_of_succ_le fun n ↦ (hrel n).1
  have hlater : ∀ n m, n ≤ m → (∀ x ∉ U n, φ m x = φ n x) ∧
      ∀ x ∈ U n, φ m x ∈ φ n '' U n := by
    intro n m h
    induction m, h using Nat.le_induction with
    | base => exact ⟨fun _ _ ↦ rfl, fun x hx ↦ mem_image_of_mem _ hx⟩
    | succ m hnm ih =>
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [(hrel m).2.1 x fun h ↦ hx (hanti hnm h), ih.1 x hx]
      · by_cases hxm : x ∈ U m
        · obtain ⟨y, hy, hyx⟩ := (hrel m).2.2 x hxm
          exact hyx ▸ ih.2 y (hanti hnm hy)
        · rw [(hrel m).2.1 x hxm]
          exact ih.2 x hx
  have hdist : ∀ n m, 0 < n → n ≤ m → ∀ x, dist (φ m x) (φ n x) ≤ (1 / 2 : ℝ) ^ n := by
    intro n m hn h x
    by_cases hx : x ∈ U n
    · obtain ⟨y, hy, hyx⟩ := (hlater n m h).2 x hx
      rw [← hyx]
      exact ((hs n).2.2.2.2 hn).2 y hy x hx
    · rw [(hlater n m h).1 x hx, dist_self]
      positivity
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : ∀ x, ∃ q, Tendsto (fun n ↦ φ n x) atTop (𝓝 q) := by
    refine fun x ↦ cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hpow ε hε
    refine ⟨N + 1, fun n hn ↦ (hdist (N + 1) n N.succ_pos hn x).trans_lt ?_⟩
    have := hN (N + 1) N.le_succ
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
  choose Q hQ using hlim
  have hQn : ∀ n, 0 < n → ∀ x, dist (Q x) (φ n x) ≤ (1 / 2 : ℝ) ^ n := fun n hn x ↦
    le_of_tendsto ((hQ x).dist tendsto_const_nhds)
      ((eventually_ge_atTop n).mono fun m hm ↦ hdist n m hn hm x)
  have hQeq : ∀ n, ∀ x ∉ U n, Q x = φ n x := fun n x hx ↦ tendsto_nhds_unique (hQ x)
    (tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun m hm ↦
      ((hlater n m hm).1 x hx).symm))
  have hQA : ∀ n, ∀ a ∈ A, Q a ∈ φ n '' closure (U n) := fun n a ha ↦ by
    rw [(φ n).image_closure]
    exact mem_closure_of_tendsto (hQ a) ((eventually_ge_atTop n).mono fun m hm ↦
      (hlater n m hm).2 a ((hs n).2.1 ha))
  have hsep : ∀ x ∉ A, ∃ N, ∀ n ≥ N, x ∉ closure (U n) := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hA.isClosed.isOpen_compl x hx
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hr)
    refine ⟨N + 1, fun n hn hcl ↦ ?_⟩
    obtain ⟨y, hyx, hy⟩ := mem_closure_iff_nhds.1 hcl _ (ball_mem_nhds x (half_pos hr))
    obtain ⟨a, ha, hya⟩ := mem_thickening_iff.1 (((hs n).2.2.2.2 (by omega)).1 hy)
    refine hball ?_ ha
    rw [mem_ball, dist_comm]
    have h₁ : (1 / n : ℝ) ≤ 1 / (N + 1) := one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast hn)
    have h₂ := dist_triangle x y a
    rw [dist_comm x y] at h₂
    linarith [mem_ball.1 hyx]
  refine ⟨Q, ?_, fun y ↦ ?_, fun x hx ↦ (hQeq 0 x hx).trans rfl, fun a ha b hb ↦ ?_, fun x y hxy ↦ ?_⟩
  · refine (Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_ :
      TendstoUniformly (fun n ↦ ⇑(φ n)) Q atTop).continuous
        (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n ↦ (φ n).continuous))
    filter_upwards [eventually_gt_atTop 0,
      hpow.eventually (gt_mem_nhds hε)] with n hn hn' x
    exact (hQn n hn x).trans_lt hn'
  · by_cases hy : y ∈ W
    · have hmem : ∀ n, (φ n).symm y ∈ closure W := fun n ↦ subset_closure <| by_contra fun h ↦
        h (by
          have := (hs n).2.2.2.1 _ h
          rw [Homeomorph.apply_symm_apply] at this
          rwa [← this])
      obtain ⟨x, -, ψ, hψ, hx⟩ := hWb.isCompact_closure.tendsto_subseq hmem
      refine ⟨x, tendsto_nhds_unique (((Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_ :
        TendstoUniformly (fun n ↦ ⇑(φ (ψ n))) Q atTop).continuous
          (Filter.Eventually.frequently
            (Filter.Eventually.of_forall fun n ↦ (φ _).continuous))).continuousAt.tendsto.comp hx) ?_⟩
      · filter_upwards [(hψ.tendsto_atTop).eventually (eventually_gt_atTop 0),
          hψ.tendsto_atTop.eventually (hpow.eventually (gt_mem_nhds hε))] with n hn hn' z
        exact (hQn _ hn z).trans_lt hn'
      · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
          dist_nonneg) ?_ (hpow.comp hψ.tendsto_atTop))
        filter_upwards [(hψ.tendsto_atTop).eventually (eventually_gt_atTop 0)] with n hn
        simpa using hQn (ψ n) hn ((φ (ψ n)).symm y)
    · exact ⟨y, (hQeq 0 y hy).trans rfl⟩
  · refine dist_le_zero.1 (le_of_tendsto_of_tendsto ((hQ a).dist (hQ b)) hpow
      ((eventually_gt_atTop 0).mono fun n hn ↦
        ((hs n).2.2.2.2 hn).2 a ((hs n).2.1 ha) b ((hs n).2.1 hb)))
  · by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · exact Or.inr ⟨hxA, hyA⟩
    · obtain ⟨N, hN⟩ := hsep y hyA
      obtain ⟨z, hz, hzx⟩ := hQA N x hxA
      rw [hQeq N y fun h ↦ hN N le_rfl (subset_closure h), ← hzx] at hxy
      exact absurd ((φ N).injective hxy ▸ hz) (hN N le_rfl)
    · obtain ⟨N, hN⟩ := hsep x hxA
      obtain ⟨z, hz, hzy⟩ := hQA N y hyA
      rw [hQeq N x fun h ↦ hN N le_rfl (subset_closure h), ← hzy] at hxy
      exact absurd ((φ N).injective hxy ▸ hz) (hN N le_rfl)
    · obtain ⟨N, hN⟩ := hsep x hxA
      obtain ⟨N', hN'⟩ := hsep y hyA
      rw [hQeq (max N N') x fun h ↦ hN _ (le_max_left _ _) (subset_closure h),
        hQeq (max N N') y fun h ↦ hN' _ (le_max_right _ _) (subset_closure h)] at hxy
      exact Or.inl ((φ _).injective hxy)

end Port
