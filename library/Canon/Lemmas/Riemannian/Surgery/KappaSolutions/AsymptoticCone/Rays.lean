/-
Rays of a non-negatively curved proper space and the stabilisation of their comparison angles.
-/
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Hinge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod

/-!
# Rays from a base point

In a non-negatively curved space the comparison angle of two rays from `o`, taken at the
parameters `s` and `t`, decreases in both.  In a proper space it does so at a uniform speed, since
the points at distance `1` from `o` form a precompact set, and every point far away is close,
relatively to its distance from `o`, to a ray from `o`.

* `LocalModels.IsRayFrom`: a ray of unit speed issuing from a point.
* `LocalModels.IsNonnegCurved.le_sq_dist_rays`: monotonicity of the comparison angle of two rays.
* `LocalModels.IsNonnegCurved.exists_forall_sq_dist_rays_le`: at a large scale `r` the comparison
  angle is constant up to `ε r²`, uniformly in the pair of rays.
* `LocalModels.IsNonnegCurved.exists_forall_ray_near`: points far away are near rays.
-/

open Filter Metric Set
open scoped Topology

namespace LocalModels

variable {X : Type*} [MetricSpace X] {o : X} {σ τ : ℝ → X} {s t S T : ℝ}

/-- A ray of unit speed from `o`, parametrised by the non-negative reals. -/
def IsRayFrom (o : X) (σ : ℝ → X) : Prop :=
  σ 0 = o ∧ ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), dist (σ s) (σ t) = |s - t|

/-- A point of a ray is at the distance of its parameter from the origin of the ray. -/
theorem IsRayFrom.dist_origin (h : IsRayFrom o σ) (ht : 0 ≤ t) : dist o (σ t) = t := by
  rw [← h.1, h.2 0 self_mem_Ici t ht, zero_sub, abs_neg, abs_of_nonneg ht]

/-- Initial pieces of rays are segments. -/
theorem IsRayFrom.isSeg (h : IsRayFrom o σ) {L : ℝ} (hL : 0 ≤ L) :
    IsSeg (fun u => σ (u * L)) o (σ L) := by
  refine ⟨by simp [h.1], by simp, fun u hu v hv => ?_⟩
  rw [h.2 _ (mul_nonneg hu.1 hL) _ (mul_nonneg hv.1 hL), h.dist_origin hL, ← sub_mul, abs_mul,
    abs_of_nonneg hL]

/-- The squared distance of points on two rays exceeds that on one ray by at most `4 s t`. -/
theorem IsRayFrom.sq_dist_sub_le (hσ : IsRayFrom o σ) (hτ : IsRayFrom o τ) (hs : 0 ≤ s)
    (ht : 0 ≤ t) : dist (σ s) (τ t) ^ 2 - (s - t) ^ 2 ≤ 4 * (s * t) := by
  have h : dist (σ s) (τ t) ≤ s + t := by
    have := dist_triangle_left (σ s) (τ t) o
    rwa [hσ.dist_origin hs, hτ.dist_origin ht] at this
  linarith [pow_le_pow_left₀ dist_nonneg h 2]

/-- The distance of points on two rays is at least the difference of their parameters. -/
theorem IsRayFrom.sub_sq_le_sq_dist (hσ : IsRayFrom o σ) (hτ : IsRayFrom o τ) (hs : 0 ≤ s)
    (ht : 0 ≤ t) : (s - t) ^ 2 ≤ dist (σ s) (τ t) ^ 2 := by
  have h1 := abs_dist_sub_le (σ s) (τ t) o
  rw [dist_comm (σ s) o, dist_comm (τ t) o, hσ.dist_origin hs, hτ.dist_origin ht] at h1
  rw [← sq_abs (s - t)]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- **Monotonicity of the comparison angle** of two rays from one point. -/
theorem IsNonnegCurved.le_sq_dist_rays (hX : IsNonnegCurved X) (hσ : IsRayFrom o σ)
    (hτ : IsRayFrom o τ) (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) (hS : 0 < S) (hT : 0 < T) :
    (s - t) ^ 2 + s * t / (S * T) * (dist (σ S) (τ T) ^ 2 - (S - T) ^ 2) ≤
      dist (σ s) (τ t) ^ 2 := by
  have h := hX.le_sq_dist_hinge (hσ.isSeg hS.le) (hτ.isSeg hT.le) (t := s / S) (u := t / T)
    ⟨div_nonneg hs.1 hS.le, (div_le_one hS).2 hs.2⟩ ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
  rwa [hσ.dist_origin hS.le, hτ.dist_origin hT.le, div_mul_cancel₀ _ hS.ne',
    div_mul_cancel₀ _ hT.ne', div_mul_div_comm] at h

/-- The distance of two rays at equal parameters, divided by the parameter, decreases. -/
theorem IsNonnegCurved.mul_dist_rays_le (hX : IsNonnegCurved X) (hσ : IsRayFrom o σ)
    (hτ : IsRayFrom o τ) (ht : 0 ≤ t) (htT : t ≤ T) :
    t * dist (σ T) (τ T) ≤ T * dist (σ t) (τ t) := by
  rcases (ht.trans htT).eq_or_lt with hT | hT
  · have : t = 0 := le_antisymm (hT ▸ htT) ht
    simp [this, ← hT]
  · have h := hX.mul_dist_le (hσ.isSeg hT.le) (hτ.isSeg hT.le) (t := t / T)
      ⟨div_nonneg ht hT.le, (div_le_one hT).2 htT⟩
    simp only [div_mul_cancel₀ t hT.ne'] at h
    rwa [div_mul_eq_mul_div, div_le_iff₀ hT, mul_comm _ T] at h

/-- In a proper space the relative distance of two rays becomes constant at a speed that does not
depend on the rays. -/
theorem IsNonnegCurved.exists_forall_mul_dist_rays_le [ProperSpace X] (hX : IsNonnegCurved X)
    (o : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, 0 < L₀ ∧ ∀ σ τ : ℝ → X, IsRayFrom o σ → IsRayFrom o τ → ∀ L ≥ L₀, ∀ μ ≥ L₀,
      μ * dist (σ L) (τ L) ≤ L * dist (σ μ) (τ μ) + ε * (L * μ) := by
  classical
  set P : Set X := {p | ∃ σ, IsRayFrom o σ ∧ σ 1 = p}
  have hP : TotallyBounded P := (isCompact_closedBall o 1).totallyBounded.subset <| by
    rintro _ ⟨σ, hσ, rfl⟩
    rw [mem_closedBall, dist_comm, hσ.dist_origin zero_le_one]
  obtain ⟨N, hN, hNfin, hcov⟩ := finite_approx_of_totallyBounded hP (ε / 8) (by positivity)
  have := hNfin.fintype
  choose ρ hρ hρ1 using fun p : N => (hN p.2 : ∃ σ, IsRayFrom o σ ∧ σ 1 = (p : X))
  -- a threshold for each pair of the net
  have hpair : ∀ p q : N, ∃ m ≥ (1 : ℝ), ∀ L ≥ m, ∀ μ ≥ m,
      μ * dist (ρ p L) (ρ q L) ≤ L * dist (ρ p μ) (ρ q μ) + ε / 2 * (L * μ) := by
    intro p q
    set f : ℝ → ℝ := fun μ => dist (ρ p μ) (ρ q μ) / μ
    have hbdd : BddBelow (f '' Ici 1) :=
      ⟨0, by rintro _ ⟨μ, hμ, rfl⟩; exact div_nonneg dist_nonneg (le_trans zero_le_one hμ)⟩
    obtain ⟨_, ⟨m, hm, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (nonempty_Ici.image f)
      (lt_add_of_pos_right (sInf (f '' Ici 1)) (half_pos hε))
    refine ⟨m, hm, fun L hL μ hμ => ?_⟩
    have hm0 : 0 < m := zero_lt_one.trans_le hm
    have hL0 : 0 < L := hm0.trans_le hL
    have hμ0 : 0 < μ := hm0.trans_le hμ
    have h1 : f L ≤ f m := (div_le_div_iff₀ hL0 hm0).2 (by
      linarith [hX.mul_dist_rays_le (hρ p) (hρ q) hm0.le hL])
    have h2 : sInf (f '' Ici 1) ≤ f μ :=
      csInf_le hbdd (mem_image_of_mem f (hm.trans hμ))
    calc μ * dist (ρ p L) (ρ q L) = μ * L * f L := by simp only [f]; field_simp
      _ ≤ μ * L * (f μ + ε / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hμ0.le hL0.le)
      _ = L * dist (ρ p μ) (ρ q μ) + ε / 2 * (L * μ) := by simp only [f]; field_simp
  choose m hm1 hm using hpair
  refine ⟨1 + ∑ z : N × N, m z.1 z.2, add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun z _ => zero_le_one.trans (hm1 _ _)), fun σ τ hσ hτ L hL μ hμ => ?_⟩
  obtain ⟨p, hp, hσp⟩ := mem_iUnion₂.1 (hcov ⟨σ, hσ, rfl⟩)
  obtain ⟨q, hq, hτq⟩ := mem_iUnion₂.1 (hcov ⟨τ, hτ, rfl⟩)
  lift p to N using hp
  lift q to N using hq
  rw [mem_ball, ← hρ1] at hσp hτq
  have hsum : m p q ≤ ∑ z : N × N, m z.1 z.2 :=
    Finset.single_le_sum (f := fun z : N × N => m z.1 z.2)
      (fun z _ => zero_le_one.trans (hm1 _ _)) (Finset.mem_univ (p, q))
  have hnear : ∀ {α β : ℝ → X}, IsRayFrom o α → IsRayFrom o β → dist (α 1) (β 1) < ε / 8 →
      ∀ ν ≥ (1 : ℝ), dist (α ν) (β ν) ≤ ν * (ε / 8) := fun {α β} hα hβ h ν hν => by
    have := hX.mul_dist_rays_le hα hβ zero_le_one hν
    linarith [mul_le_mul_of_nonneg_left h.le (zero_le_one.trans hν)]
  have h1m := hm1 p q
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hμ1 : (1 : ℝ) ≤ μ := by linarith
  have a1 := hnear hσ (hρ p) hσp L hL1
  have a2 := hnear hτ (hρ q) hτq L hL1
  have b1 := hnear hσ (hρ p) hσp μ hμ1
  have b2 := hnear hτ (hρ q) hτq μ hμ1
  have hA : dist (σ L) (τ L) ≤ dist (ρ p L) (ρ q L) + L * (ε / 4) := by
    linarith [dist_triangle4 (σ L) (ρ p L) (ρ q L) (τ L), dist_comm (τ L) (ρ q L)]
  have hB : dist (ρ p μ) (ρ q μ) ≤ dist (σ μ) (τ μ) + μ * (ε / 4) := by
    linarith [dist_triangle4 (ρ p μ) (σ μ) (τ μ) (ρ q μ), dist_comm (σ μ) (ρ p μ)]
  linarith [hm p q L (by linarith) μ (by linarith),
    mul_le_mul_of_nonneg_left hA (zero_le_one.trans hμ1),
    mul_le_mul_of_nonneg_left hB (zero_le_one.trans hL1)]

/-- **Uniform stabilisation of comparison angles.** At a large scale `r` the comparison angle of
two rays at parameters up to `R r` is, up to `ε r²`, the one at any larger parameters. -/
theorem IsNonnegCurved.exists_forall_sq_dist_rays_le [ProperSpace X] (hX : IsNonnegCurved X)
    (o : X) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ Λ, 0 < Λ ∧ ∀ r ≥ Λ, ∀ σ τ : ℝ → X, IsRayFrom o σ → IsRayFrom o τ → ∀ s t S T : ℝ,
      0 ≤ s → s ≤ R * r → 0 ≤ t → t ≤ R * r → s ≤ S → t ≤ T →
        S * T * (dist (σ s) (τ t) ^ 2 - (s - t) ^ 2) ≤
          s * t * (dist (σ S) (τ T) ^ 2 - (S - T) ^ 2) + ε * r ^ 2 * (S * T) := by
  set Q := max R 1
  have hQ : 0 < Q := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨L₀, hL₀, hstab⟩ := hX.exists_forall_mul_dist_rays_le o
    (show 0 < ε / (4 * Q ^ 2) by positivity)
  refine ⟨4 * Q * L₀ / ε, by positivity, fun r hr σ τ hσ hτ s t S T hs hsR ht htR hsS htT => ?_⟩
  have hr0 : 0 < r := (show (0 : ℝ) < 4 * Q * L₀ / ε by positivity).trans_le hr
  have hsQ : s ≤ Q * r := hsR.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0.le)
  have htQ : t ≤ Q * r := htR.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0.le)
  have hS : 0 ≤ S := hs.trans hsS
  have hT : 0 ≤ T := ht.trans htT
  rcases le_or_gt (4 * (s * t)) (ε * r ^ 2) with hst | hst
  · linarith [mul_le_mul_of_nonneg_left ((hσ.sq_dist_sub_le hτ hs ht).trans hst)
      (mul_nonneg hS hT), mul_nonneg (mul_nonneg hs ht)
      (sub_nonneg.2 (hσ.sub_sq_le_sq_dist hτ hS hT))]
  -- both small parameters are beyond the threshold
  have hεr : 4 * (Q * L₀) ≤ ε * r := by
    rw [ge_iff_le, div_le_iff₀ hε] at hr
    linarith
  have key : ∀ {u v : ℝ}, 0 ≤ u → v ≤ Q * r → ε * r ^ 2 < 4 * (u * v) → L₀ < u := by
    intro u v hu hv h
    by_contra hle
    push Not at hle
    have h1 : u * v ≤ u * (Q * r) := mul_le_mul_of_nonneg_left hv hu
    have h2 : u * (Q * r) ≤ L₀ * (Q * r) :=
      mul_le_mul_of_nonneg_right hle (mul_nonneg hQ.le hr0.le)
    linarith [mul_le_mul_of_nonneg_right hεr hr0.le]
  have hs0 : L₀ < s := key hs htQ hst
  have ht0 : L₀ < t := key ht hsQ (by linarith)
  set L := min s t
  set μ := max S T
  have hL : L₀ < L := lt_min hs0 ht0
  have hμ : L₀ < μ := lt_of_lt_of_le hs0 (hsS.trans (le_max_left _ _))
  have hLpos : 0 < L := hL₀.trans hL
  have hμpos : 0 < μ := hL₀.trans hμ
  have hSpos : 0 < S := (hL₀.trans hs0).trans_le hsS
  have hTpos : 0 < T := (hL₀.trans ht0).trans_le htT
  have h1 := hX.le_sq_dist_rays hσ hτ (s := L) (t := L) ⟨hLpos.le, min_le_left s t⟩
    ⟨hLpos.le, min_le_right s t⟩ (hL₀.trans hs0) (hL₀.trans ht0)
  have h2 := hX.le_sq_dist_rays hσ hτ ⟨hS, le_max_left S T⟩ ⟨hT, le_max_right S T⟩ hμpos hμpos
  rw [sub_self, zero_pow two_ne_zero, zero_add, div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos (hL₀.trans hs0) (hL₀.trans ht0))] at h1
  rw [sub_self μ, zero_pow two_ne_zero, sub_zero, div_mul_eq_mul_div, ← le_sub_iff_add_le',
    div_le_iff₀ (mul_pos hμpos hμpos)] at h2
  set X₁ := dist (σ s) (τ t) ^ 2 - (s - t) ^ 2
  set X₂ := dist (σ S) (τ T) ^ 2 - (S - T) ^ 2
  set a := dist (σ L) (τ L)
  set b := dist (σ μ) (τ μ)
  have hab := hstab σ τ hσ hτ L hL.le μ hμ.le
  have ha : a ≤ 2 * L := by
    have := dist_triangle_left (σ L) (τ L) o
    rw [hσ.dist_origin hLpos.le, hτ.dist_origin hLpos.le] at this
    linarith
  have hb : b ≤ 2 * μ := by
    have := dist_triangle_left (σ μ) (τ μ) o
    rw [hσ.dist_origin hμpos.le, hτ.dist_origin hμpos.le] at this
    linarith
  have hsq : (μ * a) ^ 2 ≤ (L * b) ^ 2 + ε / Q ^ 2 * (L * μ) ^ 2 := by
    rcases le_total (μ * a) (L * b) with h | h
    · linarith [pow_le_pow_left₀ (mul_nonneg hμpos.le dist_nonneg) h 2,
        show (0 : ℝ) ≤ ε / Q ^ 2 * (L * μ) ^ 2 by positivity]
    · have e1 : (μ * a - L * b) * (μ * a + L * b) ≤ ε / (4 * Q ^ 2) * (L * μ) * (4 * (L * μ)) :=
        mul_le_mul (by linarith)
          (by linarith [mul_le_mul_of_nonneg_left ha hμpos.le,
            mul_le_mul_of_nonneg_left hb hLpos.le])
          (by positivity) (by positivity)
      have e2 : ε / (4 * Q ^ 2) * (L * μ) * (4 * (L * μ)) = ε / Q ^ 2 * (L * μ) ^ 2 := by
        field_simp
      linarith
  have hfin : L ^ 2 * μ ^ 2 * (S * T * X₁) ≤
      L ^ 2 * μ ^ 2 * (s * t * X₂ + ε * r ^ 2 * (S * T)) := by
    have e1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg μ) (mul_nonneg hS hT))
    have e2 := mul_le_mul_of_nonneg_left hsq (mul_nonneg (mul_nonneg hs ht) (mul_nonneg hS hT))
    have e3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg L) (mul_nonneg hs ht))
    have e4 : s * t * (ε / Q ^ 2) ≤ ε * r ^ 2 := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul hsQ htQ ht (by positivity))
        (show (0 : ℝ) ≤ ε / Q ^ 2 by positivity)).trans (le_of_eq ?_)
      field_simp
    have e5 := mul_le_mul_of_nonneg_left e4
      (mul_nonneg (mul_nonneg hS hT) (sq_nonneg (L * μ)))
    linarith
  exact le_of_mul_le_mul_left hfin (by positivity)

/-- Points far away from `o` are close, relatively to their distance, to rays from `o`. -/
theorem IsNonnegCurved.exists_forall_ray_near [ProperSpace X] (hX : IsNonnegCurved X) (o : X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀, 0 < R₀ ∧ ∀ x, R₀ ≤ dist o x →
      ∃ σ, IsRayFrom o σ ∧ dist x (σ (dist o x)) ≤ ε * dist o x := by
  by_contra hcon
  push Not at hcon
  choose x hx hfar using fun n : ℕ => hcon (n + 1) n.cast_add_one_pos
  choose γ hγ using fun n => hX.exists_seg o (x n)
  set L : ℕ → ℝ := fun n => dist o (x n)
  have hL : ∀ n, 0 < L n := fun n => n.cast_add_one_pos.trans_le (hx n)
  set c : ℕ → ℝ → X := fun n t => γ n (max t 0 / L n)
  have hU : (hyperfilter ℕ : Filter ℕ) ≤ atTop :=
    Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  have hmem : ∀ t : ℝ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), max t 0 / L n ∈ Icc (0 : ℝ) 1 :=
    fun t => Eventually.filter_mono hU <| by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max t 0)] with n hn
      exact ⟨div_nonneg (le_max_right _ _) (hL n).le,
        (div_le_one (hL n)).2 (hn.trans ((le_add_of_nonneg_right zero_le_one).trans (hx n)))⟩
  have hcd : ∀ s t : ℝ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      dist (c n s) (c n t) = |max s 0 - max t 0| := fun s t => by
    filter_upwards [hmem s, hmem t] with n hs ht
    rw [(hγ n).2.2 _ hs _ ht, ← sub_div, abs_div, abs_of_pos (hL n)]
    exact div_mul_cancel₀ _ (hL n).ne'
  have hc0 : ∀ n, c n 0 = o := fun n => by simp [c, (hγ n).1]
  obtain ⟨σ, hσ⟩ := exists_tendsto_of_bounded (hyperfilter ℕ) c o fun t => ⟨max t 0, by
    filter_upwards [hcd t 0] with n hn
    rw [hc0, max_self, sub_zero, abs_of_nonneg (le_max_right t 0)] at hn
    exact hn.le⟩
  have hray : IsRayFrom o σ := by
    refine ⟨(tendsto_nhds_unique (hσ 0) (by simp only [hc0]; exact tendsto_const_nhds)), ?_⟩
    intro s hs t ht
    refine tendsto_nhds_unique ((hσ s).dist (hσ t)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hcd s t] with n hn
    rw [hn, max_eq_left (mem_Ici.1 hs), max_eq_left (mem_Ici.1 ht)]
  obtain ⟨n, hn, hmem1⟩ := ((Metric.tendsto_nhds.1 (hσ 1) ε hε).and (hmem 1)).exists
  rw [max_eq_left zero_le_one] at hmem1
  have h := hX.mul_dist_le (hγ n) (hray.isSeg (hL n).le) hmem1
  simp only [div_mul_cancel₀ _ (hL n).ne'] at h
  simp only [c, max_eq_left zero_le_one] at hn
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (hL n)] at h
  exact absurd (hfar n σ hray)
    (not_lt.2 (h.trans (mul_le_mul_of_nonneg_right hn.le (hL n).le)))

/-- An unbounded proper space of non-negative curvature has a ray from each point. -/
theorem IsNonnegCurved.exists_isRayFrom [ProperSpace X] (hX : IsNonnegCurved X) (o : X)
    (hunb : ∀ D : ℝ, ∃ x, D < dist o x) : ∃ σ, IsRayFrom o σ := by
  obtain ⟨R₀, -, h⟩ := hX.exists_forall_ray_near o one_pos
  obtain ⟨x, hx⟩ := hunb R₀
  obtain ⟨σ, hσ, -⟩ := h x hx.le
  exact ⟨σ, hσ⟩

/-- At a large scale `r` every point up to `R r` away from `o` is within `ε r` of a ray. -/
theorem IsNonnegCurved.exists_forall_ray_near_scale [ProperSpace X] (hX : IsNonnegCurved X)
    (o : X) (hunb : ∀ D : ℝ, ∃ x, D < dist o x) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ Λ, 0 < Λ ∧ ∀ r ≥ Λ, ∀ x, dist o x ≤ R * r →
      ∃ σ, IsRayFrom o σ ∧ dist x (σ (dist o x)) ≤ ε * r := by
  obtain ⟨R₀, hR₀, h⟩ := hX.exists_forall_ray_near o
    (show 0 < ε / max R 1 from div_pos hε (zero_lt_one.trans_le (le_max_right _ _)))
  refine ⟨2 * R₀ / ε, by positivity, fun r hr x hx => ?_⟩
  have hr0 : 0 < r := (show (0 : ℝ) < 2 * R₀ / ε by positivity).trans_le hr
  rcases le_total R₀ (dist o x) with hfar | hnear
  · obtain ⟨σ, hσ, hd⟩ := h x hfar
    refine ⟨σ, hσ, hd.trans ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (zero_lt_one.trans_le (le_max_right _ _))]
    calc ε * dist o x ≤ ε * (max R 1 * r) := mul_le_mul_of_nonneg_left
          (hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0.le)) hε.le
      _ = ε * r * max R 1 := by ring
  · obtain ⟨σ, hσ⟩ := hX.exists_isRayFrom o hunb
    refine ⟨σ, hσ, ?_⟩
    rw [ge_iff_le, div_le_iff₀ hε] at hr
    have h2 := hσ.dist_origin (dist_nonneg (x := o) (y := x))
    linarith [dist_triangle_left x (σ (dist o x)) o]

end LocalModels
