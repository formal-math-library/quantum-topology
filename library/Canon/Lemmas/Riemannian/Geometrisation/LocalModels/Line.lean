/-
A line in a non-negatively curved space splits off a Euclidean factor.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The splitting along a line

In a proper non-negatively curved space with a line the two Busemann functions of the line have
sum zero, through each point passes exactly one line along which the first of them falls at unit
speed, and the squared distance is the sum of the squared difference of that function and the
squared distance of the projections to its zero set (`LocalModels.exists_splitting_of_line`).
The same holds for every `1`-Lipschitz function that can be left at unit rate in both directions
(`LocalModels.exists_descending_line_of_reachable`, `LocalModels.exists_splitting_of_descending`).

This is the Cheeger–Gromoll splitting theorem, for Alexandrov spaces due to Toponogov.  The proof
uses only the comparison inequality: the concave function `u ↦ d(y, σ u)² - u² - 2cu` of a
parameter on the whole line is non-negative, hence constant.
-/

open Filter Metric Set
open scoped Topology

namespace LocalModels

/-- A non-negative concave function on the whole real line is constant. -/
theorem eq_of_concave_of_nonneg {g : ℝ → ℝ}
    (h : ∀ a b t : ℝ, a ≤ b → t ∈ Icc (0 : ℝ) 1 → (1 - t) * g a + t * g b ≤ g (a + t * (b - a)))
    (h0 : ∀ u, 0 ≤ g u) (u v : ℝ) : g u = g v := by
  suffices key : ∀ u v : ℝ, u < v → g u = g v by
    rcases lt_trichotomy u v with huv | rfl | huv
    exacts [key u v huv, rfl, (key v u huv).symm]
  intro u v huv
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_pos_le_add fun ε hε => ?_)
  · obtain ⟨n, hn⟩ := exists_nat_ge ((v - u) * g u / ε)
    have hd : 0 < (n : ℝ) + (v - u) := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (sub_pos.2 huv)
    have ht : (v - u) / ((n : ℝ) + (v - u)) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_pos.2 huv).le hd.le,
        (div_le_one hd).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩
    have h1 := h u (v + n) _ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) ht
    rw [show v + n - u = (n : ℝ) + (v - u) by ring, div_mul_cancel₀ _ hd.ne',
      add_sub_cancel] at h1
    have h2 : (v - u) / ((n : ℝ) + (v - u)) * g u ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      rw [div_le_iff₀ hε] at hn
      nlinarith
    nlinarith [mul_nonneg ht.1 (h0 (v + n))]
  · obtain ⟨n, hn⟩ := exists_nat_ge ((v - u) * g v / ε)
    have hd : 0 < (n : ℝ) + (v - u) := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (sub_pos.2 huv)
    have ht : (n : ℝ) / ((n : ℝ) + (v - u)) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg n) hd.le,
        (div_le_one hd).2 (le_add_of_nonneg_right (sub_pos.2 huv).le)⟩
    have h1 := h (u - n) v _ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) ht
    rw [show v - (u - n) = (n : ℝ) + (v - u) by ring, div_mul_cancel₀ _ hd.ne',
      sub_add_cancel] at h1
    have h2 : (1 - (n : ℝ) / ((n : ℝ) + (v - u))) * g v ≤ ε := by
      rw [one_sub_div hd.ne', add_sub_cancel_left, div_mul_eq_mul_div, div_le_iff₀ hd]
      rw [div_le_iff₀ hε] at hn
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (h0 (u - n))]

variable {X : Type*} [MetricSpace X]

/-- Squared distances from a line along which a `1`-Lipschitz function falls at unit speed. -/
theorem dist_sq_of_descending (hX : IsNonnegCurved X) {b : X → ℝ}
    (hb : ∀ x y, |b x - b y| ≤ dist x y) {σ : ℝ → X} (hσ : Isometry σ)
    (hbσ : ∀ u, b (σ u) = b (σ 0) - u) (y : X) (u : ℝ) :
    dist y (σ u) ^ 2 = dist y (σ 0) ^ 2 + u ^ 2 + 2 * u * (b y - b (σ 0)) := by
  have h0 : ∀ u, 0 ≤ dist y (σ u) ^ 2 - u ^ 2 - 2 * u * (b y - b (σ 0)) := fun u => by
    have h := abs_le_abs (le_trans (le_abs_self _) (hb y (σ u))) (le_trans (neg_le_abs _) (hb y (σ u)))
    rw [hbσ, abs_of_nonneg dist_nonneg] at h
    nlinarith [abs_nonneg (b y - (b (σ 0) - u)), sq_abs (b y - (b (σ 0) - u)),
      sq_nonneg (b y - b (σ 0)), pow_le_pow_left₀ (abs_nonneg _) h 2]
  have hconc : ∀ a c t : ℝ, a ≤ c → t ∈ Icc (0 : ℝ) 1 →
      (1 - t) * (dist y (σ a) ^ 2 - a ^ 2 - 2 * a * (b y - b (σ 0))) +
        t * (dist y (σ c) ^ 2 - c ^ 2 - 2 * c * (b y - b (σ 0))) ≤
      dist y (σ (a + t * (c - a))) ^ 2 - (a + t * (c - a)) ^ 2 -
        2 * (a + t * (c - a)) * (b y - b (σ 0)) := fun a c t hac ht => by
    have hseg : IsSeg (fun s => σ (a + s * (c - a))) (σ a) (σ c) :=
      ⟨by simp, by simp, fun s _ t _ => by
        rw [hσ.dist_eq, hσ.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub, ← sub_mul,
          abs_mul, abs_sub_comm a c]⟩
    have h := hX.comparison hseg y t ht
    rw [hσ.dist_eq, Real.dist_eq, sq_abs] at h
    linarith
  have := eq_of_concave_of_nonneg hconc h0 u 0
  linarith

/-- The Busemann function of a ray as the infimum over integral parameters. -/
noncomputable def busemann (γ : ℝ → X) (x : X) : ℝ := ⨅ n : ℕ, (dist x (γ n) - n)

variable {γ : ℝ → X}

/-- The Busemann function of a line is below each term that defines it. -/
theorem busemann_le (hγ : Isometry γ) (x : X) (n : ℕ) : busemann γ x ≤ dist x (γ n) - n := by
  refine ciInf_le ⟨-dist (γ 0) x, ?_⟩ n
  rintro _ ⟨m, rfl⟩
  have h := dist_triangle (γ 0) x (γ m)
  rw [hγ.dist_eq, Real.dist_eq, zero_sub, abs_neg, Nat.abs_cast] at h
  linarith

/-- The Busemann function is `1`-Lipschitz. -/
theorem abs_busemann_sub_le (hγ : Isometry γ) (x y : X) :
    |busemann γ x - busemann γ y| ≤ dist x y := by
  have key : ∀ x y, busemann γ x - dist x y ≤ busemann γ y := fun x y => le_ciInf fun n => by
    linarith [busemann_le hγ x n, dist_triangle x y (γ n)]
  rw [abs_sub_le_iff]
  constructor <;> linarith [key x y, key y x, dist_comm x y]

/-- The terms that define the Busemann function tend to it. -/
theorem tendsto_busemann (hγ : Isometry γ) (x : X) :
    Tendsto (fun n : ℕ => dist x (γ n) - n) atTop (𝓝 (busemann γ x)) := by
  refine tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => ?_) ?_
  · have h := dist_triangle x (γ n) (γ (n + 1 : ℕ))
    rw [hγ.dist_eq, Real.dist_eq, Nat.cast_succ, sub_add_cancel_left, abs_neg, abs_one] at h
    push_cast
    linarith
  · exact ⟨busemann γ x, by rintro _ ⟨n, rfl⟩; exact busemann_le hγ x n⟩

/-- The reflected line. -/
theorem isometry_reverse (hγ : Isometry γ) : Isometry fun t => γ (-t) :=
  Isometry.of_dist_eq fun s t => by simp [hγ.dist_eq, Real.dist_eq, neg_add_eq_sub, abs_sub_comm]

/-- The two Busemann functions of a line add up to zero. -/
theorem busemann_add_reverse (hX : IsNonnegCurved X) (hγ : Isometry γ) (x : X) :
    busemann γ x + busemann (fun t => γ (-t)) x = 0 := by
  refine le_antisymm ?_ ?_
  · by_contra hpos
    push Not at hpos
    set p := busemann γ x
    set q := busemann (fun t => γ (-t)) x
    obtain ⟨N, hN⟩ := exists_nat_ge (max (dist x (γ 0) ^ 2 / (p + q) + 1) (max (-p) (-q)))
    simp only [max_le_iff] at hN
    have hseg : IsSeg (fun s => γ (-N + s * (2 * N))) (γ (-N)) (γ N) :=
      ⟨by simp, by ring_nf, fun s _ t _ => by
        rw [hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub, ← sub_mul,
          abs_mul, show |(2 : ℝ) * N| = |-(N : ℝ) - N| by rw [← abs_neg]; ring_nf]⟩
    have h := hX.comparison hseg x (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hγ.dist_eq, Real.dist_eq, sq_abs, show -(N : ℝ) + 1 / 2 * (2 * N) = 0 by ring] at h
    have h1 := busemann_le hγ x N
    have h2 := busemann_le (isometry_reverse hγ) x N
    have h3 := pow_le_pow_left₀ (by linarith : 0 ≤ p + N) (by linarith : p + N ≤ dist x (γ N)) 2
    have h4 := pow_le_pow_left₀ (by linarith : 0 ≤ q + N) (by linarith : q + N ≤ dist x (γ (-N))) 2
    have h5 : dist x (γ 0) ^ 2 < N * (p + q) := by
      rw [← div_lt_iff₀ hpos]; linarith
    nlinarith [sq_nonneg p, sq_nonneg q]
  · have key : ∀ n : ℕ, 0 ≤ (dist x (γ n) - n) + (dist x (γ (-(n : ℝ))) - n) := fun n => by
      have h := dist_triangle (γ (-(n : ℝ))) x (γ n)
      rw [hγ.dist_eq, Real.dist_eq, dist_comm (γ _) x, abs_sub_comm, sub_neg_eq_add,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + n)] at h
      linarith
    exact ge_of_tendsto ((tendsto_busemann hγ x).add (tendsto_busemann (isometry_reverse hγ) x))
      (Eventually.of_forall key)

/-- From every point starts a ray along which the Busemann function falls at unit speed. -/
theorem exists_descending_ray [ProperSpace X] (hX : IsNonnegCurved X) (hγ : Isometry γ) (x : X) :
    ∃ r : ℝ → X, r 0 = x ∧ ∀ t : ℝ, 0 ≤ t → busemann γ (r t) = busemann γ x - t ∧
      ∀ s : ℝ, 0 ≤ s → dist (r s) (r t) ≤ |s - t| := by
  choose c hc using fun n : ℕ => hX.exists_seg x (γ n)
  have hlow : ∀ n : ℕ, busemann γ x + n ≤ dist x (γ n) := fun n => by
    linarith [busemann_le hγ x n]
  have hev : ∀ t : ℝ, 0 ≤ t → ∀ᶠ n : ℕ in (hyperfilter ℕ : Filter ℕ),
      t / dist x (γ n) ∈ Icc (0 : ℝ) 1 ∧ t / dist x (γ n) * dist x (γ n) = t := fun t ht => by
    refine Eventually.filter_mono (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (t + 1 - busemann γ x)] with n hn
    have hpos : 0 < dist x (γ n) := by linarith [hlow n]
    exact ⟨⟨div_nonneg ht hpos.le, (div_le_one hpos).2 (by linarith [hlow n])⟩,
      div_mul_cancel₀ _ hpos.ne'⟩
  obtain ⟨r, hr⟩ := exists_tendsto_of_bounded (hyperfilter ℕ)
    (fun n t => c n (max t 0 / dist x (γ n))) x fun t => ⟨max t 0, by
      filter_upwards [hev _ (le_max_right t 0)] with n hn
      rw [dist_comm, (hc n).dist_left hn.1, hn.2]⟩
  refine ⟨r, tendsto_nhds_unique (hr 0) ?_, fun t ht => ?_⟩
  · simp only [max_self, zero_div, (hc _).1]
    exact tendsto_const_nhds
  have hd : ∀ s : ℝ, 0 ≤ s → dist (r s) (r t) ≤ |s - t| := fun s hs => by
    refine le_of_tendsto ((hr s).dist (hr t)) ?_
    filter_upwards [hev s hs, hev t ht] with n hn hn'
    rw [max_eq_left hs, max_eq_left ht, (hc n).2.2 _ hn.1 _ hn'.1,
      ← abs_of_nonneg (dist_nonneg : 0 ≤ dist x (γ n)), ← abs_mul,
      abs_of_nonneg (dist_nonneg : 0 ≤ dist x (γ n)), sub_mul, hn.2, hn'.2]
  have hcont : Continuous (busemann γ) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun y z => by
      rw [Real.dist_eq, NNReal.coe_one, one_mul]; exact abs_busemann_sub_le hγ y z).continuous
  refine ⟨le_antisymm ?_ ?_, hd⟩
  · have hlim : Tendsto (fun n : ℕ => dist x (γ n) - n - t) (hyperfilter ℕ : Filter ℕ)
        (𝓝 (busemann γ x - t)) := ((tendsto_busemann hγ x).sub_const t).mono_left
          (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)
    refine le_of_tendsto_of_tendsto ((hcont.tendsto _).comp (hr t)) hlim ?_
    filter_upwards [hev t ht] with n hn
    simp only [Function.comp_apply, max_eq_left ht]
    refine (busemann_le hγ _ n).trans_eq ?_
    rw [(hc n).dist_right hn.1, sub_mul, one_mul, hn.2]
    ring
  · have h0 : r 0 = x := tendsto_nhds_unique (hr 0) (by
      simp only [max_self, zero_div, (hc _).1]; exact tendsto_const_nhds)
    have h1 := hd 0 le_rfl
    rw [h0, zero_sub, abs_neg, abs_of_nonneg ht] at h1
    linarith [(abs_le.1 (abs_busemann_sub_le hγ x (r t))).2]

/-- Through every point passes a line along which the Busemann function falls at unit speed. -/
theorem exists_descending_line [ProperSpace X] (hX : IsNonnegCurved X) (hγ : Isometry γ) (x : X) :
    ∃ σ : ℝ → X, Isometry σ ∧ σ 0 = x ∧ ∀ u, busemann γ (σ u) = busemann γ x - u := by
  obtain ⟨r, hr0, hr⟩ := exists_descending_ray hX hγ x
  obtain ⟨r', hr0', hr'⟩ := exists_descending_ray hX (isometry_reverse hγ) x
  have h := busemann_add_reverse hX hγ
  classical
  let σ : ℝ → X := fun u => if 0 ≤ u then r u else r' (-u)
  have hneg : ∀ u ≤ 0, σ u = r' (-u) := fun u hu => by
    rcases hu.lt_or_eq with hu | rfl
    · simp [σ, not_le.2 hu]
    · simp [σ, hr0, hr0']
  have hpos : ∀ u, 0 ≤ u → σ u = r u := fun u hu => if_pos hu
  have hb : ∀ u, busemann γ (σ u) = busemann γ x - u := fun u => by
    rcases le_total 0 u with hu | hu
    · rw [hpos u hu]
      exact (hr u hu).1
    · rw [hneg u hu]
      linarith [(hr' (-u) (neg_nonneg.2 hu)).1, h (r' (-u)), h x]
  have hup : ∀ u v, u ≤ v → dist (σ u) (σ v) ≤ v - u := fun u v huv => by
    rcases le_total 0 u with hu | hu
    · rw [hpos u hu, hpos v (hu.trans huv)]
      exact ((hr v (hu.trans huv)).2 u hu).trans_eq
        (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)])
    rw [hneg u hu]
    rcases le_total 0 v with hv | hv
    · rw [hpos v hv]
      refine (dist_triangle _ x _).trans ?_
      have h1 := (hr' 0 le_rfl).2 (-u) (neg_nonneg.2 hu)
      have h2 := (hr v hv).2 0 le_rfl
      rw [hr0', sub_zero, abs_of_nonneg (neg_nonneg.2 hu)] at h1
      rw [hr0, zero_sub, abs_neg, abs_of_nonneg hv] at h2
      linarith
    · rw [hneg v hv]
      exact ((hr' (-v) (neg_nonneg.2 hv)).2 (-u) (neg_nonneg.2 hu)).trans_eq
        (by rw [neg_sub_neg, abs_of_nonneg (sub_nonneg.2 huv)])
  refine ⟨σ, Isometry.of_dist_eq fun u v => le_antisymm ?_ ?_, by simp [σ, hr0], hb⟩
  · rw [Real.dist_eq]
    rcases le_total u v with huv | huv
    · exact (hup u v huv).trans_eq (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)])
    · rw [dist_comm]
      exact (hup v u huv).trans_eq (abs_of_nonneg (sub_nonneg.2 huv)).symm
  · have := abs_busemann_sub_le hγ (σ u) (σ v)
    rwa [hb, hb, sub_sub_sub_cancel_left, abs_sub_comm, ← Real.dist_eq] at this

/-- A `1`-Lipschitz function that every point can leave downwards and upwards at unit rate has
through every point a line along which it falls at unit speed. -/
theorem exists_descending_line_of_reachable [ProperSpace X]
    (hseg : ∀ x y : X, ∃ c, IsSeg c x y) {b : X → ℝ} (hb : ∀ x y, |b x - b y| ≤ dist x y)
    (hfar : ∀ x u, ∃ y, b y = b x + u ∧ dist x y ≤ |u|) (x : X) :
    ∃ σ : ℝ → X, Isometry σ ∧ σ 0 = x ∧ ∀ u, b (σ u) = b x - u := by
  -- `c n v` is a point at distance `|v|` with value `b x - v`, for `|v| ≤ n`
  have hpt : ∀ n : ℕ, ∃ c : ℝ → X, c 0 = x ∧ ∀ v : ℝ, |v| ≤ n → b (c v) = b x - v ∧
      ∀ w : ℝ, |w| ≤ n → dist (c v) (c w) ≤ |v - w| := fun n => by
    obtain ⟨p, hbp, hp⟩ := hfar x (-n)
    obtain ⟨q, hbq, hq⟩ := hfar x n
    rw [abs_neg, Nat.abs_cast] at hp
    rw [Nat.abs_cast] at hq
    have hdp : dist x p = n := le_antisymm hp (by
      have := hb x p; rwa [hbp, sub_add_cancel_left, neg_neg, Nat.abs_cast] at this)
    have hdq : dist x q = n := le_antisymm hq (by
      have := hb x q; rwa [hbq, sub_add_cancel_left, abs_neg, Nat.abs_cast] at this)
    obtain ⟨c₁, hc₁⟩ := hseg x p
    obtain ⟨c₂, hc₂⟩ := hseg x q
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun _ => x, rfl, fun v hv => by
        obtain rfl : v = 0 := abs_nonpos_iff.1 (by simpa using hv)
        simp⟩
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    classical
    set c : ℝ → X := fun v => if 0 ≤ v then c₁ (v / n) else c₂ (-v / n)
    have hmem : ∀ v : ℝ, 0 ≤ v → v ≤ n → v / n ∈ Icc (0 : ℝ) 1 := fun v h h' =>
      ⟨div_nonneg h hn'.le, (div_le_one hn').2 h'⟩
    have hb₁ : ∀ v : ℝ, 0 ≤ v → v ≤ n → b (c₁ (v / n)) = b x - v := fun v h h' => by
      have h1 := abs_le.1 (hb x (c₁ (v / n)))
      have h2 := abs_le.1 (hb p (c₁ (v / n)))
      rw [hc₁.dist_left (hmem v h h'), hdp, div_mul_cancel₀ _ hn'.ne'] at h1
      rw [dist_comm, hc₁.dist_right (hmem v h h'), hdp, sub_mul, one_mul,
        div_mul_cancel₀ _ hn'.ne', hbp] at h2
      linarith
    have hb₂ : ∀ v : ℝ, 0 ≤ v → v ≤ n → b (c₂ (v / n)) = b x + v := fun v h h' => by
      have h1 := abs_le.1 (hb x (c₂ (v / n)))
      have h2 := abs_le.1 (hb q (c₂ (v / n)))
      rw [hc₂.dist_left (hmem v h h'), hdq, div_mul_cancel₀ _ hn'.ne'] at h1
      rw [dist_comm, hc₂.dist_right (hmem v h h'), hdq, sub_mul, one_mul,
        div_mul_cancel₀ _ hn'.ne', hbq] at h2
      linarith
    have hbc : ∀ v : ℝ, |v| ≤ n → b (c v) = b x - v := fun v hv => by
      by_cases h : 0 ≤ v
      · simp only [c, if_pos h]
        exact hb₁ v h ((le_abs_self v).trans hv)
      · simp only [c, if_neg h]
        rw [hb₂ (-v) (by linarith) ((neg_le_abs v).trans hv), sub_eq_add_neg]
    have h0 : c 0 = x := by simp [c, hc₁.1]
    have hlen : ∀ v : ℝ, |v| ≤ n → dist x (c v) ≤ |v| := fun v hv => by
      by_cases h : 0 ≤ v
      · simp only [c, if_pos h]
        rw [hc₁.dist_left (hmem v h ((le_abs_self v).trans hv)), hdp, div_mul_cancel₀ _ hn'.ne']
        exact le_abs_self v
      · simp only [c, if_neg h]
        rw [hc₂.dist_left (hmem (-v) (by linarith) ((neg_le_abs v).trans hv)), hdq,
          div_mul_cancel₀ _ hn'.ne']
        exact neg_le_abs v
    refine ⟨c, h0, fun v hv => ⟨hbc v hv, fun w hw => ?_⟩⟩
    by_cases h : 0 ≤ v <;> by_cases h' : 0 ≤ w
    · simp only [c, if_pos h, if_pos h']
      rw [hc₁.2.2 _ (hmem v h ((le_abs_self v).trans hv)) _ (hmem w h' ((le_abs_self w).trans hw)),
        hdp, ← sub_div, abs_div, Nat.abs_cast, div_mul_cancel₀ _ hn'.ne']
    · refine (dist_triangle _ x _).trans ?_
      rw [dist_comm (c v) x]
      refine (add_le_add (hlen v hv) (hlen w hw)).trans_eq ?_
      rw [abs_of_nonneg h, abs_of_neg (not_le.1 h'), abs_of_nonneg (by linarith : 0 ≤ v - w)]
      ring
    · refine (dist_triangle _ x _).trans ?_
      rw [dist_comm (c v) x]
      refine (add_le_add (hlen v hv) (hlen w hw)).trans_eq ?_
      rw [abs_of_neg (not_le.1 h), abs_of_nonneg h', abs_of_nonpos (by linarith : v - w ≤ 0)]
      ring
    · simp only [c, if_neg h, if_neg h']
      rw [hc₂.2.2 _ (hmem (-v) (by linarith) ((neg_le_abs v).trans hv)) _
          (hmem (-w) (by linarith) ((neg_le_abs w).trans hw)),
        hdq, ← sub_div, abs_div, Nat.abs_cast, div_mul_cancel₀ _ hn'.ne', neg_sub_neg, abs_sub_comm]
  choose c hc0 hc using hpt
  have hev : ∀ v : ℝ, ∀ᶠ n : ℕ in (hyperfilter ℕ : Filter ℕ), |v| ≤ n := fun v =>
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop |v|).filter_mono
      (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)
  obtain ⟨σ, hσ⟩ := exists_tendsto_of_bounded (hyperfilter ℕ) c x fun v => ⟨|v|, by
    filter_upwards [hev v, hev 0] with n hn hn0
    simpa [hc0] using (hc n v hn).2 0 hn0⟩
  have hcont : Continuous b := (LipschitzWith.of_dist_le_mul (K := 1) fun y z => by
    rw [Real.dist_eq, NNReal.coe_one, one_mul]; exact hb y z).continuous
  have hσb : ∀ u, b (σ u) = b x - u := fun u => tendsto_nhds_unique
    ((hcont.tendsto _).comp (hσ u))
    (tendsto_const_nhds.congr' ((hev u).mono fun n hn => ((hc n u hn).1).symm))
  refine ⟨σ, Isometry.of_dist_eq fun u v => le_antisymm ?_ ?_,
    tendsto_nhds_unique (hσ 0) (by simp only [hc0]; exact tendsto_const_nhds), hσb⟩
  · rw [Real.dist_eq]
    exact le_of_tendsto ((hσ u).dist (hσ v))
      (((hev u).and (hev v)).mono fun n hn => (hc n u hn.1).2 v hn.2)
  · have := hb (σ u) (σ v)
    rwa [hσb, hσb, sub_sub_sub_cancel_left, abs_sub_comm, ← Real.dist_eq] at this

/-- **Splitting along descending lines.**  A `1`-Lipschitz function with a line through each point
along which it falls at unit speed is the coordinate of a real factor of the space. -/
theorem exists_splitting_of_descending (hX : IsNonnegCurved X) {b : X → ℝ}
    (hb : ∀ x y, |b x - b y| ≤ dist x y)
    (hline : ∀ x, ∃ σ : ℝ → X, Isometry σ ∧ σ 0 = x ∧ ∀ u, b (σ u) = b x - u) :
    ∃ π : X → X, (∀ x, b (π x) = 0) ∧ (∀ x, b x = 0 → π x = x) ∧
      (∀ x y, dist x y ^ 2 = (b x - b y) ^ 2 + dist (π x) (π y) ^ 2) ∧
      ∀ x u, ∃ y, b y = u ∧ π y = π x := by
  choose σ hσ hσ0 hσb' using hline
  have key : ∀ x y u, dist y (σ x u) ^ 2 = dist y x ^ 2 + u ^ 2 + 2 * u * (b y - b x) :=
    fun x y u => by
    have := dist_sq_of_descending hX hb (hσ x) (fun u => by rw [hσ0]; exact hσb' x u) y u
    rwa [hσ0] at this
  have hdist : ∀ x y u v, dist (σ x u) (σ y v) ^ 2 =
      dist x y ^ 2 + (u - v) ^ 2 + 2 * (u - v) * (b y - b x) := fun x y u v => by
    rw [key y (σ x u) v, dist_comm (σ x u) y, key x y u, hσb', dist_comm y x]
    ring
  refine ⟨fun x => σ x (b x), fun x => by simp [hσb'],
    fun x hx => by simp only [hx, hσ0], fun x y => by rw [hdist]; ring,
    fun x u => ⟨σ x (b x - u), by rw [hσb']; ring, ?_⟩⟩
  rw [← dist_eq_zero, ← sq_eq_zero_iff, hdist, hσb', dist_comm, key, dist_self]
  ring

/-- **Splitting along a line.**  A proper non-negatively curved space with a line has a function
`b` and a projection to its zero set which together preserve squared distances as in a product
with the real line, and all pairs of a value and a point of the zero set occur. -/
theorem exists_splitting_of_line [ProperSpace X] (hX : IsNonnegCurved X) (hγ : Isometry γ) (o : X) :
    ∃ (b : X → ℝ) (π : X → X), b o = 0 ∧ (∀ x, b (π x) = 0) ∧ (∀ x, b x = 0 → π x = x) ∧
      (∀ x y, dist x y ^ 2 = (b x - b y) ^ 2 + dist (π x) (π y) ^ 2) ∧
      ∀ x u, ∃ y, b y = u ∧ π y = π x := by
  have hlip : ∀ x y, |(busemann γ x - busemann γ o) - (busemann γ y - busemann γ o)| ≤ dist x y :=
    fun x y => by rw [sub_sub_sub_cancel_right]; exact abs_busemann_sub_le hγ x y
  obtain ⟨π, hπ⟩ := exists_splitting_of_descending hX hlip fun x => by
    obtain ⟨σ, hσ, hσ0, hσb⟩ := exists_descending_line hX hγ x
    exact ⟨σ, hσ, hσ0, fun u => by simp only [hσb]; ring⟩
  exact ⟨fun x => busemann γ x - busemann γ o, π, sub_self _, hπ⟩

end LocalModels
