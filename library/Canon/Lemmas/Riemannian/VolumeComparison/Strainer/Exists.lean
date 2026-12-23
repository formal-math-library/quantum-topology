/-
Strained balls inside balls with controlled measure.
-/
import Canon.Lemmas.Riemannian.VolumeComparison.Strainer.Basic

/-!
# Existence of strained balls

If the measure of small balls is at most `V s ^ 3` and at least `v s ^ 3`, a ball strained by
fewer than three pairs contains two points, far apart on its scale, at which the coordinates of
the pairs nearly agree: otherwise the fibres of the coordinates over a grid would be small, and
the ball would have too little measure.  The two points are one pair more on a ball about their
midpoint.  Hence every ball contains one strained by three pairs, with a radius bounded below in
terms of `v` and `V`.

## Main results

* `LocalModels.IsStrained.exists_succ`: one pair more.
* `LocalModels.exists_pos_isStrained`: three pairs in every ball.
-/

open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal

namespace LocalModels

/-- The arithmetic of a new right angle: `P` is the distance from a point near the midpoint to a
point of an old pair, `Q` that to one of the two new points, `D` the distance between the two. -/
private theorem cross_bound {δ κ L P Q D : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hκ : κ ≤ 1) (hL : 0 ≤ L) (hQ : L / 2 ≤ Q) (hQ' : Q ≤ 3 / 2 * L) (hP : 4 * L ≤ δ * P)
    (hκP : κ * P ≤ δ * L) (hD : P - 7 * (δ * L) ≤ D) :
    (1 + κ) * (P ^ 2 + Q ^ 2) - 40 * √δ * (P * Q) ≤ D ^ 2 := by
  have hP0 : 0 ≤ P := nonneg_of_mul_nonneg_right (hP.trans' (by linarith)) hδ0
  have hδL : δ * L ≤ L := mul_le_of_le_one_left hL (by linarith)
  have hD' : 0 ≤ P - 7 * (δ * L) := by
    have : δ * P ≤ 1 / 4 * P := mul_le_mul_of_nonneg_right hδ hP0
    linarith
  have h1 : (P - 7 * (δ * L)) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hD' hD 2
  have h2 : κ * P * P ≤ δ * L * P := mul_le_mul_of_nonneg_right hκP hP0
  have h3 : (1 + κ) * Q ^ 2 ≤ 9 / 2 * L ^ 2 := by
    calc (1 + κ) * Q ^ 2 ≤ 2 * (3 / 2 * L) ^ 2 := by gcongr <;> linarith
      _ = 9 / 2 * L ^ 2 := by ring
  have h4 : L * (4 * L) ≤ L * (δ * P) := mul_le_mul_of_nonneg_left hP hL
  have h5 : 40 * (δ * (P * (L / 2))) ≤ 40 * (√δ * (P * Q)) := by
    gcongr
    exact Real.le_sqrt_of_sq_le (pow_le_of_le_one hδ0.le (by linarith) two_ne_zero)
  linarith [mul_self_nonneg (δ * L), mul_nonneg (mul_nonneg hδ0.le hL) hP0]

/-- The arithmetic of a new straight angle. -/
private theorem straight_bound {δ κ L P Q : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hκ : κ ≤ δ) (hL : 0 ≤ L) (hP : L / 2 ≤ P) (hQ : L / 2 ≤ Q) (hQ' : Q ≤ 3 / 2 * L)
    (hPQ : P + Q ≤ 2 * L * (1 + 2 * δ)) :
    P ^ 2 + (1 + κ) * Q ^ 2 - (2 * L) ^ 2 ≤ ((40 * √δ) ^ 2 - 2) * (P * Q) := by
  have h1 : (P + Q) ^ 2 ≤ (2 * L * (1 + 2 * δ)) ^ 2 := pow_le_pow_left₀ (by linarith) hPQ 2
  have h2 : κ * Q ^ 2 ≤ δ * (3 / 2 * L) ^ 2 := by gcongr; linarith
  have h3 : 1600 * δ * (L / 2 * (L / 2)) ≤ 1600 * δ * (P * Q) := by gcongr; linarith
  have h4 : δ * δ * L ^ 2 ≤ 1 / 4 * δ * L ^ 2 := by gcongr
  rw [mul_pow (40 : ℝ), Real.sq_sqrt hδ0.le]
  linarith [mul_nonneg hδ0.le (sq_nonneg L)]

variable {X : Type*} [MetricSpace X]

namespace IsStrained

variable {S : Set X} {κ δ ρ : ℝ} {m : X} {k : ℕ} {a b : Fin k → X}

/-- Two points of the ball, at distance at least `θ ρ`, have nearly the same coordinates. -/
theorem exists_pair [MeasurableSpace X] (μ : Measure X) (h : IsStrained S κ δ ρ m a b)
    (hk : k ≤ 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) {θ v V : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hV0 : 0 ≤ V) (hθ : V * θ < v * δ ^ 2)
    (hV : ∀ y ∈ closedBall m ρ, ∀ s, 0 < s → s ≤ ρ →
      μ (closedBall y s) ≤ ENNReal.ofReal (V * s ^ 3))
    (hv : ENNReal.ofReal (v * ρ ^ 3) ≤ μ (closedBall m (ρ / 4))) :
    ∃ y ∈ closedBall m (ρ / 4), ∃ z ∈ closedBall m (ρ / 4), θ * ρ ≤ dist y z ∧
      ∀ i, |dist (a i) y - dist (a i) z| ≤ δ * (θ * ρ) := by
  by_contra hcon
  push Not at hcon
  have hρ := h.pos
  have hs : 0 < θ * ρ := mul_pos hθ0 hρ
  have hsρ : θ * ρ ≤ ρ := mul_le_of_le_one_left hρ.le hθ1
  have hcell : 0 < δ * (θ * ρ) := mul_pos hδ0 hs
  -- the grid coordinates
  set q : X → Fin k → ℝ := fun y i =>
    (dist (a i) y - dist (a i) m + ρ / 4) / (δ * (θ * ρ)) with hq
  set N : ℕ := ⌊ρ / (2 * (δ * (θ * ρ)))⌋₊ + 1 with hN
  have hqmem : ∀ y ∈ closedBall m (ρ / 4), ∀ i, 0 ≤ q y i ∧ ⌊q y i⌋₊ < N := by
    intro y hy i
    rw [mem_closedBall] at hy
    have h1 := abs_le.1 ((abs_dist_sub_le y m (a i)).trans hy)
    rw [dist_comm y (a i), dist_comm m (a i)] at h1
    refine ⟨div_nonneg (by linarith) hcell.le, Nat.lt_succ_of_le (Nat.floor_mono ?_)⟩
    rw [hq, div_le_div_iff₀ hcell (by positivity)]
    nlinarith
  set cell : (Fin k → Fin N) → Set X := fun n =>
    {y ∈ closedBall m (ρ / 4) | ∀ i, ⌊q y i⌋₊ = (n i : ℕ)} with hcelldef
  have hcover : closedBall m (ρ / 4) ⊆ ⋃ n, cell n := fun y hy =>
    mem_iUnion.2 ⟨fun i => ⟨_, (hqmem y hy i).2⟩, hy, fun i => rfl⟩
  have hsmall : ∀ n, μ (cell n) ≤ ENNReal.ofReal (V * (θ * ρ) ^ 3) := by
    intro n
    rcases (cell n).eq_empty_or_nonempty with he | ⟨y, hy⟩
    · simp [he]
    refine le_trans (measure_mono fun z hz => ?_)
      (hV y (closedBall_subset_closedBall (by linarith) hy.1) _ hs hsρ)
    rw [mem_closedBall, dist_comm]
    by_contra hlt
    obtain ⟨i, hi⟩ := hcon y hy.1 z hz.1 (not_le.1 hlt).le
    have h1 : ⌊q y i⌋₊ = ⌊q z i⌋₊ := (hy.2 i).trans (hz.2 i).symm
    have h2 := Nat.floor_le (hqmem y hy.1 i).1
    have h3 := Nat.lt_floor_add_one (q y i)
    have h4 := Nat.floor_le (hqmem z hz.1 i).1
    have h5 := Nat.lt_floor_add_one (q z i)
    rw [← h1] at h4 h5
    have h6 : |q y i - q z i| < 1 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    rw [hq, ← sub_div, abs_div, abs_of_pos hcell, div_lt_one hcell,
      add_sub_add_right_eq_sub, sub_sub_sub_cancel_right] at h6
    linarith
  have hNle : (N : ℝ) ≤ 1 / (δ * θ) := by
    have h1 : ρ / (2 * (δ * (θ * ρ))) = 1 / (2 * (δ * θ)) := by field_simp
    have h2 : 1 ≤ 1 / (2 * (δ * θ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    calc (N : ℝ) = ⌊ρ / (2 * (δ * (θ * ρ)))⌋₊ + 1 := by simp [hN]
      _ ≤ ρ / (2 * (δ * (θ * ρ))) + 1 := by
        have := Nat.floor_le (a := ρ / (2 * (δ * (θ * ρ)))) (by positivity)
        linarith
      _ ≤ 1 / (δ * θ) := by
        rw [h1]
        have : 1 / (δ * θ) = 2 * (1 / (2 * (δ * θ))) := by field_simp
        linarith
  have hNk : ((N ^ k : ℕ) : ℝ) ≤ (1 / (δ * θ)) ^ 2 := by
    have h1 : (1 : ℝ) ≤ N := by simp [hN]
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ h1 hk).trans (pow_le_pow_left₀ (by positivity) hNle 2)
  have hmeas : μ (closedBall m (ρ / 4)) ≤
      ENNReal.ofReal ((1 / (δ * θ)) ^ 2 * (V * (θ * ρ) ^ 3)) := by
    refine (measure_mono hcover).trans ((measure_iUnion_fintype_le μ cell).trans ?_)
    refine (Finset.sum_le_sum fun n _ => hsmall n).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hNk (by positivity))
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hv.trans hmeas)
  have h1 : (1 / (δ * θ)) ^ 2 * (V * (θ * ρ) ^ 3) = V * θ / δ ^ 2 * ρ ^ 3 := by field_simp
  rw [h1, mul_le_mul_iff_left₀ (by positivity), le_div_iff₀ (by positivity)] at hle
  linarith

/-- A coordinate hardly changes between the two points and their midpoint. -/
theorem abs_dist_sub_midpoint_le (h : IsStrained S κ δ ρ m a b)
    (H : IsAlmostNonnegCurvedOn S κ) (hδ : 0 ≤ δ) (hκ : κ ≤ 1) {y z : X} {γ : ℝ → X}
    (hγ : IsSeg γ y z) (hy : y ∈ closedBall m ρ) (hz : z ∈ closedBall m ρ)
    (hm : γ (1 / 2) ∈ closedBall m ρ) (hyz : dist y z ≤ ρ / 2) (i : Fin k)
    (hi : |dist (a i) y - dist (a i) z| ≤ δ * dist y z) {p : X} (hp : p = a i ∨ p = b i) {q : X}
    (hq : q = y ∨ q = z) : |dist p q - dist p (γ (1 / 2))| ≤ 3 * δ * dist y z := by
  set L := dist y z
  have hδL : 0 ≤ δ * L := mul_nonneg hδ dist_nonneg
  have hmid : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have key : ∀ w, (w = a i ∨ w = b i) →
      min (dist w y) (dist w z) - δ * L / 2 ≤ dist w (γ (1 / 2)) := by
    intro w hw
    have hwS : w ∈ S := by rcases hw with rfl | rfl <;> [exact (h.mem i).1; exact (h.mem i).2]
    have hfar : ∀ x ∈ closedBall m ρ, ρ ≤ δ * dist w x := fun x hx => by
      rcases hw with rfl | rfl <;> [exact (h.far i x hx).1; exact (h.far i x hx).2]
    have hcmp := H.comparison hγ (h.subset hy) (h.subset hz) hwS _ hmid
    set M := dist w (γ (1 / 2))
    set c := min (dist w y) (dist w z)
    have hc : 0 ≤ c := le_min dist_nonneg dist_nonneg
    have h1 : c ^ 2 ≤ dist w y ^ 2 := pow_le_pow_left₀ hc (min_le_left _ _) 2
    have h2 : c ^ 2 ≤ dist w z ^ 2 := pow_le_pow_left₀ hc (min_le_right _ _) 2
    have hMρ := hfar _ hm
    have h3 : (1 + κ) * L ^ 2 / 4 ≤ δ * L / 2 * M := by
      have : L ^ 2 ≤ δ * L * M := by
        calc L ^ 2 = L * L := sq L
          _ ≤ (δ * M) * L :=
            mul_le_mul_of_nonneg_right ((hyz.trans (by linarith [h.pos])).trans hMρ) dist_nonneg
          _ = δ * L * M := by ring
      nlinarith [sq_nonneg L]
    by_contra hlt
    nlinarith [mul_pos (sub_pos.2 (not_le.1 hlt)) (lt_of_lt_of_le h.pos
      (hMρ.trans (le_of_eq rfl))), dist_nonneg (x := w) (y := γ (1 / 2))]
  have hA := key (a i) (Or.inl rfl)
  have hB := key (b i) (Or.inr rfl)
  have s1 := h.sum i y hy z hz
  have s2 := h.sum i z hz y hy
  have s3 := h.sum i _ hm y hy
  have s4 := h.sum i _ hm z hz
  rw [dist_comm z y] at s2
  rw [dist_comm (γ (1 / 2)) y, hγ.dist_left hmid] at s3
  rw [hγ.dist_right hmid] at s4
  rw [abs_le] at hi
  have a1 : dist (a i) y - δ * L ≤ min (dist (a i) y) (dist (a i) z) :=
    le_min (by linarith) (by linarith)
  have a2 : dist (a i) z - δ * L ≤ min (dist (a i) y) (dist (a i) z) :=
    le_min (by linarith) (by linarith)
  have b1 : dist (b i) y - 2 * (δ * L) ≤ min (dist (b i) y) (dist (b i) z) :=
    le_min (by linarith) (by linarith)
  have b2 : dist (b i) z - 2 * (δ * L) ≤ min (dist (b i) y) (dist (b i) z) :=
    le_min (by linarith) (by linarith)
  rw [abs_le]
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> constructor <;> linarith

/-- **One pair more.** -/
theorem exists_succ [MeasurableSpace X] (μ : Measure X) (h : IsStrained S κ δ ρ m a b)
    (H : IsAlmostNonnegCurvedOn S κ) (hk : k ≤ 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) {θ v V : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hV0 : 0 ≤ V) (hθ : V * θ < v * δ ^ 2)
    (hκ : ∀ p ∈ S, ∀ q ∈ S, κ * dist p q ≤ δ * (θ * ρ) / 2)
    (hV : ∀ y ∈ closedBall m ρ, ∀ s, 0 < s → s ≤ ρ →
      μ (closedBall y s) ≤ ENNReal.ofReal (V * s ^ 3))
    (hv : ENNReal.ofReal (v * ρ ^ 3) ≤ μ (closedBall m (ρ / 4))) :
    ∃ m', ∃ ρ', ∃ a' b' : Fin (k + 1) → X, δ * θ * ρ / 2 ≤ ρ' ∧ ρ' ≤ ρ ∧
      closedBall m' ρ' ⊆ closedBall m ρ ∧ IsStrained S κ (40 * √δ) ρ' m' a' b' := by
  obtain ⟨y, hy, z, hz, hyz, hF⟩ := h.exists_pair μ hk hδ0 hδ1 hθ0 hθ1 hV0 hθ hV hv
  have hρ := h.pos
  obtain ⟨γ, hγ⟩ := H.exists_seg y z
  have hyS : y ∈ S := h.subset (closedBall_subset_closedBall (by linarith) hy)
  have hzS : z ∈ S := h.subset (closedBall_subset_closedBall (by linarith) hz)
  rw [mem_closedBall] at hy hz
  obtain ⟨L, hL⟩ : ∃ L, dist y z = 2 * L := ⟨dist y z / 2, by ring⟩
  have hyz2 : dist y z ≤ ρ / 2 := by
    have := dist_triangle_right y z m
    linarith
  have hL0 : 0 < L := by linarith [mul_pos hθ0 hρ]
  have hL2 : L ≤ ρ / 4 := by linarith
  set m' := γ (1 / 2)
  have hmid : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hym' : dist y m' = L := by rw [hγ.dist_left hmid, hL]; ring
  have hzm' : dist z m' = L := by rw [dist_comm, hγ.dist_right hmid, hL]; ring
  have hm'm : dist m' m ≤ ρ / 2 := by
    have := dist_triangle m' y m
    rw [dist_comm m' y, hym'] at this
    linarith
  have hδL : δ * L ≤ ρ / 16 := by
    calc δ * L ≤ 1 / 4 * (ρ / 4) := by gcongr
      _ = ρ / 16 := by ring
  have hbig : closedBall m' (2 * (δ * L)) ⊆ closedBall m ρ :=
    closedBall_subset_closedBall' (by linarith)
  have hκδ : κ ≤ δ := by
    have := hκ y hyS z hzS
    nlinarith [mul_le_mul_of_nonneg_left hyz H.nonneg, mul_pos hθ0 hρ]
  have hsqrt : δ ≤ √δ := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsub : closedBall m' (δ * L) ⊆ closedBall m ρ :=
    (closedBall_subset_closedBall (by nlinarith)).trans hbig
  have hnew : ∀ q, (q = y ∨ q = z) → ∀ x, dist x m' ≤ 2 * (δ * L) →
      L * (1 - 2 * δ) ≤ dist q x ∧ dist q x ≤ L * (1 + 2 * δ) := by
    intro q hq x hx
    have hqm : dist q m' = L := by rcases hq with rfl | rfl <;> assumption
    constructor
    · have := dist_triangle q x m'
      linarith
    · have := dist_triangle q m' x
      rw [dist_comm m' x] at this
      linarith
  have hfar : ∀ q, (q = y ∨ q = z) → ∀ x ∈ closedBall m' (δ * L),
      δ * L ≤ 40 * √δ * dist q x := by
    intro q hq x hx
    rw [mem_closedBall] at hx
    have h1 := (hnew q hq x (by linarith [mul_nonneg hδ0.le hL0.le])).1
    have h2 : L / 2 ≤ dist q x := by nlinarith
    calc δ * L ≤ √δ * L := mul_le_mul_of_nonneg_right hsqrt hL0.le
      _ ≤ √δ * (40 * dist q x) := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg δ)
      _ = 40 * √δ * dist q x := by ring
  have hcross : ∀ i p, (p = a i ∨ p = b i) → ∀ q, (q = y ∨ q = z) →
      ∀ x ∈ closedBall m' (δ * L),
      (1 + κ) * (dist p x ^ 2 + dist q x ^ 2) - 40 * √δ * (dist p x * dist q x) ≤
        dist p q ^ 2 := by
    intro i p hp q hq x hx
    have hxm : x ∈ closedBall m ρ := hsub hx
    rw [mem_closedBall] at hx
    obtain ⟨hQ1, hQ2⟩ := hnew q hq x (by linarith [mul_nonneg hδ0.le hL0.le])
    have hPfar : ρ ≤ δ * dist p x := by
      rcases hp with rfl | rfl <;> [exact (h.far i x hxm).1; exact (h.far i x hxm).2]
    have hpS : p ∈ S := by rcases hp with rfl | rfl <;> [exact (h.mem i).1; exact (h.mem i).2]
    have hd := h.abs_dist_sub_midpoint_le H hδ0.le (by linarith) hγ
      (closedBall_subset_closedBall (by linarith) (mem_closedBall.2 hy))
      (closedBall_subset_closedBall (by linarith) (mem_closedBall.2 hz))
      (mem_closedBall.2 (by linarith)) hyz2 i
      ((hF i).trans (mul_le_mul_of_nonneg_left hyz hδ0.le)) hp hq
    rw [hL, abs_le] at hd
    have hPx := abs_le.1 ((abs_dist_sub_le x m' p).trans hx)
    rw [dist_comm x p, dist_comm m' p] at hPx
    have hLρ : 4 * L ≤ δ * dist p x := by linarith
    have hθL : δ * (θ * ρ) ≤ δ * (2 * L) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
    exact cross_bound hδ0 hδ1 (by linarith) hL0.le (by nlinarith) (by nlinarith) hLρ
      ((hκ p hpS x (h.subset hxm)).trans (by linarith)) (by linarith)
  refine ⟨m', δ * L, Fin.snoc a y, Fin.snoc b z, ?_, by linarith, hsub, ⟨by positivity,
    hsub.trans h.subset, ?_, ?_, ?_, ?_⟩⟩
  · calc δ * θ * ρ / 2 = δ * (θ * ρ / 2) := by ring
      _ ≤ δ * L := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
  · refine Fin.lastCases ?_ fun i => ?_ <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
    exacts [⟨hyS, hzS⟩, h.mem i]
  · refine Fin.lastCases ?_ fun i => ?_ <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
    · exact fun x hx => ⟨hfar y (Or.inl rfl) x hx, hfar z (Or.inr rfl) x hx⟩
    · intro x hx
      obtain ⟨h1, h2⟩ := h.far i x (hsub hx)
      constructor <;> nlinarith [dist_nonneg (x := a i) (y := x), dist_nonneg (x := b i) (y := x)]
  · refine Fin.lastCases ?_ fun i => ?_ <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
    · intro x hx w hw
      obtain ⟨η, hη⟩ := H.exists_seg w x
      have hnear : ∀ t ∈ Icc (0 : ℝ) 1, dist (η t) m' ≤ 2 * (δ * L) := by
        intro t ht
        rw [mem_closedBall] at hx hw
        have h1 := dist_triangle (η t) w m'
        have h2 := dist_triangle (η t) x m'
        have h3 := dist_triangle_right w x m'
        rw [dist_comm (η t) w, hη.dist_left ht] at h1
        rw [hη.dist_right ht] at h2
        nlinarith [ht.1, ht.2, dist_nonneg (x := w) (y := x)]
      rw [dist_comm x w]
      refine H.sum_dist_le hη hyS hzS (fun t ht => h.subset (hbig (hnear t ht))) (by positivity)
        fun t ht => ?_
      obtain ⟨p1, p2⟩ := hnew y (Or.inl rfl) _ (hnear t ht)
      obtain ⟨q1, q2⟩ := hnew z (Or.inr rfl) _ (hnear t ht)
      have hδL' : L * δ ≤ L * (1 / 4) := mul_le_mul_of_nonneg_left hδ1 hL0.le
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hL]
      exact straight_bound hδ0 hδ1 hκδ hL0.le (by linarith) (by linarith) (by linarith)
        (by linarith)
    · intro x hx w hw
      refine (h.sum i x (hsub hx) w (hsub hw)).trans ?_
      gcongr
      linarith [Real.sqrt_nonneg δ]
  · intro i
    induction i using Fin.lastCases with
    | last =>
      intro j
      induction j using Fin.lastCases with
      | last => exact fun hij => absurd rfl hij
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        intro _ p hp q hq x hx
        rw [dist_comm p q, add_comm (dist p x ^ 2), mul_comm (dist p x)]
        exact hcross j q hq p hp x hx
    | cast i =>
      intro j
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        intro _ p hp q hq x hx
        exact hcross i p hp q hq x hx
      | cast j =>
        simp only [Fin.snoc_castSucc]
        intro hij p hp q hq x hx
        refine le_trans ?_ (h.cross i j (fun e => hij (e ▸ rfl)) p hp q hq x (hsub hx))
        gcongr
        linarith [Real.sqrt_nonneg δ]

end IsStrained

/-- **Strained balls exist.** If balls of radius `r ≤ ρ` about the points of `closedBall m ρ` have
measure between `v r ^ 3` and `V r ^ 3`, and `κ` times the diameter of `S` is small against `ρ`,
then a ball in `closedBall m ρ`, of radius at least `c ρ`, is strained by three pairs. -/
theorem exists_pos_isStrained {v V : ℝ} (hv0 : 0 < v) (hV0 : 0 < V) :
    ∃ c : ℝ, 0 < c ∧ ∀ (X : Type*) [MetricSpace X] [MeasurableSpace X] (μ : Measure X)
      (S : Set X) (κ ρ : ℝ) (m : X), IsAlmostNonnegCurvedOn S κ → 0 < ρ →
      closedBall m ρ ⊆ S → (∀ p ∈ S, ∀ q ∈ S, κ * dist p q ≤ c * ρ) →
      (∀ y ∈ closedBall m ρ, ∀ r, 0 < r → r ≤ ρ →
        μ (closedBall y r) ≤ ENNReal.ofReal (V * r ^ 3) ∧
          ENNReal.ofReal (v * r ^ 3) ≤ μ (closedBall y r)) →
      ∃ m' ρ', ∃ a b : Fin 3 → X, c * ρ ≤ ρ' ∧ ρ' ≤ ρ ∧ closedBall m' ρ' ⊆ closedBall m ρ ∧
        IsStrained S κ (1 / 12) ρ' m' a b := by
  -- the qualities, from the last to the first
  set δ₂ : ℝ := (1 / 480) ^ 2 with hd2
  set δ₁ : ℝ := (δ₂ / 40) ^ 2 with hd1
  set δ₀ : ℝ := (δ₁ / 40) ^ 2 with hd0
  have hpos₂ : 0 < δ₂ := by positivity
  have hpos₁ : 0 < δ₁ := by positivity
  have hpos₀ : 0 < δ₀ := by positivity
  have hle₂ : δ₂ ≤ 1 / 4 := by norm_num [hd2]
  have hle₁ : δ₁ ≤ δ₂ := by norm_num [hd1, hd2]
  have hle₀ : δ₀ ≤ δ₁ := by norm_num [hd0, hd1, hd2]
  have hs₂ : 40 * √δ₂ = 1 / 12 := by
    rw [hd2, Real.sqrt_sq (by norm_num)]
    norm_num
  have hs₁ : 40 * √δ₁ = δ₂ := by rw [hd1, Real.sqrt_sq (by positivity)]; ring
  have hs₀ : 40 * √δ₀ = δ₁ := by rw [hd0, Real.sqrt_sq (by positivity)]; ring
  set θ := min 1 (v * δ₀ ^ 2 / (128 * V))
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθ : ∀ δ, δ₀ ≤ δ → V * θ < v / 64 * δ ^ 2 := fun δ hδ => by
    calc V * θ ≤ V * (v * δ₀ ^ 2 / (128 * V)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hV0.le
      _ = v / 128 * δ₀ ^ 2 := by field_simp
      _ < v / 64 * δ₀ ^ 2 := by gcongr; linarith
      _ ≤ v / 64 * δ ^ 2 := by gcongr
  set f := δ₀ * θ / 2 with hf
  have hf0 : 0 < f := by positivity
  have hf1 : f ≤ 1 := by
    calc f ≤ 1 * 1 / 2 := by
          rw [hf]; gcongr <;> [norm_num [hd0, hd1, hd2]; exact min_le_left _ _]
      _ ≤ 1 := by norm_num
  refine ⟨f * f * f, by positivity, fun X _ _ μ S κ ρ m H hρ hS hκ hμ => ?_⟩
  have hmeas : ∀ m' ρ', 0 < ρ' → ρ' ≤ ρ → closedBall m' ρ' ⊆ closedBall m ρ →
      (∀ y ∈ closedBall m' ρ', ∀ s, 0 < s → s ≤ ρ' →
        μ (closedBall y s) ≤ ENNReal.ofReal (V * s ^ 3)) ∧
      ENNReal.ofReal (v / 64 * ρ' ^ 3) ≤ μ (closedBall m' (ρ' / 4)) := fun m' ρ' h0 hle hsub =>
    ⟨fun y hy s hs hsρ => (hμ y (hsub hy) s hs (hsρ.trans hle)).1,
      le_trans (le_of_eq (congrArg ENNReal.ofReal (by ring)))
        (hμ m' (hsub (mem_closedBall_self h0.le)) (ρ' / 4) (by positivity) (by linarith)).2⟩
  have hκ' : ∀ δ ρ', δ₀ ≤ δ → f * f * ρ ≤ ρ' → ∀ p ∈ S, ∀ q ∈ S,
      κ * dist p q ≤ δ * (θ * ρ') / 2 := fun δ ρ' hδ hρ' p hp q hq =>
    (hκ p hp q hq).trans <| by
      calc f * f * f * ρ = δ₀ * (θ * (f * f * ρ)) / 2 := by rw [hf]; ring
        _ ≤ δ * (θ * ρ') / 2 := by
          have : 0 ≤ f * f * ρ := by positivity
          gcongr
  have h₀ : IsStrained S κ δ₀ ρ m ![] ![] :=
    ⟨hρ, hS, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨hV₀, hv₀⟩ := hmeas m ρ hρ le_rfl subset_rfl
  obtain ⟨m₁, ρ₁, a₁, b₁, hl₁, hu₁, hc₁, h₁⟩ := h₀.exists_succ μ H (by norm_num) hpos₀
    (by linarith) hθ0 (min_le_left _ _) hV0.le (hθ _ le_rfl)
    (hκ' _ ρ le_rfl (by nlinarith [mul_le_mul hf1 hf1 hf0.le zero_le_one])) hV₀ hv₀
  rw [hs₀] at h₁
  have hl₁' : f * ρ ≤ ρ₁ := by rw [hf]; linarith
  obtain ⟨hV₁, hv₁⟩ := hmeas m₁ ρ₁ h₁.pos hu₁ hc₁
  obtain ⟨m₂, ρ₂, a₂, b₂, hl₂, hu₂, hc₂, h₂⟩ := h₁.exists_succ μ H (by norm_num) hpos₁
    (by linarith) hθ0 (min_le_left _ _) hV0.le (hθ _ hle₀)
    (hκ' _ ρ₁ hle₀ (by nlinarith [mul_le_mul_of_nonneg_left hl₁' hf0.le])) hV₁ hv₁
  rw [hs₁] at h₂
  have hl₂' : f * f * ρ ≤ ρ₂ := by
    calc f * f * ρ = f * (f * ρ) := by ring
      _ ≤ f * ρ₁ := mul_le_mul_of_nonneg_left hl₁' hf0.le
      _ ≤ δ₁ * θ * ρ₁ / 2 := by
        rw [hf]
        have := h₁.pos.le
        nlinarith [mul_le_mul_of_nonneg_right hle₀ (mul_nonneg hθ0.le this)]
      _ ≤ ρ₂ := hl₂
  obtain ⟨hV₂, hv₂⟩ := hmeas m₂ ρ₂ h₂.pos (hu₂.trans hu₁) (hc₂.trans hc₁)
  obtain ⟨m₃, ρ₃, a₃, b₃, hl₃, hu₃, hc₃, h₃⟩ := h₂.exists_succ μ H le_rfl hpos₂ hle₂ hθ0
    (min_le_left _ _) hV0.le (hθ _ (hle₀.trans hle₁))
    (hκ' _ ρ₂ (hle₀.trans hle₁) hl₂') hV₂ hv₂
  rw [hs₂] at h₃
  refine ⟨m₃, ρ₃, a₃, b₃, ?_, (hu₃.trans hu₂).trans hu₁, (hc₃.trans hc₂).trans hc₁, h₃⟩
  calc f * f * f * ρ = f * (f * f * ρ) := by ring
    _ ≤ f * ρ₂ := mul_le_mul_of_nonneg_left hl₂' hf0.le
    _ ≤ δ₂ * θ * ρ₂ / 2 := by
      rw [hf]
      have := h₂.pos.le
      nlinarith [mul_le_mul_of_nonneg_right (hle₀.trans hle₁) (mul_nonneg hθ0.le this)]
    _ ≤ ρ₃ := hl₃

end LocalModels
