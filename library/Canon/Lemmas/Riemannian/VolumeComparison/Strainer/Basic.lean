/-
Strained balls in spaces of almost non-negative curvature.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Basic
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.SupportFunctions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Strained balls

A ball is strained by pairs of points when, seen from each of its points, the two points of a pair
lie in nearly opposite directions and those of different pairs at nearly right angles.  Then the
distances from one point of each pair are coordinates: their map is open, with a Lipschitz section
up to a universal factor, so a ball strained by three pairs has a universal share of the measure
of the Euclidean ball, whatever the volume of larger balls.

Angles are read by distances alone.  Of the Riemannian structure two facts are used: the
comparison along segments, and the first variation for the sum of two distances.

## Main results

* `LocalModels.IsAlmostNonnegCurvedOn`: the two facts on a set.
* `LocalModels.IsAlmostNonnegCurvedOn.sum_dist_le`: that sum is nearly constant where the two
  points are nearly opposite.
* `LocalModels.IsStrained`: strained balls.
* `LocalModels.IsStrained.le_hausdorffMeasure_closedBall`: their measure.
-/

open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal

namespace LocalModels

variable {X : Type*} [MetricSpace X]

/-- Curvature nearly non-negative on a set `S`, with error `κ`, as it is seen by distances. -/
structure IsAlmostNonnegCurvedOn (S : Set X) (κ : ℝ) : Prop where
  /-- Segments exist. -/
  exists_seg : ∀ x y : X, ∃ γ, IsSeg γ x y
  /-- The error is non-negative. -/
  nonneg : 0 ≤ κ
  /-- The squared distance along a segment is at least as concave as in the plane, up to `κ`. -/
  comparison : ∀ {γ : ℝ → X} {a b p : X}, IsSeg γ a b → a ∈ S → b ∈ S → p ∈ S →
    ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * dist p a ^ 2 + t * dist p b ^ 2 -
      (1 + κ) * dist a b ^ 2 * (t * (1 - t)) ≤ dist p (γ t) ^ 2
  /-- Where `a` and `b` are seen from `q` at an angle near `π`, the sum of the distances to them
  changes slowly along every segment from `q`. -/
  eventually_sum_le : ∀ {γ : ℝ → X} {a b q c : X}, IsSeg γ q c → a ∈ S → b ∈ S → q ∈ S → c ∈ S →
    0 < dist a q → 0 < dist b q → ∀ {δ : ℝ}, 0 ≤ δ →
    dist a q ^ 2 + (1 + κ) * dist b q ^ 2 - dist a b ^ 2 ≤
      (δ ^ 2 - 2) * (dist a q * dist b q) → ∀ ε > 0,
    ∀ᶠ h in 𝓝[>] (0 : ℝ), dist a (γ h) + dist b (γ h) ≤
      dist a q + dist b q + (δ + ε) * (h * dist q c)

/-- The part of a segment after one of its points is a segment. -/
theorem IsSeg.part {γ : ℝ → X} {x y : X} (h : IsSeg γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsSeg (fun s => γ (t + s * (1 - t))) (γ t) y := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, t + s * (1 - t) ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by nlinarith [ht.1, ht.2, hs.1], by nlinarith [ht.1, ht.2, hs.2]⟩
  refine ⟨by simp, by simp [h.2.1], fun s hs u hu => ?_⟩
  rw [h.2.2 _ (hmem s hs) _ (hmem u hu), h.dist_right ht,
    show t + s * (1 - t) - (t + u * (1 - t)) = (s - u) * (1 - t) by ring, abs_mul,
    abs_of_nonneg (sub_nonneg.2 ht.2)]
  ring

namespace IsAlmostNonnegCurvedOn

variable {S : Set X} {κ : ℝ}

/-- If `a` and `b` are seen from the points of a segment at angles near `π`, the sum of the
distances to them changes slowly along it. -/
theorem sum_dist_le (H : IsAlmostNonnegCurvedOn S κ) {γ : ℝ → X} {a b y z : X} (hγ : IsSeg γ y z)
    (ha : a ∈ S) (hb : b ∈ S) (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) {δ : ℝ} (hδ : 0 ≤ δ)
    (hang : ∀ t ∈ Icc (0 : ℝ) 1, 0 < dist a (γ t) ∧ 0 < dist b (γ t) ∧
      dist a (γ t) ^ 2 + (1 + κ) * dist b (γ t) ^ 2 - dist a b ^ 2 ≤
        (δ ^ 2 - 2) * (dist a (γ t) * dist b (γ t))) :
    dist a z + dist b z ≤ dist a y + dist b y + δ * dist y z := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set ε := η / (dist y z + 1) with hεdef
  have hε : 0 < ε := div_pos hη (by positivity)
  have hεη : ε * dist y z ≤ η := by
    rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [dist_nonneg (x := y) (y := z)]
  rcases (dist_nonneg (x := y) (y := z)).eq_or_lt with h0 | h0
  · rw [dist_eq_zero.1 h0.symm]
    simp [hη.le]
  suffices h : dist a (γ 1) + dist b (γ 1) ≤ dist a y + dist b y + (δ + ε) * (1 * dist y z) by
    rw [hγ.2.1] at h
    linarith
  have hc : ContinuousOn (fun t => dist a (γ t) + dist b (γ t)) (Icc 0 1) :=
    (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hγ.continuousOn)).add
      (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hγ.continuousOn))
  refine image_le_of_liminf_slope_right_le_deriv_boundary hc
    (B := fun t => dist a y + dist b y + (δ + ε) * (t * dist y z))
    (B' := fun _ => (δ + ε) * dist y z) (by simp [hγ.1]) (by fun_prop)
    (fun t _ => (((hasDerivWithinAt_id t _).mul_const _).const_mul _).const_add _ |>.congr_deriv
      (by ring)) (fun t ht r hr => ?_) (right_mem_Icc.2 zero_le_one)
  have htI := Ico_subset_Icc_self ht
  have h1t : 0 < 1 - t := sub_pos.2 ht.2
  have hlim : Tendsto (fun u => (u - t) / (1 - t)) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((by fun_prop : Continuous fun u : ℝ => (u - t) / (1 - t)).tendsto' t 0 (by simp)).mono_left
        nhdsWithin_le_nhds) ?_
    exact eventually_nhdsWithin_of_forall fun u hu => div_pos (sub_pos.2 hu) h1t
  obtain ⟨hpa, hpb, hle⟩ := hang t htI
  have hz : z ∈ S := hγ.2.1 ▸ hmem 1 (right_mem_Icc.2 zero_le_one)
  refine Eventually.frequently ?_
  filter_upwards [hlim.eventually
    (H.eventually_sum_le (hγ.part htI) ha hb (hmem t htI) hz hpa hpb hδ hle ε hε),
    self_mem_nhdsWithin] with u hu (hu' : t < u)
  rw [hγ.dist_right htI, show (u - t) / (1 - t) * ((1 - t) * dist y z) = (u - t) * dist y z by
    field_simp] at hu
  simp only [show t + (u - t) / (1 - t) * (1 - t) = u by field_simp; ring] at hu
  rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hu')]
  nlinarith [mul_lt_mul_of_pos_right hr (sub_pos.2 hu'), hu]

end IsAlmostNonnegCurvedOn

/-- The closed ball of radius `ρ` about `m` is strained by the pairs `(a i, b i)` with quality
`δ`: from its points they are far away, the two distances of a pair have nearly constant sum, and
different pairs are seen at angles at least nearly a right angle. -/
structure IsStrained (S : Set X) (κ δ ρ : ℝ) (m : X) {k : ℕ} (a b : Fin k → X) : Prop where
  /-- The radius is positive. -/
  pos : 0 < ρ
  /-- The ball lies in `S`. -/
  subset : closedBall m ρ ⊆ S
  /-- The pairs lie in `S`. -/
  mem : ∀ i, a i ∈ S ∧ b i ∈ S
  /-- The pairs are far away. -/
  far : ∀ i, ∀ y ∈ closedBall m ρ, ρ ≤ δ * dist (a i) y ∧ ρ ≤ δ * dist (b i) y
  /-- The sum of the distances to a pair changes slowly. -/
  sum : ∀ i, ∀ y ∈ closedBall m ρ, ∀ z ∈ closedBall m ρ,
    dist (a i) y + dist (b i) y ≤ dist (a i) z + dist (b i) z + δ * dist y z
  /-- Different pairs are seen at nearly a right angle or more. -/
  cross : ∀ i j, i ≠ j → ∀ p, (p = a i ∨ p = b i) → ∀ q, (q = a j ∨ q = b j) →
    ∀ y ∈ closedBall m ρ,
    (1 + κ) * (dist p y ^ 2 + dist q y ^ 2) - δ * (dist p y * dist q y) ≤ dist p q ^ 2

namespace IsStrained

variable {S : Set X} {κ δ ρ : ℝ} {m : X} {k : ℕ} {a b : Fin k → X}

/-- Moving towards a point of one pair brings one hardly nearer to a point of another. -/
theorem le_dist_toward (h : IsStrained S κ δ ρ m a b) (H : IsAlmostNonnegCurvedOn S κ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {i j : Fin k} (hij : i ≠ j) {p q : X} (hp : p = a i ∨ p = b i)
    (hq : q = a j ∨ q = b j) {y : X} (hy : y ∈ closedBall m ρ) {η : ℝ → X} (hη : IsSeg η y p)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hsρ : s * dist y p ≤ ρ) :
    dist q y - δ * (s * dist y p) ≤ dist q (η s) := by
  have hpS : p ∈ S := by rcases hp with rfl | rfl <;> [exact (h.mem i).1; exact (h.mem i).2]
  have hqS : q ∈ S := by rcases hq with rfl | rfl <;> [exact (h.mem j).1; exact (h.mem j).2]
  have hcmp := H.comparison hη (h.subset hy) hpS hqS s hs
  have hcross := h.cross i j hij p hp q hq y hy
  rw [dist_comm p y, dist_comm q p] at *
  have hqfar : ρ ≤ δ * dist q y := by
    rcases hq with rfl | rfl <;> [exact (h.far j y hy).1; exact (h.far j y hy).2]
  set A := dist q y
  set B := dist y p
  set C := dist p q
  have h1 : δ * (s * B) ≤ A := by
    calc δ * (s * B) ≤ δ * ρ := mul_le_mul_of_nonneg_left hsρ hδ0
      _ ≤ δ * (δ * A) := mul_le_mul_of_nonneg_left hqfar hδ0
      _ ≤ 1 * (1 * A) := by gcongr
      _ = A := by ring
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg (le_trans ?_ hcmp)
  have h2 := mul_le_mul_of_nonneg_left hcross hs.1
  have h3 : 0 ≤ (1 + κ) * B ^ 2 * (s * s) :=
    mul_nonneg (mul_nonneg (by linarith [H.nonneg]) (sq_nonneg B)) (mul_self_nonneg s)
  have h4 : 0 ≤ s * κ * A ^ 2 := mul_nonneg (mul_nonneg hs.1 H.nonneg) (sq_nonneg A)
  have h5 : δ * (s * B) * (δ * (s * B)) ≤ A * (δ * (s * B)) :=
    mul_le_mul_of_nonneg_right h1 (mul_nonneg hδ0 (mul_nonneg hs.1 dist_nonneg))
  linarith

/-- One coordinate can be moved by `c` at cost `|c|`, keeping the others up to `2 δ |c|`. -/
theorem exists_move (h : IsStrained S κ δ ρ m a b) (H : IsAlmostNonnegCurvedOn S κ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {y : X} (i : Fin k) {c : ℝ} (hy : dist y m + |c| ≤ ρ) :
    ∃ z, dist y z ≤ |c| ∧ |dist (a i) z - dist (a i) y - c| ≤ 2 * δ * |c| ∧
      ∀ j, j ≠ i → |dist (a j) z - dist (a j) y| ≤ 2 * δ * |c| := by
  have hym : y ∈ closedBall m ρ := by
    rw [mem_closedBall]; linarith [abs_nonneg c]
  -- towards `p`, a point of the pair `i`, by the distance `t`
  have key : ∀ p, (p = a i ∨ p = b i) → ∃ z, z ∈ closedBall m ρ ∧ dist y z = |c| ∧
      dist p z = dist p y - |c| ∧
      ∀ j, j ≠ i → ∀ q, (q = a j ∨ q = b j) → dist q y - δ * |c| ≤ dist q z := by
    intro p hp
    obtain ⟨η, hη⟩ := H.exists_seg y p
    have hpfar : ρ ≤ δ * dist p y := by
      rcases hp with rfl | rfl <;> [exact (h.far i y hym).1; exact (h.far i y hym).2]
    have hcρ : |c| ≤ ρ := by linarith [dist_nonneg (x := y) (y := m)]
    have hpos : 0 < dist p y := by
      by_contra hle
      have : dist p y = 0 := le_antisymm (not_lt.1 hle) dist_nonneg
      rw [this, mul_zero] at hpfar
      linarith [h.pos]
    have hle : |c| ≤ dist p y :=
      hcρ.trans (hpfar.trans (mul_le_of_le_one_left hpos.le hδ1))
    rw [dist_comm p y] at hpos hle
    set s := |c| / dist y p
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (abs_nonneg c) hpos.le, (div_le_one hpos).2 hle⟩
    have hsd : s * dist y p = |c| := div_mul_cancel₀ _ hpos.ne'
    refine ⟨η s, ?_, by rw [hη.dist_left hs, hsd], ?_, fun j hj q hq => ?_⟩
    · rw [mem_closedBall, dist_comm]
      have := dist_triangle m y (η s)
      rw [hη.dist_left hs, hsd, dist_comm m y] at this
      linarith
    · rw [dist_comm p (η s), hη.dist_right hs, sub_mul, one_mul, hsd, dist_comm p y]
    · simpa only [hsd] using
        h.le_dist_toward H hδ0 hδ1 (Ne.symm hj) hp hq hym hη hs (hsd.trans_le hcρ)
  have hcases : ∀ z, z ∈ closedBall m ρ → dist y z = |c| →
      (dist (a i) z = dist (a i) y - |c| ∧ c ≤ 0 ∨
        dist (b i) z = dist (b i) y - |c| ∧ 0 ≤ c) →
      (∀ j, j ≠ i → ∀ q, (q = a j ∨ q = b j) → dist q y - δ * |c| ≤ dist q z) →
      dist y z ≤ |c| ∧ |dist (a i) z - dist (a i) y - c| ≤ 2 * δ * |c| ∧
        ∀ j, j ≠ i → |dist (a j) z - dist (a j) y| ≤ 2 * δ * |c| := by
    intro z hz hyz hi hj
    refine ⟨hyz.le, ?_, fun j hji => ?_⟩
    · rcases hi with ⟨he, hc⟩ | ⟨he, hc⟩
      · rw [he, abs_of_nonpos hc]
        simp only [sub_neg_eq_add, add_sub_cancel_left, sub_self, abs_zero]
        nlinarith
      · have h1 := h.sum i z hz y hym
        have h2 := h.sum i y hym z hz
        rw [dist_comm z y, hyz] at h1
        rw [hyz] at h2
        rw [abs_of_nonneg hc] at he h1 h2 ⊢
        rw [abs_le]
        constructor <;> nlinarith
    · have h1 := h.sum j z hz y hym
      rw [dist_comm z y, hyz] at h1
      have h2 := hj j hji (a j) (Or.inl rfl)
      have h3 := hj j hji (b j) (Or.inr rfl)
      have h4 : 0 ≤ δ * |c| := mul_nonneg hδ0 (abs_nonneg c)
      rw [abs_le]
      constructor <;> linarith
  rcases le_total c 0 with hc | hc
  · obtain ⟨z, hz, hyz, he, hj⟩ := key (a i) (Or.inl rfl)
    exact ⟨z, hcases z hz hyz (Or.inl ⟨he, hc⟩) hj⟩
  · obtain ⟨z, hz, hyz, he, hj⟩ := key (b i) (Or.inr rfl)
    exact ⟨z, hcases z hz hyz (Or.inr ⟨he, hc⟩) hj⟩

/-- With three pairs all coordinates can be moved at once, up to half of the move. -/
theorem exists_move_three {a b : Fin 3 → X} (h : IsStrained S κ δ ρ m a b)
    (H : IsAlmostNonnegCurvedOn S κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 12) {y : X} {Δ : Fin 3 → ℝ}
    {D : ℝ} (hΔ : ∀ i, |Δ i| ≤ D) (hy : dist y m + 3 * D ≤ ρ) :
    ∃ z, dist y z ≤ 3 * D ∧ ∀ i, |dist (a i) z - dist (a i) y - Δ i| ≤ D / 2 := by
  have hδ1 : δ ≤ 1 := by linarith
  have hD : 0 ≤ D := (abs_nonneg _).trans (hΔ 0)
  obtain ⟨z₀, hd₀, he₀, ho₀⟩ := h.exists_move H hδ0 hδ1 0 (c := Δ 0) (y := y) (by linarith [hΔ 0])
  have t₁ := dist_triangle z₀ y m
  rw [dist_comm z₀ y] at t₁
  obtain ⟨z₁, hd₁, he₁, ho₁⟩ := h.exists_move H hδ0 hδ1 1 (c := Δ 1) (y := z₀)
    (by linarith [hΔ 0, hΔ 1])
  have t₂ := dist_triangle z₁ z₀ m
  rw [dist_comm z₁ z₀] at t₂
  obtain ⟨z₂, hd₂, he₂, ho₂⟩ := h.exists_move H hδ0 hδ1 2 (c := Δ 2) (y := z₁)
    (by linarith [hΔ 0, hΔ 1, hΔ 2])
  refine ⟨z₂, by linarith [dist_triangle y z₀ z₂, dist_triangle z₀ z₁ z₂, hΔ 0, hΔ 1, hΔ 2],
    fun i => ?_⟩
  have hb : ∀ j, 2 * δ * |Δ j| ≤ D / 6 := fun j => by
    calc 2 * δ * |Δ j| ≤ 2 * (1 / 12) * D := by gcongr; exact hΔ j
      _ = D / 6 := by ring
  simp only [abs_le] at he₀ he₁ he₂ ho₀ ho₁ ho₂ ⊢
  fin_cases i
  · have e1 := ho₁ 0 (by decide)
    have e2 := ho₂ 0 (by decide)
    simp only [Fin.isValue, Fin.zero_eta] at e1 e2 ⊢
    constructor <;> linarith [hb 0, hb 1, hb 2]
  · have e1 := ho₀ 1 (by decide)
    have e2 := ho₂ 1 (by decide)
    simp only [Fin.isValue, Fin.mk_one] at e1 e2 ⊢
    constructor <;> linarith [hb 0, hb 1, hb 2]
  · have e1 := ho₀ 2 (by decide)
    have e2 := ho₁ 2 (by decide)
    simp only [Fin.isValue, Fin.reduceFinMk] at e1 e2 ⊢
    constructor <;> linarith [hb 0, hb 1, hb 2]

/-- **The coordinates of a ball strained by three pairs cover a cube.** -/
theorem exists_eq [ProperSpace X] {a b : Fin 3 → X} (h : IsStrained S κ δ ρ m a b)
    (H : IsAlmostNonnegCurvedOn S κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 12) {v : Fin 3 → ℝ}
    (hv : ∀ i, |v i - dist (a i) m| ≤ ρ / 8) :
    ∃ z ∈ closedBall m ρ, ∀ i, dist (a i) z = v i := by
  set D : ℕ → ℝ := fun n => ρ / 8 / 2 ^ n with hD
  -- each step halves the error
  have step : ∀ n, ∀ y : X, (dist y m + 6 * D n ≤ ρ ∧ ∀ i, |v i - dist (a i) y| ≤ D n) →
      ∃ z, dist y z ≤ 3 * D n ∧
        (dist z m + 6 * D (n + 1) ≤ ρ ∧ ∀ i, |v i - dist (a i) z| ≤ D (n + 1)) := by
    rintro n y ⟨hy, hvy⟩
    have hDn : D (n + 1) = D n / 2 := by simp only [hD, pow_succ]; ring
    have hD0 : 0 ≤ D n := (abs_nonneg _).trans (hvy 0)
    obtain ⟨z, hz, hzi⟩ := h.exists_move_three H hδ0 hδ hvy (y := y) (by linarith)
    refine ⟨z, hz, ?_, fun i => ?_⟩
    · have := dist_triangle z y m
      rw [dist_comm z y] at this
      rw [hDn]
      linarith
    · rw [hDn, abs_sub_comm]
      refine le_trans (le_of_eq ?_) (hzi i)
      congr 1
      ring
  choose! f hf using step
  let u : ℕ → X := fun n => Nat.rec m (fun n y => f n y) n
  have hu : ∀ n, dist (u n) m + 6 * D n ≤ ρ ∧ ∀ i, |v i - dist (a i) (u n)| ≤ D n := by
    intro n
    induction n with
    | zero => exact ⟨by simp [u, hD]; linarith [h.pos], by simpa [u, hD] using hv⟩
    | succ n ih => exact (hf n (u n) ih).2
  have hdist : ∀ n, dist (u n) (u (n + 1)) ≤ 6 * (ρ / 8) / 2 / 2 ^ n := fun n =>
    ((hf n (u n) (hu n)).1).trans_eq (by simp only [hD]; ring)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hdist)
  refine ⟨z, ?_, fun i => ?_⟩
  · rw [mem_closedBall]
    refine le_of_tendsto (hz.dist tendsto_const_nhds) (Eventually.of_forall fun n => ?_)
    have : 0 ≤ D n := (abs_nonneg _).trans ((hu n).2 0)
    linarith [(hu n).1]
  · have hl : Tendsto (fun n => |v i - dist (a i) (u n)|) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => abs_nonneg _) (fun n => (hu n).2 i) ?_
      simpa [hD, div_eq_mul_inv, inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).const_mul (ρ / 8)
    have := tendsto_nhds_unique ((tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := a i)).dist hz)).abs) hl
    linarith [abs_eq_zero.1 this]

/-- **A ball strained by three pairs is fat**: its Hausdorff measure is at least `(ρ / 4) ^ 3`. -/
theorem le_hausdorffMeasure_closedBall [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {a b : Fin 3 → X} (h : IsStrained S κ δ ρ m a b) (H : IsAlmostNonnegCurvedOn S κ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 12) :
    ENNReal.ofReal ((ρ / 4) ^ 3) ≤ μH[(3 : ℝ)] (closedBall m ρ) := by
  set f : X → Fin 3 → ℝ := fun y i => dist (a i) y
  have hf : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun y z => by
    rw [NNReal.coe_one, one_mul]
    exact (dist_pi_le_iff dist_nonneg).2 fun i => by
      simp only [f, Real.dist_eq]
      rw [dist_comm (a i) y, dist_comm (a i) z]
      exact abs_dist_sub_le y z (a i)
  have hsub : closedBall (f m) (ρ / 8) ⊆ f '' closedBall m ρ := by
    intro v hv
    rw [mem_closedBall, dist_pi_le_iff (by linarith [h.pos])] at hv
    obtain ⟨z, hz, hzv⟩ := h.exists_eq H hδ0 hδ (v := v) fun i => by
      simpa [f, Real.dist_eq] using hv i
    exact ⟨z, hz, funext hzv⟩
  have h1 : μH[(3 : ℝ)] (f '' closedBall m ρ) ≤ μH[(3 : ℝ)] (closedBall m ρ) := by
    have := hf.hausdorffMeasure_image_le (d := (3 : ℝ)) (by norm_num) (closedBall m ρ)
    simpa using this
  refine le_trans (le_trans (le_of_eq ?_) (measure_mono hsub)) h1
  rw [show (μH[(3 : ℝ)] : Measure (Fin 3 → ℝ)) = volume by
    simpa using (hausdorffMeasure_pi_real (ι := Fin 3)),
    Real.volume_pi_closedBall _ (by linarith [h.pos]), Fintype.card_fin]
  congr 1
  ring

end IsStrained

end LocalModels
