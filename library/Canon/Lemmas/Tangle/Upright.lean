/-
A map of space that sets the ends of tangles upright.
-/
import Canon.Lemmas.Tangle.JunctionPull

/-!
# Setting the ends of tangles upright

An arc of a tangle may be tangent to the face on which it ends.  Near a point `e` of space the map
`(x, y, z) ↦ ((1 - l) x, (1 - l) y, z + l k x)`, in coordinates around `e`, carries horizontal
distances from the vertical line through `e` over to heights.  For `l = 1` it collapses a
neighbourhood of `e` onto this line.  It keeps the function `z + k x`.  If this function grows along
a curve through `e`, then the map is injective on the curve.
-/

open Function Metric Set Filter Topology
open scoped ContDiff

noncomputable section

namespace TangleB

variable {ι : Type*} [Fintype ι] {E : ι → ℝ × ℝ × ℝ} {φ : ∀ e, ContDiffBump (E e)} {k : ι → ℝ}
  {u r : ℝ} {q v : ℝ × ℝ × ℝ} {e : ι}

/-- Near the points `E e`, the fraction `u * φ e q` of the horizontal distance from the vertical
line through `E e` is removed, and the multiple `k e` of its first coordinate is added to the
height. -/
def upright (φ : ∀ e, ContDiffBump (E e)) (k : ι → ℝ) (u : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  q + ∑ e, (u * φ e q) • (-(q.1 - (E e).1), -(q.2.1 - (E e).2.1), k e * (q.1 - (E e).1))

theorem contDiff_upright {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : F → ι → ℝ}
    {u : F → ℝ} {γ : F → ℝ × ℝ × ℝ} (hk : ∀ e, ContDiff ℝ ∞ fun x => k x e) (hu : ContDiff ℝ ∞ u)
    (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ fun x => upright φ (k x) (u x) (γ x) :=
  hγ.add (ContDiff.sum fun e _ => (hu.mul ((φ e).contDiff.comp hγ)).smul
    ((hγ.fst.sub contDiff_const).neg.prodMk ((hγ.snd.fst.sub contDiff_const).neg.prodMk
      ((hk e).mul (hγ.fst.sub contDiff_const)))))

@[simp]
theorem upright_zero (q : ℝ × ℝ × ℝ) : upright φ k 0 q = q := by
  simp [upright]

/-- The function that the map keeps near the point `E e`. -/
def slopeHeight (k : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) +
    k • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

@[simp]
theorem slopeHeight_apply (k : ℝ) (v : ℝ × ℝ × ℝ) : slopeHeight k v = v.2.2 + k * v.1 :=
  rfl

/-- The points `E e` and the supports of the bump functions are so far from each other that only one
summand counts near `E e`. -/
structure IsSparse (φ : ∀ e, ContDiffBump (E e)) (r : ℝ) : Prop where
  pos : 0 < r
  rOut_eq : ∀ e, (φ e).rOut = 2 * r
  sep : ∀ e e', e ≠ e' → 8 * r ≤ dist (E e) (E e')

omit [Fintype ι] in
theorem exists_isSparse (hr : 0 < r) (hE : ∀ e e', e ≠ e' → 8 * r ≤ dist (E e) (E e')) :
    ∃ φ : ∀ e, ContDiffBump (E e), IsSparse φ r ∧ ∀ e, (φ e).rIn = r :=
  ⟨fun e => ⟨r, 2 * r, hr, by linarith⟩, ⟨hr, fun _ => rfl, hE⟩, fun _ => rfl⟩

/-- Near the point `e` the function `z + k x` separates the points of the tangle `S` and has no
critical points on it, and it grows with the height from `e` on. -/
structure IsSteep {a c : ℕ} (S : TangleB a c) (e : ℝ × ℝ × ℝ) (k r : ℝ) : Prop where
  slopeHeight_ne_zero : ∀ q ∈ S.orientedCarrier, dist q.1 e < r → slopeHeight k q.2 ≠ 0
  injOn : InjOn (slopeHeight k) (S.carrier ∩ ball e r)
  pos : ∀ p ∈ S.carrier, dist p e < r → p ≠ e → 0 < slopeHeight k (p - e) * (p - e).2.2

namespace IsSparse

theorem upright_near (h : IsSparse φ r) (hq : dist q (E e) < 4 * r) : upright φ k u q =
    (q.1 - u * φ e q * (q.1 - (E e).1), q.2.1 - u * φ e q * (q.2.1 - (E e).2.1),
      q.2.2 + u * φ e q * (k e * (q.1 - (E e).1))) := by
  have h0 : upright φ k u q =
      q + (u * φ e q) • (-(q.1 - (E e).1), -(q.2.1 - (E e).2.1), k e * (q.1 - (E e).1)) := by
    refine congrArg (q + ·) (Finset.sum_eq_single e (fun e' _ he => ?_) (by simp))
    rw [(φ e').zero_of_le_dist, mul_zero, zero_smul]
    have h1 := h.sep e e' he.symm
    have h2 := dist_triangle_left (E e) (E e') q
    rw [h.rOut_eq]
    linarith [h.pos]
  rw [h0]
  ext <;> simp [sub_eq_add_neg, ← mul_neg]

theorem upright_far (h : IsSparse φ r) (hq : ∀ e, 2 * r ≤ dist q (E e)) : upright φ k u q = q := by
  refine add_eq_left.2 (Finset.sum_eq_zero fun e _ => ?_)
  rw [(φ e).zero_of_le_dist (by rw [h.rOut_eq]; exact hq e), mul_zero, zero_smul]

theorem slopeHeight_upright (h : IsSparse φ r) (hq : dist q (E e) < 4 * r) :
    slopeHeight (k e) (upright φ k u q) = slopeHeight (k e) q := by
  rw [h.upright_near hq, slopeHeight_apply, slopeHeight_apply]
  ring

theorem dist_upright_lt (h : IsSparse φ r) (hk : |k e| ≤ 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hq : dist q (E e) < 4 * r) : dist (upright φ k u q) (E e) < 4 * r := by
  rcases le_or_gt (2 * r) (dist q (E e)) with h2 | h2
  · rw [h.upright_near hq, (φ e).zero_of_le_dist (by rwa [h.rOut_eq])]
    simpa using hq
  · rw [h.upright_near hq, dist_lt_iff]
    obtain ⟨hx, hy, hz⟩ := dist_lt_iff.1 h2
    obtain ⟨l, hl⟩ : ∃ l, u * φ e q = l := ⟨_, rfl⟩
    have hl0 : 0 ≤ l := hl ▸ mul_nonneg hu.1 (φ e).nonneg
    have hl1 : l ≤ 1 := hl ▸ mul_le_one₀ hu.2 (φ e).nonneg (φ e).le_one
    have key : ∀ a b : ℝ, |a - b| < 2 * r → |a - l * (a - b) - b| < 4 * r := fun a b hab => by
      rw [show a - l * (a - b) - b = (1 - l) * (a - b) by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.2 hl1)]
      nlinarith [abs_nonneg (a - b), h.pos]
    rw [hl]
    refine ⟨key _ _ hx, key _ _ hy, ?_⟩
    have h3 : |l * (k e * (q.1 - (E e).1))| ≤ 1 * (1 * |q.1 - (E e).1|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hl0]
      gcongr
    rw [show q.2.2 + l * (k e * (q.1 - (E e).1)) - (E e).2.2 =
      q.2.2 - (E e).2.2 + l * (k e * (q.1 - (E e).1)) by ring]
    linarith [abs_add_le (q.2.2 - (E e).2.2) (l * (k e * (q.1 - (E e).1)))]

theorem le_dist_upright (h : IsSparse φ r) (hk : ∀ e, |k e| ≤ 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hq : 4 * r ≤ dist q (E e)) : 4 * r ≤ dist (upright φ k u q) (E e) := by
  by_cases hq' : ∃ e', dist q (E e') < 4 * r
  · obtain ⟨e', he'⟩ := hq'
    have h1 := h.dist_upright_lt (hk e') hu he'
    have h2 := h.sep e e' fun heq => (heq ▸ he').not_ge hq
    linarith [dist_triangle_left (E e) (E e') (upright φ k u q)]
  · push Not at hq'
    rwa [h.upright_far fun e' => by linarith [hq' e', h.pos]]

theorem apply_self (h : IsSparse φ r) (e : ι) : upright φ k u (E e) = E e := by
  rw [h.upright_near (e := e) (by rw [dist_self]; linarith [h.pos])]
  simp

/-- Away from the points `E e` nothing moves. -/
theorem eventuallyEq (h : IsSparse φ r) (hq : ∀ e, 2 * r < dist q (E e)) :
    upright φ k u =ᶠ[𝓝 q] id := by
  filter_upwards [eventually_all.2 fun e =>
    (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds (hq e))] with p hp
  exact h.upright_far fun e => (hp e).le

theorem slopeHeight_fderiv (h : IsSparse φ r) (hq : dist q (E e) < 4 * r) (v : ℝ × ℝ × ℝ) :
    slopeHeight (k e) (fderiv ℝ (upright φ k u) q v) = slopeHeight (k e) v := by
  have hd : DifferentiableAt ℝ (upright φ k u) q :=
    (contDiff_upright (k := fun _ => k) (u := fun _ => u) (fun _ => contDiff_const) contDiff_const
      contDiff_id).differentiable (by simp) q
  have h1 := ((slopeHeight (k e)).hasFDerivAt.comp q hd.hasFDerivAt).fderiv
  have h2 : slopeHeight (k e) ∘ upright φ k u =ᶠ[𝓝 q] slopeHeight (k e) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hq)] with p hp
    exact h.slopeHeight_upright hp
  rw [h2.fderiv_eq, ContinuousLinearMap.fderiv] at h1
  exact (DFunLike.congr_fun h1 v).symm

variable {a c : ℕ} {S : TangleB a c}

/-- **The map carries tangles** whose end points are among the points `E e`, when the tangle is
steep near these points. -/
theorem isCarriedBy (h : IsSparse φ r) (hk : ∀ e, |k e| ≤ 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hh : 4 * r ≤ S.height) (hE : ∀ e, (∃ p ∈ S.carrier, dist p (E e) < 4 * r) →
      E e ∈ endLines S.width S.height ∧ IsSteep S (E e) (k e) (4 * r))
    (hend : ∀ i, S.endPoint i ∈ range E) : S.IsCarriedBy (upright φ k u) := by
  have hc : ContDiff ℝ ∞ (upright φ k u) := contDiff_upright (k := fun _ => k)
    (u := fun _ => u) (fun _ => contDiff_const) contDiff_const contDiff_id
  refine ⟨hc, fun p hp q hq he => ?_, fun q hq h0 => ?_, fun p hp hb => ?_, fun i => ?_,
    fun i => ?_⟩
  · by_cases hp' : ∃ e, dist p (E e) < 4 * r
    · obtain ⟨e, hpe⟩ := hp'
      have hqe : dist q (E e) < 4 * r := by
        by_contra hcon
        have := h.le_dist_upright hk hu (not_lt.1 hcon)
        rw [← he] at this
        exact (h.dist_upright_lt (hk e) hu hpe).not_ge this
      refine (hE e ⟨p, hp, hpe⟩).2.injOn ⟨hp, hpe⟩ ⟨hq, hqe⟩ ?_
      rw [← h.slopeHeight_upright (u := u) hpe, ← h.slopeHeight_upright (u := u) hqe, he]
    · push Not at hp'
      have hq' : ∀ e, 4 * r ≤ dist q (E e) := fun e => by
        by_contra hcon
        have := h.le_dist_upright hk hu (hp' e)
        rw [he] at this
        exact (h.dist_upright_lt (hk e) hu (not_le.1 hcon)).not_ge this
      rwa [h.upright_far fun e => by linarith [hp' e, h.pos],
        h.upright_far fun e => by linarith [hq' e, h.pos]] at he
  · by_cases hp' : ∃ e, dist q.1 (E e) < 4 * r
    · obtain ⟨e, hpe⟩ := hp'
      refine (hE e ⟨q.1, S.mem_carrier_iff_exists.2 ⟨q.2, hq⟩, hpe⟩).2.slopeHeight_ne_zero q hq
        hpe ?_
      rw [← h.slopeHeight_fderiv (u := u) hpe, h0, map_zero]
    · push Not at hp'
      rw [(h.eventuallyEq fun e => by linarith [hp' e, h.pos]).fderiv_eq, fderiv_id] at h0
      exact S.snd_ne_zero_of_mem_orientedCarrier hq h0
  · by_cases hp' : ∃ e, dist p (E e) < 4 * r
    · obtain ⟨e, hpe⟩ := hp'
      obtain ⟨he, hs⟩ := hE e ⟨p, hp, hpe⟩
      have h1 := (dist_lt_iff.1 (h.dist_upright_lt (hk e) hu hpe)).2.2
      have hl0 : 0 ≤ u * φ e p := mul_nonneg hu.1 (φ e).nonneg
      have hl1 : u * φ e p ≤ 1 := mul_le_one₀ hu.2 (φ e).nonneg (φ e).le_one
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
      obtain ⟨e1, e2, e3, e4⟩ := he
      have h2 := hs.pos p hp hpe fun heq => by
        rw [← heq] at e4
        rcases e4 with e4 | e4 <;> linarith
      rw [h.upright_near hpe] at h1 ⊢
      obtain ⟨l, hl⟩ : ∃ l, u * φ e p = l := ⟨_, rfl⟩
      rw [hl] at h1 hl0 hl1 ⊢
      have hx := sub_mul_sub_mem_Ioo (x := p.1) ⟨b1, b2⟩ ⟨e1, e2⟩ hl0 hl1
      have hy := sub_mul_sub_mem_Ioo (x := p.2.1) ⟨b3, b4⟩ (y := (E e).2.1) (by rw [e3]; norm_num)
        hl0 hl1
      suffices hz : p.2.2 + l * (k e * (p.1 - (E e).1)) ∈ Ioo 0 S.height from
        ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩
      change 0 < (p.2.2 - (E e).2.2 + k e * (p.1 - (E e).1)) * (p.2.2 - (E e).2.2) at h2
      obtain ⟨w, hw⟩ : ∃ w, k e * (p.1 - (E e).1) = w := ⟨_, rfl⟩
      rw [hw] at h1 h2 ⊢
      change |p.2.2 + l * w - (E e).2.2| < 4 * r at h1
      rw [abs_lt] at h1
      have h3 : min w 0 ≤ l * w ∧ l * w ≤ max w 0 := by
        rcases le_total w 0 with h0 | h0 <;> simp only [h0, inf_of_le_left, inf_of_le_right,
          sup_of_le_left, sup_of_le_right] <;> constructor <;> nlinarith
      rcases e4 with e4 | e4 <;> rw [e4] at h1 h2
      · rw [sub_zero, mul_pos_iff_of_pos_right b5] at h2
        exact ⟨by linarith [lt_min (show -p.2.2 < w by linarith) (neg_lt_zero.2 b5)], by linarith⟩
      · have h4 := neg_of_mul_pos_left h2 (by linarith)
        exact ⟨by linarith, by
          linarith [max_lt (show w < S.height - p.2.2 by linarith) (sub_pos.2 b6)]⟩
    · push Not at hp'
      rwa [h.upright_far fun e => by linarith [hp' e, h.pos]]
  · obtain ⟨e, he⟩ := hend (i, false)
    rw [← S.endPoint_false, ← he, h.apply_self]
  · obtain ⟨e, he⟩ := hend (i, true)
    rw [← S.endPoint_true, ← he, h.apply_self]

theorem proj_fderiv_ne_zero (h : IsSparse φ r)
    (hE : ∀ e, (∃ p ∈ S.carrier, dist p (E e) < 4 * r) → IsSteep S (E e) (k e) (4 * r))
    {q : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ} (hq : q ∈ S.orientedCarrier) (h0 : proj q.2 ≠ 0) :
    proj (fderiv ℝ (upright φ k u) q.1 q.2) ≠ 0 := by
  by_cases hq' : ∃ e, dist q.1 (E e) < 4 * r
  · obtain ⟨e, he⟩ := hq'
    have h1 := (hE e ⟨q.1, S.mem_carrier_iff_exists.2 ⟨q.2, hq⟩, he⟩).slopeHeight_ne_zero q hq he
    rw [← h.slopeHeight_fderiv (u := u) he] at h1
    intro h2
    obtain ⟨h3, h4⟩ := Prod.mk_eq_zero.1 h2
    exact h1 (by rw [slopeHeight_apply, h3, h4, mul_zero, add_zero])
  · push Not at hq'
    rwa [(h.eventuallyEq fun e => by linarith [hq' e, h.pos]).fderiv_eq, fderiv_id]

/-- The map fixes the points above and below the points `E e`. -/
theorem upright_eq_self (h : IsSparse φ r)
    (hq : ∀ e, dist q (E e) < 4 * r → q.1 = (E e).1 ∧ q.2.1 = (E e).2.1) : upright φ k u q = q := by
  by_cases hq' : ∃ e, dist q (E e) < 4 * r
  · obtain ⟨e, he⟩ := hq'
    rw [h.upright_near he, (hq e he).1, (hq e he).2]
    simp [← (hq e he).1, ← (hq e he).2]
  · push Not at hq'
    exact h.upright_far fun e => by linarith [hq' e, h.pos]

/-- At the end, a neighbourhood of `E e` lies on the vertical line through `E e`. -/
theorem upright_one (h : IsSparse φ r) (hq : dist q (E e) < (φ e).rIn) :
    (upright φ k 1 q).1 = (E e).1 ∧ (upright φ k 1 q).2.1 = (E e).2.1 := by
  rw [h.upright_near (e := e) (by linarith [(φ e).rIn_lt_rOut, h.rOut_eq e, h.pos]),
    (φ e).one_of_mem_closedBall (mem_closedBall.2 hq.le)]
  simp

end IsSparse

end TangleB

end
