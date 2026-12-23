/-
Framed tangles whose arcs meet the faces of the box orthogonally. The arcs of a framed tangle may
meet the faces at any angle; both ends of every arc are bent into the vertical direction, for all
members of a smooth family at once, with the end points and the framing kept.

Main results: `exists_family_isOrthogonal`, that a smooth family can be made orthogonal at the ends,
and `IsOrthogonal.fixedEndIsotopic_iff` and `IsOrthogonal.freeEndIsotopic_iff`, that framed tangles
with orthogonal ends are isotopic exactly when they are isotopic through such framed tangles.
-/
import Canon.Lemmas.Reidemeister.Smooth.MovingCurve
import Canon.Lemmas.Tangle.CarrierInvariance
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.FrameCurves
import Canon.Lemmas.Tangle.Straighten

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Supplements.FramedTangle

open TangleB.Curve FramedTangleB

/-! ### The bend -/

/-- The parameter near `0`, cut off beyond `2 η`. -/
def bend (η t : ℝ) : ℝ :=
  t * endBump η t

/-- The bend is smooth. -/
theorem contDiff_bend (η : ℝ) : ContDiff ℝ ∞ (bend η) :=
  contDiff_id.mul (contDiff_endBump η)

/-- Up to the parameter `η` the bend is the parameter. -/
theorem bend_of_le {η t : ℝ} (hη : 0 < η) (ht : t ≤ η) : bend η t = t := by
  rw [bend, endBump_of_le hη ht, mul_one]

/-- From the parameter `2 η` on there is no bend. -/
theorem bend_of_ge {η t : ℝ} (hη : 0 < η) (ht : 2 * η ≤ t) : bend η t = 0 := by
  rw [bend, endBump_of_ge hη ht, mul_zero]

/-- The bend is not negative on positive parameters. -/
theorem bend_nonneg {η t : ℝ} (ht : 0 ≤ t) : 0 ≤ bend η t :=
  mul_nonneg ht (endBump_nonneg η t)

/-- The size of the bend is at most `2 η`. -/
theorem bend_le {η t : ℝ} (hη : 0 < η) (ht : 0 ≤ t) : bend η t ≤ 2 * η := by
  rcases le_total (2 * η) t with h | h
  · rw [bend_of_ge hη h]
    positivity
  · exact (mul_le_of_le_one_right ht (endBump_le_one η t)).trans h

/-- The bend has slope `1` at `0`. -/
theorem deriv_bend_zero {η : ℝ} (hη : 0 < η) : deriv (bend η) 0 = 1 := by
  have h : bend η =ᶠ[𝓝 0] fun t => t := by
    filter_upwards [Iio_mem_nhds hη] with t ht using bend_of_le hη (le_of_lt ht)
  rw [h.deriv_eq, deriv_id'']

/-- Beyond `2 η` the bend is flat. -/
theorem deriv_bend_of_gt {η t : ℝ} (hη : 0 < η) (ht : 2 * η < t) : deriv (bend η) t = 0 := by
  have h : bend η =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using bend_of_ge hη (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

/-- The slope of the bend is bounded, whatever its size. -/
theorem exists_abs_deriv_bend_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ η > 0, ∀ t, |deriv (bend η) t| ≤ C := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (f := fun x => (x + 1) * deriv Real.smoothTransition x)
    ((continuous_id.add continuous_const).mul (hs.continuous_deriv (by simp))).continuousOn
  have h0 : ∀ x, x ∉ Icc (0 : ℝ) 1 → deriv Real.smoothTransition x = 0 := by
    intro x hx
    rcases not_and_or.1 hx with h | h
    · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [e.deriv_eq, deriv_const]
    · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [e.deriv_eq, deriv_const]
  refine ⟨1 + |M|, by positivity, fun η hη t => ?_⟩
  have hd : HasDerivAt (fun t => t / η - 1) (1 / η) t :=
    ((hasDerivAt_id t).div_const η).sub_const 1
  have hT : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (t / η - 1))
      (t / η - 1) := (hs.differentiable (by simp) _).hasDerivAt
  have hb : HasDerivAt (endBump η) (-(deriv Real.smoothTransition (t / η - 1) * (1 / η))) t :=
    (HasDerivAt.comp t (h := fun t => t / η - 1) hT hd).const_sub 1
  have hm : HasDerivAt (bend η)
      (1 * endBump η t + t * -(deriv Real.smoothTransition (t / η - 1) * (1 / η))) t :=
    (hasDerivAt_id t).mul hb
  rw [hm.deriv]
  have e : t * -(deriv Real.smoothTransition (t / η - 1) * (1 / η)) =
      -((t / η - 1 + 1) * deriv Real.smoothTransition (t / η - 1)) := by
    field_simp
    ring
  rw [e, one_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (endBump_nonneg η t)]
    exact endBump_le_one η t
  · rw [abs_neg]
    by_cases hx : t / η - 1 ∈ Icc (0 : ℝ) 1
    · exact (hM _ hx).trans (le_abs_self M)
    · rw [h0 _ hx, mul_zero, abs_zero]
      positivity

variable {a c : ℕ}

/-! ### The ends of an arc -/

/-- The inward sign of the height along the arc `i` at the end `τ = 0` or `τ = 1`. -/
def inward (T : FramedTangleB a c) (i : Fin a) (τ : ℝ) : ℝ :=
  (1 - 2 * τ) * (1 - 2 * (T.arc i τ).2.2 / T.height)

/-- The vector that makes the velocity of the arc `i` vertical at the end `τ`, and keeps it
pointing into the box. -/
def slant (T : FramedTangleB a c) (i : Fin a) (τ : ℝ) : ℝ × ℝ × ℝ :=
  (-(deriv (T.arc i) τ).1, -(deriv (T.arc i) τ).2.1, inward T i τ * (deriv (T.arc i) τ).1 ^ 2)

variable (T : FramedTangleB a c) (i : Fin a) {τ : ℝ}

/-- The ends of an arc lie on the lines of the end points. -/
theorem arc_end_mem (hτ : τ = 0 ∨ τ = 1) : T.arc i τ ∈ TangleB.endLines T.width T.height := by
  rcases hτ with rfl | rfl
  · exact T.arc_zero_mem i
  · exact T.arc_one_mem i

/-- The framing vector at both ends of an arc. -/
theorem arcFrame_end (hτ : τ = 0 ∨ τ = 1) : T.arcFrame i τ = (0, -1, 0) := by
  rcases hτ with rfl | rfl
  · exact T.arcFrame_zero i
  · exact T.arcFrame_one i

/-- The ends are parameters of the arc. -/
theorem mem_Icc_end (hτ : τ = 0 ∨ τ = 1) : τ ∈ Icc (0 : ℝ) 1 := by
  rcases hτ with rfl | rfl <;> simp

/-- The inward sign is `1` for an arc that rises from its end into the box, `-1` for one that
falls. -/
theorem inward_eq (hτ : τ = 0 ∨ τ = 1) :
    inward T i τ = (1 - 2 * τ) ∧ (T.arc i τ).2.2 = 0 ∨
      inward T i τ = -(1 - 2 * τ) ∧ (T.arc i τ).2.2 = T.height := by
  have hh := T.height_pos.ne'
  rcases (arc_end_mem T i hτ).2.2.2 with h | h
  · exact Or.inl ⟨by rw [inward, h]; simp, h⟩
  · refine Or.inr ⟨?_, h⟩
    rw [inward, h]
    field_simp
    ring

/-- The inward sign is a sign. -/
theorem inward_mul_self (hτ : τ = 0 ∨ τ = 1) : inward T i τ * inward T i τ = 1 := by
  rcases inward_eq T i hτ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rcases hτ with rfl | rfl <;> norm_num

/-- The height of an arc moves into the box at its ends. -/
theorem inward_mul_deriv_nonneg (hτ : τ = 0 ∨ τ = 1) :
    0 ≤ inward T i τ * (deriv (T.arc i) τ).2.2 := by
  have hd : HasDerivAt (fun t => (T.arc i t).2.2) (deriv (T.arc i) τ).2.2 τ :=
    ((T.arc_contDiff i).differentiable (by simp) τ).hasDerivAt.snd.snd
  have hsq : (1 - 2 * τ) * (1 - 2 * τ) = 1 := by rcases hτ with rfl | rfl <;> norm_num
  -- on the side of the box the end is the lowest or the highest point of the arc
  have hmin : IsMinOn (fun t => inward T i τ * (1 - 2 * τ) * (T.arc i t).2.2)
      (Icc (0 : ℝ) 1) τ := by
    intro t ht
    have hbox : 0 ≤ (T.arc i t).2.2 ∧ (T.arc i t).2.2 ≤ T.height := by
      have hh := T.height_pos.le
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · rcases (T.arc_zero_mem i).2.2.2 with h | h <;> rw [h] <;> exact ⟨by linarith, by linarith⟩
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · rcases (T.arc_one_mem i).2.2.2 with h | h <;> rw [h] <;> exact ⟨by linarith, by linarith⟩
      · have h := (T.arc_mem_openBox i t ⟨h0, h1⟩).2.2.2.2
        exact ⟨h.1.le, h.2.le⟩
    show inward T i τ * (1 - 2 * τ) * (T.arc i τ).2.2 ≤ inward T i τ * (1 - 2 * τ) * (T.arc i t).2.2
    rcases inward_eq T i hτ with ⟨h, hz⟩ | ⟨h, hz⟩ <;> rw [h, hz] <;> simp only [neg_mul, hsq] <;>
      linarith [hbox.1, hbox.2]
  have hy : 1 - 2 * τ ∈ posTangentConeAt (Icc (0 : ℝ) 1) τ := by
    refine mem_posTangentConeAt_of_segment_subset
      ((convex_Icc 0 1).segment_subset (mem_Icc_end hτ) ?_)
    rcases hτ with rfl | rfl <;> norm_num
  have h := hmin.localize.hasFDerivWithinAt_nonneg
    (hd.const_mul (inward T i τ * (1 - 2 * τ))).hasFDerivAt.hasFDerivWithinAt hy
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h
  linear_combination h + (inward T i τ * (deriv (T.arc i) τ).2.2) * hsq

/-- The covector that vanishes on the slant is positive on the velocity at the end: the framing
keeps the velocity off the `y`-axis. -/
theorem slant_pos (hτ : τ = 0 ∨ τ = 1) :
    0 < (deriv (T.arc i) τ).1 * (deriv (T.arc i) τ).1 +
      inward T i τ * (deriv (T.arc i) τ).2.2 := by
  have h1 := inward_mul_deriv_nonneg T i hτ
  have h2 := mul_self_nonneg (deriv (T.arc i) τ).1
  refine lt_of_le_of_ne (add_nonneg h2 h1) fun h0 => ?_
  have hx : (deriv (T.arc i) τ).1 = 0 := mul_self_eq_zero.1 (by linarith)
  have hz : (deriv (T.arc i) τ).2.2 = 0 := by
    have h3 : inward T i τ * (deriv (T.arc i) τ).2.2 = 0 := by linarith
    have h4 := inward_mul_self T i hτ
    rcases mul_eq_zero.1 h3 with h | h
    · rw [h] at h4
      norm_num at h4
    · exact h
  have hv := T.arc_deriv_ne_zero i τ (mem_Icc_end hτ)
  exact T.arcFrame_not_tangent i τ (mem_Icc_end hτ) _
    ((arcFrame_end T i hτ).trans (TangleB.depth_eq_smul hv hx hz))

/-! ### Bent arcs -/

/-- The linear form of the velocity at an end that vanishes on the slant. -/
def level (T : FramedTangleB a c) (i : Fin a) (τ : ℝ) (v : ℝ × ℝ × ℝ) : ℝ :=
  (deriv (T.arc i) τ).1 * v.1 + inward T i τ * v.2.2

/-- The linear form does not change along the slant. -/
theorem level_add_smul_slant (hτ : τ = 0 ∨ τ = 1) (v : ℝ × ℝ × ℝ) (k : ℝ) :
    level T i τ (v + k • slant T i τ) = level T i τ v := by
  have h := inward_mul_self T i hτ
  simp only [level, slant, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination k * (deriv (T.arc i) τ).1 ^ 2 * h

/-- The arc `i` with both ends bent into the vertical direction. -/
def bentArc (T : FramedTangleB a c) (η : ℝ) (i : Fin a) (t : ℝ) : ℝ × ℝ × ℝ :=
  T.arc i t + bend η t • slant T i 0 - bend η (1 - t) • slant T i 1

/-- The velocity of a bent arc. -/
theorem hasDerivAt_bentArc (η t : ℝ) : HasDerivAt (bentArc T η i)
    (deriv (T.arc i) t + deriv (bend η) t • slant T i 0 + deriv (bend η) (1 - t) • slant T i 1)
    t := by
  have h0 : HasDerivAt (T.arc i) (deriv (T.arc i) t) t :=
    ((T.arc_contDiff i).differentiable (by simp) t).hasDerivAt
  have hb : ∀ s, HasDerivAt (bend η) (deriv (bend η) s) s := fun s =>
    ((contDiff_bend η).differentiable (by simp) s).hasDerivAt
  have h1 : HasDerivAt (fun t => bend η (1 - t)) (-deriv (bend η) (1 - t)) t :=
    (hb (1 - t)).comp_const_sub 1 t
  refine ((h0.add ((hb t).smul_const _)).sub (h1.smul_const _)).congr_deriv ?_
  rw [neg_smul, sub_neg_eq_add]

/-- The numbers at which the ends of a framed tangle can be bent: `δ` is the length of the end
pieces, `ρ` their distance from the rest, and `η` the length of the bends. -/
structure IsBendScale (T : FramedTangleB a c) (C δ ρ η : ℝ) : Prop where
  pos : 0 < η
  lt : 2 * η < δ
  lt' : δ < 1 / 4
  rise : ∀ i τ, τ = 0 ∨ τ = 1 → ∀ t, |t - τ| ≤ δ → 0 < level T i τ (deriv (T.arc i) t)
  frame : ∀ i τ, τ = 0 ∨ τ = 1 → ∀ t, |t - τ| ≤ δ → ∀ k, |k| ≤ C → ∀ r : ℝ,
    T.arcFrame i t ≠ r • (deriv (T.arc i) t + k • slant T i τ)
  arc_far : ∀ i τ, τ = 0 ∨ τ = 1 → ∀ i', ∀ t ∈ Icc (0 : ℝ) 1,
    dist (T.arc i' t) (T.arc i τ) < 4 * ρ → i' = i ∧ |t - τ| < δ
  circle_far : ∀ i τ, τ = 0 ∨ τ = 1 → ∀ j t, 4 * ρ ≤ dist (T.circle j t) (T.arc i τ)
  box : ∀ i τ, τ = 0 ∨ τ = 1 → 4 * ρ ≤ (T.arc i τ).1 ∧ (T.arc i τ).1 + 4 * ρ ≤ T.width ∧
    4 * ρ ≤ T.height ∧ 4 * ρ ≤ 1
  near : ∀ i τ, τ = 0 ∨ τ = 1 → ∀ t, |t - τ| ≤ 2 * η → dist (T.arc i t) (T.arc i τ) < ρ
  slant_le : ∀ i τ, τ = 0 ∨ τ = 1 → 2 * η * ‖slant T i τ‖ ≤ ρ

variable {T} {C δ ρ η : ℝ} {t : ℝ}

/-- Near an end only the bend at this end matters. -/
theorem IsBendScale.exists_eq (h : IsBendScale T C δ ρ η)
    (hC : ∀ t, |deriv (bend η) t| ≤ C) (i : Fin a) (hτ : τ = 0 ∨ τ = 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hd : |t - τ| ≤ δ) :
    ∃ k k' : ℝ, bentArc T η i t = T.arc i t + k • slant T i τ ∧
      deriv (bentArc T η i) t = deriv (T.arc i) t + k' • slant T i τ ∧ |k'| ≤ C ∧
      |k| ≤ 2 * η ∧ 0 ≤ (1 - 2 * τ) * k := by
  have h1 := h.lt
  have h2 := h.lt'
  rcases hτ with rfl | rfl
  · have ht' : 2 * η < 1 - t := by
      have := (abs_le.1 hd).2
      linarith
    refine ⟨bend η t, deriv (bend η) t, ?_, ?_, hC t, ?_, ?_⟩
    · rw [bentArc, bend_of_ge h.pos ht'.le, zero_smul, sub_zero]
    · rw [(hasDerivAt_bentArc T i η t).deriv, deriv_bend_of_gt h.pos ht', zero_smul, add_zero]
    · rw [abs_of_nonneg (bend_nonneg ht.1)]
      exact bend_le h.pos ht.1
    · simpa using bend_nonneg ht.1
  · have ht' : 2 * η < t := by
      have := (abs_le.1 hd).1
      linarith
    have h0 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    refine ⟨-bend η (1 - t), deriv (bend η) (1 - t), ?_, ?_, hC _, ?_, ?_⟩
    · rw [bentArc, bend_of_ge h.pos ht'.le, zero_smul, add_zero, neg_smul, sub_eq_add_neg]
    · rw [(hasDerivAt_bentArc T i η t).deriv, deriv_bend_of_gt h.pos ht', zero_smul, add_zero]
    · rw [abs_neg, abs_of_nonneg (bend_nonneg h0)]
      exact bend_le h.pos h0
    · have := bend_nonneg (η := η) h0
      linarith

/-- Away from the ends nothing changes. -/
theorem IsBendScale.eq_of_far (h : IsBendScale T C δ ρ η) (i : Fin a)
    (h0 : 2 * η < |t - 0|) (h1 : 2 * η < |t - 1|) (ht : t ∈ Icc (0 : ℝ) 1) :
    bentArc T η i t = T.arc i t ∧ deriv (bentArc T η i) t = deriv (T.arc i) t := by
  rw [sub_zero, abs_of_nonneg ht.1] at h0
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at h1
  constructor
  · rw [bentArc, bend_of_ge h.pos h0.le, bend_of_ge h.pos h1.le]
    simp
  · rw [(hasDerivAt_bentArc T i η t).deriv, deriv_bend_of_gt h.pos h0, deriv_bend_of_gt h.pos h1]
    simp

/-- The bent arc stays close to the arc. -/
theorem IsBendScale.dist_le (h : IsBendScale T C δ ρ η) (hC : ∀ t, |deriv (bend η) t| ≤ C)
    (i : Fin a) (ht : t ∈ Icc (0 : ℝ) 1) : dist (bentArc T η i t) (T.arc i t) ≤ ρ := by
  have key : ∀ τ : ℝ, τ = 0 ∨ τ = 1 → |t - τ| ≤ 2 * η → dist (bentArc T η i t) (T.arc i t) ≤ ρ := by
    intro τ hτ hd
    obtain ⟨k, k', hk, -, -, hk2, -⟩ := h.exists_eq hC i hτ ht (hd.trans h.lt.le)
    rw [hk, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hk2 (norm_nonneg _)).trans (h.slant_le i τ hτ)
  rcases le_or_gt |t - 0| (2 * η) with h0 | h0
  · exact key 0 (Or.inl rfl) h0
  rcases le_or_gt |t - 1| (2 * η) with h1 | h1
  · exact key 1 (Or.inr rfl) h1
  rw [(h.eq_of_far i h0 h1 ht).1, dist_self]
  exact dist_nonneg.trans (h.near i 0 (Or.inl rfl) 0 (by simpa using h.pos.le)).le

/-- A point of a bent arc close to an end lies close to the end point. -/
theorem IsBendScale.dist_end_lt (h : IsBendScale T C δ ρ η) (hC : ∀ t, |deriv (bend η) t| ≤ C)
    (i : Fin a) (hτ : τ = 0 ∨ τ = 1) (ht : t ∈ Icc (0 : ℝ) 1) (hd : |t - τ| ≤ 2 * η) :
    dist (bentArc T η i t) (T.arc i τ) < 2 * ρ := by
  have h1 := h.dist_le hC i ht
  have h2 := h.near i τ hτ t hd
  have h3 := dist_triangle (bentArc T η i t) (T.arc i t) (T.arc i τ)
  linarith

/-- On an end piece a bent arc is injective: a linear form rises along it. -/
theorem IsBendScale.eq_of_near (h : IsBendScale T C δ ρ η) (hC : ∀ t, |deriv (bend η) t| ≤ C)
    (i : Fin a) (hτ : τ = 0 ∨ τ = 1) {t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (hd : |t - τ| ≤ δ) (hd' : |t' - τ| ≤ δ) (he : bentArc T η i t = bentArc T η i t') : t = t' := by
  obtain ⟨k, -, hk, -⟩ := h.exists_eq hC i hτ ht hd
  obtain ⟨k', -, hk', -⟩ := h.exists_eq hC i hτ ht' hd'
  have hl : level T i τ (T.arc i t) = level T i τ (T.arc i t') := by
    rw [← level_add_smul_slant T i hτ _ k, ← level_add_smul_slant T i hτ (T.arc i t') k', ← hk,
      ← hk', he]
  have hder : ∀ s, HasDerivAt (fun s => level T i τ (T.arc i s))
      (level T i τ (deriv (T.arc i) s)) s := fun s => by
      have hs := ((T.arc_contDiff i).differentiable (by simp) s).hasDerivAt
      have hx : HasDerivAt (fun s => (T.arc i s).1) (deriv (T.arc i) s).1 s := hs.fst
      have hz : HasDerivAt (fun s => (T.arc i s).2.2) (deriv (T.arc i) s).2.2 s := hs.snd.snd
      exact (hx.const_mul _).add (hz.const_mul _)
  have hmono : StrictMonoOn (fun s => level T i τ (T.arc i s)) (Icc (τ - δ) (τ + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s _ => (hder s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [(hder s).deriv]
    refine h.rise i τ hτ s ?_
    rw [interior_Icc] at hs
    exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmem : ∀ s, |s - τ| ≤ δ → s ∈ Icc (τ - δ) (τ + δ) := fun s hs =>
    ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩
  exact hmono.injOn (hmem t hd) (hmem t' hd') hl

/-- The bent arcs are disjoint and have no double points. -/
theorem IsBendScale.injective (h : IsBendScale T C δ ρ η) (hC : ∀ t, |deriv (bend η) t| ≤ C)
    (i i' : Fin a) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (t' : ℝ) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (he : bentArc T η i t = bentArc T η i' t') : i = i' ∧ t = t' := by
  have key : ∀ (i i' : Fin a) (t t' τ : ℝ), t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 → τ = 0 ∨ τ = 1 →
      |t - τ| ≤ 2 * η → bentArc T η i t = bentArc T η i' t' → i = i' ∧ t = t' := by
    intro i i' t t' τ ht ht' hτ hd he
    have h1 := h.dist_end_lt hC i hτ ht hd
    have h2 := h.dist_le hC i' ht'
    have h3 := dist_triangle (T.arc i' t') (bentArc T η i' t') (T.arc i τ)
    rw [dist_comm (T.arc i' t') (bentArc T η i' t'), ← he] at h3
    rw [← he] at h2
    obtain ⟨rfl, hd'⟩ := h.arc_far i τ hτ i' t' ht' (by linarith [dist_nonneg.trans h2])
    exact ⟨rfl, h.eq_of_near hC _ hτ ht ht' (hd.trans h.lt.le) hd'.le he⟩
  by_cases h0 : |t - 0| ≤ 2 * η
  · exact key i i' t t' 0 ht ht' (Or.inl rfl) h0 he
  by_cases h1 : |t - 1| ≤ 2 * η
  · exact key i i' t t' 1 ht ht' (Or.inr rfl) h1 he
  by_cases h0' : |t' - 0| ≤ 2 * η
  · obtain ⟨rfl, rfl⟩ := key i' i t' t 0 ht' ht (Or.inl rfl) h0' he.symm
    exact ⟨rfl, rfl⟩
  by_cases h1' : |t' - 1| ≤ 2 * η
  · obtain ⟨rfl, rfl⟩ := key i' i t' t 1 ht' ht (Or.inr rfl) h1' he.symm
    exact ⟨rfl, rfl⟩
  rw [(h.eq_of_far i (not_le.1 h0) (not_le.1 h1) ht).1,
    (h.eq_of_far i' (not_le.1 h0') (not_le.1 h1') ht').1] at he
  exact T.arc_injective i i' t ht t' ht' he

/-- The bent arcs stay in the box. -/
theorem IsBendScale.mem_openBox (h : IsBendScale T C δ ρ η) (hC : ∀ t, |deriv (bend η) t| ≤ C)
    (i : Fin a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    bentArc T η i t ∈ TangleB.openBox T.width T.height := by
  have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have key : ∀ τ : ℝ, τ = 0 ∨ τ = 1 → |t - τ| ≤ 2 * η →
      bentArc T η i t ∈ TangleB.openBox T.width T.height := by
    intro τ hτ hd
    obtain ⟨k, -, hk, -, -, -, hkτ⟩ := h.exists_eq hC i hτ htI (hd.trans h.lt.le)
    have hq₀ := h.dist_end_lt hC i hτ htI hd
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, Real.dist_eq,
      Real.dist_eq] at hq₀
    obtain ⟨hx, hy, hz⟩ := hq₀
    obtain ⟨b1, b2, b3, b4⟩ := h.box i τ hτ
    obtain ⟨e1, e2, e3, -⟩ := arc_end_mem T i hτ
    have hρ : 0 < ρ := dist_nonneg.trans_lt (h.near i τ hτ τ (by simpa using h.pos.le))
    have hin := (T.arc_mem_openBox i t ht).2.2.2.2
    have hq : (bentArc T η i t).2.2 =
        (T.arc i t).2.2 + k * (inward T i τ * (deriv (T.arc i) τ).1 ^ 2) := by
      rw [hk]
      rfl
    have hsq : 0 ≤ (1 - 2 * τ) * k * (deriv (T.arc i) τ).1 ^ 2 := mul_nonneg hkτ (sq_nonneg _)
    rw [e3] at hy
    rw [abs_lt] at hx hy hz
    refine ⟨by linarith [hx.1], by linarith [hx.2], by linarith [hy.1], by linarith [hy.2], ?_⟩
    rcases inward_eq T i hτ with ⟨hi, hf⟩ | ⟨hi, hf⟩ <;> rw [hi] at hq <;> rw [hf] at hz
    · exact ⟨by rw [hq]; linarith [hin.1], by linarith [hz.2]⟩
    · exact ⟨by linarith [hz.1], by rw [hq]; linarith [hin.2]⟩
  by_cases h0 : |t - 0| ≤ 2 * η
  · exact key 0 (Or.inl rfl) h0
  by_cases h1 : |t - 1| ≤ 2 * η
  · exact key 1 (Or.inr rfl) h1
  rw [(h.eq_of_far i (not_le.1 h0) (not_le.1 h1) htI).1]
  exact T.arc_mem_openBox i t ht

/-- The bent arcs avoid the closed components. -/
theorem IsBendScale.ne_circle (h : IsBendScale T C δ ρ η) (hC : ∀ t, |deriv (bend η) t| ≤ C)
    (i : Fin a) (j : Fin c) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (t' : ℝ) :
    bentArc T η i t ≠ T.circle j t' := by
  have key : ∀ τ : ℝ, τ = 0 ∨ τ = 1 → |t - τ| ≤ 2 * η → bentArc T η i t ≠ T.circle j t' := by
    intro τ hτ hd he
    have h1 := h.dist_end_lt hC i hτ ht hd
    have h2 := h.circle_far i τ hτ j t'
    rw [he] at h1
    linarith [dist_nonneg.trans_lt h1]
  by_cases h0 : |t - 0| ≤ 2 * η
  · exact key 0 (Or.inl rfl) h0
  by_cases h1 : |t - 1| ≤ 2 * η
  · exact key 1 (Or.inr rfl) h1
  rw [(h.eq_of_far i (not_le.1 h0) (not_le.1 h1) ht).1]
  exact T.arc_ne_circle i j t ht t'

/-- The framing is nowhere tangent to the bent arcs. -/
theorem IsBendScale.frame_ne (h : IsBendScale T C δ ρ η) (hC : ∀ t, |deriv (bend η) t| ≤ C)
    (i : Fin a) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    T.arcFrame i t ≠ r • deriv (bentArc T η i) t := by
  have key : ∀ τ : ℝ, τ = 0 ∨ τ = 1 → |t - τ| ≤ 2 * η →
      T.arcFrame i t ≠ r • deriv (bentArc T η i) t := by
    intro τ hτ hd
    obtain ⟨-, k', -, hk', hk'C, -⟩ := h.exists_eq hC i hτ ht (hd.trans h.lt.le)
    rw [hk']
    exact h.frame i τ hτ t (hd.trans h.lt.le) k' hk'C r
  by_cases h0 : |t - 0| ≤ 2 * η
  · exact key 0 (Or.inl rfl) h0
  by_cases h1 : |t - 1| ≤ 2 * η
  · exact key 1 (Or.inr rfl) h1
  rw [(h.eq_of_far i (not_le.1 h0) (not_le.1 h1) ht).2]
  exact T.arcFrame_not_tangent i t ht r

/-- A bent arc has no singular point. -/
theorem IsBendScale.deriv_ne_zero (h : IsBendScale T C δ ρ η)
    (hC : ∀ t, |deriv (bend η) t| ≤ C) (i : Fin a) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (bentArc T η i) t ≠ 0 := by
  have key : ∀ τ : ℝ, τ = 0 ∨ τ = 1 → |t - τ| ≤ 2 * η → deriv (bentArc T η i) t ≠ 0 := by
    intro τ hτ hd he
    obtain ⟨-, k', -, hk', -⟩ := h.exists_eq hC i hτ ht (hd.trans h.lt.le)
    have h1 := h.rise i τ hτ t (hd.trans h.lt.le)
    rw [← level_add_smul_slant T i hτ _ k', ← hk', he] at h1
    simp [level] at h1
  by_cases h0 : |t - 0| ≤ 2 * η
  · exact key 0 (Or.inl rfl) h0
  by_cases h1 : |t - 1| ≤ 2 * η
  · exact key 1 (Or.inr rfl) h1
  rw [(h.eq_of_far i (not_le.1 h0) (not_le.1 h1) ht).2]
  exact T.arc_deriv_ne_zero i t ht

/-- The ends do not move. -/
theorem IsBendScale.bentArc_end (h : IsBendScale T C δ ρ η) (i : Fin a) (hτ : τ = 0 ∨ τ = 1) :
    bentArc T η i τ = T.arc i τ := by
  have h1 := h.lt
  have h2 := h.lt'
  have h3 := h.pos
  rcases hτ with rfl | rfl
  · rw [bentArc, bend_of_le h3 h3.le, bend_of_ge h3 (by linarith)]
    simp
  · rw [bentArc, bend_of_ge h3 (by linarith), sub_self, bend_of_le h3 h3.le]
    simp

/-- At its ends a bent arc is vertical. -/
theorem IsBendScale.deriv_bentArc_end (h : IsBendScale T C δ ρ η) (i : Fin a)
    (hτ : τ = 0 ∨ τ = 1) : (deriv (bentArc T η i) τ).1 = 0 ∧ (deriv (bentArc T η i) τ).2.1 = 0 := by
  have h1 := h.lt
  have h2 := h.lt'
  have e : deriv (bentArc T η i) τ = deriv (T.arc i) τ + slant T i τ := by
    rw [(hasDerivAt_bentArc T i η τ).deriv]
    rcases hτ with rfl | rfl
    · rw [deriv_bend_zero h.pos, deriv_bend_of_gt h.pos (by linarith)]
      simp
    · rw [deriv_bend_of_gt h.pos (by linarith), sub_self, deriv_bend_zero h.pos]
      simp
  rw [e]
  exact ⟨add_neg_cancel _, add_neg_cancel _⟩

/-- Bent arcs are smooth. -/
theorem contDiff_bentArc (T : FramedTangleB a c) (η : ℝ) (i : Fin a) :
    ContDiff ℝ ∞ (bentArc T η i) :=
  ((T.arc_contDiff i).add ((contDiff_bend η).smul contDiff_const)).sub
    (((contDiff_bend η).comp (contDiff_const.sub contDiff_id)).smul contDiff_const)

/-- The framed tangle with bent ends: the framing and the closed components are kept. -/
def bent (T : FramedTangleB a c) (h : IsBendScale T C δ ρ η) (hC : ∀ t, |deriv (bend η) t| ≤ C) :
    FramedTangleB a c :=
  { T with
    arc := bentArc T η
    arc_contDiff := contDiff_bentArc T η
    arc_deriv_ne_zero := h.deriv_ne_zero hC
    arc_injective := fun i i' t ht t' ht' => h.injective hC i i' t ht t' ht'
    arc_ne_circle := h.ne_circle hC
    arc_mem_openBox := h.mem_openBox hC
    arc_zero_mem := fun i => by
      rw [h.bentArc_end i (Or.inl rfl)]
      exact T.arc_zero_mem i
    arc_one_mem := fun i => by
      rw [h.bentArc_end i (Or.inr rfl)]
      exact T.arc_one_mem i
    arcFrame_not_tangent := h.frame_ne hC }

/-! ### One scale for a family -/

/-- A continuous function that is positive over a compact set at the parameter `τ` is positive over
it near `τ`. -/
theorem eventually_forall_near {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : ℝ → X → ℝ} (hf : Continuous fun z : ℝ × X => f z.1 z.2) {τ : ℝ} (h : ∀ x ∈ K, 0 < f τ x) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t, |t - τ| ≤ 2 * δ → ∀ x ∈ K, 0 < f t x := by
  have h1 : ∀ᶠ t in 𝓝 τ, ∀ x ∈ K, 0 < f t x :=
    hK.eventually_forall_of_forall_eventually fun x hx =>
      hf.continuousAt.eventually (lt_mem_nhds (h x hx))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with δ hδ t ht
  exact h2 (by rw [Real.dist_eq]; linarith [hδ.2])

/-- A continuous function that is positive on a compact set has a positive lower bound. -/
theorem eventually_four_mul_le {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (hf : Continuous f) (h : ∀ x ∈ K, 0 < f x) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ K, 4 * ρ ≤ f x := by
  obtain ⟨m, hm, hmf⟩ := hK.exists_forall_le' hf.continuousOn h
  filter_upwards [Ioo_mem_nhdsGT (show 0 < m / 4 by positivity)] with ρ hρ x hx
  linarith [hmf x hx, hρ.2]

/-- A statement at both ends of every arc may be proved at one end of one arc. -/
theorem eventually_ends {P : ℝ → Fin a → ℝ → Prop}
    (h : ∀ i τ, τ = 0 ∨ τ = 1 → ∀ᶠ δ in 𝓝[>] (0 : ℝ), P δ i τ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i τ, τ = 0 ∨ τ = 1 → P δ i τ := by
  filter_upwards [eventually_all.2 fun i => h i 0 (Or.inl rfl),
    eventually_all.2 fun i => h i 1 (Or.inr rfl)] with δ h0 h1 i τ hτ
  rcases hτ with rfl | rfl
  · exact h0 i
  · exact h1 i

/-- A number that vanishes when the vector `n` is a multiple of `v`: two coordinates of their cross
product, squared. -/
def skew (n v : ℝ × ℝ × ℝ) : ℝ :=
  (n.2.1 * v.1 - n.1 * v.2.1) ^ 2 + (n.2.1 * v.2.2 - n.2.2 * v.2.1) ^ 2

/-- The number depends continuously on the two vectors. -/
theorem continuous_skew : Continuous fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => skew p.1 p.2 := by
  unfold skew
  fun_prop

/-- The number vanishes when the first vector is a multiple of the second. -/
theorem skew_smul (r : ℝ) (v : ℝ × ℝ × ℝ) : skew (r • v) v = 0 := by
  simp only [skew, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- **The ends of all members of a smooth family can be bent at the same scale.** -/
theorem exists_isBendScale {F : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F) (C : ℝ) :
    ∃ δ ρ η, ∀ u ∈ Icc (0 : ℝ) 1, IsBendScale (F u) C δ ρ η := by
  have hK : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hA : ∀ i, Continuous fun p : ℝ × ℝ => (F p.1).arc i p.2 := fun i =>
    (hF.1.contDiff_arc i).continuous
  have hB : ∀ j, Continuous fun p : ℝ × ℝ => (F p.1).circle j p.2 := fun j =>
    (hF.1.contDiff_circle j).continuous
  have hD : ∀ i, Continuous fun p : ℝ × ℝ => deriv ((F p.1).arc i) p.2 := fun i =>
    (Reidemeister.Smooth.contDiff_deriv_moving (γ := fun s => (F s).arc i)
      (hF.1.contDiff_arc i)).continuous
  have hN : ∀ i, Continuous fun p : ℝ × ℝ => (F p.1).arcFrame i p.2 := fun i =>
    (hF.contDiff_arcFrame i).continuous
  have hh : ∀ u, (F u).height = (F 0).height := fun u => hF.1.height_eq u 0
  have hw : ∀ u, (F u).width = (F 0).width := fun u => hF.1.width_eq u 0
  have hV : ∀ i τ, Continuous fun u : ℝ => deriv ((F u).arc i) τ := fun i τ =>
    (hD i).comp (continuous_id.prodMk continuous_const)
  have hE : ∀ i τ, Continuous fun u : ℝ => (F u).arc i τ := fun i τ =>
    (hA i).comp (continuous_id.prodMk continuous_const)
  have hI : ∀ i τ, Continuous fun u : ℝ => inward (F u) i τ := fun i τ => by
    simp only [inward, hh]
    have := hE i τ
    fun_prop
  have hS : ∀ i τ, Continuous fun u : ℝ => slant (F u) i τ := fun i τ => by
    have h1 := hV i τ
    have h2 := hI i τ
    unfold slant
    fun_prop
  -- the length of the end pieces
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i τ, τ = 0 ∨ τ = 1 → ∀ t, |t - τ| ≤ 2 * δ →
      ∀ u ∈ Icc (0 : ℝ) 1, 0 < level (F u) i τ (deriv ((F u).arc i) t) :=
    eventually_ends fun i τ hτ => eventually_forall_near hK
      (f := fun t u => level (F u) i τ (deriv ((F u).arc i) t))
      (by
        have h1 := (hV i τ).comp (continuous_snd (X := ℝ) (Y := ℝ))
        have h2 := (hI i τ).comp (continuous_snd (X := ℝ) (Y := ℝ))
        have h3 := (hD i).comp (continuous_swap (X := ℝ) (Y := ℝ))
        simp only [Function.comp_def, Prod.swap] at h1 h2 h3
        unfold level
        fun_prop)
      fun u _ => slant_pos (F u) i hτ
  have hfr : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i τ, τ = 0 ∨ τ = 1 → ∀ t, |t - τ| ≤ 2 * δ →
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-C) C, 0 < skew ((F x.1).arcFrame i t)
        (deriv ((F x.1).arc i) t + x.2 • slant (F x.1) i τ) :=
    eventually_ends fun i τ hτ => eventually_forall_near (hK.prod isCompact_Icc)
      (f := fun t x => skew ((F x.1).arcFrame i t)
        (deriv ((F x.1).arc i) t + x.2 • slant (F x.1) i τ))
      (by
        have h1 : Continuous fun z : ℝ × ℝ × ℝ => slant (F z.2.1) i τ :=
          (hS i τ).comp (continuous_fst.comp continuous_snd)
        have h2 : Continuous fun z : ℝ × ℝ × ℝ => deriv ((F z.2.1).arc i) z.1 :=
          (hD i).comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
        have h3 : Continuous fun z : ℝ × ℝ × ℝ => (F z.2.1).arcFrame i z.1 :=
          (hN i).comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
        exact continuous_skew.comp
          (h3.prodMk (h2.add ((continuous_snd.comp continuous_snd).smul h1))))
      fun x _ => by
        have h1 := slant_pos (F x.1) i hτ
        rw [← level, ← level_add_smul_slant (F x.1) i hτ _ x.2, level] at h1
        rw [arcFrame_end (F x.1) i hτ, skew]
        by_contra hcon
        have hx := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm (by nlinarith) (sq_nonneg
          (deriv ((F x.1).arc i) τ + x.2 • slant (F x.1) i τ).1))
        have hz := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm (by nlinarith) (sq_nonneg
          (deriv ((F x.1).arc i) τ + x.2 • slant (F x.1) i τ).2.2))
        rw [hx, hz] at h1
        simp at h1
  obtain ⟨δ, ⟨⟨hδ, hfr⟩, hδ4⟩, hδ0⟩ := ((hδ.and hfr).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).and self_mem_nhdsWithin |>.exists
  have hδ0 : 0 < δ := hδ0
  -- the distance from the rest of the tangle
  have harc : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i τ, τ = 0 ∨ τ = 1 → ∀ i', ∀ x ∈
      {x : ℝ × ℝ | x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ (i' = i → δ ≤ |x.2 - τ|)},
      4 * ρ ≤ dist ((F x.1).arc i' x.2) ((F x.1).arc i τ) := by
    refine eventually_ends fun i τ hτ => eventually_all.2 fun i' =>
      eventually_four_mul_le ((hK.prod hK).inter_right ?_)
        ((hA i').dist ((hE i τ).comp continuous_fst)) fun x hx => ?_
    · by_cases h : i' = i
      · simp only [h, true_imp_iff]
        exact isClosed_le continuous_const (by fun_prop)
      · simp only [h, false_imp_iff]
        exact isClosed_const
    · refine dist_pos.2 fun h => ?_
      obtain ⟨h1, h2⟩ := (F x.1).arc_injective i' i x.2 hx.1.2 τ (mem_Icc_end hτ) h
      have h3 := hx.2 h1
      rw [h2, sub_self, abs_zero] at h3
      exact absurd h3 (not_le.2 hδ0)
  have hcircle : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i τ, τ = 0 ∨ τ = 1 → ∀ j,
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      4 * ρ ≤ dist ((F x.1).circle j x.2) ((F x.1).arc i τ) :=
    eventually_ends fun i τ hτ => eventually_all.2 fun j => eventually_four_mul_le (hK.prod hK)
      ((hB j).dist ((hE i τ).comp continuous_fst)) fun x _ =>
        dist_pos.2 ((F x.1).arc_ne_circle i j τ (mem_Icc_end hτ) x.2).symm
  have hbox : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i τ, τ = 0 ∨ τ = 1 → ∀ u ∈ Icc (0 : ℝ) 1,
      4 * ρ ≤ min (((F u).arc i τ).1) ((F 0).width - ((F u).arc i τ).1) :=
    eventually_ends fun i τ hτ => eventually_four_mul_le hK
      ((hE i τ).fst.min (continuous_const.sub (hE i τ).fst)) fun u _ => by
        have h := arc_end_mem (F u) i hτ
        rw [hw] at h
        exact lt_min h.1 (sub_pos.2 h.2.1)
  obtain ⟨ρ, ⟨⟨⟨harc, hcircle⟩, hbox⟩, hρ⟩, hρ0⟩ := (((harc.and hcircle).and hbox).and
    (Ioo_mem_nhdsGT (show 0 < min (F 0).height 1 / 4 by
      have := (F 0).height_pos
      positivity))).and self_mem_nhdsWithin |>.exists
  have hρ0 : 0 < ρ := hρ0
  -- the length of the bends
  have hnear : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i τ, τ = 0 ∨ τ = 1 → ∀ t, |t - τ| ≤ 2 * η →
      ∀ u ∈ Icc (0 : ℝ) 1, 0 < ρ - dist ((F u).arc i t) ((F u).arc i τ) :=
    eventually_ends fun i τ hτ => eventually_forall_near hK
      (f := fun t u => ρ - dist ((F u).arc i t) ((F u).arc i τ))
      (continuous_const.sub (((hA i).comp continuous_swap).dist ((hE i τ).comp continuous_snd)))
      fun u _ => by rwa [dist_self, sub_zero]
  have hslant : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i τ, τ = 0 ∨ τ = 1 → ∀ t, |t - 0| ≤ 2 * η →
      ∀ u ∈ Icc (0 : ℝ) 1, 0 < ρ - t * ‖slant (F u) i τ‖ :=
    eventually_ends fun i τ hτ => eventually_forall_near hK
      (f := fun t u => ρ - t * ‖slant (F u) i τ‖)
      (continuous_const.sub (continuous_fst.mul ((hS i τ).norm.comp continuous_snd)))
      fun u _ => by rwa [zero_mul, sub_zero]
  obtain ⟨η, ⟨hnear, hslant⟩, hη⟩ := ((hnear.and hslant).and
    (Ioo_mem_nhdsGT (show 0 < δ / 2 by positivity))).exists
  refine ⟨δ, ρ, η, fun u hu => ?_⟩
  have hδ2 : δ ≤ 2 * δ := by linarith
  exact
    { pos := hη.1
      lt := by linarith [hη.2]
      lt' := hδ4.2
      rise := fun i τ hτ t ht => hδ i τ hτ t (ht.trans hδ2) u hu
      frame := fun i τ hτ t ht k hk r he => by
        have h := hfr i τ hτ t (ht.trans hδ2) (u, k) ⟨hu, abs_le.1 hk⟩
        rw [he, skew_smul] at h
        exact lt_irrefl 0 h
      arc_far := fun i τ hτ i' t ht hd => by
        by_contra hcon
        refine not_le.2 hd (harc i τ hτ i' (u, t) ⟨⟨hu, ht⟩, fun h => ?_⟩)
        exact not_lt.1 fun h' => hcon ⟨h, h'⟩
      circle_far := fun i τ hτ j t => by
        have hp : (F u).circle j (Int.fract t) = (F u).circle j t := by
          have h := ((F u).circle_periodic j).sub_int_mul_eq (x := t) ⌊t⌋
          rwa [mul_one] at h
        have h := hcircle i τ hτ j (u, Int.fract t)
          ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
        rwa [hp] at h
      box := fun i τ hτ => by
        have h := le_min_iff.1 (hbox i τ hτ u hu)
        have h' := min_le_left (F 0).height 1
        have h'' := min_le_right (F 0).height 1
        rw [hw, hh]
        exact ⟨h.1, by linarith [h.2], by linarith [hρ.2], by linarith [hρ.2]⟩
      near := fun i τ hτ t ht => sub_pos.1 (hnear i τ hτ t ht u hu)
      slant_le := fun i τ hτ => by
        have h := hslant i τ hτ (2 * η) (by rw [sub_zero, abs_of_pos (by linarith [hη.1])]) u hu
        linarith }

/-! ### Framed tangles with orthogonal ends -/

/-- The arcs of the framed tangle meet the two faces of the box orthogonally. -/
def IsOrthogonal (T : FramedTangleB a c) : Prop :=
  ∀ i, ∀ e : ℝ, e = 0 ∨ e = 1 → (deriv (T.arc i) e).1 = 0 ∧ (deriv (T.arc i) e).2.1 = 0

/-- Ends that are orthogonal already are not bent. -/
theorem IsOrthogonal.bent_eq (hT : IsOrthogonal T) (h : IsBendScale T C δ ρ η)
    (hC : ∀ t, |deriv (bend η) t| ≤ C) : bent T h hC = T := by
  have hs : ∀ i τ, τ = 0 ∨ τ = 1 → slant T i τ = 0 := fun i τ hτ => by
    rw [slant, (hT i τ hτ).1, (hT i τ hτ).2]
    simp
  refine ext_of (TangleB.ext_of rfl rfl (fun i t => ?_) fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl
  show bentArc T η i t = T.arc i t
  rw [bentArc, hs i 0 (Or.inl rfl), hs i 1 (Or.inr rfl)]
  simp

/-- **A smooth family can be made orthogonal at the ends.** The members that are orthogonal already
are kept, and so are the end points of all members. The parameter of the family is confined to the
interval `[0, 1]` by the smooth transition from `0` to `1`. -/
theorem exists_family_isOrthogonal {F : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F) :
    ∃ G : ℝ → FramedTangleB a c, IsSmoothFamily G ∧ (∀ s, IsOrthogonal (G s)) ∧
      (∀ s i τ, τ = 0 ∨ τ = 1 → (G s).arc i τ = (F (Real.smoothTransition s)).arc i τ) ∧
      ∀ s, IsOrthogonal (F (Real.smoothTransition s)) → G s = F (Real.smoothTransition s) := by
  obtain ⟨C, -, hC⟩ := exists_abs_deriv_bend_le
  obtain ⟨δ, ρ, η, hb⟩ := exists_isBendScale hF C
  have h : ∀ s, IsBendScale (F (Real.smoothTransition s)) C δ ρ η := fun s =>
    hb _ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hF' : IsSmoothFamily fun s => F (Real.smoothTransition s) :=
    hF.comp Real.smoothTransition.contDiff
  have hD : ∀ i τ, ContDiff ℝ ∞ fun s => deriv ((F (Real.smoothTransition s)).arc i) τ := fun i τ =>
    (Reidemeister.Smooth.contDiff_deriv_moving
      (γ := fun s => (F (Real.smoothTransition s)).arc i) (hF'.1.contDiff_arc i)).comp
      (contDiff_id.prodMk contDiff_const)
  have hI : ∀ i τ, ContDiff ℝ ∞ fun s => inward (F (Real.smoothTransition s)) i τ := fun i τ => by
    have hE : ContDiff ℝ ∞ fun s => (F (Real.smoothTransition s)).arc i τ :=
      (hF'.1.contDiff_arc i).comp (contDiff_id.prodMk contDiff_const)
    have hh : ∀ u, (F u).height = (F 0).height := fun u => hF.1.height_eq u 0
    simp only [inward, hh]
    exact contDiff_const.mul
      (contDiff_const.sub ((contDiff_const.mul hE.snd.snd).div_const _))
  have hS : ∀ i τ, ContDiff ℝ ∞ fun s => slant (F (Real.smoothTransition s)) i τ := fun i τ =>
    (hD i τ).fst.neg.prodMk ((hD i τ).snd.fst.neg.prodMk ((hI i τ).mul ((hD i τ).fst.pow 2)))
  refine ⟨fun s => bent (F (Real.smoothTransition s)) (h s) (hC η (h s).pos),
    ⟨⟨hF'.1.1, hF'.1.2.1, fun i => ?_, hF'.1.2.2.2⟩, hF'.2⟩, fun s i τ hτ => ?_,
    fun s i τ hτ => (h s).bentArc_end i hτ, fun s hs => hs.bent_eq (h s) _⟩
  · exact ((hF'.1.contDiff_arc i).add (((contDiff_bend η).comp contDiff_snd).smul
      ((hS i 0).comp contDiff_fst))).sub (((contDiff_bend η).comp
        (contDiff_const.sub contDiff_snd)).smul ((hS i 1).comp contDiff_fst))
  · exact (h s).deriv_bentArc_end i hτ

/-- Orthogonal ends do not depend on the parametrisation. -/
theorem IsOrthogonal.of_isReparam {T T' : FramedTangleB a c} (hT : IsOrthogonal T)
    (h : T.IsReparam T') : IsOrthogonal T' := by
  obtain ⟨σ, τ, φ, ψ, h, -, -⟩ := h
  intro i' e he
  obtain ⟨i, rfl⟩ := σ.surjective i'
  have hφ : φ i e = e := by
    rcases he with rfl | rfl
    · exact h.arc_zero i
    · exact h.arc_one i
  have hd : deriv (T'.arc (σ i)) e = deriv (φ i) e • deriv (T.arc i) e := by
    have h1 := h.deriv_arc_eq i (mem_Icc_end he)
    rwa [hφ] at h1
  rw [hd, Prod.smul_fst, Prod.smul_snd, Prod.smul_fst, (hT i e he).1, (hT i e he).2, smul_zero]
  exact ⟨rfl, rfl⟩

/-- Orthogonal ends are kept by a rescaling of the box. -/
theorem IsOrthogonal.of_isRescaling {T T' : FramedTangleB a c} (hT : IsOrthogonal T)
    (h : T.IsRescaling T') : IsOrthogonal T' := by
  obtain ⟨f, g, ⟨hf, -, -, -, -, -, harc, -⟩, -, -⟩ := h
  intro i e he
  have hd : HasDerivAt (T.arc i) (deriv (T.arc i) e) e :=
    ((T.arc_contDiff i).differentiable (by simp) e).hasDerivAt
  have hd' : HasDerivAt (T'.arc i) (deriv (T'.arc i) e) e :=
    ((T'.arc_contDiff i).differentiable (by simp) e).hasDerivAt
  have hx : HasDerivAt (fun t => (T'.arc i t).1)
      (deriv f (T.arc i e).1 * (deriv (T.arc i) e).1) e := by
    simp only [harc]
    exact (hf.hasDerivAt _).comp e (h := fun t => (T.arc i t).1) hd.fst
  have hy : HasDerivAt (fun t => (T'.arc i t).2.1) (deriv (T.arc i) e).2.1 e := by
    simp only [harc]
    exact hd.snd.fst
  have hx' : HasDerivAt (fun t => (T'.arc i t).1) (deriv (T'.arc i) e).1 e := hd'.fst
  have hy' : HasDerivAt (fun t => (T'.arc i t).2.1) (deriv (T'.arc i) e).2.1 e := hd'.snd.fst
  rw [hx'.unique hx, hy'.unique hy, (hT i e he).1, (hT i e he).2, mul_zero]
  exact ⟨rfl, rfl⟩

/-- **Isotopy with fixed ends, through framed tangles with orthogonal ends.** -/
theorem IsOrthogonal.fixedEndIsotopic_iff {T T' : FramedTangleB a c} (hT : IsOrthogonal T)
    (hT' : IsOrthogonal T') :
    T.FixedEndIsotopic T' ↔ ∃ F : ℝ → FramedTangleB a c, IsSmoothFamily F ∧
      (∀ s, IsOrthogonal (F s)) ∧ TangleB.HasFixedEnds (fun s => (F s).toTangleB) ∧
      T.IsReparam (F 0) ∧ (F 1).IsReparam T' := by
  constructor
  · rintro ⟨F, hF, hE, h0, h1⟩
    obtain ⟨G, hG, hO, hends, hkeep⟩ := exists_family_isOrthogonal hF
    have e0 : G 0 = F 0 := by
      have h := hkeep 0
      rw [Real.smoothTransition.zero] at h
      exact h (hT.of_isReparam h0)
    have e1 : G 1 = F 1 := by
      have h := hkeep 1
      rw [Real.smoothTransition.one] at h
      exact h (hT'.of_isReparam h1.symm)
    refine ⟨G, hG, hO, fun s i => ⟨?_, ?_⟩, e0 ▸ h0, e1 ▸ h1⟩
    · show (G s).arc i 0 = (G 0).arc i 0
      rw [hends s i 0 (Or.inl rfl), e0]
      exact (hE _ i).1
    · show (G s).arc i 1 = (G 0).arc i 1
      rw [hends s i 1 (Or.inr rfl), e0]
      exact (hE _ i).2
  · rintro ⟨F, hF, -, hE, h0, h1⟩
    exact ⟨F, hF, hE, h0, h1⟩

/-- **Isotopy with free ends, through framed tangles with orthogonal ends.** -/
theorem IsOrthogonal.freeEndIsotopic_iff {T T' : FramedTangleB a c} (hT : IsOrthogonal T)
    (hT' : IsOrthogonal T') :
    T.FreeEndIsotopic T' ↔ ∃ T₁ : FramedTangleB a c, T.IsRescaling T₁ ∧
      ∃ F : ℝ → FramedTangleB a c, IsSmoothFamily F ∧ (∀ s, IsOrthogonal (F s)) ∧
        T₁.IsReparam (F 0) ∧ (F 1).IsReparam T' := by
  constructor
  · rintro ⟨T₁, hr, F, hF, h0, h1⟩
    obtain ⟨G, hG, hO, -, hkeep⟩ := exists_family_isOrthogonal hF
    have e0 : G 0 = F 0 := by
      have h := hkeep 0
      rw [Real.smoothTransition.zero] at h
      exact h ((hT.of_isRescaling hr).of_isReparam h0)
    have e1 : G 1 = F 1 := by
      have h := hkeep 1
      rw [Real.smoothTransition.one] at h
      exact h (hT'.of_isReparam h1.symm)
    exact ⟨T₁, hr, G, hG, hO, e0 ▸ h0, e1 ▸ h1⟩
  · rintro ⟨T₁, hr, F, hF, -, h0, h1⟩
    exact ⟨T₁, hr, F, hF, h0, h1⟩

end Supplements.FramedTangle
