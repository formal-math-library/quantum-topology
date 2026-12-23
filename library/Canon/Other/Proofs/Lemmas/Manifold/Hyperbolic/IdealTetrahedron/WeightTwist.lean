import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Twisted barycentric weights

The twist of weights `u` on a simplex by a matrix `d` multiplies `u k` by
`exp (∑ l, d k l * u l)` and normalises the sum to one. For antisymmetric `d` it is injective on
the simplex: the logarithms of two weight vectors with one image differ monotonically, and the
linear part drops out of the pairing with their difference. For small `d` it is a homeomorphism.

## Main results

* `Canon.IdealTetrahedron.weightTwist_injOn`
* `Canon.IdealTetrahedron.twistHomeomorph`
-/

noncomputable section

open Finset Real
open scoped NNReal Topology

namespace Canon.IdealTetrahedron

variable {ι : Type*} [Fintype ι] {d : ι → ι → ℝ}

/-- The weights `u k * exp (∑ l, d k l * u l)`, normalised to have sum one. -/
def weightTwist (d : ι → ι → ℝ) (u : ι → ℝ) (k : ι) : ℝ :=
  u k * exp (∑ l, d k l * u l) / ∑ j, u j * exp (∑ l, d j l * u l)

theorem twistTotal_pos {u : ι → ℝ} (hu : u ∈ stdSimplex ℝ ι) (c : ι → ℝ) :
    0 < ∑ j, u j * exp (c j) := by
  obtain ⟨k, hk⟩ : ∃ k, 0 < u k := by
    by_contra h
    push Not at h
    have := sum_nonpos (s := univ) fun k _ => h k
    linarith [hu.2]
  exact sum_pos' (fun j _ => mul_nonneg (hu.1 j) (exp_pos _).le)
    ⟨k, mem_univ k, mul_pos hk (exp_pos _)⟩

/-- The twist of weights is a vector of weights. -/
theorem weightTwist_mem {u : ι → ℝ} (hu : u ∈ stdSimplex ℝ ι) :
    weightTwist d u ∈ stdSimplex ℝ ι :=
  ⟨fun k => div_nonneg (mul_nonneg (hu.1 k) (exp_pos _).le) (twistTotal_pos hu _).le, by
    simp only [weightTwist, ← sum_div]; exact div_self (twistTotal_pos hu _).ne'⟩

/-- Twisting keeps the support. -/
theorem weightTwist_eq_zero_iff {u : ι → ℝ} (hu : u ∈ stdSimplex ℝ ι) {k : ι} :
    weightTwist d u k = 0 ↔ u k = 0 := by
  simp [weightTwist, (twistTotal_pos hu fun j => ∑ l, d j l * u l).ne', exp_ne_zero]

/-- A weight is one exactly when its twist is. -/
theorem weightTwist_eq_one_iff {u : ι → ℝ} (hu : u ∈ stdSimplex ℝ ι) {k : ι} :
    weightTwist d u k = 1 ↔ u k = 1 := by
  classical
  have key : ∀ v ∈ stdSimplex ℝ ι, (v k = 1 ↔ ∀ l, l ≠ k → v l = 0) := fun v hv => by
    have h := add_sum_erase univ v (mem_univ k)
    rw [hv.2] at h
    refine ⟨fun h1 l hl => (sum_eq_zero_iff_of_nonneg fun x _ => hv.1 x).1 (by linarith) l
      (mem_erase.2 ⟨hl, mem_univ l⟩), fun h0 => ?_⟩
    rw [sum_eq_zero fun l hl => h0 l (ne_of_mem_erase hl), add_zero] at h
    exact h
  rw [key _ (weightTwist_mem hu), key _ hu]
  simp only [weightTwist_eq_zero_iff hu]

/-- The zero matrix gives the identity. -/
theorem weightTwist_zero {u : ι → ℝ} (hu : u ∈ stdSimplex ℝ ι) :
    weightTwist (fun _ _ => (0 : ℝ)) u = u := by
  funext k
  simp [weightTwist, hu.2]

/-- A change of the indices commutes with the twist. -/
theorem weightTwist_comp {κ : Type*} [Fintype κ] (σ : κ ≃ ι) (u : ι → ℝ) :
    weightTwist (fun k l => d (σ k) (σ l)) (u ∘ σ) = weightTwist d u ∘ σ := by
  funext k
  simp only [weightTwist, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun l => d (σ k) l * u l), ← Equiv.sum_comp σ fun j =>
    u j * exp (∑ l, d j l * u l)]
  simp only [fun j => Equiv.sum_comp σ fun l => d (σ j) l * u l]

/-- The twist only sees the entries on the support of the weights. -/
theorem weightTwist_congr {d' : ι → ι → ℝ} {u : ι → ℝ}
    (h : ∀ j l, u j ≠ 0 → u l ≠ 0 → d j l = d' j l) : weightTwist d u = weightTwist d' u := by
  have key : ∀ j, u j * exp (∑ l, d j l * u l) = u j * exp (∑ l, d' j l * u l) := by
    intro j
    rcases eq_or_ne (u j) 0 with hj | hj
    · simp [hj]
    · congr 2
      refine Finset.sum_congr rfl fun l _ => ?_
      rcases eq_or_ne (u l) 0 with hl | hl
      · simp [hl]
      · rw [h j l hj hl]
  funext k
  simp only [weightTwist, key]

/-- Adding `L k - L l` to the matrix multiplies the twisted weights by `exp (L k)` before they are
normalised. -/
theorem weightTwist_add_sub (L : ι → ℝ) {u : ι → ℝ} (hu : u ∈ stdSimplex ℝ ι) (k : ι) :
    weightTwist (fun a b => d a b + (L a - L b)) u k =
      exp (L k) * weightTwist d u k / ∑ j, exp (L j) * weightTwist d u j := by
  set S := ∑ j, u j * exp (∑ l, d j l * u l) with hS
  set c := ∑ l, L l * u l with hc
  have e : ∀ a, exp (∑ l, (d a l + (L a - L l)) * u l) =
      exp (∑ l, d a l * u l) * exp (L a) * exp (-c) := fun a => by
    rw [← exp_add, ← exp_add]
    congr 1
    simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum, hu.2, mul_one, hc]
    ring
  have hSpos : 0 < S := twistTotal_pos hu _
  have hden : ∑ j, u j * (exp (∑ l, d j l * u l) * exp (L j) * exp (-c)) =
      exp (-c) * (S * ∑ j, exp (L j) * (u j * exp (∑ l, d j l * u l) / S)) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    field_simp
  simp only [weightTwist, e, ← hS, hden]
  field_simp [hSpos.ne', exp_ne_zero]

/-- For an antisymmetric matrix weights are equal if, wherever they differ, their twists have one
positive ratio: the logarithms differ monotonically, and the linear part drops out of the pairing
with the difference. -/
theorem eq_of_weightTwist_eq_mul (hd : ∀ k l, d l k = -d k l) {u v : ι → ℝ}
    (hu : u ∈ stdSimplex ℝ ι) (hv : v ∈ stdSimplex ℝ ι) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ k, u k ≠ v k → weightTwist d u k = κ * weightTwist d v k) : u = v := by
  set e := fun k => u k - v k with he
  have hanti : ∑ k, e k * ∑ l, d k l * e l = 0 := by
    have h2 : ∑ k, e k * ∑ l, d k l * e l = -∑ k, e k * ∑ l, d k l * e l := by
      simp only [mul_sum]
      conv_lhs => rw [sum_comm]
      simp only [← sum_neg_distrib]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      rw [hd k l]; ring
    linarith
  set Su := ∑ j, u j * exp (∑ l, d j l * u l)
  set Sv := ∑ j, v j * exp (∑ l, d j l * v l)
  have hSu : 0 < Su := twistTotal_pos hu _
  have hSv : 0 < Sv := twistTotal_pos hv _
  have hpos : ∀ k, u k ≠ v k → 0 < u k ∧ 0 < v k := fun k hk => by
    have hiff : u k = 0 ↔ v k = 0 := by
      rw [← weightTwist_eq_zero_iff hu, h k hk, mul_eq_zero, weightTwist_eq_zero_iff hv,
        or_iff_right hκ.ne']
    exact ⟨(hu.1 k).lt_of_ne' fun h0 => hk (h0.trans (hiff.1 h0).symm),
      (hv.1 k).lt_of_ne' fun h0 => hk ((hiff.2 h0).trans h0.symm)⟩
  have hterm : ∀ k, (log (u k) - log (v k)) * e k + e k * ∑ l, d k l * e l =
      (log Su - log Sv + log κ) * e k := by
    intro k
    rcases eq_or_ne (u k) (v k) with h0 | h0
    · simp [he, h0]
    · obtain ⟨hu0, hv0⟩ := hpos k h0
      have hk := congrArg log (h k h0)
      simp only [weightTwist] at hk
      rw [log_mul hκ.ne' (div_ne_zero (mul_ne_zero hv0.ne' (exp_ne_zero _)) hSv.ne'),
        log_div (mul_ne_zero hu0.ne' (exp_ne_zero _)) hSu.ne', log_div (mul_ne_zero hv0.ne'
        (exp_ne_zero _)) hSv.ne', log_mul hu0.ne' (exp_ne_zero _), log_mul hv0.ne' (exp_ne_zero _),
        log_exp, log_exp] at hk
      simp only [he, mul_sub, sum_sub_distrib]
      linear_combination (u k - v k) * hk
  have hsum : ∑ k, (log (u k) - log (v k)) * e k = 0 := by
    have := sum_congr rfl fun k (_ : k ∈ univ) => hterm k
    rw [sum_add_distrib, hanti, add_zero, ← mul_sum] at this
    simpa [he, sum_sub_distrib, hu.2, hv.2] using this
  have hnn : ∀ k ∈ univ, 0 ≤ (log (u k) - log (v k)) * e k := by
    intro k _
    rcases eq_or_ne (u k) (v k) with h0 | h0
    · simp [he, h0]
    · obtain ⟨hup, hvp⟩ := hpos k h0
      rcases le_total (u k) (v k) with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (log_le_log hup hle)) (sub_nonpos.2 hle)
      · exact mul_nonneg (sub_nonneg.2 (log_le_log hvp hle)) (sub_nonneg.2 hle)
  funext k
  by_contra h0
  rcases mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg hnn).1 hsum k (mem_univ k)) with hl | hl
  · exact h0 (log_injOn_pos (hpos k h0).1 (hpos k h0).2 (sub_eq_zero.1 hl))
  · exact h0 (sub_eq_zero.1 hl)

/-- An antisymmetric matrix gives an injective twist. -/
theorem weightTwist_injOn (hd : ∀ k l, d l k = -d k l) :
    Set.InjOn (weightTwist d) (stdSimplex ℝ ι) := fun _ hu _ hv h =>
  eq_of_weightTwist_eq_mul hd hu hv one_pos fun k _ => by rw [one_mul, h]

/-- The twist is continuous on the simplex. -/
theorem continuousOn_weightTwist : ContinuousOn (weightTwist d) (stdSimplex ℝ ι) :=
  continuousOn_pi.2 fun _ => ContinuousOn.div (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) fun _ hu => (twistTotal_pos hu _).ne'

/-- Normalised products of weights with positive factors: two nearby factors give nearby
weights. -/
theorem abs_normalised_sub_le {p : ι → ℝ} (hp : p ∈ stdSimplex ℝ ι) {c : ι → ℝ} {η : ℝ}
    (hη : 2 * η ≤ 1) (hc : ∀ k, |c k| ≤ η) (k : ι) :
    |p k * exp (c k) / ∑ j, p j * exp (c j) - p k| ≤ 4 * η := by
  set S := ∑ j, p j * exp (c j)
  have hS : 0 < S := twistTotal_pos hp _
  have hlo : exp (-η) ≤ S := by
    calc exp (-η) = ∑ j, p j * exp (-η) := by rw [← sum_mul, hp.2, one_mul]
      _ ≤ S := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (exp_le_exp.2 (abs_le.1 (hc j)).1) (hp.1 j)
  have hhi : S ≤ exp η := by
    calc S ≤ ∑ j, p j * exp η := sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (exp_le_exp.2 (abs_le.1 (hc j)).2) (hp.1 j)
      _ = exp η := by rw [← sum_mul, hp.2, one_mul]
  have hlog : |c k - log S| ≤ 2 * η := by
    have h1 := (le_log_iff_exp_le hS).2 hlo
    have h2 := (log_le_iff_le_exp hS).2 hhi
    have h3 := abs_le.1 (hc k)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h1 : p k ≤ 1 := hp.2 ▸ single_le_sum (fun j _ => hp.1 j) (mem_univ k)
  rw [show p k * exp (c k) / S - p k = p k * (exp (c k - log S) - 1) by
    rw [exp_sub, exp_log hS]; ring, abs_mul, abs_of_nonneg (hp.1 k)]
  calc p k * |exp (c k - log S) - 1| ≤ 1 * (2 * |c k - log S|) :=
        mul_le_mul h1 (abs_exp_sub_one_le (hlog.trans hη)) (abs_nonneg _) zero_le_one
    _ ≤ 4 * η := by linarith

/-- For a small matrix every vector of weights is a twist. -/
theorem exists_weightTwist_eq {δ : ℝ} (hd : ∀ k l, |d k l| ≤ δ)
    (hδ : Fintype.card ι * δ ≤ 1 / 8) {w : ι → ℝ} (hw : w ∈ stdSimplex ℝ ι) :
    ∃ u ∈ stdSimplex ℝ ι, weightTwist d u = w := by
  -- a fixed point of `u ↦ normalised (w * exp (-d u))`
  set T : (ι → ℝ) → ι → ℝ := fun u k =>
    w k * exp (-∑ l, d k l * u l) / ∑ j, w j * exp (-∑ l, d j l * u l) with hT
  have hmaps : Set.MapsTo T (stdSimplex ℝ ι) (stdSimplex ℝ ι) := fun u _ =>
    ⟨fun k => div_nonneg (mul_nonneg (hw.1 k) (exp_pos _).le) (twistTotal_pos hw _).le, by
      simp only [hT, ← sum_div]; exact div_self (twistTotal_pos hw _).ne'⟩
  have : CompleteSpace (stdSimplex ℝ ι) :=
    (isCompact_stdSimplex ℝ ι).isClosed.completeSpace_coe
  have : Nonempty (stdSimplex ℝ ι) := ⟨⟨w, hw⟩⟩
  set f : stdSimplex ℝ ι → stdSimplex ℝ ι := hmaps.restrict T _ _
  have hf : ContractingWith (1 / 2) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_pi_le_iff (by positivity)]
    intro k
    have hD : dist u.1 v.1 ≤ 1 := (dist_pi_le_iff zero_le_one).2 fun l => by
      have hu1 : u.1 l ≤ 1 := u.2.2 ▸ single_le_sum (fun j _ => u.2.1 j) (mem_univ l)
      have hv1 : v.1 l ≤ 1 := v.2.2 ▸ single_le_sum (fun j _ => v.2.1 j) (mem_univ l)
      exact abs_le.2 ⟨by linarith [u.2.1 l], by linarith [v.2.1 l]⟩
    set c := fun j => -∑ l, d j l * (u.1 l - v.1 l) with hc
    have hη : ∀ j, |c j| ≤ Fintype.card ι * δ * dist u.1 v.1 := fun j => by
      rw [hc, abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ => (abs_mul _ _).trans_le
        (mul_le_mul (hd j l) (dist_le_pi_dist u.1 v.1 l) (abs_nonneg _)
          ((abs_nonneg _).trans (hd j l)))).trans_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
    have hη1 : 2 * (Fintype.card ι * δ * dist u.1 v.1) ≤ 1 := by
      have := mul_le_mul hδ hD dist_nonneg (by norm_num)
      linarith
    have hTu : T u.1 k = T v.1 k * exp (c k) / ∑ j, T v.1 j * exp (c j) := by
      have hS := (twistTotal_pos hw fun j => -∑ l, d j l * v.1 l).ne'
      have e : ∀ j, w j * exp (-∑ l, d j l * u.1 l) =
          (w j * exp (-∑ l, d j l * v.1 l)) * exp (c j) := fun j => by
        rw [mul_assoc, ← exp_add, hc]
        congr 2
        simp only [mul_sub, sum_sub_distrib]
        ring
      simp only [hT, e, div_mul_eq_mul_div, ← sum_div]
      rw [div_div_div_cancel_right₀ hS]
    show |T u.1 k - T v.1 k| ≤ _
    rw [hTu]
    refine (abs_normalised_sub_le (hmaps v.2) hη1 hη k).trans ?_
    push_cast
    nlinarith [dist_nonneg (x := u.1) (y := v.1)]
  obtain ⟨u, hu⟩ : ∃ u, Function.IsFixedPt f u := ⟨_, hf.fixedPoint_isFixedPt⟩
  refine ⟨u.1, u.2, ?_⟩
  have hu' : T u.1 = u.1 := congrArg Subtype.val hu
  funext k
  set S := ∑ j, w j * exp (-∑ l, d j l * u.1 l)
  have hS : 0 < S := twistTotal_pos hw _
  have e : ∀ j, u.1 j * exp (∑ l, d j l * u.1 l) = w j / S := fun j => by
    conv_lhs => arg 1; rw [← hu']
    simp only [hT, div_mul_eq_mul_div, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    rfl
  simp only [weightTwist, e, ← sum_div, hw.2]
  field_simp

/-- For a small antisymmetric matrix the twist is a homeomorphism of the simplex. -/
def twistHomeomorph {δ : ℝ} (hd : ∀ k l, |d k l| ≤ δ) (hδ : Fintype.card ι * δ ≤ 1 / 8)
    (hanti : ∀ k l, d l k = -d k l) : stdSimplex ℝ ι ≃ₜ stdSimplex ℝ ι :=
  have : CompactSpace (stdSimplex ℝ ι) := isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ ι)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun u : stdSimplex ℝ ι => ⟨weightTwist d u, weightTwist_mem u.2⟩)
      ⟨fun u v h => Subtype.ext (weightTwist_injOn hanti u.2 v.2 (congrArg Subtype.val h)),
        fun w => let ⟨u, hu, h⟩ := exists_weightTwist_eq hd hδ w.2; ⟨⟨u, hu⟩, Subtype.ext h⟩⟩)
    (continuousOn_weightTwist.domRestrict.subtype_mk _)

end Canon.IdealTetrahedron

end
