/-
The spun domains of a disc with some of the holes of the standard handlebody.
-/
import Canon.Lemmas.Manifold.SpunDomain.Congr
import Canon.Lemmas.Surface.StandardModel

/-!
# Spun discs with holes

For a set `S` of the holes of the standard model of genus `g` the profile
`-(1 - x² - y²) ∏_{i ∈ S} hole i` defines the unit disc with the holes in `S` removed.  Its spun
domain is the 3-sphere for `S = ∅`, and for all the holes it is the double of the standard
handlebody.  Away from the holes that they do not share, two profiles define the same domain.

## Main definitions and results

* `Manifold3.GenusBound.profileFun g S`, `Manifold3.GenusBound.isDefining_profileFun`.
* `Manifold3.GenusBound.profileFun_nonpos_congr`: locality in the holes.
* `Manifold3.GenusBound.hole_pos_of_abs_sub_cut`: the lines between the holes.
* `Manifold3.GenusBound.exists_partialDiffeomorph_profile`: the rescaling between two profiles
  over an open set where they define the same domain.
-/

open scoped Manifold ContDiff Topology
open Manifold Manifold.SpunDomain Surface.StandardModel

noncomputable section

namespace Manifold3.GenusBound

/-- The defining function of the unit disc with the holes in `S` removed. -/
def profileFun (g : ℕ) (S : Finset (Fin g)) (p : Plane) : ℝ :=
  -((1 - p 0 ^ 2 - p 1 ^ 2) * ∏ i ∈ S, hole g i (p 0) (p 1))

/-- With all the holes it is minus the profile of the standard handlebody. -/
theorem profileFun_univ (g : ℕ) (p : Plane) :
    profileFun g Finset.univ p = -profile g (p 0) (p 1) :=
  rfl

/-- With no holes it is the defining function of the disc. -/
theorem profileFun_empty (g : ℕ) (p : Plane) : profileFun g ∅ p = p 0 ^ 2 + p 1 ^ 2 - 1 := by
  simp only [profileFun, Finset.prod_empty]
  ring

/-- The domain of a profile: the closed disc outside the open holes. -/
theorem profileFun_nonpos_iff {g : ℕ} {S : Finset (Fin g)} {p : Plane} :
    profileFun g S p ≤ 0 ↔
      0 ≤ 1 - p 0 ^ 2 - p 1 ^ 2 ∧ ∀ i ∈ S, 0 ≤ hole g i (p 0) (p 1) := by
  rw [profileFun, neg_nonpos]
  constructor
  · intro h
    have hholes : ∀ i ∈ S, 0 ≤ hole g i (p 0) (p 1) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨i, hiS, hi⟩ := hcon
      have hu := disc_pos_of_hole_nonpos hi.le
      have hrest : 0 < ∏ j ∈ S.erase i, hole g j (p 0) (p 1) := Finset.prod_pos fun j hj =>
        hole_pos_of_hole_nonpos (Finset.ne_of_mem_erase hj).symm hi.le
      rw [← Finset.mul_prod_erase _ _ hiS] at h
      nlinarith [mul_neg_of_neg_of_pos hi hrest]
    refine ⟨?_, hholes⟩
    by_contra hcon
    push Not at hcon
    have hprod : 0 < ∏ i ∈ S, hole g i (p 0) (p 1) := Finset.prod_pos fun i _ => by
      by_contra hi
      push Not at hi
      linarith [disc_pos_of_hole_nonpos hi]
    nlinarith
  · rintro ⟨hu, hh⟩
    exact mul_nonneg hu (Finset.prod_nonneg hh)

/-- Near a zero of the first of two factors the product has the differential of that factor,
scaled by the other. -/
theorem fderiv_mul_of_left_eq_zero {a b : Plane → ℝ} {p : Plane} (ha : DifferentiableAt ℝ a p)
    (hb : DifferentiableAt ℝ b p) (h0 : a p = 0) :
    fderiv ℝ (fun q => a q * b q) p = b p • fderiv ℝ a p := by
  rw [fderiv_fun_mul ha hb, h0, zero_smul, zero_add]

/-- The differential of the squared distance from `(c, 0)`, applied to the radial vector. -/
theorem fderiv_circle_apply (c k : ℝ) (p : Plane) :
    fderiv ℝ (fun q : Plane => (q 0 - c) ^ 2 + q 1 ^ 2 - k) p !₂[p 0 - c, p 1] =
      2 * ((p 0 - c) ^ 2 + p 1 ^ 2) := by
  have h0 : HasFDerivAt (fun q : Plane => q 0) (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) p
      :=
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun q : Plane => q 1) (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) p
      :=
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt
  have h : HasFDerivAt (fun q : Plane => (q 0 - c) ^ 2 + q 1 ^ 2 - k) _ p :=
    (((h0.sub_const c).pow 2).add (h1.pow 2)).sub_const k
  rw [h.fderiv]
  simp
  ring

/-- The profile of every set of holes defines a compact planar domain with smooth boundary. -/
theorem isDefining_profileFun (g : ℕ) (S : Finset (Fin g)) : IsDefining (profileFun g S) := by
  have hsm : ContDiff ℝ ∞ (profileFun g S) := by
    have h0 : ContDiff ℝ ∞ fun q : Plane => q 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ ∞ fun q : Plane => q 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    unfold profileFun hole
    exact ((contDiff_const.sub (h0.pow 2)).sub (h1.pow 2) |>.mul
      (contDiff_prod fun i _ => ((h0.sub contDiff_const).pow 2).add (h1.pow 2) |>.sub
        contDiff_const)).neg
  refine ⟨hsm, fun p hp => ?_, ?_⟩
  · have hle := profileFun_nonpos_iff.1 hp.le
    rcases mul_eq_zero.1 (neg_eq_zero.1 hp) with hu | hh
    · -- the outer circle
      have hpos : 0 < ∏ i ∈ S, hole g i (p 0) (p 1) := Finset.prod_pos fun i hi => by
        refine lt_of_le_of_ne (hle.2 i hi) fun h0 => ?_
        linarith [disc_pos_of_hole_nonpos h0.symm.le]
      have hfun : profileFun g S = fun q : Plane =>
          ((q 0 - 0) ^ 2 + q 1 ^ 2 - 1) * ∏ i ∈ S, hole g i (q 0) (q 1) := by
        funext q
        simp only [profileFun, sub_zero]
        ring
      intro hd
      rw [hfun, fderiv_mul_of_left_eq_zero (by fun_prop) (by unfold hole; fun_prop)
        (by linarith)] at hd
      have h2 := congrArg (fun L : Plane →L[ℝ] ℝ => L !₂[p 0 - 0, p 1]) hd
      simp only [smul_apply, fderiv_circle_apply, zero_apply, smul_eq_mul] at h2
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact hpos.ne' h3
      · nlinarith
    · -- the circle of a hole
      obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.1 hh
      have hu : 0 < 1 - p 0 ^ 2 - p 1 ^ 2 := disc_pos_of_hole_nonpos hj0.le
      have hrest : 0 < ∏ i ∈ S.erase j, hole g i (p 0) (p 1) := Finset.prod_pos fun i hi =>
        hole_pos_of_hole_nonpos (Finset.ne_of_mem_erase hi).symm hj0.le
      have hfun : profileFun g S = fun q : Plane => hole g j (q 0) (q 1) *
          -((1 - q 0 ^ 2 - q 1 ^ 2) * ∏ i ∈ S.erase j, hole g i (q 0) (q 1)) := by
        funext q
        rw [profileFun, ← Finset.mul_prod_erase _ _ hj]
        ring
      intro hd
      rw [hfun, fderiv_mul_of_left_eq_zero (by unfold hole; fun_prop) (by unfold hole; fun_prop)
        hj0] at hd
      have h2 := congrArg (fun L : Plane →L[ℝ] ℝ =>
        L !₂[p 0 - (-1 + (2 * (j : ℝ) + 1) / g), p 1]) hd
      unfold hole at h2 hj0
      simp only [smul_apply, fderiv_circle_apply, zero_apply, smul_eq_mul] at h2
      have hr := pow_pos (radius_pos j) 2
      rcases mul_eq_zero.1 h2 with h3 | h3
      · rw [neg_eq_zero] at h3
        exact (mul_pos hu hrest).ne' h3
      · nlinarith
  · refine (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset
      (isClosed_le hsm.continuous continuous_const) fun p hp => mem_closedBall_zero_iff.2 ?_
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.2 ?_
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    linarith [(profileFun_nonpos_iff.1 hp).1]

/-- The carrier of the profile domain is nonempty. -/
instance instNonemptyCarrier (g : ℕ) (S : Finset (Fin g)) :
    Nonempty (isDefining_profileFun g S).Carrier :=
  ⟨(isDefining_profileFun g S).point (!₂[1, 0], 0) (by simp [spinFun, profileFun])⟩

/-- Two sets of holes define the same domain at a point which lies in no hole in which they
differ. -/
theorem profileFun_nonpos_congr {g : ℕ} {S T : Finset (Fin g)} {p : Plane}
    (h : ∀ i, ¬(i ∈ S ↔ i ∈ T) → 0 ≤ hole g i (p 0) (p 1)) :
    profileFun g S p ≤ 0 ↔ profileFun g T p ≤ 0 := by
  rw [profileFun_nonpos_iff, profileFun_nonpos_iff]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  by_cases hi : i ∈ S ↔ i ∈ T
  · rw [hi]
  · exact ⟨fun _ _ => h i hi, fun _ _ => h i hi⟩

/-- The first coordinate `-1 + 2 k / g` of the `k`-th cut, between the holes `k - 1` and `k`. -/
def cut (g k : ℕ) : ℝ :=
  -1 + 2 * k / g

/-- Outside the strip of the hole `i` the factor of the hole is positive. -/
theorem hole_pos_of_radius_lt {g : ℕ} {i : Fin g} {x y : ℝ}
    (h : 1 / (3 * (g : ℝ)) < |x - (-1 + (2 * (i : ℝ) + 1) / g)|) : 0 < hole g i x y := by
  have h1 := pow_lt_pow_left₀ h (radius_pos i).le two_ne_zero
  rw [sq_abs] at h1
  unfold hole
  nlinarith [sq_nonneg y]

/-- The strip of width `2 / (3 g)` about a cut meets no hole. -/
theorem hole_pos_of_abs_sub_cut {g k : ℕ} {i : Fin g} {x y : ℝ}
    (h : |x - cut g k| < 1 / (3 * (g : ℝ))) : 0 < hole g i x y := by
  refine hole_pos_of_radius_lt ?_
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
  have hd : 1 / (g : ℝ) ≤ |cut g k - (-1 + (2 * (i : ℝ) + 1) / g)| := by
    have he : cut g k - (-1 + (2 * (i : ℝ) + 1) / g) = (((2 * (k : ℤ) - (2 * i + 1) : ℤ)) : ℝ) / g
        := by
      rw [cut]
      push_cast
      ring
    rw [he, abs_div, abs_of_pos hg, ← Int.cast_abs]
    refine div_le_div_of_nonneg_right ?_ hg.le
    exact_mod_cast Int.one_le_abs (show (2 * (k : ℤ) - (2 * (i : ℕ) + 1)) ≠ 0 by omega)
  have htri := abs_sub_le (cut g k) x (-1 + (2 * (i : ℝ) + 1) / g)
  rw [abs_sub_comm (cut g k) x] at htri
  have h3 : 1 / (g : ℝ) = 3 * (1 / (3 * (g : ℝ))) := by field_simp
  linarith [radius_pos i]

/-- A hole left of a cut misses the half plane right of the strip's left edge. -/
theorem hole_pos_of_left {g k : ℕ} {i : Fin g} (hik : (i : ℕ) < k) {x y : ℝ}
    (hx : cut g k - 1 / (3 * (g : ℝ)) < x) : 0 < hole g i x y := by
  refine hole_pos_of_radius_lt (lt_abs.2 (Or.inl ?_))
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
  have hi : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
  have h1 : 2 * (k : ℝ) / g - (2 * (i : ℝ) + 1) / g ≥ 3 * (1 / (3 * (g : ℝ))) := by
    rw [ge_iff_le, div_sub_div_same, mul_one_div, div_le_div_iff₀ (by positivity) hg]
    nlinarith
  unfold cut at hx
  linarith [radius_pos i]

/-- A hole right of a cut misses the half plane left of the strip's right edge. -/
theorem hole_pos_of_right {g k : ℕ} {i : Fin g} (hki : k ≤ (i : ℕ)) {x y : ℝ}
    (hx : x < cut g k + 1 / (3 * (g : ℝ))) : 0 < hole g i x y := by
  refine hole_pos_of_radius_lt (lt_abs.2 (Or.inr ?_))
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
  have hi : (k : ℝ) ≤ i := by exact_mod_cast hki
  have h1 : (2 * (i : ℝ) + 1) / g - 2 * (k : ℝ) / g ≥ 3 * (1 / (3 * (g : ℝ))) := by
    rw [ge_iff_le, div_sub_div_same, mul_one_div, div_le_div_iff₀ (by positivity) hg]
    nlinarith
  unfold cut at hx
  linarith [radius_pos i]

/-- **Rescaling between two profiles.**  Over an open set on which two profiles define the same
domain the spun domains are diffeomorphic by `(p, v) ↦ (p, s p • v)`. -/
theorem exists_partialDiffeomorph_profile {g g' : ℕ} (S : Finset (Fin g)) (T : Finset (Fin g'))
    {U : Set Plane} (hU : IsOpen U)
    (h : ∀ p ∈ U, profileFun g S p ≤ 0 ↔ profileFun g' T p ≤ 0) :
    ∃ (Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) (isDefining_profileFun g S).Carrier
        (isDefining_profileFun g' T).Carrier ∞) (s : Plane → ℝ),
      Ψ.source = {x | ((isDefining_profileFun g S).val x).1 ∈ U} ∧
      Ψ.target = {y | ((isDefining_profileFun g' T).val y).1 ∈ U} ∧
      ContDiffOn ℝ ∞ s U ∧ (∀ p ∈ U, 0 < s p) ∧
      (∀ x ∈ Ψ.source, (isDefining_profileFun g' T).val (Ψ x) =
        liftMap id s ((isDefining_profileFun g S).val x)) ∧
      ∀ x ∈ Ψ.source, (isDefining_profileFun g S).orientation.PreservesAt
        (isDefining_profileFun g' T).orientation Ψ x := by
  have := exists_partialDiffeomorph (isDefining_profileFun g S) (isDefining_profileFun g' T)
    (OpenPartialHomeomorph.ofSet U hU) contDiffOn_id contDiffOn_id
    (fun p hp => by simp [fderiv_id]) h
  simpa using this

end Manifold3.GenusBound
