/-
Compactly supported isotopies of `ℝ³` which move points along straight segments.
-/
import Canon.Lemmas.Skein.IsotopyExtension.Carry
import Canon.Lemmas.Skein.SlideShear

/-!
# Displacements along straight segments

A smooth displacement field `d` of `ℝ³` with compact support need not give an injective map
`x ↦ x + d x`.  But the `N`-th part of it does, for large `N`, and the `N`-fold iterate of
`x ↦ x + d x / N` moves a point `x` to `x + d x` as soon as `d` is constant on the segment from
`x` to `x + d x`.  This gives a compactly supported isotopy of `ℝ³` which moves every such point
along its segment.

## Main results

* `Skein.Fibred.iterate_add_smul`: the iterates of `x ↦ x + d x / N` along a segment on which
  `d` is constant.
* `Skein.Fibred.exists_isCompactIsotopy_displace`: the isotopy.
-/

open scoped ContDiff NNReal

open Set

noncomputable section

namespace Skein.Fibred

open BallStandard

/-- **The steps of a displacement along a segment.**  If the displacement field `d` takes the
value `d x` at the points `x + (i / N) • d x` for `i < j`, then `j` steps `y ↦ y + (1 / N) • d y`
move `x` to `x + (j / N) • d x`. -/
theorem iterate_add_smul (d : E3 → E3) (N : ℕ) (x : E3) (j : ℕ)
    (h : ∀ i < j, d (x + ((i : ℝ) / N) • d x) = d x) :
    (fun y => y + (1 / (N : ℝ)) • d y)^[j] x = x + ((j : ℝ) / N) • d x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih fun i hi => h i (Nat.lt_succ_of_lt hi),
      h j (Nat.lt_succ_self j), add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

/-- **Displacement along straight segments.**  For a smooth displacement field `d` of `ℝ³` which
vanishes outside the compact set `K` there is a compactly supported isotopy of `ℝ³`, with
support in `K`, whose end moves `x` to `x + d x` for every point `x` such that `d` is constant on
the segment from `x` to `x + d x`. -/
theorem exists_isCompactIsotopy_displace {d : E3 → E3} (hd : ContDiff ℝ ∞ d) {K : Set E3}
    (hK : IsCompact K) (hsupp : ∀ x ∉ K, d x = 0) :
    ∃ D : ℝ → E3 → E3, IsCompactIsotopy D K ∧
      ∀ x, (∀ t ∈ Icc (0 : ℝ) 1, d (x + t • d x) = d x) → D 1 x = x + d x := by
  have hc : HasCompactSupport d := HasCompactSupport.intro hK hsupp
  obtain ⟨C, hC⟩ := hd.lipschitzWith_of_hasCompactSupport hc (by simp)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (C : ℝ))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  set e : ℝ → E3 → E3 := fun s q => (Real.smoothTransition s / N) • d q with he
  have hsm : ContDiff ℝ ∞ fun z : ℝ × E3 => e z.1 z.2 :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).div_const _).smul (hd.comp contDiff_snd)
  have hlip : ∀ s, LipschitzWith (1 / 2 : ℝ≥0) (e s) := by
    intro s
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 : dist (d x) (d y) ≤ C * dist x y := hC.dist_le_mul x y
    have h2 : dist (e s x) (e s y) = (Real.smoothTransition s / N) * dist (d x) (d y) := by
      rw [he, dist_smul₀, Real.norm_of_nonneg
        (div_nonneg (Real.smoothTransition.nonneg s) hN0.le)]
    have h3 : Real.smoothTransition s / N ≤ 1 / N :=
      div_le_div_of_nonneg_right (Real.smoothTransition.le_one s) hN0.le
    have h4 : (1 / (N : ℝ)) * C ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hN0]
      linarith
    rw [h2]
    calc Real.smoothTransition s / N * dist (d x) (d y)
        ≤ 1 / N * (C * dist x y) := mul_le_mul h3 h1 dist_nonneg (by positivity)
      _ = (1 / N * C) * dist x y := by ring
      _ ≤ 1 / 2 * dist x y := mul_le_mul_of_nonneg_right h4 dist_nonneg
      _ = ((1 / 2 : ℝ≥0) : ℝ) * dist x y := by norm_num
  have hstep : IsCompactIsotopy (fun s q => q + e s q) K :=
    isCompactIsotopy_id_add hsm (fun q => by simp [he, Real.smoothTransition.zero]) hK
      (fun s q hq => by simp [he, hsupp q hq]) (by norm_num) hlip
  refine ⟨fun s => (fun q => q + e s q)^[N], hstep.iterate N, fun x hx => ?_⟩
  have h1 : (fun q => q + e 1 q) = fun y => y + (1 / (N : ℝ)) • d y := by
    funext q
    simp [he, Real.smoothTransition.one]
  show (fun q => q + e 1 q)^[N] x = x + d x
  rw [h1, iterate_add_smul d N x N fun i hi => hx _ ⟨by positivity, ?_⟩, div_self hN0.ne',
    one_smul]
  rw [div_le_one hN0]
  exact_mod_cast hi.le

end Skein.Fibred
