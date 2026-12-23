/-
Born annuli and strands continued through further shells.
-/
import Canon.Models.StatementNotions.Shapes.Primitives

/-!
# Stacking shells

The ends of a born curve are straight, so scaling it down and continuing its ends by the straight
new strands gives the born curve scaled by the product; and the constant strands of a cable with a
further pair are the old ones and the pair.  With these identities the shapes of stacked shells
are unions over intervals of radii.

## Main definitions and results

* `Lasagna.Shape.pairStrands k i J`: the two new strands over the radii in `J`.
* `Lasagna.Shape.strands_addPair`: the strands of a cable with a further pair.
* `Lasagna.Shape.scale_bornShape_union`: a born annulus continued.
* `Lasagna.Shape.stack_bare`: the stack of two bare annuli.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Lasagna.Shape

variable {m : ℕ} (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

/-- The two new strands of a cable with a further pair over the radii in `J`. -/
def pairStrands (J : Set ℝ) : Shape m :=
  {q | ∃ a : Strand (addPair k i), (a = Strand.newPos k i ∨ a = Strand.newNeg k i) ∧
    ∃ ρ ∈ J, ∃ c : ℝ, 0 < c ∧ q = (a.1, (ρ, a.point), (c * a.direction) • ((1 : ℝ), (0 : ℂ)))}

/-- The membership of constant strands. -/
theorem mem_strands_const {J : Set ℝ} {q : Fin m × (ℝ × ℂ) × (ℝ × ℂ)} :
    q ∈ strands k (constPath k) J ↔ ∃ a : Strand k, ∃ ρ ∈ J, ∃ c : ℝ, 0 < c ∧
      q = (a.1, (ρ, a.point), (c * a.direction) • ((1 : ℝ), (0 : ℂ))) := by
  have h : ∀ (a : Strand k) (ρ : ℝ), deriv (constPath k a) ρ = 0 := fun a ρ =>
    deriv_const ρ a.point
  simp only [strands, mem_ofPred_eq, h, constPath]

/-- **The strands of a cable with a further pair** are the old ones and the pair. -/
theorem strands_addPair (J : Set ℝ) :
    strands (addPair k i) (constPath (addPair k i)) J =
      strands k (constPath k) J ∪ pairStrands k i J := by
  ext q
  simp only [mem_union, mem_strands_const, pairStrands, mem_ofPred_eq]
  constructor
  · rintro ⟨a, ρ, hρ, c, hc, rfl⟩
    rcases Strand.old_or_new k i a with ⟨b, rfl⟩ | h | h
    · obtain ⟨h1, h2, h3⟩ := Strand.old_spec k i b
      exact .inl ⟨b, ρ, hρ, c, hc, by rw [h1, h2, h3]⟩
    · exact .inr ⟨a, .inl h, ρ, hρ, c, hc, rfl⟩
    · exact .inr ⟨a, .inr h, ρ, hρ, c, hc, rfl⟩
  · rintro (⟨b, ρ, hρ, c, hc, rfl⟩ | ⟨a, -, h⟩)
    · obtain ⟨h1, h2, h3⟩ := Strand.old_spec k i b
      exact ⟨Strand.old i b, ρ, hρ, c, hc, by rw [h1, h2, h3]⟩
    · exact ⟨a, h⟩

/-- Strands over a union of intervals of radii. -/
theorem strands_Icc_union {w : Strand k → ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    strands k w (Icc a b) ∪ strands k w (Icc b c) = strands k w (Icc a c) := by
  rw [← strands_union, Icc_union_Icc_eq_Icc hab hbc]

/-- Scaled constant strands. -/
theorem scale_strands_const {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    scale c (strands k (constPath k) (Icc a b)) = strands k (constPath k) (Icc (c * a) (c * b)) := by
  refine (scale_strands hc (constPath k) _ fun a => differentiable_const a.point).trans ?_
  rw [image_mul_left_Icc' hc]
  rfl

/-- Strands at rest at the places of a relabelling are the constant strands. -/
theorem strands_eq_const_of_rest {k : (Fin m → ℕ) × (Fin m → ℕ)} {w : Strand k → ℝ → ℂ} (e : Equiv.Perm (Strand k))
    (he : ∀ a, (e a).1 = a.1 ∧ (e a).direction = a.direction) {J : Set ℝ}
    (hv : ∀ a, ∀ ρ ∈ J, w a ρ = (e a).point ∧ deriv (w a) ρ = 0) :
    strands k w J = strands k (constPath k) J := by
  ext q
  rw [mem_strands_const]
  constructor
  · rintro ⟨a, ρ, hρ, c, hc, rfl⟩
    exact ⟨e a, ρ, hρ, c, hc, by rw [(hv a ρ hρ).1, (hv a ρ hρ).2, (he a).1, (he a).2]⟩
  · rintro ⟨a, ρ, hρ, c, hc, rfl⟩
    refine ⟨e.symm a, ρ, hρ, c, hc, ?_⟩
    obtain ⟨h1, h2⟩ := hv (e.symm a) ρ hρ
    obtain ⟨h3, h4⟩ := he (e.symm a)
    rw [e.apply_symm_apply] at h1 h3 h4
    rw [h1, h2, h3, h4]

/-- Strands of paths that agree near the radii. -/
theorem strands_congr {w w' : Strand k → ℝ → ℂ} {J : Set ℝ}
    (h : ∀ a, ∀ ρ ∈ J, w a =ᶠ[𝓝 ρ] w' a) : strands k w J = strands k w' J := by
  have key : ∀ {u v : Strand k → ℝ → ℂ}, (∀ a, ∀ ρ ∈ J, u a =ᶠ[𝓝 ρ] v a) →
      strands k u J ⊆ strands k v J := by
    rintro u v huv _ ⟨a, ρ, hρ, c, hc, rfl⟩
    exact ⟨a, ρ, hρ, c, hc, by rw [(huv a ρ hρ).eq_of_nhds, (huv a ρ hρ).deriv_eq]⟩
  exact Subset.antisymm (key h) (key fun a ρ hρ => (h a ρ hρ).symm)

/-- The derivative of a born curve after its interval of change. -/
theorem bornCurve_tail {ε c : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) {u : ℝ} (hu : 1 ≤ u) :
    bornCurve k i ε c u = (c * bornHeight u, (Strand.newPos k i).point) ∧
      deriv (bornCurve k i ε c) u = (c * deriv bornHeight u, 0) ∧
    bornCurve k i ε c (1 - u) = (c * bornHeight u, (Strand.newNeg k i).point) ∧
      deriv (bornCurve k i ε c) (1 - u) = (-(c * deriv bornHeight u), 0) := by
  have hb : HasDerivAt bornHeight (deriv bornHeight u) u :=
    ((contDiff_bornHeight.differentiable (by simp)) u).hasDerivAt
  have e1 : ∀ v, 1 - ε < v → bornCurve k i ε c v = (c * bornHeight v, (Strand.newPos k i).point) :=
    fun v hv => by
      simp only [bornCurve, bornHeight_one_sub, bornTime_of_le hε hε' (show 1 - v ≤ ε by linarith),
        (bornArc_ends k i).1]
  have e2 : ∀ v, v < ε → bornCurve k i ε c v = (c * bornHeight (1 - v), (Strand.newNeg k i).point) :=
    fun v hv => by
      simp only [bornCurve, bornTime_of_ge hε (show 1 - ε ≤ 1 - v by linarith),
        (bornArc_ends k i).2]
  refine ⟨e1 u (by linarith), ?_, ?_, ?_⟩
  · refine (((hb.const_mul c).prodMk (hasDerivAt_const u
      ((Strand.newPos k i).point))).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds (show 1 - ε < u by linarith)] with v hv using e1 v hv
  · rw [e2 _ (by linarith), sub_sub_cancel]
  · have hb' : HasDerivAt (fun v => bornHeight (1 - v)) (deriv bornHeight u * -1) (1 - u) := by
      have h : HasDerivAt bornHeight (deriv bornHeight u) (1 - (1 - u)) := by rwa [sub_sub_cancel]
      exact h.comp (1 - u) ((hasDerivAt_id (1 - u)).const_sub 1)
    refine (((hb'.const_mul c).prodMk (hasDerivAt_const (1 - u)
      ((Strand.newNeg k i).point))).congr_of_eventuallyEq ?_).deriv.trans (by simp)
    filter_upwards [Iio_mem_nhds (show 1 - u < ε by linarith)] with v hv using e2 v hv

/-- The ends of scaled intervals grow as the scale decreases. -/
theorem bornEnd_le {c c' : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hc' : 0 < c') (h : c' ≤ c) :
    bornEnd c ≤ bornEnd c' := by
  obtain ⟨a1, a2⟩ := bornEnd_spec hc hc1
  obtain ⟨b1, b2⟩ := bornEnd_spec hc' (h.trans hc1)
  refine (strictMonoOn_bornHeight.le_iff_le (show 1 / 2 ≤ bornEnd c by linarith)
    (show 1 / 2 ≤ bornEnd c' by linarith)).1 (le_of_mul_le_mul_left ?_ hc)
  rw [a2, ← b2]
  exact mul_le_mul_of_nonneg_right h (le_trans (by norm_num) (le_bornHeight _))

/-- **A born annulus continued** by its two new strands. -/
theorem scale_bornShape_union {ε c c' : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (hc : 0 < c) (hc1 : c ≤ 1)
    (hd : 0 < c') (hd1 : c' ≤ 1) :
    scale c' (bornShape k i ε c) ∪ pairStrands k i (Icc c' 1) = bornShape k i ε (c' * c) := by
  have hle := bornEnd_le hc hc1 (mul_pos hd hc) (mul_le_of_le_one_left hc.le hd1)
  obtain ⟨a1, a2⟩ := bornEnd_spec hc hc1
  obtain ⟨b1, b2⟩ := bornEnd_spec (mul_pos hd hc) (mul_le_one₀ hd1 hc.le hc1)
  set e := bornEnd c
  set e' := bornEnd (c' * c)
  have hcur : (fun u => (c' * (bornCurve k i ε c u).1, (bornCurve k i ε c u).2)) =
      bornCurve k i ε (c' * c) :=
    funext fun u => Prod.ext (mul_assoc _ _ _).symm rfl
  rw [bornShape, scale_arc _ _ _ _ ((contDiff_bornCurve k i ε c).differentiable (by simp)), hcur,
    bornShape]
  have hsplit : bornInterval (c' * c) = bornInterval c ∪ (Icc e e' ∪ Icc (1 - e') (1 - e)) := by
    ext u
    simp only [bornInterval, mem_union, mem_Icc, ← show e = bornEnd c from rfl,
      ← show e' = bornEnd (c' * c) from rfl]
    constructor
    · intro h
      rcases le_total u (1 - e) with h1 | h1
      · exact .inr (.inr ⟨h.1, h1⟩)
      · rcases le_total u e with h2 | h2
        · exact .inl ⟨h1, h2⟩
        · exact .inr (.inl ⟨h2, h.2⟩)
    · rintro (h | h | h) <;> constructor <;> linarith [h.1, h.2]
  rw [hsplit, arc_union]
  congr 1
  have hd0 : ∀ u, 1 ≤ u → 0 < c' * c * deriv bornHeight u := fun u hu =>
    mul_pos (mul_pos hd hc) (deriv_bornHeight_pos (by linarith))
  have hrange : ∀ ρ ∈ Icc c' 1, ∃ u ∈ Icc e e', c' * c * bornHeight u = ρ := fun ρ hρ =>
    intermediate_value_Icc hle
      ((contDiff_bornHeight.continuous.const_mul (c' * c)).continuousOn)
      ⟨by rw [mul_assoc, a2, mul_one]; exact hρ.1, by rw [b2]; exact hρ.2⟩
  have hmem : ∀ u ∈ Icc e e', c' * c * bornHeight u ∈ Icc c' 1 := fun u hu => by
    have h1 : 1 / 2 ≤ e := by linarith
    constructor
    · calc c' = c' * c * bornHeight e := by rw [mul_assoc, a2, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left (strictMonoOn_bornHeight.monotoneOn h1
          (show 1 / 2 ≤ u by linarith [hu.1]) hu.1) (mul_pos hd hc).le
    · refine le_trans (mul_le_mul_of_nonneg_left (strictMonoOn_bornHeight.monotoneOn
        (show 1 / 2 ≤ u by linarith [hu.1]) (show 1 / 2 ≤ e' by linarith [hu.1, hu.2]) hu.2)
        (mul_pos hd hc).le) b2.le
  ext q
  constructor
  · rintro ⟨a, ha, ρ, hρ, s, hs, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hrange ρ hρ
    have hu1 : 1 ≤ u := a1.trans hu.1
    obtain ⟨p1, p2, n1, n2⟩ := bornCurve_tail k i (c := c' * c) hε hε' hu1
    rcases ha with rfl | rfl
    · refine ⟨u, .inl hu, s / (c' * c * deriv bornHeight u), div_pos hs (hd0 u hu1), ?_⟩
      rw [p1, p2, (Strand.direction_new k i).1]
      simp [Strand.newPos, div_mul_cancel₀ _ (hd0 u hu1).ne']
    · refine ⟨1 - u, .inr ⟨by linarith [hu.2], by linarith [hu.1]⟩,
        s / (c' * c * deriv bornHeight u), div_pos hs (hd0 u hu1), ?_⟩
      rw [n1, n2, (Strand.direction_new k i).2]
      simp [Strand.newNeg, div_mul_cancel₀ _ (hd0 u hu1).ne']
  · rintro ⟨u, hu | hu, s, hs, rfl⟩
    · have hu1 : 1 ≤ u := a1.trans hu.1
      obtain ⟨p1, p2, -, -⟩ := bornCurve_tail k i (c := c' * c) hε hε' hu1
      refine ⟨Strand.newPos k i, .inl rfl, _, hmem u hu, s * (c' * c * deriv bornHeight u),
        mul_pos hs (hd0 u hu1), ?_⟩
      rw [p1, p2, (Strand.direction_new k i).1]
      simp [Strand.newPos]
    · have hu1 : 1 ≤ 1 - u := a1.trans (by linarith [hu.2])
      obtain ⟨-, -, n1, n2⟩ := bornCurve_tail k i (c := c' * c) hε hε' hu1
      rw [sub_sub_cancel] at n1 n2
      refine ⟨Strand.newNeg k i, .inr rfl, _,
        hmem (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩,
        s * (c' * c * deriv bornHeight (1 - u)), mul_pos hs (hd0 _ hu1), ?_⟩
      rw [n1, n2, (Strand.direction_new k i).2]
      simp [Strand.newNeg]

/-- Unions are kept by scaling. -/
theorem scale_union (c : ℝ) (S S' : Shape m) : scale c (S ∪ S') = scale c S ∪ scale c S' :=
  image_union _ _ _

/-- A born annulus stands still under the scale `1`. -/
theorem scale_scale (c c' : ℝ) (S : Shape m) : scale c (scale c' S) = scale (c * c') S := by
  rw [scale, scale, scale, image_image]
  simp only [mul_assoc]

/-- **The stack of two bare annuli.** -/
theorem stack_bare (j : Fin m) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) :
    bareShape (addPair k i) j ε (1 / 2) ∪ scale (1 / 2) (bareShape k i ε (1 / 2)) =
      strands k (constPath k) (Icc (1 / 4) 1) ∪
        (bornShape k i ε (1 / 2) ∪ bornShape (addPair k i) j ε 1) := by
  have h : bornShape k i ε (1 / 2) =
      scale (1 / 2) (bornShape k i ε 1) ∪ pairStrands k i (Icc (1 / 2) 1) := by
    rw [scale_bornShape_union k i hε hε' one_pos le_rfl (by norm_num) (by norm_num), mul_one]
  rw [h, bareShape, bareShape, scale_union, scale_strands_const k (by norm_num), strands_addPair,
    show ((1 : ℝ) / 2 * (1 / 2)) = 1 / 4 by norm_num, mul_one,
    ← strands_Icc_union k (w := constPath k) (show (1 : ℝ) / 4 ≤ 1 / 2 by norm_num)
      (show (1 : ℝ) / 2 ≤ 1 by norm_num)]
  ac_rfl

end Lasagna.Shape

end
