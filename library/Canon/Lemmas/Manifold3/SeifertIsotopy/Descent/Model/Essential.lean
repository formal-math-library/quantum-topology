/-
The circles of the standard discs are not null-homotopic in the middle level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Windings
import Mathlib.Topology.Homotopy.Lifting

/-!
# The standard discs are essential

A circle map that is constant outside a window crossed once by the circle of the bottom disc has
degree one on it. For the circle of the top disc, which separates the middle level, the same is
done on the double cover by a square root of the direction of `1 - s²`.

## Main definitions

* `Manifold3.SeifertBlocks.windowMap`

## Main results

* `Manifold3.SeifertBlocks.isEssentialDiscRel_bottomDisc`
* `Manifold3.SeifertBlocks.isEssentialDiscRel_topDisc`
-/

open Set Function Filter Topology Real
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy

/-- A null-homotopic map to the circle has a real lift. -/
theorem exists_lift_of_nullhomotopic {X : Type*} [TopologicalSpace X] {g : C(X, Circle)}
    (hg : g.Nullhomotopic) : ∃ f : C(X, ℝ), ∀ x, Circle.exp (f x) = g x := by
  obtain ⟨y, ⟨H⟩⟩ := hg
  set K : C(unitInterval × X, Circle) := H.symm.toContinuousMap
  have h0 : ∀ x, K (0, x) = Circle.exp (Complex.arg (y : ℂ)) := fun x => by
    rw [Circle.exp_arg]
    exact H.symm.apply_zero x
  refine ⟨(Circle.isCoveringMap_exp.liftHomotopy K (ContinuousMap.const X _) h0).comp
    ((ContinuousMap.const X 1).prodMk (ContinuousMap.id X)), fun x => ?_⟩
  exact (congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts K _ h0) (1, x)).trans
    (H.symm.apply_one x)

/-- A circle map that runs once round on the upper half circle and is constant on the lower one is
not null-homotopic. -/
theorem not_nullhomotopic_of_upper {g : C(Circle, Circle)} {F : ℝ → ℝ} (hF : Continuous F)
    (h0 : F (-1) = 0) (h1 : F 1 = 1)
    (hup : ∀ u : Circle, 0 ≤ (u : ℂ).im → g u = Circle.exp (2 * π * F (u : ℂ).re))
    (hlow : ∀ u : Circle, (u : ℂ).im < 0 → g u = 1) : ¬g.Nullhomotopic := by
  intro hn
  obtain ⟨f, hf⟩ := exists_lift_of_nullhomotopic hn
  set G : ℝ → ℝ := fun t => if t ≤ π then 2 * π * F (cos t) else 0 with hG
  have hGc : Continuous G := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
    intro t ht
    simp [ht, h0]
  have hint : ∀ t ∈ Icc 0 (2 * π), ∃ k : ℤ, (f (Circle.exp t) - G t) / (2 * π) = k := by
    intro t ht
    have hre : ((Circle.exp t : Circle) : ℂ).re = cos t := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have him : ((Circle.exp t : Circle) : ℂ).im = sin t := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have he : Circle.exp (f (Circle.exp t)) = Circle.exp (G t) := by
      rw [hf, hG]
      by_cases hle : t ≤ π
      · simp only [if_pos hle]
        rw [hup _ (him ▸ sin_nonneg_of_nonneg_of_le_pi ht.1 hle), hre]
      · simp only [if_neg hle, Circle.exp_zero]
        push Not at hle
        rcases ht.2.eq_or_lt with rfl | hlt
        · rw [hup _ (by rw [him, sin_two_pi]), hre, cos_two_pi, h1, mul_one, Circle.exp_two_pi]
        · refine hlow _ ?_
          rw [him, ← sin_sub_two_pi]
          exact sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
    exact ⟨k, by rw [hk]; field_simp; ring⟩
  have hc : ContinuousOn (fun t => (f (Circle.exp t) - G t) / (2 * π)) (Icc 0 (2 * π)) :=
    ((by fun_prop : Continuous fun t => f (Circle.exp t)).sub hGc).div_const _ |>.continuousOn
  obtain ⟨j, hj⟩ := hint 0 ⟨le_rfl, two_pi_pos.le⟩
  obtain ⟨k, hk⟩ := hint (2 * π) ⟨two_pi_pos.le, le_rfl⟩
  have hjk : j = k := by
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i : ℤ, ((i : ℝ) + 1 / 2) ∈
        uIcc ((f (Circle.exp 0) - G 0) / (2 * π))
          ((f (Circle.exp (2 * π)) - G (2 * π)) / (2 * π)) := by
      rw [hj, hk]
      rcases lt_or_gt_of_ne hne with h | h
      · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_iff.2 h
        exact ⟨j, by rw [uIcc_of_le (by linarith)]; constructor <;> linarith⟩
      · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast Int.add_one_le_iff.2 h
        exact ⟨k, by rw [uIcc_of_ge (by linarith)]; constructor <;> linarith⟩
    obtain ⟨t, ht, hti⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le two_pi_pos.le]) hi
    rw [uIcc_of_le two_pi_pos.le] at ht
    obtain ⟨l, hl⟩ := hint t ht
    simp only at hti
    rw [hl] at hti
    have : ((2 * l : ℤ) : ℝ) = ((2 * i + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_inj.1 this
    omega
  rw [hjk, ← hk, Circle.exp_two_pi, ← Circle.exp_zero] at hj
  simp only [hG] at hj
  rw [if_pos pi_pos.le, if_neg (by linarith [pi_pos]), cos_zero, h1] at hj
  field_simp at hj
  nlinarith [pi_pos]

/-- Where the cosine vanishes the sine is `±1`. -/
theorem abs_sin_eq_one_of_cos_eq_zero {x : ℝ} (h : cos x = 0) : |sin x| = 1 := by
  have := sin_sq_add_cos_sq x
  rw [h] at this
  have h2 : sin x ^ 2 = 1 := by simpa using this
  exact (sq_eq_one_iff.1 h2).elim (fun h => by simp [h]) fun h => by simp [h]

/-- A ramp from `0` at `-1/8` to `1` at `1/8`. -/
def ramp (x : ℝ) : ℝ :=
  min 1 (max 0 (4 * x + 1 / 2))

theorem continuous_ramp : Continuous ramp :=
  continuous_const.min (continuous_const.max (by fun_prop))

theorem exp_ramp_of_le {x : ℝ} (h : 1 / 8 ≤ |x|) : Circle.exp (2 * π * ramp x) = 1 := by
  rcases le_abs.1 h with h | h
  · rw [ramp, min_eq_left (le_max_of_le_right (by linarith)), mul_one, Circle.exp_two_pi]
  · rw [ramp, max_eq_left (by linarith), min_eq_right zero_le_one, mul_zero, Circle.exp_zero]

/-- Once round as `v` crosses zero in the window `0 < c`, on the side `0 < σ`; constant
elsewhere. -/
def windowMap {X : Type*} (c v σ : X → ℝ) (x : X) : Circle :=
  if 0 < c x ∧ 0 < σ x then Circle.exp (2 * π * ramp (v x)) else 1

theorem continuous_windowMap {X : Type*} [TopologicalSpace X] {c v σ : X → ℝ} (hc : Continuous c)
    (hv : Continuous v) (hσ : Continuous σ) (hside : ∀ x, 0 < c x → σ x ≠ 0)
    (hend : ∀ x, c x = 0 → 1 / 4 ≤ |v x|) : Continuous (windowMap c v σ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases lt_trichotomy (c x) 0 with h | h | h
  · refine continuousAt_const.congr (f := fun _ => (1 : Circle)) ?_
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with y hy
    rw [windowMap, if_neg fun hh => hy.not_gt hh.1]
  · refine continuousAt_const.congr (f := fun _ => (1 : Circle)) ?_
    filter_upwards [continuousAt_const.eventually_lt hv.continuousAt.abs
      (show 1 / 8 < |v x| by linarith [hend x h])] with y hy
    rw [windowMap, exp_ramp_of_le hy.le, ite_self]
  · rcases lt_or_gt_of_ne (hside x h) with hs | hs
    · refine continuousAt_const.congr (f := fun _ => (1 : Circle)) ?_
      filter_upwards [hσ.continuousAt.eventually_lt continuousAt_const hs] with y hy
      rw [windowMap, if_neg fun hh => hy.not_gt hh.2]
    · refine (Circle.exp.continuous.continuousAt.comp
        (f := fun y => 2 * π * ramp (v y))
        ((continuous_ramp.comp hv).const_mul (2 * π) |>.continuousAt)).congr ?_
      filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h,
        continuousAt_const.eventually_lt hσ.continuousAt hs] with y hy hy'
      rw [windowMap, if_pos ⟨hy, hy'⟩]
      rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
  (hg : IsSaddleProfile (Sweep.profile ε))

include hε hε' in
/-- A periodic function of the coordinates of the pants is continuous on the middle level. -/
theorem continuous_onPants_level {X : Type*} [TopologicalSpace X] {f : ℝ × ℂ → X} (d : X)
    (hf : ∀ φ (k : ℤ) z, f (φ + k * (2 * π), z) = f (φ, z))
    (hc : ∀ φ z, z ∈ domain → ContinuousAt f (φ, z)) :
    Continuous fun x : ↥(B.height ε ⁻¹' {midValue}) => B.onPants f (fun _ => d) x := by
  refine continuous_iff_continuousAt.2 fun ⟨x, hx⟩ => ?_
  obtain ⟨ψ, s, hp, rfl⟩ := B.exists_middlePoint_of_mem_level hε hε' hx
  exact ContinuousAt.comp (g := B.onPants f fun _ => d) (f := Subtype.val)
    (B.continuousAt_onPants (φ := 2 * π * ψ) hf (inPants_of_mem_surface hε hε' hp)
      (hc _ _ (inPants_of_mem_surface hε hε' hp))) continuous_subtype_val.continuousAt

theorem onPants_middlePoint {X : Type*} {f : ℝ × ℂ → X} {g : M → X}
    (hf : ∀ φ (k : ℤ) z, f (φ + k * (2 * π), z) = f (φ, z)) (ψ : ℝ) {s : ℂ} (hd : InPants s) :
    B.onPants f g (B.middlePoint ψ s) = f (2 * π * ψ, Sweep.saddlePoint s) :=
  B.onPants_pants hf _ hd

/-- The height of a circle of a disc in an interval. -/
def discSide (w : ℝ → ℝ) (m : ℝ) (u : Circle) : ℝ × ℝ :=
  (m + (u : ℂ).re / 4, Real.sign (u : ℂ).im * w (m + (u : ℂ).re / 4))

theorem discSide_spec {w : ℝ → ℝ} (hw : Continuous w) {m : ℝ} (hl : w (m - 1 / 4) = 0)
    (hr : w (m + 1 / 4) = 0) (hnn : ∀ x, 0 ≤ w x) :
    Continuous (discSide w m) ∧ ∀ u : Circle, (discSide w m u).1 ∈ Icc (m - 1 / 4) (m + 1 / 4) ∧
      |(discSide w m u).2| = w (discSide w m u).1 := by
  have hends : ∀ u : Circle, (u : ℂ).im = 0 → w (m + (u : ℂ).re / 4) = 0 := fun u h => by
    have := Circle.normSq_coe u
    rw [Complex.normSq_apply, h, mul_zero, add_zero, mul_self_eq_one_iff] at this
    rcases this with h' | h' <;> rw [h']
    · convert hr using 2
    · convert hl using 2; ring
  refine ⟨Continuous.prodMk (by fun_prop) (continuous_iff_continuousAt.2 fun u =>
    continuousAt_sign_mul (hw.comp (by fun_prop)).continuousAt (by fun_prop) (hends u)),
    fun u => ⟨?_, ?_⟩⟩
  · have := abs_le.1 ((Complex.abs_re_le_norm (u : ℂ)).trans (Circle.norm_coe u).le)
    constructor <;> simp only [discSide] <;> linarith [this.1, this.2]
  · rcases eq_or_ne (u : ℂ).im 0 with h | h
    · simp [discSide, hends u h, h]
    · rcases Real.sign_apply_eq_of_ne_zero _ h with hs | hs <;>
        simp [discSide, hs, abs_of_nonneg (hnn _)]

/-- The trigonometric functions along the fibre intervals of the two discs. -/
theorem sin_window (x : ℝ) : -sin (2 * π * (1 / 2 + x / 4)) = sin (π * x / 2) ∧
    -cos (2 * π * (1 / 2 + x / 4)) = cos (π * x / 2) ∧
    sin (2 * π * (0 + x / 4)) = sin (π * x / 2) ∧ cos (2 * π * (0 + x / 4)) = cos (π * x / 2) := by
  rw [show 2 * π * (1 / 2 + x / 4) = π * x / 2 + π by ring,
    show 2 * π * (0 + x / 4) = π * x / 2 by ring, sin_add_pi, cos_add_pi, neg_neg, neg_neg]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The window along a circle of a disc. -/
theorem not_nullhomotopic_of_window {g : C(Circle, Circle)}
    (hg : ∀ u : Circle, g u = if 0 < cos (π * (u : ℂ).re / 2) ∧ 0 < (u : ℂ).im then
      Circle.exp (2 * π * ramp (sin (π * (u : ℂ).re / 2))) else 1) : ¬g.Nullhomotopic := by
  refine not_nullhomotopic_of_upper (F := fun x => ramp (sin (π * x / 2)))
    (continuous_ramp.comp (by fun_prop)) ?_ ?_ (fun u hu => ?_) fun u hu => ?_
  · rw [show π * -1 / 2 = -(π / 2) by ring, sin_neg, sin_pi_div_two]
    norm_num [ramp]
  · rw [show π * 1 / 2 = π / 2 by ring, sin_pi_div_two]
    norm_num [ramp]
  · rw [hg]
    split_ifs with h
    · rfl
    · have hre := abs_le.1 ((Complex.abs_re_le_norm (u : ℂ)).trans (Circle.norm_coe u).le)
      have h0 : 0 ≤ cos (π * (u : ℂ).re / 2) :=
        cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
      have habs : |sin (π * (u : ℂ).re / 2)| = 1 := by
        rcases not_and_or.1 h with hc | hi
        · exact abs_sin_eq_one_of_cos_eq_zero (le_antisymm (not_lt.1 hc) h0)
        · have hsq := Circle.normSq_coe u
          rw [Complex.normSq_apply, le_antisymm (not_lt.1 hi) hu, mul_zero, add_zero,
            mul_self_eq_one_iff] at hsq
          rcases hsq with hh | hh <;> rw [hh]
          · simp
          · rw [show π * -1 / 2 = -(π / 2) by ring, sin_neg]
            simp
      exact (exp_ramp_of_le (by rw [habs]; norm_num)).symm
  · rw [hg, if_neg fun h => h.2.not_gt hu]

variable [T2Space M]

include hε hε' in
/-- **The bottom disc is essential.** -/
theorem isEssentialDiscRel_bottomDisc :
    IsEssentialDiscRel (B.height ε ⁻¹' {midValue}) (B.bottomDisc hg) := by
  set L := B.height ε ⁻¹' {midValue}
  refine ⟨B.isProperDiscRel_bottomDisc hε hε' hg, fun ⟨γ, hγ, hrange, hnull⟩ => ?_⟩
  have hend : ∀ ψ : ℝ, cos (2 * π * ψ) = 0 → bottomWidth hg ψ = 0 := fun ψ h => by
    rw [bottomWidth,
      le_antisymm ((radius_zero_sign hg ψ).2.1 h.le) ((radius_zero_sign hg ψ).1 h.ge),
      exp_zero, sub_self, sqrt_zero]
  obtain ⟨hc, hp⟩ := discSide_spec (continuous_bottomWidth hg) (m := 1 / 2)
    (hend _ (by rw [show 2 * π * ((1 : ℝ) / 2 - 1 / 4) = π / 2 by ring, cos_pi_div_two]))
    (hend _ (by rw [show 2 * π * ((1 : ℝ) / 2 + 1 / 4) = π / 2 + π by ring, cos_add_pi,
      cos_pi_div_two, neg_zero]))
    fun x => sqrt_nonneg _
  have hlt : ∀ u, |(discSide (bottomWidth hg) (1 / 2) u).2| < 1 := fun u =>
    (hp u).2.trans_lt (bottomWidth_lt_one hg _)
  set pt : Circle → M := fun u => B.middlePoint (discSide (bottomWidth hg) (1 / 2) u).1
    ((discSide (bottomWidth hg) (1 / 2) u).2 : ℂ)
  have hmem : ∀ u, pt u ∈ L := fun u => by
    obtain ⟨hA, hB⟩ := B.height_bottom_iff hε hε' hg
      (ψ := (discSide (bottomWidth hg) (1 / 2) u).1) (hlt u)
    have hsq : 1 - (discSide (bottomWidth hg) (1 / 2) u).2 ^ 2 =
        exp (hg.radius (Circle.exp (2 * π * (discSide (bottomWidth hg) (1 / 2) u).1)) 0) := by
      rw [← sq_abs, (hp u).2, bottomWidth, sq_sqrt, sub_sub_cancel]
      rw [sub_nonneg, exp_le_one_iff]
      exact (radius_zero_sign hg _).2.1 (cos_nonpos_of_mem (hp u).1)
    exact le_antisymm (hA.2 hsq.ge) (hB.2 hsq.le)
  let c : C(Circle, L) := ⟨fun u => ⟨pt u, hmem u⟩,
    ((B.continuousOn_middlePoint Complex.continuous_ofReal fun q hq =>
      inPants_real hq).comp_continuous hc hlt).subtype_mk _⟩
  have hcγ : ∀ u, c u ∈ range γ := fun u => by
    rw [hrange]
    exact ⟨_, ⟨(hp u).1, (hp u).2.le⟩, rfl⟩
  let k : C(Circle, Circle) := ⟨fun u => hγ.toHomeomorph.symm ⟨c u, hcγ u⟩,
    hγ.toHomeomorph.symm.continuous.comp (c.continuous.subtype_mk _)⟩
  have hk : γ.comp k = c := ContinuousMap.ext fun u =>
    congrArg Subtype.val (hγ.toHomeomorph.apply_symm_apply ⟨c u, hcγ u⟩)
  -- the window
  let cL : L → ℝ := fun x => B.onPants (fun p => -cos p.1) (fun _ => 0) x
  let vL : L → ℝ := fun x => B.onPants (fun p => -sin p.1) (fun _ => 0) x
  let σL : L → ℝ := fun x => B.onPants (fun p => p.2.re - 3 / 8) (fun _ => 0) x
  have hper1 : ∀ φ (j : ℤ) (_ : ℂ), -cos (φ + j * (2 * π)) = -cos φ := fun φ j _ => by
    rw [cos_add_int_mul_two_pi]
  have hper2 : ∀ φ (j : ℤ) (_ : ℂ), -sin (φ + j * (2 * π)) = -sin φ := fun φ j _ => by
    rw [sin_add_int_mul_two_pi]
  have hW : Continuous (windowMap cL vL σL) := by
    refine continuous_windowMap
      (B.continuous_onPants_level hε hε' (f := fun p => -cos p.1) 0 hper1 fun _ _ _ => by fun_prop)
      (B.continuous_onPants_level hε hε' (f := fun p => -sin p.1) 0 hper2 fun _ _ _ => by fun_prop)
      (B.continuous_onPants_level hε hε' (f := fun p => p.2.re - 3 / 8) 0 (fun _ _ _ => rfl)
        fun _ _ _ => by fun_prop) ?_ ?_ <;> rintro ⟨x, hx⟩ h <;>
      obtain ⟨ψ, s, hs, rfl⟩ := B.exists_middlePoint_of_mem_level hε hε' hx <;>
      have hd := inPants_of_mem_surface hε hε' hs
    · intro h0
      simp only [cL, σL, B.onPants_middlePoint (f := fun p => -cos p.1) hper1 ψ hd,
        B.onPants_middlePoint (f := fun p => p.2.re - 3 / 8) (fun _ _ _ => rfl) ψ hd,
        saddlePoint_re] at h h0
      obtain ⟨y, rfl⟩ : ∃ y : ℝ, (y : ℂ) * Complex.I = s :=
        ⟨s.im, Complex.ext (by simp; linarith) (by simp)⟩
      obtain ⟨-, hB⟩ := B.height_top_iff hε hε' hg (ψ := ψ) hd
      have hle := hB.1 hx.ge
      have := exp_lt_one_iff.2 ((radius_zero_sign hg ψ).2.2.2 (by linarith))
      nlinarith
    · simp only [cL, vL, B.onPants_middlePoint (f := fun p => -cos p.1) hper1 ψ hd,
        B.onPants_middlePoint (f := fun p => -sin p.1) hper2 ψ hd, neg_eq_zero] at h ⊢
      rw [abs_neg, abs_sin_eq_one_of_cos_eq_zero h]
      norm_num
  refine not_nullhomotopic_of_window (g := (ContinuousMap.mk _ hW).comp c) (fun u => ?_)
    (hk ▸ (hnull.comp_left k).comp_right _)
  have hd := inPants_real (hlt u)
  obtain ⟨hs, hcos, -⟩ := sin_window (u : ℂ).re
  show windowMap cL vL σL (c u) = _
  simp only [windowMap, cL, vL, σL, c, ContinuousMap.coe_mk, pt,
    B.onPants_middlePoint (f := fun p => -cos p.1) hper1 _ hd,
    B.onPants_middlePoint (f := fun p => -sin p.1) hper2 _ hd,
    B.onPants_middlePoint (f := fun p => p.2.re - 3 / 8) (fun _ _ _ => rfl) _ hd,
    saddlePoint_re, Complex.ofReal_re]
  rw [show (discSide (bottomWidth hg) (1 / 2) u).1 = 1 / 2 + (u : ℂ).re / 4 from rfl, hs, hcos]
  refine if_congr (and_congr_right fun hpos => ?_) rfl rfl
  have hw : 0 < bottomWidth hg (1 / 2 + (u : ℂ).re / 4) := by
    rw [bottomWidth, sqrt_pos, sub_pos, exp_lt_one_iff]
    exact (radius_zero_sign hg _).2.2.2 (by linarith)
  have hval : (discSide (bottomWidth hg) (1 / 2) u).2 =
      Real.sign (u : ℂ).im * bottomWidth hg (1 / 2 + (u : ℂ).re / 4) := rfl
  rw [hval]
  rcases lt_trichotomy (u : ℂ).im 0 with h | h | h <;>
    simp [Real.sign_of_neg, Real.sign_of_pos, h, not_lt.2 h.le] <;> nlinarith

include hε hε' in
/-- **The top disc is essential.** -/
theorem isEssentialDiscRel_topDisc :
    IsEssentialDiscRel (B.height ε ⁻¹' {midValue}) (B.topDisc hg) := by
  set L := B.height ε ⁻¹' {midValue}
  refine ⟨B.isProperDiscRel_topDisc hε hε' hg, fun ⟨γ, hγ, hrange, hnull⟩ => ?_⟩
  have hend : ∀ ψ : ℝ, cos (2 * π * ψ) = 0 → topWidth hg ψ = 0 := fun ψ h => by
    rw [topWidth, le_antisymm ((radius_zero_sign hg ψ).2.1 h.le) ((radius_zero_sign hg ψ).1 h.ge),
      exp_zero, sub_self, sqrt_zero]
  obtain ⟨hc, hp⟩ := discSide_spec (continuous_topWidth hg) (m := 0)
    (hend _ (by rw [show 2 * π * ((0 : ℝ) - 1 / 4) = -(π / 2) by ring, cos_neg, cos_pi_div_two]))
    (hend _ (by rw [show 2 * π * ((0 : ℝ) + 1 / 4) = π / 2 by ring, cos_pi_div_two]))
    fun x => sqrt_nonneg _
  set d := discSide (topWidth hg) 0
  have hd : ∀ u, InPants (((d u).2 : ℂ) * Complex.I) := fun u =>
    inPants_of_le_topWidth hε hε' hg (hp u).2.le
  set pt : Circle → M := fun u => B.middlePoint (d u).1 (((d u).2 : ℂ) * Complex.I)
  have hmem : ∀ u, pt u ∈ L := fun u => by
    obtain ⟨hA, hB⟩ := B.height_top_iff hε hε' hg (ψ := (d u).1) (hd u)
    have hsq : 1 + (d u).2 ^ 2 = exp (hg.radius (Circle.exp (2 * π * (d u).1)) 0) := by
      rw [← sq_abs, (hp u).2, topWidth, sq_sqrt, add_sub_cancel]
      rw [sub_nonneg, one_le_exp_iff]
      exact (radius_zero_sign hg _).1 (cos_nonneg_of_mem (hp u).1)
    exact le_antisymm (hA.2 hsq.ge) (hB.2 hsq.le)
  let c : C(Circle, L) := ⟨fun u => ⟨pt u, hmem u⟩,
    ((B.continuousOn_middlePoint (σ := fun a : ℝ => (a : ℂ) * Complex.I) (by fun_prop)
      fun q hq => inPants_of_le_topWidth hε hε' hg hq).comp_continuous hc
        fun u => (hp u).2.le).subtype_mk _⟩
  have hcγ : ∀ u, c u ∈ range γ := fun u => by
    rw [hrange]
    exact ⟨_, ⟨(hp u).1, (hp u).2.le⟩, rfl⟩
  let k : C(Circle, Circle) := ⟨fun u => hγ.toHomeomorph.symm ⟨c u, hcγ u⟩,
    hγ.toHomeomorph.symm.continuous.comp (c.continuous.subtype_mk _)⟩
  have hk : γ.comp k = c := ContinuousMap.ext fun u =>
    congrArg Subtype.val (hγ.toHomeomorph.apply_symm_apply ⟨c u, hcγ u⟩)
  obtain ⟨y, ⟨H⟩⟩ : c.Nullhomotopic := hk ▸ hnull.comp_left k
  set K : C(unitInterval × Circle, L) := H.symm.toContinuousMap
  -- the double cover
  let Z : L → ℂ := fun x => B.onPants (fun p => p.2) (fun _ => 0) x
  have hZc : Continuous Z :=
    B.continuous_onPants_level hε hε' (f := fun p => p.2) 0 (fun _ _ _ => rfl)
      fun _ _ _ => by fun_prop
  let V : L → ℂ := fun x => Z x * (Sweep.hole - Z x)
  have hV : ∀ x, V x ≠ 0 := fun ⟨x, hx⟩ => by
    obtain ⟨ψ, s, hs, rfl⟩ := B.exists_middlePoint_of_mem_level hε hε' hx
    have hd := inPants_of_mem_surface hε hε' hs
    simp only [V, Z, B.onPants_middlePoint (f := fun p => p.2) (fun _ _ _ => rfl) ψ hd,
      saddlePoint_mul]
    exact mul_ne_zero (by norm_num) (one_sub_sq_ne_zero hd)
  have hΘ : Continuous fun x => Circle.exp (Complex.arg (V x)) :=
    continuous_iff_continuousAt.2 fun x => (continuousAt_exp_arg (hV x)).comp
      (f := V) (hZc.mul (continuous_const.sub hZc)).continuousAt
  set Θ : C(unitInterval × Circle, Circle) := (ContinuousMap.mk _ hΘ).comp K
  have h0 : ∀ u, Θ (0, u) = Circle.exp (Complex.arg (V y)) := fun u => by
    simp only [Θ, ContinuousMap.comp_apply, ContinuousMap.coe_mk, K]
    rw [show H.symm.toContinuousMap (0, u) = y from H.symm.apply_zero u]
  set θ := Circle.isCoveringMap_exp.liftHomotopy Θ (ContinuousMap.const Circle _) h0
  have hθ : ∀ q, Circle.exp (θ q) = Circle.exp (Complex.arg (V (K q))) := fun q =>
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts Θ _ h0) q
  set w : unitInterval × Circle → ℂ := fun q => (Circle.exp (θ q / 2) : ℂ)
  -- the window upstairs
  let cW : unitInterval × Circle → ℝ := fun q => B.onPants (fun p => cos p.1) (fun _ => 0) (K q)
  let vW : unitInterval × Circle → ℝ := fun q => B.onPants (fun p => sin p.1) (fun _ => 0) (K q)
  let σW : unitInterval × Circle → ℝ := fun q =>
    ((Z (K q) - Sweep.saddle) * (starRingEnd ℂ) (w q)).im
  have hper1 : ∀ φ (j : ℤ) (_ : ℂ), cos (φ + j * (2 * π)) = cos φ := fun φ j _ =>
    cos_add_int_mul_two_pi φ j
  have hper2 : ∀ φ (j : ℤ) (_ : ℂ), sin (φ + j * (2 * π)) = sin φ := fun φ j _ =>
    sin_add_int_mul_two_pi φ j
  have hW : Continuous (windowMap cW vW σW) := by
    refine continuous_windowMap
      ((B.continuous_onPants_level hε hε' (f := fun p => cos p.1) 0 hper1
        fun _ _ _ => by fun_prop).comp K.continuous)
      ((B.continuous_onPants_level hε hε' (f := fun p => sin p.1) 0 hper2
        fun _ _ _ => by fun_prop).comp K.continuous)
      (Complex.continuous_im.comp (((hZc.comp K.continuous).sub continuous_const).mul
        (Complex.continuous_conj.comp ((continuous_subtype_val.comp
          (Circle.exp.continuous.comp (θ.continuous.div_const 2))))))) ?_ ?_ <;>
      intro q h <;>
      obtain ⟨ψ, s, hs, hKq⟩ := B.exists_middlePoint_of_mem_level hε hε' (K q).2 <;>
      have hd := inPants_of_mem_surface hε hε' hs
    · intro h0
      simp only [cW, σW, Z, ← hKq,
        B.onPants_middlePoint (f := fun p => cos p.1) hper1 ψ hd,
        B.onPants_middlePoint (f := fun p => p.2) (fun _ _ _ => rfl) ψ hd] at h h0
      have hθq := hθ q
      simp only [V, Z, ← hKq, B.onPants_middlePoint (f := fun p => p.2) (fun _ _ _ => rfl) ψ hd,
        saddlePoint_mul] at hθq
      set v : ℂ := 1 - s ^ 2 with hv
      have hne : v ≠ 0 := one_sub_sq_ne_zero hd
      have hn := norm_pos_iff.2 hne
      have hw2 : w q * w q = v / ‖v‖ := by
        simp only [w, ← Circle.coe_mul, ← Circle.exp_add, add_halves]
        rw [hθq, coe_exp_arg (mul_ne_zero (by norm_num) hne), norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num)]
        push_cast
        field_simp
      have hw1 : (starRingEnd ℂ) (w q) * w q = 1 := by
        rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
      set t : ℝ := (s * (starRingEnd ℂ) (w q)).re with ht
      have hst : s = t * w q := by
        have hreal : s * (starRingEnd ℂ) (w q) = t := Complex.ext rfl (by
          simp only [Complex.ofReal_im]
          simp only [Sweep.saddlePoint, add_sub_cancel_left, mul_assoc,
            Complex.im_ofReal_mul] at h0
          linarith)
        rw [← hreal, mul_assoc, hw1, mul_one]
      have hs2 : s ^ 2 = (t ^ 2 : ℝ) * (v / ‖v‖) := by
        rw [hst, mul_pow, ← hw2]; push_cast; ring
      have hkey : v * ((1 + t ^ 2 / ‖v‖ : ℝ) : ℂ) = 1 := by
        have : v + s ^ 2 = 1 := by rw [hv]; ring
        rw [hs2] at this
        push_cast at this ⊢
        linear_combination this
      have hvn := congrArg norm hkey
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_one, mul_add,
        mul_one, mul_div_cancel₀ _ hn.ne'] at hvn
      have hsurf : ‖v‖ = exp (Sweep.profile ε (s ^ 2) * (Circle.exp (2 * π * ψ) : ℂ).re) := hs
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hsurf
      have h1 : 1 ≤ ‖v‖ := hsurf ▸ one_le_exp (mul_nonneg (hg.nonneg _) h.le)
      have ht0 : t = 0 := by nlinarith
      have hs0 : s = 0 := by rw [hst, ht0, Complex.ofReal_zero, zero_mul]
      rw [hv, hs0] at hsurf
      norm_num at hsurf
      linarith [one_lt_exp_iff.2 (mul_pos hg.pos h)]
    · simp only [cW, vW, ← hKq, B.onPants_middlePoint (f := fun p => cos p.1) hper1 ψ hd,
        B.onPants_middlePoint (f := fun p => sin p.1) hper2 ψ hd] at h ⊢
      rw [abs_sin_eq_one_of_cos_eq_zero h]
      norm_num
  set G : C(unitInterval × Circle, Circle) := ⟨_, hW⟩
  set j₁ : C(Circle, unitInterval × Circle) :=
    (ContinuousMap.const Circle 1).prodMk (ContinuousMap.id Circle)
  have hG : (G.comp j₁).Nullhomotopic := by
    have hK0 : ∀ u, (K (0, u)) = y := fun u => H.symm.apply_zero u
    have hθ0 : ∀ u, θ (0, u) = Complex.arg (V y) := fun u =>
      Circle.isCoveringMap_exp.liftHomotopy_zero Θ _ h0 u
    refine ⟨G (0, 1), ⟨?_⟩⟩
    exact ContinuousMap.Homotopy.symm
      { toContinuousMap := G
        map_zero_left := fun u => by
          show windowMap cW vW σW (0, u) = windowMap cW vW σW (0, 1)
          simp only [windowMap, cW, vW, σW, w, hK0, hθ0]
        map_one_left := fun u => rfl }
  -- the lift on the circle of the disc is constant
  have hK1 : ∀ u, K (1, u) = c u := fun u => H.symm.apply_one u
  have hθ1 : ∀ u, ∃ n : ℤ, θ (1, u) = n * (2 * π) := fun u => by
    have he := hθ (1, u)
    simp only [hK1, V, Z, c, ContinuousMap.coe_mk, pt,
      B.onPants_middlePoint (f := fun p => p.2) (fun _ _ _ => rfl) _ (hd u), saddlePoint_mul,
      one_sub_sq_imag] at he
    rw [← Complex.ofReal_mul, Complex.arg_ofReal_of_nonneg (by positivity), Circle.exp_zero,
      Circle.exp_eq_one] at he
    exact he
  obtain ⟨σ, hσ, hw⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ u, w (1, u) = σ := by
    obtain ⟨n, hn⟩ := hθ1 1
    have hall : ∀ u, θ (1, u) = n * (2 * π) := fun u => by
      obtain ⟨m, hm⟩ := hθ1 u
      have hdisc : (range fun u : Circle => θ (1, u) / (2 * π)) ⊆ range ((↑) : ℤ → ℝ) := by
        rintro _ ⟨v, rfl⟩
        obtain ⟨l, hl⟩ := hθ1 v
        exact ⟨l, by simp only; rw [hl]; field_simp⟩
      have hθc : Continuous fun u : Circle => θ (1, u) / (2 * π) :=
        (θ.continuous.comp (continuous_const.prodMk continuous_id)).div_const _
      have : θ (1, u) / (2 * π) = θ (1, 1) / (2 * π) := (countable_range _).isTotallyDisconnected
        _ hdisc (isPreconnected_range hθc) ⟨u, rfl⟩ ⟨1, rfl⟩
      rw [hm, hn] at this
      field_simp at this
      rw [hm, this]
    refine ⟨(-1) ^ n, ?_, fun u => ?_⟩
    · rcases Int.even_or_odd n with h | h <;> simp [h.neg_one_zpow]
    · simp only [w, hall, show (n : ℝ) * (2 * π) / 2 = n * π by ring, Circle.coe_exp]
      push_cast
      rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  set e : C(Circle, Circle) :=
    if σ = 1 then ContinuousMap.id Circle else ⟨fun u => u⁻¹, continuous_inv⟩ with he
  refine not_nullhomotopic_of_window (g := (G.comp j₁).comp e) (fun u => ?_) (hG.comp_left e)
  have heu : ((e u : Circle) : ℂ).re = (u : ℂ).re ∧ ((e u : Circle) : ℂ).im = σ * (u : ℂ).im := by
    rcases hσ with rfl | rfl
    · simp [he]
    · rw [he, if_neg (by norm_num)]
      simp only [ContinuousMap.coe_mk, Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im]
      exact ⟨trivial, by ring⟩
  obtain ⟨-, -, hs, hcos⟩ := sin_window (u : ℂ).re
  show windowMap cW vW σW (1, e u) = _
  simp only [windowMap, cW, vW, σW, Z, hK1, hw, c, ContinuousMap.coe_mk, pt,
    B.onPants_middlePoint (f := fun p => cos p.1) hper1 _ (hd (e u)),
    B.onPants_middlePoint (f := fun p => sin p.1) hper2 _ (hd (e u)),
    B.onPants_middlePoint (f := fun p => p.2) (fun _ _ _ => rfl) _ (hd (e u))]
  rw [show (d (e u)).1 = 0 + (u : ℂ).re / 4 by rw [← heu.1]; rfl, hs, hcos]
  refine if_congr (and_congr_right fun hpos => ?_) rfl rfl
  have hw0 : 0 < topWidth hg (0 + (u : ℂ).re / 4) := by
    rw [topWidth, sqrt_pos, sub_pos, one_lt_exp_iff]
    exact (radius_zero_sign hg _).2.2.1 (hcos ▸ hpos)
  have hval : (d (e u)).2 = Real.sign (σ * (u : ℂ).im) * topWidth hg (0 + (u : ℂ).re / 4) := by
    rw [← heu.1, ← heu.2]; rfl
  rw [hval]
  simp [Sweep.saddlePoint, Complex.mul_im]
  rw [zero_add] at hw0
  rcases hσ with rfl | rfl <;> rcases lt_trichotomy (u : ℂ).im 0 with h | h | h <;>
    simp [Real.sign_of_neg, Real.sign_of_pos, h, not_lt.2 h.le, hw0] <;> nlinarith

end Manifold3.SeifertBlocks
