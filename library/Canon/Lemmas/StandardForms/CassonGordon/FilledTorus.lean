/-
A solid torus whose hole is filled by the thickened disc across it.
-/
import Canon.Lemmas.Manifold3.LevelSurface
import Canon.Lemmas.Manifold3.WeakReducibilityModels
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Manifold3.Irreducible
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.PathConnected

/-!
# The filled torus

An example for the tests of compressions: a solid torus of space, the filled body less a filling
of its hole, whose radius is `t²` at height `t` for `1/2 ≤ |t|`, and an outer piece covering the
rest of space.  The horizontal disc across the hole compresses the outer piece; the compressed
piece on the side of the torus is the star-shaped filled body, a ball, whose boundary bounds no
ball in either of the two pieces before the compression.

* `StandardForms.CassonGordon.FilledTorus.filledEquation`: the equation of the filled body.
* `StandardForms.CassonGordon.FilledTorus.holeTube`: the tube about the disc across the hole.
* `StandardForms.CassonGordon.FilledTorus.holeProfile`: the half-thickness of the filling.
-/

namespace StandardForms.CassonGordon.FilledTorus

open Set Metric Topology Manifold3.WeakReducibilityTest
open scoped Manifold ContDiff

/-- The equation of the filled body: positive inside, negative outside. -/
noncomputable def filledEquation (q : E3) : ℝ :=
  q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 4 + expNegInvGlue (1 - q 2 ^ 2) -
    (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) ^ 3 * expNegInvGlue (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 - 9)

/-- The glue function is at most one. -/
theorem glue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  unfold expNegInvGlue
  split_ifs with h
  · exact zero_le_one
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))

/-- The filling is thick at the heights up to one half. -/
theorem sixteenth_lt_glue {x : ℝ} (hx : 3 / 4 ≤ x) : 1 / 16 < expNegInvGlue x := by
  refine lt_of_lt_of_le ?_ (expNegInvGlue.monotone hx)
  rw [expNegInvGlue, if_neg (by norm_num), Real.exp_neg, one_div,
    inv_lt_inv₀ (by norm_num) (Real.exp_pos _)]
  have h1 : Real.exp ((3 / 4 : ℝ))⁻¹ ≤ Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by norm_num)
  have h2 := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos 1]

/-- The equation is smooth. -/
theorem contDiff_filledEquation : ContDiff ℝ ∞ filledEquation := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hn := (((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)
  exact ((((hp 0).pow 2).add ((hp 1).pow 2)).sub ((hp 2).pow 4)).add
    (expNegInvGlue.contDiff.comp (contDiff_const.sub ((hp 2).pow 2))) |>.sub
    ((hn.pow 3).mul (expNegInvGlue.contDiff.comp (hn.sub contDiff_const)))

/-- The equation is continuous. -/
theorem continuous_filledEquation : Continuous filledEquation := contDiff_filledEquation.continuous

/-- The body contains the origin. -/
theorem filledEquation_zero_pos : 0 < filledEquation 0 := by
  simp [filledEquation, expNegInvGlue.pos_of_pos]

/-- **The body is star-shaped**: nearer to the origin on a ray the equation is positive. -/
theorem filledEquation_smul_pos {q : E3} (hq : 0 ≤ filledEquation q) {l : ℝ} (h0 : 0 ≤ l)
    (h1 : l < 1) : 0 < filledEquation (l • q) := by
  rcases h0.eq_or_lt with rfl | h0
  · simpa using filledEquation_zero_pos
  unfold filledEquation at hq ⊢
  simp only [PiLp.smul_apply, smul_eq_mul]
  set a := q 0 ^ 2 + q 1 ^ 2
  set s := q 2 ^ 2 with hs
  set n := a + s
  have hs0 : 0 ≤ s := sq_nonneg _
  have hn : 0 ≤ n := by positivity
  have e : (l * q 0) ^ 2 + (l * q 1) ^ 2 = l ^ 2 * a := by ring
  rw [e, show (l * q 2) ^ 4 = l ^ 4 * s ^ 2 by ring, show (l * q 2) ^ 2 = l ^ 2 * s by ring,
    show l ^ 2 * a + l ^ 2 * s = l ^ 2 * n by ring]
  rw [show q 2 ^ 4 = s ^ 2 by ring] at hq
  have hl : l ^ 2 < 1 := by nlinarith
  have hg : expNegInvGlue (1 - s) ≤ expNegInvGlue (1 - l ^ 2 * s) :=
    expNegInvGlue.monotone (by nlinarith)
  have hh : expNegInvGlue (l ^ 2 * n - 9) ≤ expNegInvGlue (n - 9) :=
    expNegInvGlue.monotone (by nlinarith)
  have hn3 : 0 ≤ n ^ 3 := pow_nonneg hn 3
  have hl2 : 0 < l ^ 2 := by positivity
  set B := expNegInvGlue (1 - s)
  set E := n ^ 3 * expNegInvGlue (n - 9)
  have hB : 0 ≤ B := expNegInvGlue.nonneg _
  have hE : 0 ≤ E := mul_nonneg hn3 (expNegInvGlue.nonneg _)
  have hE' : (l ^ 2 * n) ^ 3 * expNegInvGlue (l ^ 2 * n - 9) ≤ (l ^ 2) ^ 3 * E := by
    calc (l ^ 2 * n) ^ 3 * expNegInvGlue (l ^ 2 * n - 9)
        ≤ (l ^ 2 * n) ^ 3 * expNegInvGlue (n - 9) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (l ^ 2) ^ 3 * E := by ring
  have hsE : 0 < B ∨ 0 < s := by
    rcases hs0.eq_or_lt with h | h
    · exact Or.inl (expNegInvGlue.pos_of_pos (by linarith))
    · exact Or.inr h
  have hl' : (0 : ℝ) < 1 - l ^ 2 := by linarith
  have k1 := mul_nonneg hl2.le hq
  have k2 := mul_nonneg (mul_nonneg hl2.le hl'.le) (sq_nonneg s)
  have k3 := mul_nonneg hl'.le hB
  have k4 := mul_nonneg (mul_nonneg hl2.le hl'.le)
    (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + l ^ 2) hE)
  rcases hsE with h | h
  · nlinarith [mul_pos hl' h]
  · nlinarith [mul_pos (mul_pos hl2 hl') (pow_pos h 2)]

/-- The equation decreases strictly along the ray through a zero. -/
theorem fderiv_filledEquation_ne_zero (q : E3) (hq : filledEquation q = 0) :
    fderiv ℝ filledEquation q ≠ 0 := by
  intro h
  set a := q 0 ^ 2 + q 1 ^ 2
  set s := q 2 ^ 2 with hs
  set n := a + s
  have hl : HasDerivAt (fun l : ℝ => l • q) q 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const q
  have hF : HasFDerivAt filledEquation (0 : E3 →L[ℝ] ℝ) ((1 : ℝ) • q) := by
    rw [one_smul, ← h]
    exact ((contDiff_filledEquation.differentiable (by simp)) q).hasFDerivAt
  have h1 : HasDerivAt (fun l : ℝ => filledEquation (l • q)) 0 1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun l : ℝ => l • q) (1 : ℝ) hF hl
  have hd : ∀ x, HasDerivAt expNegInvGlue (deriv expNegInvGlue x) x := fun x =>
    ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt
  have hd0 : ∀ x, 0 ≤ deriv expNegInvGlue x := fun x => expNegInvGlue.monotone.deriv_nonneg
  have heq : (fun l : ℝ => filledEquation (l • q)) = fun l : ℝ => l ^ 2 * a - l ^ 4 * s ^ 2 +
      expNegInvGlue (1 - l ^ 2 * s) - l ^ 6 * n ^ 3 * expNegInvGlue (l ^ 2 * n - 9) := by
    funext l
    simp only [filledEquation, PiLp.smul_apply, smul_eq_mul, n, a, s]
    rw [show (l * q 0) ^ 2 + (l * q 1) ^ 2 + (l * q 2) ^ 2 =
      l ^ 2 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) by ring]
    ring_nf
  have hp : ∀ k : ℕ, HasDerivAt (fun l : ℝ => l ^ k) (k : ℝ) 1 := fun k => by
    simpa using hasDerivAt_pow k (1 : ℝ)
  have h2 := ((((hp 2).mul_const a).sub ((hp 4).mul_const (s ^ 2))).add
    ((hd (1 - 1 ^ 2 * s)).comp 1 (((hp 2).mul_const s).const_sub 1))).sub
    (((hp 6).mul_const (n ^ 3)).mul
      ((hd (1 ^ 2 * n - 9)).comp 1 (((hp 2).mul_const n).sub_const 9)))
  rw [heq] at h1
  have hz := h1.unique (by exact h2)
  have hq' : a - s ^ 2 + expNegInvGlue (1 - s) - n ^ 3 * expNegInvGlue (n - 9) = 0 := by
    rw [← hq]
    simp only [filledEquation, n, a, s]
    ring
  have hs0 : 0 ≤ s := sq_nonneg _
  have hn : 0 ≤ n := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hs0
  have hE : 0 ≤ n ^ 3 * expNegInvGlue (n - 9) :=
    mul_nonneg (pow_nonneg hn 3) (expNegInvGlue.nonneg _)
  simp only [one_pow, one_mul, Function.comp_def, Nat.cast_ofNat] at hz
  have hB := expNegInvGlue.nonneg (1 - s)
  have hpos : 0 < expNegInvGlue (1 - s) ∨ 0 < s ^ 2 := by
    rcases hs0.eq_or_lt with h | h
    · exact Or.inl (expNegInvGlue.pos_of_pos (by linarith))
    · exact Or.inr (pow_pos h 2)
  have hu := mul_nonneg (hd0 (1 - s)) hs0
  have hv := mul_nonneg (mul_nonneg (hd0 (n - 9)) hn) (pow_nonneg hn 3)
  rcases hpos with hpos | hpos <;> nlinarith [sq_nonneg s]

/-- Far from the origin the equation is negative. -/
theorem filledEquation_neg_of_le {q : E3} (hq : 4 ≤ ‖q‖) : filledEquation q < 0 := by
  have hn : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  unfold filledEquation
  set n := q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 with hn'
  have h16 : 16 ≤ n := by nlinarith
  have hg : 1 / 16 < expNegInvGlue (n - 9) := sixteenth_lt_glue (by linarith)
  have hle : q 0 ^ 2 + q 1 ^ 2 ≤ n := by nlinarith [sq_nonneg (q 2)]
  nlinarith [glue_le_one (1 - q 2 ^ 2), sq_nonneg (q 2 ^ 2), mul_le_mul_of_nonneg_left hg.le
    (pow_nonneg (by linarith : 0 ≤ n) 3), mul_le_mul h16 h16 (by norm_num) (by linarith)]

/-- The boundary of the filled body. -/
def boundarySphere : Set E3 := {q | filledEquation q = 0}

/-- The boundary is compact. -/
theorem isCompact_boundarySphere : IsCompact boundarySphere :=
  (isCompact_closedBall (0 : E3) 4).of_isClosed_subset
    (isClosed_eq continuous_filledEquation continuous_const) fun q hq => by
      rw [mem_closedBall_zero_iff]
      exact le_of_not_gt fun h => (filledEquation_neg_of_le h.le).ne hq

/-- The origin is not on the boundary. -/
theorem ne_zero_of_mem_boundarySphere {q : E3} (hq : q ∈ boundarySphere) : q ≠ 0 := by
  rintro rfl
  exact filledEquation_zero_pos.ne' hq

/-- The boundary is homeomorphic to the sphere by the radial projection. -/
theorem exists_radial_homeomorph :
    ∃ e : boundarySphere ≃ₜ sphere (0 : E3) 1, ∀ z, (e z : E3) = ‖(z : E3)‖⁻¹ • (z : E3) := by
  have hne : ∀ z : boundarySphere, ‖(z : E3)‖ ≠ 0 := fun z =>
    norm_ne_zero_iff.2 (ne_zero_of_mem_boundarySphere z.2)
  let f : boundarySphere → sphere (0 : E3) 1 := fun z => ⟨‖(z : E3)‖⁻¹ • (z : E3), by
    simp [norm_smul, hne z]⟩
  have hf : Continuous f :=
    ((continuous_subtype_val.norm.inv₀ hne).smul continuous_subtype_val).subtype_mk _
  have hlt : ∀ z w : boundarySphere, f z = f w → ¬ ‖(z : E3)‖ < ‖(w : E3)‖ := by
    intro z w h hlt
    have hw : 0 < ‖(w : E3)‖ := (norm_nonneg _).trans_lt hlt
    have he : (z : E3) = (‖(z : E3)‖ / ‖(w : E3)‖) • (w : E3) := by
      rw [div_eq_mul_inv, mul_smul, ← show ‖(z : E3)‖⁻¹ • (z : E3) = ‖(w : E3)‖⁻¹ • (w : E3) from
        congrArg Subtype.val h, smul_inv_smul₀ (hne z)]
    refine (filledEquation_smul_pos (q := (w : E3)) w.2.ge (by positivity)
      ((div_lt_one hw).2 hlt)).ne' ?_
    rw [← he]
    exact z.2
  have hinj : Function.Injective f := by
    intro z w h
    have hn : ‖(z : E3)‖ = ‖(w : E3)‖ :=
      le_antisymm (not_lt.1 (hlt w z h.symm)) (not_lt.1 (hlt z w h))
    have := congrArg Subtype.val h
    simp only [f, hn] at this
    exact Subtype.ext (smul_right_injective E3 (inv_ne_zero (hne w)) this)
  have hsurj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
    obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 4 by norm_num)
      (f := fun c : ℝ => filledEquation (c • v))
      (continuous_filledEquation.comp (continuous_id.smul continuous_const)).continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from
        ⟨(filledEquation_neg_of_le (by rw [norm_smul, hv1]; norm_num)).le,
          by simpa using filledEquation_zero_pos.le⟩)
    have hc0 : 0 < c := hc.1.lt_of_ne fun h => by
      simp [← h] at hcv
      exact filledEquation_zero_pos.ne' hcv
    refine ⟨⟨c • v, hcv⟩, Subtype.ext ?_⟩
    show ‖c • v‖⁻¹ • c • v = v
    rw [norm_smul, hv1, mul_one, Real.norm_of_nonneg hc0.le, inv_smul_smul₀ hc0.ne']
  have : CompactSpace boundarySphere := isCompact_iff_compactSpace.1 isCompact_boundarySphere
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩), fun z => rfl⟩

/-- The boundary is connected. -/
theorem isConnected_boundarySphere : IsConnected boundarySphere := by
  obtain ⟨e, -⟩ := exists_radial_homeomorph
  have : ConnectedSpace (sphere (0 : E3) 1) := isConnected_iff_connectedSpace.1
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  exact isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)

/-- The filled body: the compressed piece on the side of the torus. -/
def filledBody : Set E3 := {q | 0 ≤ filledEquation q}

/-- The outside of the filled body: the other compressed piece. -/
def filledOutside : Set E3 := {q | filledEquation q ≤ 0}

/-- **The boundary bounds a ball in the filled body.** -/
theorem boundsBall_filledBody :
    Manifold3.BoundsBall (M := ↥filledBody) (Subtype.val ⁻¹' boundarySphere) := by
  classical
  obtain ⟨e, he⟩ := exists_radial_homeomorph
  set R : E3 → ℝ := fun x => if h : x = 0 then 1 else
    ‖(e.symm ⟨‖x‖⁻¹ • x, by simp [norm_smul, norm_ne_zero_iff.2 h]⟩ : E3)‖
  set F : E3 → E3 := fun x => R x • x
  have hR : ∀ x, ∀ h : x ≠ 0, ∃ z ∈ boundarySphere, R x = ‖z‖ ∧ z = R x • (‖x‖⁻¹ • x) := by
    intro x hx
    set u : sphere (0 : E3) 1 := ⟨‖x‖⁻¹ • x, by simp [norm_smul, norm_ne_zero_iff.2 hx]⟩
    have h1 := he (e.symm u)
    rw [e.apply_symm_apply] at h1
    have h2 : R x = ‖(e.symm u : E3)‖ := dif_neg hx
    refine ⟨e.symm u, (e.symm u).2, h2, ?_⟩
    rw [h2, show ‖x‖⁻¹ • x = (u : E3) from rfl, h1,
      smul_inv_smul₀ (norm_ne_zero_iff.2 (ne_zero_of_mem_boundarySphere (e.symm u).2))]
  have hF : ∀ x, ∀ h : x ≠ 0, ∃ z ∈ boundarySphere, F x = ‖x‖ • z := fun x hx => by
    obtain ⟨z, hz, -, hzx⟩ := hR x hx
    exact ⟨z, hz, by rw [hzx, smul_comm, smul_inv_smul₀ (norm_ne_zero_iff.2 hx)]⟩
  have hbd : ∀ z ∈ boundarySphere, ‖z‖ ≤ 4 := fun z (hz : filledEquation z = 0) =>
    le_of_not_gt fun h => (filledEquation_neg_of_le h.le).ne hz
  have hFn : ∀ x, ‖F x‖ ≤ 4 * ‖x‖ := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [F]
    · obtain ⟨z, hz, hzx⟩ := hF x hx
      rw [hzx, norm_smul, norm_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd z hz) (norm_nonneg x)
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · have : Filter.Tendsto F (𝓝 0) (𝓝 (0 : E3)) := squeeze_zero_norm hFn
        (Continuous.tendsto' (f := fun x : E3 => 4 * ‖x‖) (by fun_prop) 0 0 (by simp))
      rwa [ContinuousAt, show F 0 = 0 by simp [F]]
    · have hU : {y : E3 | y ≠ 0} ∈ 𝓝 x := isOpen_ne.mem_nhds hx
      suffices ContinuousOn R {y : E3 | y ≠ 0} from (this.continuousAt hU).smul continuousAt_id
      rw [continuousOn_iff_continuous_domRestrict]
      have hu : Continuous fun y : {y : E3 | y ≠ 0} => (⟨‖(y : E3)‖⁻¹ • (y : E3), by
          simp [norm_smul, norm_ne_zero_iff.2 y.2]⟩ : sphere (0 : E3) 1) :=
        ((continuous_subtype_val.norm.inv₀ fun y => norm_ne_zero_iff.2 y.2).smul
          continuous_subtype_val).subtype_mk _
      exact (continuous_norm.comp (continuous_subtype_val.comp (e.symm.continuous.comp hu))).congr
        fun y => by
          simp only [Set.domRestrict_apply, Function.comp_apply, R]
          rw [dif_neg (show (y : E3) ≠ 0 from y.2)]
  have hin : ∀ x, ‖x‖ < 1 → 0 < filledEquation (F x) := fun x hx => by
    rcases eq_or_ne x 0 with rfl | h
    · simpa [F] using filledEquation_zero_pos
    · obtain ⟨z, hz, hzx⟩ := hF x h
      rw [hzx]
      exact filledEquation_smul_pos hz.ge (norm_nonneg x) hx
  have hon : ∀ x, ‖x‖ = 1 → filledEquation (F x) = 0 := fun x hx => by
    obtain ⟨z, hz, hzx⟩ := hF x (by rintro rfl; simp at hx)
    rw [hzx, hx, one_smul]
    exact hz
  have hinj : Function.Injective F := by
    intro x y hxy
    rcases eq_or_ne x 0 with rfl | hx
    · rcases eq_or_ne y 0 with rfl | hy
      · rfl
      · obtain ⟨z, hz, hzy⟩ := hF y hy
        simp [F] at hxy
        have := smul_eq_zero.1 (hzy.symm.trans hxy.symm)
        exact absurd this (not_or.2 ⟨norm_ne_zero_iff.2 hy, ne_zero_of_mem_boundarySphere hz⟩)
    · obtain ⟨z, hz, hzn, hzx⟩ := hR x hx
      have hRx : 0 < R x := hzn ▸ norm_pos_iff.2 (ne_zero_of_mem_boundarySphere hz)
      rcases eq_or_ne y 0 with rfl | hy
      · exact absurd (by simpa [F, hRx.ne'] using hxy) hx
      · obtain ⟨z', hz', hzn', hzy⟩ := hR y hy
        have hRy : 0 < R y := hzn' ▸ norm_pos_iff.2 (ne_zero_of_mem_boundarySphere hz')
        have hu : ‖x‖⁻¹ • x = ‖y‖⁻¹ • y := by
          have h := congrArg (fun v : E3 => ‖v‖⁻¹ • v) hxy
          simpa [F, norm_smul, abs_of_pos hRx, abs_of_pos hRy, smul_smul, mul_comm,
            mul_inv_cancel_left₀ hRx.ne', mul_inv_cancel_left₀ hRy.ne', hRx.ne', hRy.ne'] using h
        have hRR : R x = R y := by
          show dite _ _ _ = dite _ _ _
          rw [dif_neg hx, dif_neg hy]
          congr 3
          exact Subtype.ext hu
        exact smul_right_injective E3 hRy.ne' (by simpa [F, hRR] using hxy)
  have hle : ∀ x : closedBall (0 : E3) 1, F x ∈ filledBody := fun x =>
    (mem_closedBall_zero_iff.1 x.2).lt_or_eq.elim (fun h => (hin _ h).le) fun h => (hon _ h).ge
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  set f : closedBall (0 : E3) 1 → filledBody := fun x => ⟨F x, hle x⟩
  have hfc : Continuous f := (hFc.comp continuous_subtype_val).subtype_mk _
  have hfi : Function.Injective f := fun x y h =>
    Subtype.ext (hinj (congrArg Subtype.val h))
  have hsurj : ∀ p : filledBody, ∃ x, f x = p := by
    intro p
    rcases eq_or_ne (p : E3) 0 with h | h
    · exact ⟨⟨0, by simp⟩, Subtype.ext (by simp [f, F, h])⟩
    · obtain ⟨z, hz, hzn, hzp⟩ := hR p h
      have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (ne_zero_of_mem_boundarySphere hz)
      have hx : ‖(‖z‖⁻¹ • (p : E3))‖ ≤ 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_le_one₀ hz0]
        refine le_of_not_gt fun hgt => ?_
        have := filledEquation_smul_pos p.2 (l := ‖z‖ / ‖(p : E3)‖) (by positivity)
          ((div_lt_one (norm_pos_iff.2 h)).2 hgt)
        rw [div_eq_mul_inv, mul_smul, ← hzn, ← hzp] at this
        exact this.ne' hz
      refine ⟨⟨_, mem_closedBall_zero_iff.2 hx⟩, Subtype.ext ?_⟩
      show R (‖z‖⁻¹ • (p : E3)) • (‖z‖⁻¹ • (p : E3)) = p
      have hR' : R (‖z‖⁻¹ • (p : E3)) = R p := by
        show dite _ _ _ = dite _ _ _
        rw [dif_neg (smul_ne_zero (inv_ne_zero hz0.ne') h), dif_neg h]
        congr 3
        refine Subtype.ext ?_
        show ‖‖z‖⁻¹ • (p : E3)‖⁻¹ • ‖z‖⁻¹ • (p : E3) = ‖(p : E3)‖⁻¹ • (p : E3)
        rw [norm_smul, norm_inv, norm_norm, smul_smul]
        congr 1
        field_simp
      rw [hR', hzn, smul_inv_smul₀ hz0.ne']
  refine ⟨f, (hfc.isClosedEmbedding hfi).isEmbedding, ?_, ?_⟩
  · rw [show f '' {x | ‖(x : E3)‖ < 1} = Subtype.val ⁻¹' {q | 0 < filledEquation q} from ?_]
    · exact (isOpen_lt continuous_const continuous_filledEquation).preimage continuous_subtype_val
    · refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hin _ hx) fun p hp => ?_
      obtain ⟨x, rfl⟩ := hsurj p
      exact ⟨x, (mem_closedBall_zero_iff.1 x.2).lt_of_ne fun h => hp.ne' (hon _ h), rfl⟩
  · refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hon _ hx) fun p hp => ?_
    obtain ⟨x, rfl⟩ := hsurj p
    exact ⟨x, (mem_closedBall_zero_iff.1 x.2).antisymm
      (le_of_not_gt fun h => (hin _ h).ne' hp), rfl⟩

/-- The radius of the hole at height `t`. -/
noncomputable def holeRadius (t : ℝ) : ℝ := t ^ 2 + expNegInvGlue (1 / 4 - t ^ 2)

/-- The radius is positive. -/
theorem holeRadius_pos (t : ℝ) : 0 < holeRadius t := by
  rcases eq_or_ne t 0 with rfl | h
  · simp [holeRadius, expNegInvGlue.pos_of_pos]
  · exact add_pos_of_pos_of_nonneg (by positivity) (expNegInvGlue.nonneg _)

/-- Above height one half the radius is the square of the height. -/
theorem holeRadius_eq {t : ℝ} (ht : 1 / 2 ≤ |t|) : holeRadius t = t ^ 2 := by
  rw [holeRadius, expNegInvGlue.zero_of_nonpos (by nlinarith [sq_abs t]), add_zero]

/-- In the tube the hole has radius below three halves. -/
theorem holeRadius_lt {t : ℝ} (ht : |t| < 6 / 5) : holeRadius t < 3 / 2 := by
  rcases lt_or_ge |t| (1 / 2) with h | h
  · have := glue_le_one (1 / 4 - t ^ 2)
    unfold holeRadius
    nlinarith [sq_abs t, abs_nonneg t]
  · rw [holeRadius_eq h]
    nlinarith [sq_abs t, abs_nonneg t]

/-- The radius is smooth. -/
theorem contDiff_holeRadius : ContDiff ℝ ∞ holeRadius :=
  (contDiff_id.pow 2).add (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))

/-- **The tube about the disc across the hole.** -/
noncomputable def holeTube : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ) E3 ∞ where
  toFun p := !₂[holeRadius p.2 * p.1.re, holeRadius p.2 * p.1.im, p.2]
  invFun q := ((holeRadius (q 2))⁻¹ • shadow 0 q, q 2)
  source := ball 0 (3 / 2) ×ˢ Ioo (-(6 / 5)) (6 / 5)
  target := {q | ‖(holeRadius (q 2))⁻¹ • shadow 0 q‖ < 3 / 2} ∩
    {q | q 2 ∈ Ioo (-(6 / 5) : ℝ) (6 / 5)}
  map_source' p hp := by
    refine ⟨?_, by simpa using hp.2⟩
    have h := mem_ball_zero_iff.1 hp.1
    refine (le_of_eq (congrArg norm ?_)).trans_lt h
    apply Complex.ext <;> simp [shadow, (holeRadius_pos p.2).ne']
  map_target' q hq := ⟨mem_ball_zero_iff.2 hq.1, hq.2⟩
  left_inv' p _ := by
    refine Prod.ext ?_ (by simp)
    apply Complex.ext <;> simp [shadow, (holeRadius_pos p.2).ne']
  right_inv' q _ := by
    ext i
    fin_cases i <;> simp [shadow, (holeRadius_pos (q 2)).ne']
  open_source := isOpen_ball.prod isOpen_Ioo
  open_target := by
    have h2 : Continuous fun q : E3 => q 2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    refine (isOpen_lt (((contDiff_holeRadius.continuous.comp h2).inv₀ fun q =>
      (holeRadius_pos _).ne').smul ?_).norm continuous_const).inter (isOpen_Ioo.preimage h2)
    unfold shadow
    fun_prop
  contMDiffOn_toFun := by
    refine (contMDiff_iff_contDiff.2 ?_).contMDiffOn
    have hr : ContDiff ℝ ∞ fun p : ℂ × ℝ => holeRadius p.2 := contDiff_holeRadius.comp contDiff_snd
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa using hr.mul (Complex.reCLM.contDiff.comp (contDiff_fst (𝕜 := ℝ)))
    · simpa using hr.mul (Complex.imCLM.contDiff.comp (contDiff_fst (𝕜 := ℝ)))
    · simpa using contDiff_snd
  contMDiffOn_invFun := by
    refine (contMDiff_iff_contDiff.2 ?_).contMDiffOn
    have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine ((((contDiff_holeRadius.comp (hp 2)).inv fun q => (holeRadius_pos _).ne')).smul ?_).prodMk
      (hp 2)
    unfold shadow
    exact (Complex.ofRealCLM.contDiff.comp ((hp 0).sub contDiff_const)).add
      ((Complex.ofRealCLM.contDiff.comp (hp 1)).mul contDiff_const)

/-- The equation read in the tube, and its height. -/
theorem filledEquation_holeTube {p : ℂ × ℝ} (hp : p ∈ holeTube.source) :
    filledEquation (holeTube p) =
        holeRadius p.2 ^ 2 * ‖p.1‖ ^ 2 - p.2 ^ 4 + expNegInvGlue (1 - p.2 ^ 2) ∧
      holeTube p 2 = p.2 := by
  have h2 : |p.2| < 6 / 5 := abs_lt.2 hp.2
  have h1 : ‖p.1‖ < 3 / 2 := mem_ball_zero_iff.1 hp.1
  have hc : holeTube p = !₂[holeRadius p.2 * p.1.re, holeRadius p.2 * p.1.im, p.2] := rfl
  have e0 : holeTube p 0 ^ 2 + holeTube p 1 ^ 2 = holeRadius p.2 ^ 2 * ‖p.1‖ ^ 2 := by
    rw [hc, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have e2 : holeTube p 2 = p.2 := by rw [hc]; simp
  have hlt : holeRadius p.2 * ‖p.1‖ ≤ 3 / 2 * (3 / 2) :=
    mul_le_mul (holeRadius_lt h2).le h1.le (norm_nonneg _) (by norm_num)
  refine ⟨?_, e2⟩
  unfold filledEquation
  rw [e0, e2, expNegInvGlue.zero_of_nonpos (x := _ - 9) (by
    nlinarith [sq_abs p.2, abs_nonneg p.2, mul_nonneg (holeRadius_pos p.2).le (norm_nonneg p.1)]),
    mul_zero, sub_zero]

/-- The depth of the filling over a height, on `[1/4, 1]` in the squared height. -/
noncomputable def depth (s : ℝ) : ℝ := expNegInvGlue (1 - s) / s ^ 2

/-- The squared height of the filling is read off from the depth. -/
noncomputable def depthInverse : ℝ → ℝ := Function.invFunOn depth (Icc (1 / 4) 1)

/-- The depth decreases strictly. -/
theorem strictAntiOn_depth : StrictAntiOn depth (Icc (1 / 4) 1) := by
  intro s hs s' hs' h
  have h0 : 0 < s := by linarith [hs.1]
  have hg : 0 < expNegInvGlue (1 - s) := expNegInvGlue.pos_of_pos (by linarith [hs'.2])
  calc depth s' ≤ expNegInvGlue (1 - s) / s' ^ 2 :=
        div_le_div_of_nonneg_right (expNegInvGlue.monotone (by linarith)) (by positivity)
    _ < depth s := div_lt_div_of_pos_left hg (by positivity) (by nlinarith)

/-- The depth is continuous. -/
theorem continuousOn_depth : ContinuousOn depth (Icc (1 / 4) 1) :=
  ((expNegInvGlue.contDiff (n := 1)).continuous.comp
    (continuous_const.sub continuous_id)).continuousOn.div (continuousOn_id.pow 2)
    fun s hs => by
      have : (0 : ℝ) < s := by linarith [hs.1]
      positivity

/-- Every depth up to one is taken. -/
theorem depthInverse_spec {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    depthInverse y ∈ Icc (1 / 4 : ℝ) 1 ∧ depth (depthInverse y) = y := by
  refine Function.invFunOn_pos ?_
  have h4 : 1 ≤ depth (1 / 4) := by
    have := sixteenth_lt_glue (x := 1 - 1 / 4) (by norm_num)
    rw [depth, le_div_iff₀ (by norm_num)]
    linarith
  exact intermediate_value_Icc' (by norm_num) continuousOn_depth
    ⟨by simpa [depth] using hy.1, hy.2.trans h4⟩

/-- The inverse of the depth is continuous. -/
theorem continuousOn_depthInverse : ContinuousOn depthInverse (Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : CompactSpace (Icc (1 / 4 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hK : IsClosedEmbedding ((Icc (1 / 4 : ℝ) 1).domRestrict depth) :=
    (continuousOn_iff_continuous_domRestrict.1 continuousOn_depth).isClosedEmbedding
      strictAntiOn_depth.injOn.injective
  have hcont : Continuous fun y : Icc (0 : ℝ) 1 =>
      (⟨depthInverse y, (depthInverse_spec y.2).1⟩ : Icc (1 / 4 : ℝ) 1) := by
    rw [hK.isEmbedding.continuous_iff]
    exact continuous_subtype_val.congr fun y => (depthInverse_spec y.2).2.symm
  exact continuous_subtype_val.comp hcont

/-- **The half-thickness of the filling** over a point of the disc. -/
noncomputable def holeProfile (z : ℂ) : ℝ := Real.sqrt (depthInverse (1 - ‖z‖ ^ 2))

/-- The values of the profile. -/
theorem holeProfile_spec {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 / 2 ≤ holeProfile z ∧ holeProfile z ≤ 1 ∧ (‖z‖ = 1 → holeProfile z = 1) ∧
      holeProfile z ^ 2 = depthInverse (1 - ‖z‖ ^ 2) := by
  obtain ⟨h1, h2⟩ := depthInverse_spec (y := 1 - ‖z‖ ^ 2)
    ⟨by nlinarith [norm_nonneg z], by nlinarith [norm_nonneg z]⟩
  refine ⟨Real.le_sqrt_of_sq_le (by nlinarith [h1.1]), Real.sqrt_le_one.2 h1.2, fun h => ?_,
    Real.sq_sqrt (by linarith [h1.1])⟩
  rw [h, one_pow, sub_self] at h2 h1
  have : depthInverse 0 = 1 := strictAntiOn_depth.injOn h1 (by norm_num) (h2.trans (by simp [depth]))
  simp [holeProfile, h, this]

/-- The profile is continuous on the closed disc. -/
theorem continuousOn_holeProfile : ContinuousOn holeProfile (closedBall 0 1) :=
  Real.continuous_sqrt.comp_continuousOn (continuousOn_depthInverse.comp (by fun_prop)
    fun z hz => ⟨by nlinarith [norm_nonneg z, mem_closedBall_zero_iff.1 hz],
      by nlinarith [norm_nonneg z]⟩)

/-- **The sign of the equation in the tube.** -/
theorem holeTube_sign {p : ℂ × ℝ} (hp : p ∈ holeTube.source) :
    (1 < ‖p.1‖ → 0 < filledEquation (holeTube p)) ∧
      (‖p.1‖ ≤ 1 → (|p.2| < holeProfile p.1 → 0 < filledEquation (holeTube p)) ∧
        (|p.2| ≤ holeProfile p.1 → 0 ≤ filledEquation (holeTube p)) ∧
        (holeProfile p.1 ≤ |p.2| → filledEquation (holeTube p) ≤ 0)) := by
  obtain ⟨he, -⟩ := filledEquation_holeTube hp
  rw [he]
  set t := p.2
  set r := ‖p.1‖ ^ 2 with hr
  have hs : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have hg := expNegInvGlue.nonneg (1 - t ^ 2)
  rcases lt_or_ge |t| (1 / 2) with hlt | hge
  · have hb := sixteenth_lt_glue (x := 1 - t ^ 2) (by nlinarith [abs_nonneg t])
    have hpos : 0 < holeRadius t ^ 2 * r - t ^ 4 + expNegInvGlue (1 - t ^ 2) := by
      nlinarith [mul_nonneg (sq_nonneg (holeRadius t)) (sq_nonneg ‖p.1‖), abs_nonneg t,
        mul_le_mul (show t ^ 2 ≤ 1 / 4 by nlinarith [abs_nonneg t])
          (show t ^ 2 ≤ 1 / 4 by nlinarith [abs_nonneg t]) (sq_nonneg t) (by norm_num)]
    exact ⟨fun _ => hpos, fun h => ⟨fun _ => hpos, fun _ => hpos.le,
      fun h' => absurd hlt (((holeProfile_spec h).1.trans h').not_gt)⟩⟩
  · have hs4 : 1 / 4 ≤ t ^ 2 := by nlinarith
    rw [holeRadius_eq hge, show (t ^ 2) ^ 2 * r - t ^ 4 = (t ^ 2) ^ 2 * (r - 1) by ring]
    refine ⟨fun h => add_pos_of_pos_of_nonneg (mul_pos (by positivity) (by nlinarith)) hg,
      fun h => ?_⟩
    obtain ⟨h2, h1, -, hsq⟩ := holeProfile_spec h
    have hy : 1 - r ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [norm_nonneg p.1], by nlinarith⟩
    obtain ⟨hmem, hdep⟩ := depthInverse_spec hy
    have hk : t ^ 2 ≤ 1 → (t ^ 2) ^ 2 * (r - 1) + expNegInvGlue (1 - t ^ 2) =
        (t ^ 2) ^ 2 * (depth (t ^ 2) - depth (holeProfile p.1 ^ 2)) := fun _ => by
      rw [hsq, hdep, depth, mul_sub _ (expNegInvGlue _ / _), mul_div_cancel₀ _ (by positivity)]
      ring
    have hmem' : holeProfile p.1 ^ 2 ∈ Icc (1 / 4 : ℝ) 1 := hsq.symm ▸ hmem
    have hone : |t| ≤ holeProfile p.1 → t ^ 2 ≤ 1 := fun h' => by nlinarith [abs_nonneg t]
    refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
    · rw [hk (hone h'.le)]
      exact mul_pos (by positivity) (sub_pos.2 (strictAntiOn_depth ⟨hs4, hone h'.le⟩ hmem'
        (by nlinarith [abs_nonneg t])))
    · rw [hk (hone h')]
      exact mul_nonneg (by positivity) (sub_nonneg.2 (strictAntiOn_depth.antitoneOn
        ⟨hs4, hone h'⟩ hmem' (by nlinarith [abs_nonneg t])))
    · rcases le_or_gt (t ^ 2) 1 with h3 | h3
      · rw [hk h3]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2
          (strictAntiOn_depth.antitoneOn hmem' ⟨hs4, h3⟩ (by nlinarith [abs_nonneg t])))
      · rw [expNegInvGlue.zero_of_nonpos (by linarith), add_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hy.1])

/-- The open neighbourhood that the tube removes. -/
def holeInterior : Set E3 := holeTube '' {p | ‖p.1‖ ≤ 1 ∧ |p.2| < holeProfile p.1}

/-- The solid torus: the filled body less the filling without the wall. -/
def torusPiece : Set E3 :=
  filledBody \ holeTube '' {p | ‖p.1‖ < 1 ∧ |p.2| ≤ holeProfile p.1}

/-- The outer piece: the outside of the filled body with the open filling of the hole. -/
def outerPiece : Set E3 := filledOutside ∪ holeInterior

/-- The neighbourhoods of the disc lie in the tube. -/
theorem mem_source_of_le {p : ℂ × ℝ} (h1 : ‖p.1‖ ≤ 1) (h2 : |p.2| ≤ holeProfile p.1) :
    p ∈ holeTube.source :=
  ⟨mem_ball_zero_iff.2 (by linarith), abs_lt.1 (by linarith [(holeProfile_spec h1).2.1])⟩

/-- The boundary lies in the outer piece and bounds no ball there. -/
theorem not_boundsBall_outerPiece :
    ¬ Manifold3.BoundsBall (M := ↥outerPiece) (Subtype.val ⁻¹' boundarySphere) := by
  rintro ⟨f, hf, hopen, hS⟩
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  set F : closedBall (0 : E3) 1 → E3 := fun x => (f x : E3)
  have hFc : Continuous F := continuous_subtype_val.comp hf.continuous
  obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.1 hopen
  have hint : ∀ x : closedBall (0 : E3) 1, ‖(x : E3)‖ < 1 → filledEquation (F x) ≠ 0 := by
    intro x hx h0
    obtain ⟨y, hy, hyx⟩ := hS.ge (show f x ∈ Subtype.val ⁻¹' boundarySphere from h0)
    rw [hf.injective hyx] at hy
    exact hx.ne hy
  by_cases hneg : ∃ x : closedBall (0 : E3) 1, ‖(x : E3)‖ < 1 ∧ filledEquation (F x) < 0
  · obtain ⟨x, hx, hxn⟩ := hneg
    set q := F x
    have hq0 : q ≠ 0 := fun h => lt_asymm filledEquation_zero_pos (h ▸ hxn)
    set Γ := (fun l : ℝ => l • q) '' Ici 1
    have hΓ : ∀ y ∈ Γ, filledEquation y < 0 := by
      rintro _ ⟨l, (hl : 1 ≤ l), rfl⟩
      refine lt_of_not_ge fun h => ?_
      rcases hl.eq_or_lt with rfl | hlt
      · simp only [one_smul] at h
        exact hxn.not_ge h
      · have := filledEquation_smul_pos h (l := l⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ hlt)
        rw [inv_smul_smul₀ (by positivity)] at this
        exact lt_asymm this hxn
    have hW' : ∀ y ∈ Γ, y ∈ W → y ∈ range F := fun y hy hyW => by
      obtain ⟨x', -, he⟩ := hWeq.le (show (⟨y, Or.inl (hΓ y hy).le⟩ : outerPiece) ∈ _ from hyW)
      exact ⟨x', congrArg Subtype.val he⟩
    have hΓc : IsPreconnected Γ :=
      isPreconnected_Ici.image _ (continuous_id.smul continuous_const).continuousOn
    have hsub : Γ ⊆ W := by
      refine (IsPreconnected.subset_left_of_subset_union (s := Γ)
        (hW.inter (isOpen_lt continuous_filledEquation continuous_const))
        (isCompact_range hFc).isClosed.isOpen_compl ?_ ?_
        ⟨q, ⟨1, self_mem_Ici, one_smul ℝ q⟩, hWeq.ge (mem_image_of_mem f hx), hxn⟩ hΓc).trans
        inter_subset_left
      · refine disjoint_left.2 fun y hy hn => hn ?_
        have hy' : y ∈ outerPiece := Or.inl (show filledEquation y ≤ 0 from hy.2.le)
        obtain ⟨x', -, he⟩ := hWeq.le (show (⟨y, hy'⟩ : outerPiece) ∈ _ from hy.1)
        exact ⟨x', congrArg Subtype.val he⟩
      · intro y hy
        refine (em (y ∈ range F)).imp (fun ⟨x', hx'⟩ => ⟨?_, hΓ y hy⟩) id
        rw [← hx']
        refine hWeq.ge (mem_image_of_mem f (show ‖(x' : E3)‖ < 1 from
          (mem_closedBall_zero_iff.1 x'.2).lt_of_ne fun h1 => ?_))
        exact (hΓ y hy).ne (hx' ▸ hS.le (mem_image_of_mem f h1))
    obtain ⟨C, hC⟩ := (isCompact_range hFc).isBounded.subset_closedBall 0
    have hl : (|C| + 1) / ‖q‖ + 1 ∈ Ici (1 : ℝ) := by
      simp only [mem_Ici, le_add_iff_nonneg_left]
      positivity
    have := mem_closedBall_zero_iff.1 (hC (hW' _ ⟨_, hl, rfl⟩ (hsub ⟨_, hl, rfl⟩)))
    have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq0
    rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, div_mul_cancel₀ _ hqn.ne'] at this
    linarith [le_abs_self C]
  · push Not at hneg
    set N := holeTube '' {p | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ holeProfile p.1}
    have hN : IsClosed (N) := by
      have hc : IsCompact {p : ℂ × ℝ | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ holeProfile p.1} := by
        refine ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
          ).of_isClosed_subset ?_ fun p hp => ⟨mem_closedBall_zero_iff.2 hp.1,
            abs_le.1 (hp.2.trans (holeProfile_spec hp.1).2.1)⟩
        convert (isClosed_closedBall.preimage continuous_fst).isClosed_le
          (f := fun p : ℂ × ℝ => |p.2|) (g := fun p => holeProfile p.1)
          continuous_snd.abs.continuousOn
          (continuousOn_holeProfile.comp continuous_fst.continuousOn fun p hp => hp) using 1
        ext p
        simp
      exact (hc.image_of_continuousOn (holeTube.contMDiffOn_toFun.continuousOn.mono
        fun p hp => mem_source_of_le hp.1 hp.2)).isClosed
    have hsub : F '' {x | ‖(x : E3)‖ < 1} ⊆ N := by
      rintro _ ⟨x, hx, rfl⟩
      rcases (f x).2 with h | ⟨p, hp, hpe⟩
      · exact absurd ((le_antisymm h (hneg x hx))) (hint x hx)
      · exact ⟨p, ⟨hp.1, hp.2.le⟩, hpe⟩
    obtain ⟨e, he⟩ := exists_radial_homeomorph
    set v : sphere (0 : E3) 1 := ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp⟩
    set z := e.symm v
    have hz2 : (z : E3) 2 = 0 := by
      have h1 := congrArg (fun w : E3 => w 2) (he z)
      simp [z, v, ne_zero_of_mem_boundarySphere z.2] at h1
      exact h1
    have hzP : (z : E3) ∈ outerPiece := Or.inl z.2.le
    obtain ⟨x, hx, hxz⟩ := hS.ge (show (⟨z, hzP⟩ : outerPiece) ∈ Subtype.val ⁻¹' boundarySphere
      from z.2)
    have hxc : x ∈ closure {y : closedBall (0 : E3) 1 | ‖(y : E3)‖ < 1} := by
      rw [closure_subtype]
      refine closure_mono (fun y hy => ?_) ((closure_ball (0 : E3) one_ne_zero).ge x.2)
      exact ⟨⟨y, ball_subset_closedBall hy⟩, mem_ball_zero_iff.1 hy, rfl⟩
    have hzN : (z : E3) ∈ N := by
      rw [← show F x = (z : E3) from congrArg Subtype.val hxz]
      exact hN.closure_subset_iff.2 hsub (image_closure_subset_closure_image hFc ⟨x, hxc, rfl⟩)
    obtain ⟨p, hp, hpe⟩ := hzN
    have hps := mem_source_of_le hp.1 hp.2
    have hp2 : p.2 = 0 := by rw [← (filledEquation_holeTube hps).2, hpe, hz2]
    have := ((holeTube_sign hps).2 hp.1).1 (by
      rw [hp2, abs_zero]; linarith [(holeProfile_spec hp.1).1])
    rw [hpe] at this
    exact this.ne' z.2

/-- The boundary bounds no ball in the torus. -/
theorem not_boundsBall_torusPiece :
    ¬ Manifold3.BoundsBall (M := ↥torusPiece) (Subtype.val ⁻¹' boundarySphere) := by
  classical
  rintro ⟨f, hf, -, hS⟩
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  set F : closedBall (0 : E3) 1 → E3 := fun x => (f x : E3)
  have hFc : Continuous F := continuous_subtype_val.comp hf.continuous
  set U := F '' {x | ‖(x : E3)‖ < 1}
  have hU : IsOpen U := by
    set G : E3 → E3 := fun y => if h : y ∈ closedBall (0 : E3) 1 then F ⟨y, h⟩ else 0
    have hG : ∀ y : closedBall (0 : E3) 1, G y = F y := fun y => dif_pos y.2
    have hc : ContinuousOn G (ball (0 : E3) 1) := by
      refine ContinuousOn.mono ?_ ball_subset_closedBall
      rw [continuousOn_iff_continuous_domRestrict]
      exact hFc.congr fun y => (hG y).symm
    have hi : InjOn G (ball (0 : E3) 1) := fun a ha b hb hab => by
      have h : F ⟨a, ball_subset_closedBall ha⟩ = F ⟨b, ball_subset_closedBall hb⟩ := by
        rwa [← hG, ← hG]
      exact congrArg Subtype.val (hf.injective (Subtype.ext h))
    rw [show U = G '' ball (0 : E3) 1 from ?_]
    · exact Brouwer.isOpen_image_of_injOn isOpen_ball hc hi
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, mem_ball_zero_iff.2 hx, hG x⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, ball_subset_closedBall hy⟩, mem_ball_zero_iff.1 hy, (hG _).symm⟩
  set P := {q : E3 | 0 < filledEquation q}
  have hUP : U ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    refine (show 0 ≤ filledEquation (F x) from (f x).2.1).lt_of_ne fun h0 => ?_
    obtain ⟨y, hy, hyx⟩ := hS.ge (show f x ∈ Subtype.val ⁻¹' boundarySphere from h0.symm)
    rw [hf.injective hyx] at hy
    exact (show ‖(x : E3)‖ < 1 from hx).ne hy
  have hPc : IsPreconnected P := by
    refine IsConnected.isPreconnected (IsPathConnected.isConnected ?_)
    refine StarConvex.isPathConnected (a := (0 : E3)) ?_ filledEquation_zero_pos
    refine starConvex_iff_segment_subset.2 fun q hq => ?_
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    rw [smul_zero, zero_add]
    rcases (show b ≤ 1 by linarith).eq_or_lt with rfl | h
    · simpa using hq
    · exact filledEquation_smul_pos (le_of_lt hq) hb h
  have hsub : P ⊆ U := by
    refine hPc.subset_left_of_subset_union hU (isCompact_range hFc).isClosed.isOpen_compl
      (disjoint_left.2 fun y hy hn => hn (image_subset_range _ _ hy)) (fun y hy => ?_)
      ⟨F ⟨0, by simp⟩, hUP ⟨⟨0, by simp⟩, by simp, rfl⟩, ⟨⟨0, by simp⟩, by simp, rfl⟩⟩
    refine (em (y ∈ range F)).imp (fun ⟨x, hx⟩ => ⟨x, ?_, hx⟩) id
    exact (mem_closedBall_zero_iff.1 x.2).lt_of_ne fun h1 =>
      (show 0 < filledEquation y from hy).ne' (hx ▸ hS.le (mem_image_of_mem f h1))
  obtain ⟨x, -, hx⟩ := hsub filledEquation_zero_pos
  refine (hx ▸ (f x).2 : (0 : E3) ∈ torusPiece).2 ⟨(0, 0), ⟨by simp, ?_⟩, ?_⟩
  · simpa using le_trans (by norm_num) (holeProfile_spec (z := 0) (by simp)).1
  · ext i
    fin_cases i <;> simp [holeTube]

end StandardForms.CassonGordon.FilledTorus
