/-
The windings of the two sides of the middle level about the cores.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Chart

/-!
# The windings about the cores

On the bottom side the invariant `α 0 χ - β 0 φ` of the gluing, with `χ` the angle of the base
point, is the winding about the first core. On a part of the top side the invariant of its core,
turned so that it is one on the top disc, is the winding about that core.

## Main definitions

* `Manifold3.SeifertBlocks.bottomWinding`, `Manifold3.SeifertBlocks.bottomLift`
* `Manifold3.SeifertBlocks.partWinding`, `Manifold3.SeifertBlocks.stripLift`
* `Manifold3.SeifertBlocks.collar`, `Manifold3.SeifertBlocks.collarSide`,
  `Manifold3.SeifertBlocks.collarLift`

## Main results

* `Manifold3.SeifertBlocks.exists_bottom_winding`
* `Manifold3.SeifertBlocks.exists_part_winding`
-/

open Set Function Filter Topology Real
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy SeifertIsotopy.Blowup

/-- The direction of a nonzero complex number. -/
theorem coe_exp_arg {z : ℂ} (hz : z ≠ 0) : (Circle.exp (Complex.arg z) : ℂ) = z / ‖z‖ := by
  rw [eq_div_iff (by simpa using hz), Circle.coe_exp, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- The direction is multiplicative. -/
theorem exp_arg_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    Circle.exp (Complex.arg (z * w)) = Circle.exp (Complex.arg z) * Circle.exp (Complex.arg w) := by
  refine Circle.ext ?_
  rw [Circle.coe_mul, coe_exp_arg hz, coe_exp_arg hw, coe_exp_arg (mul_ne_zero hz hw), norm_mul,
    Complex.ofReal_mul, div_mul_div_comm]

/-- The direction is continuous off zero. -/
theorem continuousAt_exp_arg {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun w : ℂ => Circle.exp (Complex.arg w)) z := by
  refine (show Topology.IsInducing ((↑) : Circle → ℂ) from
    Topology.IsInducing.subtypeVal).continuousAt_iff.2 ?_
  refine (continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    (by simpa using hz)).congr ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  exact (coe_exp_arg hw).symm

theorem exp_int_mul (n : ℤ) (x : ℝ) : Circle.exp (n * x) = Circle.exp x ^ n := by
  rw [← zsmul_eq_mul]
  exact map_zsmul Circle.expHom n x

theorem exp_arg_of_pos {c : ℝ} (hc : 0 < c) (t : ℝ) :
    Circle.exp (Complex.arg (c * Complex.exp (t * Complex.I))) = Circle.exp t := by
  refine Circle.ext ?_
  rw [coe_exp_arg (mul_ne_zero (by simpa using hc.ne') (Complex.exp_ne_zero _)),
    norm_mul_exp hc.le, Circle.coe_exp, mul_div_cancel_left₀ _ (by simpa using hc.ne')]

/-- Two numbers with positive product and positive sum of real parts have positive real part. -/
theorem re_pos_of_mul_eq {u v : ℂ} {c : ℝ} (hc : 0 < c) (h : u * v = c)
    (hsum : 0 < u.re + v.re) : 0 < u.re := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h1 h2
  have h3 : c * v.re = u.re * (v.re ^ 2 + v.im ^ 2) := by
    linear_combination -v.re * h1 - v.im * h2
  by_contra hle
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle)
    (show 0 ≤ v.re ^ 2 + v.im ^ 2 by positivity)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ}

open Classical in
/-- A function given in the coordinates of the pants, with values `g` off them. -/
def onPants {X : Type*} (f : ℝ × ℂ → X) (g : M → X) (x : M) : X :=
  if h : ∃ φ, ∃ z ∈ domain, B.pants (φ, z) = x then f (h.choose, h.choose_spec.choose) else g x

open Classical in
/-- A function given in the coordinate of the `i`th core, with a default value off it. -/
def onCore {X : Type*} (i : Fin 3) (f : ℝ → X) (default : X) (x : M) : X :=
  if h : ∃ t, B.torus i (t, 0) = x then f h.choose else default

variable {X : Type*} {f : ℝ × ℂ → X} {g : M → X}

theorem onPants_pants (hf : ∀ φ (k : ℤ) z, f (φ + k * (2 * π), z) = f (φ, z)) (φ : ℝ) {z : ℂ}
    (hz : z ∈ domain) : B.onPants f g (B.pants (φ, z)) = f (φ, z) := by
  have h : ∃ φ', ∃ z' ∈ domain, B.pants (φ', z') = B.pants (φ, z) := ⟨φ, z, hz, rfl⟩
  rw [onPants, dif_pos h]
  obtain ⟨hz', he⟩ := h.choose_spec.choose_spec
  obtain ⟨hzz, k, hk⟩ := (B.pants_eq_iff _ _ _ _ hz' hz).1 he
  rw [hzz, show h.choose = φ + k * (2 * π) by linarith, hf]

theorem onPants_core (i : Fin 3) (t : ℝ) :
    B.onPants f g (B.torus i (t, 0)) = g (B.torus i (t, 0)) := by
  rw [onPants, dif_neg fun ⟨φ, z, hz, he⟩ => B.torus_zero_ne i t φ z hz he.symm]

theorem onCore_core (i : Fin 3) {F : ℝ → X} {d : X} (hF : ∀ t (k : ℤ), F (t + k * (2 * π)) = F t)
    (t : ℝ) : B.onCore i F d (B.torus i (t, 0)) = F t := by
  have h : ∃ t', B.torus i (t', 0) = B.torus i (t, 0) := ⟨t, rfl⟩
  rw [onCore, dif_pos h]
  obtain ⟨-, -, k, hk⟩ := (B.torus_eq_iff _ _ _ _ _ _).1 h.choose_spec
  rw [show h.choose = t + k * (2 * π) by linarith, hF]

variable [TopologicalSpace X]

/-- Continuity at a point of the pants is read in their coordinates. -/
theorem continuousAt_onPants (hf : ∀ φ (k : ℤ) z, f (φ + k * (2 * π), z) = f (φ, z)) {φ : ℝ}
    {z : ℂ} (hz : z ∈ domain) (hc : ContinuousAt f (φ, z)) :
    ContinuousAt (B.onPants f g) (B.pants (φ, z)) := by
  rw [ContinuousAt, ← B.isLocalHomeomorphOn_pants.map_nhds_eq (x := (φ, z)) hz,
    tendsto_map'_iff, B.onPants_pants hf φ hz]
  refine hc.congr' ?_
  filter_upwards [(isOpen_domain.preimage continuous_snd).mem_nhds hz] with q hq
  exact (B.onPants_pants hf q.1 hq).symm

/-- Continuity at a core is read in the solid torus. -/
theorem continuousAt_core {h : M → X} {G : ℝ → X} (hG : Continuous G) (i : Fin 3) (t : ℝ) {r : ℝ}
    (hr : 0 < r) (he : ∀ t w, ‖w‖ < r → h (B.torus i (t, w)) = G t) :
    ContinuousAt h (B.torus i (t, 0)) := by
  rw [ContinuousAt, ← (B.isLocalDiffeomorph_torus i).isLocalHomeomorph.map_nhds_eq (t, 0),
    tendsto_map'_iff, he t 0 (by simpa using hr)]
  refine ((hG.comp continuous_fst).tendsto (t, (0 : ℂ))).congr' ?_
  filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
    (show ‖((t, (0 : ℂ)) : ℝ × ℂ).2‖ < r by simpa using hr)] with q hq
  exact (he q.1 q.2 hq).symm

/-- The winding of the bottom side in the pants. -/
def bottomAngle (α β : Fin 3 → ℤ) (p : ℝ × ℂ) : Circle :=
  Circle.exp (α 0 * Complex.arg p.2 - β 0 * p.1)

/-- The winding about the first core. -/
def bottomWinding : M → Circle :=
  B.onPants (bottomAngle α β) (B.onCore 0 Circle.exp 1)

theorem bottomAngle_periodic (α β : Fin 3 → ℤ) (φ : ℝ) (k : ℤ) (z : ℂ) :
    bottomAngle α β (φ + k * (2 * π), z) = bottomAngle α β (φ, z) :=
  Circle.exp_eq_exp.2 ⟨-(β 0 * k), by push_cast; ring⟩

theorem continuousAt_bottomAngle {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    ContinuousAt (bottomAngle α β) p := by
  have : bottomAngle α β = fun p : ℝ × ℂ =>
      Circle.exp (Complex.arg p.2) ^ α 0 * Circle.exp (-β 0 * p.1) := by
    funext p
    rw [← exp_int_mul, ← Circle.exp_add]
    simp [bottomAngle, sub_eq_add_neg]
  rw [this]
  exact (((continuousAt_exp_arg hp).comp (f := Prod.snd) continuousAt_snd).zpow (α 0)).mul
    (by fun_prop)

theorem bottomWinding_torus (t : ℝ) (w : ℂ) :
    B.bottomWinding (B.torus 0 (t, w)) = Circle.exp t := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [bottomWinding, onPants_core,
      B.onCore_core 0 fun t k => Circle.exp_eq_exp.2 ⟨k, by ring⟩]
  obtain ⟨u, θ, rfl⟩ : ∃ u θ : ℝ, w = Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) :=
    ⟨(Complex.log w).re, (Complex.log w).im, by rw [Complex.re_add_im, Complex.exp_log hw]⟩
  rw [B.torus_exp, bottomWinding,
    B.onPants_pants (bottomAngle_periodic α β) _ (ring_mem_domain _ _ _), bottomAngle,
    sub_eq_add_neg, Circle.exp_add, exp_int_mul]
  simp only [ring, Matrix.cons_val]
  rw [exp_arg_of_pos (by linarith [(outerRadius_mem u).1]), ← exp_int_mul, ← Circle.exp_add]
  congr 1
  linear_combination t * (by exact_mod_cast B.det 0 : (α 0 : ℝ) * b 0 - β 0 * a 0 = 1)

variable (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hg : IsSaddleProfile (Sweep.profile ε))

/-- The winding is continuous on the bottom side. -/
theorem continuousOn_bottomWinding :
    ContinuousOn B.bottomWinding (B.height ε ⁻¹' Iic midValue) := fun x => by
  refine B.forall_middlePoint_core (P := fun x => x ∈ B.height ε ⁻¹' Iic midValue →
    ContinuousWithinAt B.bottomWinding (B.height ε ⁻¹' Iic midValue) x) (fun ψ s hd _ => ?_)
    (fun i t hx => ?_) x
  · exact (B.continuousAt_onPants (bottomAngle_periodic α β) hd
      (continuousAt_bottomAngle fun h => (Sweep.pos_of_mem_domain hd).1.ne'
        (norm_eq_zero.2 h))).continuousWithinAt
  · have h0 : i = 0 := by
      by_contra h0
      have := Sweep.potential_saddle_mem
      rw [mem_preimage, B.height_core, mem_Iic] at hx
      revert h0 hx
      fin_cases i <;> simp [coreValue] <;> linarith [this.2]
    subst h0
    exact (B.continuousAt_core Circle.exp.continuous 0 t one_pos
      fun t w _ => B.bottomWinding_torus t w).continuousWithinAt

/-- The lift of the bottom winding in the chart. -/
def bottomLift (z : ℂ) : ℝ :=
  α 0 * (z.re + 1 / 4 + Complex.arg (Sweep.saddlePoint (hg.fullSheet (liftPoint z)) *
    Complex.exp ((-(2 * π * (z.re + 1 / 4)) : ℝ) * Complex.I)) / (2 * π)) -
  β 0 * (liftPoint z).2

/-- The two base coordinates have their product on the sheets. -/
theorem saddlePoint_mul (s : ℂ) :
    Sweep.saddlePoint s * (Sweep.hole - Sweep.saddlePoint s) =
      ((9 / 64 : ℝ) : ℂ) * (1 - s ^ 2) := by
  rw [Sweep.saddlePoint, Sweep.saddle, Sweep.hole]
  push_cast
  ring

include hg in
/-- The point `1 - s²` of the full sheet over `(x, ψ)`. -/
theorem one_sub_fullSheet_sq {q : ℝ × ℝ} (hq : q ∉ slits) :
    ∃ c : ℝ, 0 < c ∧
      1 - hg.fullSheet q ^ 2 = (c : ℂ) * Complex.exp ((4 * π * q.1 : ℝ) * Complex.I) := by
  obtain ⟨σ, hσ, h⟩ := IsSaddleProfile.exists_sign q
  refine ⟨exp (hg.radius (Circle.exp (2 * π * q.2)) (4 * π * q.1)), exp_pos _, ?_⟩
  rw [← hg.sheet_eq_fullSheet hσ h hq, hg.sheet_sq hσ h, IsSaddleProfile.radicand,
    sub_sub_cancel, IsSaddleProfile.value, Complex.exp_add, Complex.ofReal_exp]

include hg in
/-- **On the chart the base point turns with `re`.** -/
theorem re_saddlePoint_fullSheet_pos {q : ℝ × ℝ} (hq : q ∉ slits) :
    0 < (Sweep.saddlePoint (hg.fullSheet q) *
      Complex.exp ((-(2 * π * (q.1 + 1 / 4)) : ℝ) * Complex.I)).re := by
  set s := hg.fullSheet q with hs
  set e := Complex.exp ((-(2 * π * (q.1 + 1 / 4)) : ℝ) * Complex.I) with he
  obtain ⟨c, hc, hcs⟩ := one_sub_fullSheet_sq hg hq
  refine re_pos_of_mul_eq (v := (Sweep.saddlePoint s - Sweep.hole) * e) (c := 9 / 64 * c)
    (by positivity) ?_ ?_
  · rw [show Sweep.saddlePoint s * e * ((Sweep.saddlePoint s - Sweep.hole) * e) =
      -(Sweep.saddlePoint s * (Sweep.hole - Sweep.saddlePoint s)) * (e * e) by ring,
      saddlePoint_mul, hcs, he, ← Complex.exp_add]
    rw [show ((-(2 * π * (q.1 + 1 / 4)) : ℝ) : ℂ) * Complex.I +
      ((-(2 * π * (q.1 + 1 / 4)) : ℝ) : ℂ) * Complex.I =
      -(((4 * π * q.1 : ℝ) : ℂ) * Complex.I) + -((π : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_neg, Complex.exp_pi_mul_I]
    have := Complex.exp_ne_zero (((4 * π * q.1 : ℝ) : ℂ) * Complex.I)
    field_simp
    push_cast
    ring
  · have hS : e.re = -sin (2 * π * q.1) ∧ e.im = -cos (2 * π * q.1) := by
      rw [he, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg,
        show 2 * π * (q.1 + 1 / 4) = 2 * π * q.1 + π / 2 by ring, cos_add_pi_div_two,
        sin_add_pi_div_two]
      exact ⟨rfl, rfl⟩
    have hsum : (Sweep.saddlePoint s * e).re + ((Sweep.saddlePoint s - Sweep.hole) * e).re =
        3 / 4 * (s.re * e.re - s.im * e.im) := by
      simp [Sweep.saddlePoint, Sweep.saddle, Sweep.hole]
      ring
    rw [hsum]
    refine mul_pos (by norm_num) ?_
    have hre : s.re * e.re = |sin (2 * π * q.1)| * hg.rootRe q := by
      rw [hS.1, hs]
      rcases lt_trichotomy (sin (2 * π * q.1)) 0 with h | h | h <;>
        simp [IsSaddleProfile.fullSheet, IsSaddleProfile.sheet, h, Real.sign_of_neg,
          Real.sign_of_pos, abs_of_neg, abs_of_pos] <;> ring
    have him : s.im * e.im = -(|cos (2 * π * q.1)| * hg.rootIm q) := by
      rw [hS.2, hs]
      rcases lt_trichotomy (cos (2 * π * q.1)) 0 with h | h | h <;>
        simp [IsSaddleProfile.fullSheet, IsSaddleProfile.sheet, h, Real.sign_of_neg,
          Real.sign_of_pos, abs_of_neg, abs_of_pos] <;> ring
    rw [hre, him, sub_neg_eq_add]
    have h1 : 0 ≤ |sin (2 * π * q.1)| * hg.rootRe q := mul_nonneg (abs_nonneg _) (sqrt_nonneg _)
    have h2 : 0 ≤ |cos (2 * π * q.1)| * hg.rootIm q := mul_nonneg (abs_nonneg _) (sqrt_nonneg _)
    refine lt_of_le_of_ne (by linarith) fun h0 => hq ?_
    obtain ⟨σ, hσ, hσs⟩ := IsSaddleProfile.exists_sign q
    rw [← hg.mem_slits_iff hσ hσs, hg.sheet_eq_fullSheet hσ hσs hq]
    suffices hg.fullSheet q = 0 by simp [this]
    have hA : |sin (2 * π * q.1)| * hg.rootRe q = 0 := le_antisymm (by linarith) h1
    have hB : |cos (2 * π * q.1)| * hg.rootIm q = 0 := le_antisymm (by linarith) h2
    apply Complex.ext
    · rcases mul_eq_zero.1 hA with h | h
      · exact hg.re_fullSheet_eq_zero_iff.2 (abs_eq_zero.1 h)
      · simp [IsSaddleProfile.fullSheet, IsSaddleProfile.sheet, h]
    · rcases mul_eq_zero.1 hB with h | h
      · simp [IsSaddleProfile.fullSheet, IsSaddleProfile.sheet, abs_eq_zero.1 h]
      · simp [IsSaddleProfile.fullSheet, IsSaddleProfile.sheet, h]

theorem continuousOn_bottomLift : ContinuousOn (bottomLift (α := α) (β := β) hg) spotsᶜ := by
  intro z hz
  have hs : ContinuousAt (fun w => hg.fullSheet (liftPoint w)) z :=
    (hg.continuousAt_fullSheet (liftPoint_notMem hz)).comp (continuousAt_liftPoint hz)
  have hval : ContinuousAt (fun w : ℂ => Complex.arg (Sweep.saddlePoint (hg.fullSheet (liftPoint w))
      * Complex.exp ((-(2 * π * (w.re + 1 / 4)) : ℝ) * Complex.I))) z :=
    ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg
      (Or.inl (re_saddlePoint_fullSheet_pos hg (liftPoint_notMem hz))))
      ((continuousAt_const.add (continuousAt_const.mul hs)).mul (by fun_prop))
  exact ((continuousAt_const.mul ((Complex.continuous_re.continuousAt.add continuousAt_const).add
    (hval.div_const _))).sub (continuousAt_const.mul (continuousAt_liftPoint hz).snd))
    |>.continuousWithinAt

theorem bottomLift_add_int {z : ℂ} (hz : z ∉ spots) (m n : ℤ) :
    bottomLift (α := α) (β := β) hg (z + (m + n * Complex.I)) =
      bottomLift (α := α) (β := β) hg z + (α 0 * m - β 0 * n : ℤ) := by
  have he : Complex.exp ((-(2 * π * (z.re + m + 1 / 4)) : ℝ) * Complex.I) =
      Complex.exp ((-(2 * π * (z.re + 1 / 4)) : ℝ) * Complex.I) :=
    Complex.exp_eq_exp_iff_exists_int.2 ⟨-m, by push_cast; ring⟩
  rw [bottomLift, bottomLift, liftPoint_add_int hz, hg.fullSheet_add_int,
    show (z + (m + n * Complex.I)).re = z.re + m by simp, he]
  push_cast
  ring

include hε hε' in
theorem bottomWinding_levelChart {z : ℂ} (hz : z ∉ spots) :
    B.bottomWinding (B.levelChart hg z) =
      Circle.exp (2 * π * bottomLift (α := α) (β := β) hg z) := by
  have hd := inPants_fullSheet hε hε' hg hz
  have hpos := re_saddlePoint_fullSheet_pos hg (liftPoint_notMem hz)
  set w := Sweep.saddlePoint (hg.fullSheet (liftPoint z))
  set τ := 2 * π * (z.re + 1 / 4) with hτ
  have hw : w ≠ 0 := norm_pos_iff.1 (Sweep.pos_of_mem_domain hd).1
  have harg : Circle.exp (Complex.arg w) =
      Circle.exp (τ + Complex.arg (w * Complex.exp ((-τ : ℝ) * Complex.I))) := by
    rw [Circle.exp_add, exp_arg_mul hw (Complex.exp_ne_zero _), show (Complex.exp ((-τ : ℝ) *
      Complex.I)) = ((1 : ℝ) : ℂ) * Complex.exp ((-τ : ℝ) * Complex.I) by simp,
      exp_arg_of_pos one_pos, mul_left_comm, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
      mul_one]
  rw [levelChart, middlePoint, bottomWinding, B.onPants_pants (bottomAngle_periodic α β) _ hd,
    bottomAngle, sub_eq_add_neg, Circle.exp_add, exp_int_mul, harg, ← exp_int_mul,
    ← Circle.exp_add, bottomLift]
  congr 1
  rw [show (liftPoint z).1 = z.re from rfl] at *
  simp only [hτ, w]
  field_simp
  ring

/-- A two-sided neighbourhood of the bottom disc in the bottom side. -/
def collar : Set M :=
  B.pants '' {p | p.2 ∈ domain ∧ 0 < p.2.re ∧ p.2.re < 3 / 4 ∧ cos p.1 < 1 / 2}

/-- The side in the collar. -/
def collarSide : M → ℝ :=
  B.onPants (fun p => p.2.im) fun _ => 0

/-- The lift of the bottom winding on the collar, in the pants. -/
def collarAngle (α β : Fin 3 → ℤ) (p : ℝ × ℂ) : ℝ :=
  (α 0 * Complex.arg p.2 - β 0 * (Complex.arg (-(Circle.exp p.1 : ℂ)) + π)) / (2 * π)

/-- The lift of the bottom winding on the collar. -/
def collarLift : M → ℝ :=
  B.onPants (collarAngle α β) fun _ => 0

theorem collarAngle_periodic (α β : Fin 3 → ℤ) (φ : ℝ) (k : ℤ) (z : ℂ) :
    collarAngle α β (φ + k * (2 * π), z) = collarAngle α β (φ, z) := by
  simp only [collarAngle, Circle.periodic_exp.int_mul k φ]

theorem isOpen_collar : IsOpen B.collar :=
  B.isOpen_image_pants ((isOpen_domain.preimage continuous_snd).inter
    ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).inter
      ((isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const).inter
        (isOpen_lt (continuous_cos.comp continuous_fst) continuous_const)))) fun _ h => h.1

include hε hε' in
theorem bottomDisc_subset_collar : B.bottomDisc hg ⊆ B.collar := by
  rintro _ ⟨⟨ψ, a⟩, ⟨hψ, ha⟩, rfl⟩
  have ha1 : |a| < 1 := ha.trans_lt (bottomWidth_lt_one hg _)
  obtain ⟨h1, h2⟩ := abs_lt.1 ha1
  refine ⟨_, ⟨inPants_real ha1, ?_, ?_, ?_⟩, rfl⟩
  · simp only [saddlePoint_re, Complex.ofReal_re]; linarith
  · simp only [saddlePoint_re, Complex.ofReal_re]; linarith
  · show cos (2 * π * ψ) < 1 / 2
    linarith [cos_nonpos_of_mem hψ]

theorem continuousAt_collar {φ : ℝ} {z : ℂ} (hz : z ∈ domain) (hre : 0 < z.re)
    (hφ : cos φ < 1 / 2) :
    ContinuousAt B.collarSide (B.pants (φ, z)) ∧ ContinuousAt B.collarLift (B.pants (φ, z)) := by
  refine ⟨B.continuousAt_onPants (fun _ _ _ => rfl) hz (by fun_prop),
    B.continuousAt_onPants (collarAngle_periodic α β) hz ?_⟩
  have h1 : ContinuousAt (fun p : ℝ × ℂ => Complex.arg p.2) (φ, z) :=
    ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (Or.inl hre)) continuousAt_snd
  have h2 : ContinuousAt (fun p : ℝ × ℂ => Complex.arg (-(Circle.exp p.1 : ℂ))) (φ, z) := by
    refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg ?_) (by fun_prop)
    rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    by_cases hs : sin φ = 0
    · left
      rcases sin_eq_zero_iff_cos_eq.1 hs with hc | hc <;> linarith
    · exact Or.inr (neg_ne_zero.2 hs)
  exact ((continuousAt_const.mul h1).sub (continuousAt_const.mul
    (h2.add continuousAt_const))).div_const _

theorem exp_collarAngle (φ : ℝ) (z : ℂ) :
    Circle.exp (2 * π * collarAngle α β (φ, z)) = bottomAngle α β (φ, z) := by
  have h : Circle.exp (Complex.arg (-(Circle.exp φ : ℂ)) + π) = Circle.exp φ := by
    refine Circle.ext ?_
    rw [Circle.exp_add, Circle.coe_mul, coe_exp_arg (neg_ne_zero.2 (Circle.coe_ne_zero _)),
      norm_neg, Circle.norm_coe, Complex.ofReal_one, div_one, Circle.coe_exp (t := π),
      Complex.exp_pi_mul_I, mul_neg_one, neg_neg]
  rw [collarAngle, mul_div_cancel₀ _ two_pi_pos.ne', bottomAngle, sub_eq_add_neg,
    sub_eq_add_neg, ← neg_mul, ← neg_mul, ← Int.cast_neg, Circle.exp_add, Circle.exp_add,
    exp_int_mul (-β 0), exp_int_mul (-β 0), h]

include hε hε' in
/-- The side of a point of the chart near a spot is the sign of `cos (2π re)` there. -/
theorem eventually_collarSide {p : ℂ} (hp : p ∈ spots) (u : Circle) :
    ∀ᶠ q : ℝ × Circle in 𝓝[>] 0 ×ˢ 𝓝 u,
      0 < B.collarSide (B.levelChart hg (p + q.1 * q.2)) *
        (if p.re = ⌊p.re⌋ then 1 else -1) := by
  obtain ⟨⟨k, hk, hc⟩, -⟩ := cos_two_pi_of_mem_spots hp
  have hfloor : (if p.re = ⌊p.re⌋ then (1 : ℝ) else -1) = (-1 : ℝ) ^ k := by
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [if_pos (by rw [hk]; simp), (even_two_mul j).neg_one_zpow]
    · rw [if_neg fun h => ?_, (odd_two_mul_add_one j).neg_one_zpow]
      rw [hk] at h
      have h' : ((2 * j + 1 : ℤ) : ℝ) = ((2 * ⌊((2 * j + 1 : ℤ) : ℝ) / 2⌋ : ℤ) : ℝ) := by
        push_cast at h ⊢; linarith
      have := Int.cast_inj.1 h'
      omega
  have hpos : ∀ᶠ q : ℝ × Circle in 𝓝[>] 0 ×ˢ 𝓝 u, 0 < q.1 ∧ q.1 < 1 / 8 :=
    tendsto_fst.eventually (Ioo_mem_nhdsGT (by norm_num))
  filter_upwards [hpos] with q ⟨hq0, hq8⟩
  have hq : ‖(q.1 : ℂ) * q.2‖ = q.1 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have hδ : |((q.1 : ℂ) * q.2).re| ≤ q.1 := (Complex.abs_re_le_norm _).trans hq.le
  have hz : p + q.1 * q.2 ∉ spots := by
    rintro ⟨m, n, hm, hn⟩
    obtain ⟨m', n', hm', hn'⟩ := hp
    rw [Complex.add_re, hm'] at hm
    rw [Complex.add_im, hn'] at hn
    obtain ⟨h1, h2⟩ := abs_le.1 hδ
    obtain ⟨h3, h4⟩ := abs_le.1 ((Complex.abs_im_le_norm _).trans hq.le)
    have e1 : (m : ℝ) - m' < 1 ∧ -1 < (m : ℝ) - m' := ⟨by linarith, by linarith⟩
    have e2 : (n : ℝ) - n' < 1 ∧ -1 < (n : ℝ) - n' := ⟨by linarith, by linarith⟩
    have i1 : m - m' < 1 ∧ -1 < m - m' := ⟨by exact_mod_cast e1.1, by exact_mod_cast e1.2⟩
    have i2 : n - n' < 1 ∧ -1 < n - n' := ⟨by exact_mod_cast e2.1, by exact_mod_cast e2.2⟩
    obtain rfl : m = m' := by omega
    obtain rfl : n = n' := by omega
    have hz0 : (q.1 : ℂ) * q.2 = 0 := Complex.ext (by rw [Complex.zero_re]; linarith)
      (by rw [Complex.zero_im]; linarith)
    rw [hz0, norm_zero] at hq
    linarith
  set δ := ((q.1 : ℂ) * q.2).re
  obtain ⟨d1, d2⟩ := abs_le.1 hδ
  have hx : (liftPoint (p + q.1 * q.2)).1 = δ + k / 2 := by simp [liftPoint, hk, δ]; ring
  have hcos : 0 < cos (2 * π * δ) :=
    cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  have htrig := (IsSaddleProfile.trig_add_half δ k).2
  rw [← hx] at htrig
  have hne : cos (2 * π * (liftPoint (p + q.1 * q.2)).1) ≠ 0 := by
    rw [htrig]
    exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hcos.ne'
  have h := cos_mul_im_fullSheet_pos hg (liftPoint_notMem hz) hne
  rw [htrig] at h
  rw [hfloor, levelChart, middlePoint, collarSide,
    B.onPants_pants (fun _ _ _ => rfl) _ (inPants_fullSheet hε hε' hg hz)]
  simp only [Sweep.saddlePoint, Sweep.saddle, Complex.add_im, Complex.ofReal_im, zero_add,
    Complex.im_ofReal_mul]
  rcases Int.even_or_odd k with hk' | hk' <;> rw [hk'.neg_one_zpow] at h ⊢ <;> nlinarith

include hε hε' in
/-- **The winding of the bottom side, with its lift on a collar of the bottom disc.** -/
theorem exists_bottom_winding :
    ∃ (W : M → Circle) (ℓ : ℂ → ℝ) (N : Set M) (s m : M → ℝ),
      ContinuousOn W ((B.height ε ⁻¹' Iic midValue) \ B.bottomDisc hg) ∧ ContinuousOn ℓ spotsᶜ ∧
      (∀ z ∉ spots, W (B.levelChart hg z) = Circle.exp (2 * π * ℓ z)) ∧
      (∀ z ∉ spots, ∀ m n : ℤ, ℓ (z + (m + n * Complex.I)) = ℓ z + (α 0 * m - β 0 * n : ℤ)) ∧
      IsOpen N ∧ B.bottomDisc hg ⊆ N ∧ ContinuousOn s ((B.height ε ⁻¹' Iic midValue) ∩ N) ∧
      (∀ x ∈ (B.height ε ⁻¹' Iic midValue) ∩ N, s x = 0 ↔ x ∈ B.bottomDisc hg) ∧
      ContinuousOn m (((B.height ε ⁻¹' Iic midValue) ∩ N) \ B.bottomDisc hg) ∧
      (∀ x ∈ ((B.height ε ⁻¹' Iic midValue) ∩ N) \ B.bottomDisc hg,
        W x = Circle.exp (2 * π * m x)) ∧
      ∀ p ∈ spots, ∀ u : Circle, ∀ᶠ q : ℝ × Circle in 𝓝[>] 0 ×ˢ 𝓝 u,
        0 < s (B.levelChart hg (p + q.1 * q.2)) * (if p.re = ⌊p.re⌋ then 1 else -1) := by
  refine ⟨B.bottomWinding, bottomLift (α := α) (β := β) hg, B.collar, B.collarSide, B.collarLift,
    B.continuousOn_bottomWinding.mono sdiff_subset, continuousOn_bottomLift hg,
    fun z hz => B.bottomWinding_levelChart hε hε' hg hz, fun z hz => bottomLift_add_int hg hz,
    B.isOpen_collar, B.bottomDisc_subset_collar hε hε' hg, ?_, ?_, ?_, ?_,
    fun p hp u => B.eventually_collarSide hε hε' hg hp u⟩
  · rintro _ ⟨-, ⟨⟨φ, z⟩, ⟨hz, h0, -, hφ⟩, rfl⟩⟩
    exact (B.continuousAt_collar hz h0 hφ).1.continuousWithinAt
  · rintro _ ⟨hA, ⟨⟨φ, z⟩, ⟨hz, h0, h34, -⟩, rfl⟩⟩
    obtain ⟨ψ, s, he, hs, -⟩ := B.exists_middlePoint (φ := φ) z
    have hd : InPants s := show Sweep.saddlePoint s ∈ domain from hs ▸ hz
    simp only at h0 h34 hA
    rw [← hs, saddlePoint_re] at h0 h34
    rw [collarSide, B.onPants_pants (fun _ _ _ => rfl) _ hz, ← he,
      B.mem_bottomDisc_iff hε hε' hg hd, ← hs]
    have him : (Sweep.saddlePoint s).im = 3 / 8 * s.im := by simp [Sweep.saddlePoint, Sweep.saddle]
    rw [← he] at hA
    show (Sweep.saddlePoint s).im = 0 ↔ _
    exact ⟨fun h => ⟨by linarith, abs_lt.2 ⟨by linarith, by linarith⟩, hA⟩,
      fun h => by rw [him, h.1, mul_zero]⟩
  · rintro _ ⟨⟨-, ⟨⟨φ, z⟩, ⟨hz, h0, -, hφ⟩, rfl⟩⟩, -⟩
    exact (B.continuousAt_collar hz h0 hφ).2.continuousWithinAt
  · rintro _ ⟨⟨-, ⟨⟨φ, z⟩, ⟨hz, -⟩, rfl⟩⟩, -⟩
    rw [bottomWinding, B.onPants_pants (bottomAngle_periodic α β) _ hz, collarLift,
      B.onPants_pants (collarAngle_periodic α β) _ hz, exp_collarAngle]

/-- The coordinate at the end of the part `i`. -/
def nearCoord (i : Fin 3) (z : ℂ) : ℂ :=
  if i = 1 then z else Sweep.hole - z

/-- The coordinate at the other inner end. -/
def farCoord (i : Fin 3) (z : ℂ) : ℂ :=
  if i = 1 then Sweep.hole - z else z

/-- The monotone degree-one map of the circle that is constant on the fibre coordinates of the top
disc. -/
def fibreStep (ψ : ℝ) : ℝ :=
  collapse 0 (ψ + 1 / 2) - 1

theorem fibreStep_add_int (ψ : ℝ) (k : ℤ) : fibreStep (ψ + k) = fibreStep ψ + k := by
  rw [fibreStep, fibreStep, add_right_comm, collapse_add_int]
  ring

/-- The fibre step is an integer on the top disc. -/
theorem exists_fibreStep_eq {ψ : ℝ} (h : 0 ≤ cos (2 * π * ψ)) : ∃ n : ℤ, fibreStep ψ = n := by
  obtain ⟨m, n, -, hn⟩ := (collapse_mem_spots_iff 0 (ψ + 1 / 2)).2 ⟨by simp, by
    rw [mul_add, show 2 * π * (1 / 2) = π by ring, cos_add_pi]; linarith⟩
  exact ⟨n - 1, by rw [fibreStep, show collapse 0 (ψ + 1 / 2) = n from hn]; push_cast; ring⟩

/-- Over a line `re = k/2` the fibre step is the floor of the height. -/
theorem fibreStep_eq_floor {x ψ : ℝ} (hx : sin (2 * π * x) = 0) (hψ : 0 < cos (2 * π * ψ)) :
    fibreStep ψ = ⌊collapse x ψ⌋ := by
  have hw : width x = 0 := abs_eq_zero.2 hx
  have hw0 : width 0 = 0 := by simp [width]
  obtain ⟨h1, h2⟩ := fract_sub_half_mem ψ
  set v := Int.fract ψ - 1 / 2 with hv
  have hv4 : v < -(1 / 4) ∨ 1 / 4 < v := by
    have := mt (cos_nonpos_iff ψ).2 hψ.not_ge
    rw [abs_le, not_and_or, not_le, not_le] at this
    exact this
  have hψe : ψ = ⌊ψ⌋ + 1 / 2 + v := by rw [hv, Int.fract]; ring
  rw [fibreStep, hψe, collapse_of_mem x ⌊ψ⌋ h1 h2, hw, stretch_zero_left]
  rcases hv4 with h | h
  · rw [show (⌊ψ⌋ : ℝ) + 1 / 2 + v + 1 / 2 = (⌊ψ⌋ : ℝ) + 1 / 2 + (v + 1 / 2) by ring,
      collapse_of_mem 0 ⌊ψ⌋ (by linarith) (by linarith), hw0, stretch_zero_left,
      clamp_of_mem (abs_le.2 ⟨by linarith, by linarith⟩), sub_self, mul_zero, add_zero,
      show clamp v = -(1 / 4) from max_eq_left (by rw [min_eq_right (by linarith)]; linarith),
      show ⌊(⌊ψ⌋ : ℝ) + 2 * (v - -(1 / 4))⌋ = ⌊ψ⌋ - 1 from
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩]
    push_cast
    ring
  · rw [show (⌊ψ⌋ : ℝ) + 1 / 2 + v + 1 / 2 = ((⌊ψ⌋ + 1 : ℤ) : ℝ) + 1 / 2 + (v - 1 / 2) by
        push_cast; ring,
      collapse_of_mem 0 _ (by linarith) (by linarith), hw0, stretch_zero_left,
      clamp_of_mem (abs_le.2 ⟨by linarith, by linarith⟩), sub_self, mul_zero, add_zero,
      show clamp v = 1 / 4 by rw [clamp, min_eq_left h.le, max_eq_right (by norm_num)],
      show ⌊(⌊ψ⌋ : ℝ) + 2 * (v - 1 / 4)⌋ = ⌊ψ⌋ from
        Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩]
    push_cast
    ring

/-- The winding of the part `i` in the pants. -/
def partAngle (α β : Fin 3 → ℤ) (i : Fin 3) (p : ℝ × ℂ) : Circle :=
  Circle.exp (α i * Complex.arg (nearCoord i p.2) + β i * p.1 +
    (1 - Sweep.innerCut (‖nearCoord i p.2‖ ^ 2)) * (α i * Complex.arg (farCoord i p.2) +
      β i * (2 * π * (fibreStep (p.1 / (2 * π)) - p.1 / (2 * π)))))

/-- The winding about the `i`th core. -/
def partWinding (i : Fin 3) : M → Circle :=
  B.onPants (partAngle α β i)
    (B.onCore i (fun t => Circle.exp ((if i = 1 then 0 else α i * π) - t)) 1)

theorem partAngle_periodic (α β : Fin 3 → ℤ) (i : Fin 3) (φ : ℝ) (k : ℤ) (z : ℂ) :
    partAngle α β i (φ + k * (2 * π), z) = partAngle α β i (φ, z) := by
  have h : (φ + k * (2 * π)) / (2 * π) = φ / (2 * π) + k := by field_simp
  simp only [partAngle, h, fibreStep_add_int]
  exact Circle.exp_eq_exp.2 ⟨β i * k, by push_cast; ring⟩

theorem continuousAt_partAngle {i : Fin 3} {p : ℝ × ℂ} (h0 : nearCoord i p.2 ≠ 0)
    (h1 : 0 < (farCoord i p.2).re) : ContinuousAt (partAngle α β i) p := by
  have hnear : Continuous (nearCoord i) := by unfold nearCoord; split_ifs <;> fun_prop
  have hfar : Continuous (farCoord i) := by unfold farCoord; split_ifs <;> fun_prop
  have hstep : Continuous fibreStep :=
    (continuous_collapse.comp (continuous_const.prodMk
      (continuous_id.add continuous_const))).sub continuous_const
  have hcut : Continuous Sweep.innerCut :=
    Real.smoothTransition.continuous.comp (by fun_prop)
  have heq : partAngle α β i = fun p : ℝ × ℂ =>
      Circle.exp (Complex.arg (nearCoord i p.2)) ^ α i * Circle.exp (β i * p.1 +
        (1 - Sweep.innerCut (‖nearCoord i p.2‖ ^ 2)) * (α i * Complex.arg (farCoord i p.2) +
          β i * (2 * π * (fibreStep (p.1 / (2 * π)) - p.1 / (2 * π))))) := by
    funext p
    rw [← exp_int_mul, ← Circle.exp_add]
    simp [partAngle, add_assoc]
  rw [heq]
  refine (((continuousAt_exp_arg h0).comp
    (f := fun p : ℝ × ℂ => nearCoord i p.2) (hnear.comp continuous_snd).continuousAt).zpow _).mul
    (Circle.exp.continuous.continuousAt.comp ?_)
  have harg : ContinuousAt (fun p : ℝ × ℂ => Complex.arg (farCoord i p.2)) p :=
    ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (Or.inl h1))
      (hfar.comp continuous_snd).continuousAt
  exact (continuous_const.mul continuous_fst).continuousAt.add
    ((continuous_const.sub (hcut.comp ((hnear.comp continuous_snd).norm.pow 2))).continuousAt.mul
      ((continuousAt_const.mul harg).add
        (continuous_const.mul (continuous_const.mul ((hstep.comp (continuous_fst.div_const _)).sub
          (continuous_fst.div_const _)))).continuousAt))

/-- Near its core the winding is the core coordinate reversed. -/
theorem partWinding_torus {i : Fin 3} (hi : i ≠ 0) (t : ℝ) {w : ℂ} (hw : ‖w‖ < 1 / 8) :
    B.partWinding i (B.torus i (t, w)) = Circle.exp ((if i = 1 then 0 else α i * π) - t) := by
  have hper : ∀ s (k : ℤ), Circle.exp ((if i = 1 then 0 else α i * π) - (s + k * (2 * π))) =
      Circle.exp ((if i = 1 then 0 else α i * π) - s) :=
    fun s k => Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [partWinding, onPants_core, B.onCore_core i hper]
  obtain ⟨u, θ, rfl⟩ : ∃ u θ : ℝ, w = Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) :=
    ⟨(Complex.log w).re, (Complex.log w).im, by rw [Complex.re_add_im, Complex.exp_log hw0]⟩
  rw [Complex.norm_exp] at hw
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hw
  obtain ⟨hρ, -⟩ := innerRadius_mem u
  have hρ16 : innerRadius u < 1 / 16 := by
    rw [innerRadius, div_lt_iff₀ (by positivity)]
    have : 1 ≤ √(2 * (1 + Real.exp u ^ 2)) := one_le_sqrt.2 (by nlinarith)
    linarith
  set χ := (β i : ℝ) * θ + (b i : ℝ) * t with hχ
  have hnear : nearCoord i (ring i u χ) = (innerRadius u : ℂ) *
      Complex.exp (((if i = 1 then 0 else π) - χ : ℝ) * Complex.I) := by
    fin_cases i
    · exact absurd rfl hi
    · simp [nearCoord, ring]
    · simp [nearCoord, ring, Sweep.hole, Complex.exp_sub, Complex.exp_pi_mul_I, sub_mul,
        Complex.exp_neg]
      ring
  have hκ : Sweep.innerCut (‖nearCoord i (ring i u χ)‖ ^ 2) = 1 := by
    rw [hnear, norm_mul_exp hρ.le]
    exact Sweep.innerCut_of_ge (by nlinarith)
  rw [B.torus_exp, partWinding, B.onPants_pants (partAngle_periodic α β i) _
    (ring_mem_domain _ _ _), partAngle, hκ, sub_self, zero_mul, add_zero, Circle.exp_add,
    exp_int_mul, hnear, exp_arg_of_pos hρ, ← exp_int_mul, ← Circle.exp_add]
  congr 1
  rw [mul_sub]
  have hdet : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast B.det i
  split_ifs <;> linear_combination -t * hdet

theorem farCoord_re_of_mem {i : Fin 3} (hi : i ≠ 0) {ψ : ℝ} {s : ℂ} (hd : InPants s)
    (h : B.middlePoint ψ s ∈ B.topPart ε i) : 0 < (farCoord i (Sweep.saddlePoint s)).re := by
  fin_cases i
  · exact absurd rfl hi
  · have := mt (B.mem_end_iff hd).2.2 h.2
    simp [farCoord, Sweep.hole, saddlePoint_re]
    linarith [not_lt.1 this]
  · have := mt (B.mem_end_iff hd).1.2 h.2
    simp [farCoord, saddlePoint_re]
    linarith [not_lt.1 this]

theorem continuousOn_partWinding {i : Fin 3} (hi : i ≠ 0) :
    ContinuousOn (B.partWinding i) (B.topPart ε i) := fun x => by
  refine B.forall_middlePoint_core (P := fun x => x ∈ B.topPart ε i →
    ContinuousWithinAt (B.partWinding i) (B.topPart ε i) x) (fun ψ s hd hx => ?_)
    (fun j t hx => ?_) x
  · refine (B.continuousAt_onPants (partAngle_periodic α β i) hd (continuousAt_partAngle ?_
      (B.farCoord_re_of_mem hi hd hx))).continuousWithinAt
    obtain ⟨h1, h2, -⟩ := Sweep.pos_of_mem_domain hd
    unfold nearCoord
    split_ifs
    · exact norm_pos_iff.1 h1
    · rw [norm_sub_rev] at h2
      exact norm_pos_iff.1 h2
  · have hj : j = i := by
      fin_cases i
      · exact absurd rfl hi
      all_goals
        obtain ⟨hA, hE⟩ := hx
        have := Sweep.potential_saddle_mem
        rw [mem_preimage, B.height_core, mem_Ici] at hA
      · have := mt (B.core_mem_end_iff j t).2.2 hE
        revert this hA
        fin_cases j <;> simp [coreValue]
        all_goals linarith [this.1]
      · have := mt (B.core_mem_end_iff j t).1.2 hE
        revert this hA
        fin_cases j <;> simp [coreValue]
        all_goals linarith [this.1]
    subst hj
    exact (B.continuousAt_core (G := fun t => Circle.exp ((if j = 1 then 0 else α j * π) - t))
      (Circle.exp.continuous.comp (continuous_const.sub continuous_id)) j t
      (by norm_num : (0 : ℝ) < 1 / 8) fun t w hw => B.partWinding_torus hi t hw).continuousWithinAt

/-- In the middle of the pants the winding is the sum of both angles. -/
theorem partAngle_middle {i : Fin 3} {φ : ℝ} {z : ℂ} (h0 : 1 / 8 ≤ ‖nearCoord i z‖)
    (h1 : farCoord i z ≠ 0) : partAngle α β i (φ, z) =
      Circle.exp (Complex.arg (z * (Sweep.hole - z))) ^ α i *
        Circle.exp (β i * (2 * π * fibreStep (φ / (2 * π)))) := by
  have hn : nearCoord i z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hprod : z * (Sweep.hole - z) = nearCoord i z * farCoord i z := by
    unfold nearCoord farCoord
    split_ifs <;> ring
  rw [partAngle, Sweep.innerCut_of_le (by nlinarith), sub_zero, one_mul, hprod,
    exp_arg_mul hn h1, mul_zpow, ← exp_int_mul, ← exp_int_mul, ← Circle.exp_add,
    ← Circle.exp_add]
  congr 1
  field_simp
  ring

include hε hε' in
theorem partWinding_topDisc {i : Fin 3} {x : M} (hx : x ∈ B.topDisc hg) :
    B.partWinding i x = 1 := by
  obtain ⟨⟨ψ, a⟩, ⟨hψ, ha⟩, rfl⟩ := hx
  have hd := inPants_of_le_topWidth hε hε' hg ha
  obtain ⟨h0, h1, -⟩ := Sweep.pos_of_mem_domain hd
  have hre := saddlePoint_re ((a : ℂ) * Complex.I)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, mul_one, sub_self, add_zero] at hre
  have h8 : 1 / 8 ≤ ‖nearCoord i (Sweep.saddlePoint ((a : ℂ) * Complex.I))‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    unfold nearCoord
    split_ifs <;> simp [Sweep.hole, hre] <;> norm_num
  have hfar : farCoord i (Sweep.saddlePoint ((a : ℂ) * Complex.I)) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    revert this
    unfold farCoord
    split_ifs <;> simp [Sweep.hole, hre]
    all_goals norm_num
  obtain ⟨n, hn⟩ := exists_fibreStep_eq (cos_nonneg_of_mem hψ)
  show B.partWinding i (B.middlePoint ψ _) = _
  rw [middlePoint, partWinding, B.onPants_pants (partAngle_periodic α β i) _ hd,
    partAngle_middle h8 hfar, saddlePoint_mul, one_sub_sq_imag, ← Complex.ofReal_mul,
    Complex.arg_ofReal_of_nonneg (by positivity), Circle.exp_zero, one_zpow, one_mul,
    show 2 * π * ψ / (2 * π) = ψ by field_simp, hn]
  exact Circle.exp_eq_one.2 ⟨β i * n, by push_cast; ring⟩

/-- The lift of the part winding on the strip `k`. -/
def stripLift (α β : Fin 3 → ℤ) (i : Fin 3) (k : ℤ) (z : ℂ) : ℝ :=
  α i * (2 * z.re - k) + β i * fibreStep (liftPoint z).2

include hε hε' in
theorem partWinding_levelChart (i : Fin 3) (k : ℤ) {z : ℂ} (hz : z ∉ spots) :
    B.partWinding i (B.levelChart hg z) = Circle.exp (2 * π * stripLift α β i k z) := by
  have hq := liftPoint_notMem hz
  have hd := inPants_fullSheet hε hε' hg hz
  obtain ⟨h0, h1, -⟩ := middle_of_mem_saddleSurface hε.le hε' (hg.fullSheet_mem hq)
  have h8 : 1 / 8 ≤ ‖nearCoord i (Sweep.saddlePoint (hg.fullSheet (liftPoint z)))‖ := by
    unfold nearCoord
    split_ifs
    · exact h0.le
    · rw [norm_sub_rev]; exact h1.le
  have hfar : farCoord i (Sweep.saddlePoint (hg.fullSheet (liftPoint z))) ≠ 0 := by
    unfold farCoord
    split_ifs
    · exact norm_pos_iff.1 (by rw [norm_sub_rev]; exact lt_trans (by norm_num) h1)
    · exact norm_pos_iff.1 (lt_trans (by norm_num) h0)
  obtain ⟨c, hc, hcs⟩ := one_sub_fullSheet_sq hg hq
  rw [levelChart, middlePoint, partWinding, B.onPants_pants (partAngle_periodic α β i) _ hd,
    partAngle_middle h8 hfar, saddlePoint_mul, hcs, ← mul_assoc, ← Complex.ofReal_mul,
    exp_arg_of_pos (by positivity), ← exp_int_mul, ← Circle.exp_add,
    show 2 * π * (liftPoint z).2 / (2 * π) = (liftPoint z).2 by field_simp]
  refine Circle.exp_eq_exp.2 ⟨α i * k, ?_⟩
  rw [stripLift, show (liftPoint z).1 = z.re from rfl]
  push_cast
  ring

theorem stripLift_ends (α β : Fin 3 → ℤ) (i : Fin 3) (k : ℤ) {z : ℂ} (hz : z ∉ spots) :
    (z.re = k / 2 → stripLift α β i k z = (β i * ⌊z.im⌋ : ℤ)) ∧
      (z.re = (k + 1) / 2 → stripLift α β i k z = (α i + β i * ⌊z.im⌋ : ℤ)) := by
  have key : ∀ j : ℤ, z.re = j / 2 → fibreStep (liftPoint z).2 = ⌊z.im⌋ := fun j hj => by
    have hsin : sin (2 * π * z.re) = 0 := abs_eq_zero.1 ((width_eq_zero_iff _).2 ⟨j, hj⟩)
    rw [fibreStep_eq_floor hsin (not_le.1 fun h => liftPoint_notMem hz ⟨hsin, h⟩),
      collapse_liftPoint]
  constructor <;> intro h
  · rw [stripLift, key k h, h]
    push_cast
    ring
  · rw [stripLift, key (k + 1) (by rw [h]; push_cast; ring), h]
    push_cast
    ring

include hε hε' in
/-- **The windings of the parts of the top side.** -/
theorem exists_part_winding {i : Fin 3} (hi : i ≠ 0) :
    ∃ W : M → Circle, ContinuousOn W (B.topPart ε i) ∧
      (∀ x ∈ B.topPart ε i ∩ B.topDisc hg, W x = 1) ∧ ∀ k : ℤ, stripPart k = i → ∃ ℓ : ℂ → ℝ,
        ContinuousOn ℓ (spotStrip k \ spots) ∧
        (∀ z ∈ spotStrip k \ spots,
          W (B.levelChart hg z) = Circle.exp (2 * π * ℓ z)) ∧
        ∀ z ∉ spots, (z.re = k / 2 → ℓ z = (β i * ⌊z.im⌋ : ℤ)) ∧
          (z.re = (k + 1) / 2 → ℓ z = (α i + β i * ⌊z.im⌋ : ℤ)) := by
  refine ⟨B.partWinding i, B.continuousOn_partWinding hi,
    fun x hx => B.partWinding_topDisc hε hε' hg hx.2, fun k _ => ⟨stripLift α β i k, ?_,
      fun z hz => B.partWinding_levelChart hε hε' hg i k hz.2,
      fun z hz => stripLift_ends α β i k hz⟩⟩
  intro z hz
  have hstep : Continuous fibreStep :=
    (continuous_collapse.comp (continuous_const.prodMk
      (continuous_id.add continuous_const))).sub continuous_const
  exact ((continuousAt_const.mul ((continuousAt_const.mul
    Complex.continuous_re.continuousAt).sub continuousAt_const)).add (continuousAt_const.mul
      (hstep.continuousAt.comp (continuousAt_liftPoint hz.2).snd))).continuousWithinAt

include hε hε' in
/-- The strips lie in their parts of the top side. -/
theorem image_spotStrip_subset (k : ℤ) :
    B.levelChart hg '' (spotStrip k \ spots) ⊆ B.topPart ε (stripPart k) := by
  rintro _ ⟨z, ⟨hs, hz⟩, rfl⟩
  have hmem : B.levelChart hg z ∈ B.height ε ⁻¹' Ici midValue :=
    le_of_eq (B.levelChart_mem hε hε' hg hz).1.symm
  have hd := inPants_fullSheet hε hε' hg hz
  have hsin : 0 ≤ (-1 : ℝ) ^ k * sin (2 * π * z.re) := by
    obtain ⟨h1, h2⟩ := hs
    have htr := (IsSaddleProfile.trig_add_half (z.re - k / 2) k).1
    rw [sub_add_cancel] at htr
    rw [htr, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), (Even.add_self k).neg_one_zpow,
      one_mul]
    exact sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  have hre : (-1 : ℝ) ^ k * (hg.fullSheet (liftPoint z)).re ≤ 0 := by
    have he : (hg.fullSheet (liftPoint z)).re =
        -(Real.sign (sin (2 * π * z.re)) * hg.rootRe (liftPoint z)) := by
      simp [IsSaddleProfile.fullSheet, IsSaddleProfile.sheet, liftPoint]
    have hP : 0 ≤ hg.rootRe (liftPoint z) := sqrt_nonneg _
    rw [he]
    rcases lt_trichotomy (sin (2 * π * z.re)) 0 with h | h | h
    · rw [Real.sign_of_neg h]
      rcases Int.even_or_odd k with h' | h' <;> rw [h'.neg_one_zpow] at hsin ⊢ <;> nlinarith
    · simp [h]
    · rw [Real.sign_of_pos h]
      rcases Int.even_or_odd k with h' | h' <;> rw [h'.neg_one_zpow] at hsin ⊢ <;> nlinarith
  rcases Int.even_or_odd k with h' | h' <;> rw [h'.neg_one_zpow] at hre
  · rw [stripPart, if_pos h']
    exact ⟨hmem, fun h => by linarith [(B.mem_end_iff hd).2.1 h]⟩
  · rw [stripPart, if_neg (Int.not_even_iff_odd.2 h')]
    exact ⟨hmem, fun h => by linarith [(B.mem_end_iff hd).1.1 h]⟩

end Manifold3.SeifertBlocks
