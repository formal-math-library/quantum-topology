/-
A chart of `SU(2)` around the identity and the family of representations of a free group that it
gives around a given one.
-/
import Canon.Lemmas.SU2Rep.SliceFrame
import Canon.Lemmas.SU2Rep.GenusTwoChart

/-!
# The family of representations of a free group around a given one

The map `x ↦ su2Curve x 1 = (1 + X) / √(1 + |x|²)`, where `X` is the matrix of `su(2)` with
coordinates `x`, is a chart of `SU(2)` around the identity: a bijection of `ℝ³` onto the matrices
with positive scalar part, with inverse `SU2Rep.su2Chart`.  Multiplying the images of the
letters under a tuple `A` by the chart gives a family `SU2Rep.wordFamily A x` of representations
of the free group, with parameter `x` in `(ℝ³)^ι`, which is `FreeGroup.lift A` at `x = 0`.

## Main results

* `SU2Rep.su2Chart_su2Curve`, `SU2Rep.su2Curve_su2Chart`: the chart and its inverse.
* `SU2Rep.contDiff_wordFamily`: the entries of the image of a word are smooth in the parameter.
* `SU2Rep.hasDerivAt_wordFamily_smul`: along the line through `0` with direction `ξ`, the image
  of a word `w` has velocity `v w * ρ w`, for the crossed homomorphism `v` with values `ξ` on
  the letters.
* `SU2Rep.genFamily_tupleChart`: the tuples near `A` are of the form `genFamily A x`.
* `SU2Rep.continuous_lift_apply`: the image of a word depends continuously on the tuple.
-/

open Matrix
open scoped ContDiff

namespace SU2Rep

/-! ### The chart of `SU(2)` around the identity -/

/-- The point of the chart with parameter `t • x` is the point of the curve at time `t`. -/
theorem su2Curve_smul (x : Fin 3 → ℝ) (t : ℝ) : su2Curve (t • x) 1 = su2Curve x t := by
  apply Subtype.ext
  rw [su2Curve_coe, su2Curve_coe]
  have h1 : curveFactor ((t • x) 0 ^ 2 + (t • x) 1 ^ 2 + (t • x) 2 ^ 2) 1 =
      curveFactor (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) t := by
    unfold curveFactor
    congr 2
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat] <;> ring

/-- The scalar part of a point of the chart. -/
theorem su2Curve_one_apply_zero_zero_re (x : Fin 3 → ℝ) :
    ((su2Curve x 1).1 0 0).re = curveFactor (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) 1 := by
  rw [su2Curve_coe]
  simp [su2Mat]

/-- The coordinates of the `su(2)`-part of a point of the chart. -/
theorem su2Coord_su2Curve_one (x : Fin 3 → ℝ) (t : Fin 3) :
    su2Coord (su2Curve x 1).1 t = curveFactor (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) 1 * x t := by
  rw [su2Curve_coe]
  fin_cases t <;> simp [su2Coord, su2Mat]

/-- The normalising factor is positive. -/
theorem curveFactor_pos {κ : ℝ} (hκ : 0 ≤ κ) (t : ℝ) : 0 < curveFactor κ t := by
  unfold curveFactor
  have : 0 < 1 + t ^ 2 * κ := by positivity
  positivity

/-- The inverse of the chart of `SU(2)` around the identity: a matrix with scalar part `r` and
`su(2)`-part of coordinates `u` is sent to `u / r`. -/
noncomputable def su2Chart (U : specialUnitaryGroup (Fin 2) ℂ) : Fin 3 → ℝ :=
  fun t => su2Coord U.1 t / (U.1 0 0).re

/-- The inverse chart recovers the parameter. -/
theorem su2Chart_su2Curve (x : Fin 3 → ℝ) : su2Chart (su2Curve x 1) = x := by
  funext t
  have h := curveFactor_pos (κ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) (by positivity) 1
  rw [su2Chart, su2Coord_su2Curve_one, su2Curve_one_apply_zero_zero_re]
  field_simp

/-- A matrix of `SU(2)` with positive scalar part is the point of the chart with parameter its
image under the inverse chart. -/
theorem su2Curve_su2Chart {U : specialUnitaryGroup (Fin 2) ℂ} (hU : 0 < (U.1 0 0).re) :
    su2Curve (su2Chart U) 1 = U := by
  apply Subtype.ext
  have hsq := re_sq_add_su2Coord_sq U
  set r := (U.1 0 0).re with hr
  have hr0 : r ≠ 0 := hU.ne'
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
  have hκ : su2Chart U 0 ^ 2 + su2Chart U 1 ^ 2 + su2Chart U 2 ^ 2 = (r⁻¹) ^ 2 - 1 := by
    simp only [su2Chart, ← hr]
    field_simp
    linarith
  have hf : curveFactor (su2Chart U 0 ^ 2 + su2Chart U 1 ^ 2 + su2Chart U 2 ^ 2) 1 = r := by
    rw [hκ]
    unfold curveFactor
    have : (1 : ℝ) + 1 ^ 2 * (r⁻¹ ^ 2 - 1) = r⁻¹ ^ 2 := by ring
    rw [this, Real.sqrt_sq (inv_nonneg.2 hU.le), inv_inv]
  rw [su2Curve_coe, hf]
  conv_rhs => rw [coe_eq_smul_one_add U]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat, su2Chart, ← hr] <;> field_simp

/-- The chart at the parameter `0` is the identity. -/
theorem su2Curve_zero_left (t : ℝ) : su2Curve 0 t = 1 := by
  have h := su2Curve_smul 0 t
  have h0 := su2Curve_smul 0 0
  rw [smul_zero] at h h0
  rw [← h, h0, su2Curve_zero]

/-! ### Smoothness of the chart -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The entries of `su2Mat` of three smooth functions are smooth. -/
theorem contDiff_su2Mat_apply {a b c : E → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (p q : Fin 2) :
    ContDiff ℝ ∞ (fun y => su2Mat (a y) (b y) (c y) p q) := by
  have hA : ContDiff ℝ ∞ (fun y => ((a y : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp ha
  have hB : ContDiff ℝ ∞ (fun y => ((b y : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hb
  have hC : ContDiff ℝ ∞ (fun y => ((c y : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hc
  fin_cases p <;> fin_cases q
  · exact hA.mul contDiff_const
  · exact hB.add (hC.mul contDiff_const)
  · exact hB.neg.add (hC.mul contDiff_const)
  · exact (hA.mul contDiff_const).neg

/-- The entries of the chart of `SU(2)`, composed with a smooth map, are smooth. -/
theorem contDiff_su2Curve_one_comp {v : E → Fin 3 → ℝ} (hv : ContDiff ℝ ∞ v) (p q : Fin 2) :
    ContDiff ℝ ∞ (fun y => (su2Curve (v y) 1).1 p q) := by
  have h0 : ContDiff ℝ ∞ (fun y => v y 0) := contDiff_pi.1 hv 0
  have h1 : ContDiff ℝ ∞ (fun y => v y 1) := contDiff_pi.1 hv 1
  have h2 : ContDiff ℝ ∞ (fun y => v y 2) := contDiff_pi.1 hv 2
  have hκ : ContDiff ℝ ∞ (fun y => 1 + 1 ^ 2 * (v y 0 ^ 2 + v y 1 ^ 2 + v y 2 ^ 2)) :=
    contDiff_const.add (contDiff_const.mul (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)))
  have hpos : ∀ y, 0 < 1 + 1 ^ 2 * (v y 0 ^ 2 + v y 1 ^ 2 + v y 2 ^ 2) := fun y => by positivity
  have hf : ContDiff ℝ ∞ (fun y => curveFactor (v y 0 ^ 2 + v y 1 ^ 2 + v y 2 ^ 2) 1) := by
    unfold curveFactor
    exact (hκ.sqrt fun y => (hpos y).ne').inv fun y => (Real.sqrt_pos.2 (hpos y)).ne'
  have hF : ContDiff ℝ ∞
      (fun y => ((curveFactor (v y 0 ^ 2 + v y 1 ^ 2 + v y 2 ^ 2) 1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hf
  have e : (fun y => (su2Curve (v y) 1).1 p q) = fun y =>
      ((curveFactor (v y 0 ^ 2 + v y 1 ^ 2 + v y 2 ^ 2) 1 : ℝ) : ℂ) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) p q + su2Mat (v y 0) (v y 1) (v y 2) p q) := by
    funext y
    rw [su2Curve_coe]
    simp
  rw [e]
  exact hF.mul (contDiff_const.add (contDiff_su2Mat_apply h0 h1 h2 p q))

end Smooth

/-! ### The family of representations -/

section Family

variable {ι : Type*}

/-- The tuple of matrices of `SU(2)` with parameter `x` around the tuple `A`: the letter `k` is
sent to the product of the point of the chart with parameter `x k` and of `A k`. -/
noncomputable def genFamily (A : ι → specialUnitaryGroup (Fin 2) ℂ) (x : ι × Fin 3 → ℝ) :
    ι → specialUnitaryGroup (Fin 2) ℂ :=
  fun k => su2Curve (fun t => x (k, t)) 1 * A k

/-- The representation of the free group with parameter `x` around the tuple `A`. -/
noncomputable def wordFamily (A : ι → specialUnitaryGroup (Fin 2) ℂ) (x : ι × Fin 3 → ℝ) :
    FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ :=
  FreeGroup.lift (genFamily A x)

/-- The word family on a letter `k`: the curve with coordinates `x (k, ·)` at time `1`, times
`A k`. -/
theorem wordFamily_of (A : ι → specialUnitaryGroup (Fin 2) ℂ) (x : ι × Fin 3 → ℝ) (k : ι) :
    wordFamily A x (FreeGroup.of k) = su2Curve (fun t => x (k, t)) 1 * A k := by
  simp [wordFamily, genFamily]

/-- At the parameter `0` the family is the representation with the tuple `A`. -/
theorem genFamily_zero (A : ι → specialUnitaryGroup (Fin 2) ℂ) : genFamily A 0 = A := by
  funext k
  have h : (fun t : Fin 3 => (0 : ι × Fin 3 → ℝ) (k, t)) = 0 := rfl
  rw [genFamily, h, su2Curve_zero_left, one_mul]

/-- Along the line through `0` with direction `ξ`, the family around the tuple of a
representation `ρ` is the deformation of `ρ` along the crossed homomorphism with values `ξ` on
the letters. -/
theorem wordFamily_smul (ρ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ)
    (ξ : ι × Fin 3 → ℝ) (t : ℝ) :
    wordFamily (fun k => ρ (FreeGroup.of k)) (t • ξ) =
      deform ρ (freeCocycle ρ (su2Family ι ξ)) t := by
  apply FreeGroup.ext_hom
  intro k
  rw [wordFamily_of]
  simp only [deform, FreeGroup.lift_apply_of, freeCocycle_of, su2Family_apply, su2Coord_su2Mat]
  have h1 : (fun s : Fin 3 => (t • ξ) (k, s)) = t • fun s : Fin 3 => ξ (k, s) := rfl
  have h2 : (fun s : Fin 3 => ξ (k, s)) = ![ξ (k, 0), ξ (k, 1), ξ (k, 2)] := by
    funext s
    fin_cases s <;> rfl
  rw [h1, su2Curve_smul, h2]

/-- Along the line through `0` with direction `ξ`, the entries of the image of a word `w` have
the entries of `v w * ρ w` as derivatives at `0`, where `v` is the crossed homomorphism with
values `ξ` on the letters. -/
theorem hasDerivAt_wordFamily_smul (ρ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ)
    (ξ : ι × Fin 3 → ℝ) (w : FreeGroup ι) (p q : Fin 2) :
    HasDerivAt (fun t : ℝ => (wordFamily (fun k => ρ (FreeGroup.of k)) (t • ξ) w).1 p q)
      ((freeCocycle ρ (su2Family ι ξ) w * (ρ w).1) p q) 0 := by
  simp only [wordFamily_smul]
  exact hasDerivAt_deform (freeCocycle_mem_cocycles ρ (su2Family_mem ξ)) w p q

/-- The family around a conjugate tuple: conjugating the tuple `genFamily A x` by `h` gives the
representation conjugate by `h`. -/
theorem lift_conj (B : ι → specialUnitaryGroup (Fin 2) ℂ) (h : specialUnitaryGroup (Fin 2) ℂ)
    (w : FreeGroup ι) :
    FreeGroup.lift (fun k => h * B k * h⁻¹) w = h * FreeGroup.lift B w * h⁻¹ := by
  have e : FreeGroup.lift (fun k => h * B k * h⁻¹) =
      (MulAut.conj h).toMonoidHom.comp (FreeGroup.lift B) := by
    apply FreeGroup.ext_hom
    intro k
    simp
  rw [e]
  rfl

/-- The image of a word depends continuously on the tuple. -/
theorem continuous_lift_apply (w : FreeGroup ι) :
    Continuous fun B : ι → specialUnitaryGroup (Fin 2) ℂ => FreeGroup.lift B w := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    simp only [map_one]
    exact continuous_const
  | of k =>
    simp only [FreeGroup.lift_apply_of]
    exact continuous_apply k
  | inv_of k ih =>
    simp only [map_inv]
    exact continuous_inv_su2.comp ih
  | mul v w hv hw =>
    simp only [map_mul]
    exact hv.mul hw

/-- The entries of the image of a word under the family are smooth functions of the
parameter. -/
theorem contDiff_wordFamily [Fintype ι] (A : ι → specialUnitaryGroup (Fin 2) ℂ) (w : FreeGroup ι)
    (p q : Fin 2) : ContDiff ℝ ∞ (fun x : ι × Fin 3 → ℝ => (wordFamily A x w).1 p q) := by
  rw [← contDiffOn_univ]
  induction w using FreeGroup.induction_on generalizing p q with
  | C1 =>
    simp only [map_one]
    exact contDiffOn_const
  | of k =>
    simp only [wordFamily_of]
    refine contDiffOn_su2_mul (fun p q => ?_) (fun p q => contDiffOn_const) p q
    have hv : ContDiff ℝ ∞ (fun x : ι × Fin 3 → ℝ => fun t : Fin 3 => x (k, t)) :=
      contDiff_pi.2 fun t => contDiff_apply ℝ ℝ (k, t)
    exact (contDiff_su2Curve_one_comp hv p q).contDiffOn
  | inv_of k ih =>
    simp only [map_inv]
    exact contDiffOn_su2_inv ih p q
  | mul v w hv hw =>
    simp only [map_mul]
    exact contDiffOn_su2_mul hv hw p q

/-- The parameter of a tuple near `A`: the letter `k` has the image of `B k * (A k)⁻¹` under the
inverse chart as parameter. -/
noncomputable def tupleChart (A B : ι → specialUnitaryGroup (Fin 2) ℂ) : ι × Fin 3 → ℝ :=
  fun p => su2Chart (B p.1 * (A p.1)⁻¹) p.2

/-- The parameter of the tuple `genFamily A x` is `x`. -/
theorem tupleChart_genFamily (A : ι → specialUnitaryGroup (Fin 2) ℂ) (x : ι × Fin 3 → ℝ) :
    tupleChart A (genFamily A x) = x := by
  funext p
  rw [tupleChart, genFamily, mul_inv_cancel_right, su2Chart_su2Curve]

/-- A tuple `B` such that every `B k * (A k)⁻¹` has positive scalar part is the tuple of the
family around `A` with parameter `tupleChart A B`. -/
theorem genFamily_tupleChart (A : ι → specialUnitaryGroup (Fin 2) ℂ)
    {B : ι → specialUnitaryGroup (Fin 2) ℂ} (hB : ∀ k, 0 < ((B k * (A k)⁻¹).1 0 0).re) :
    genFamily A (tupleChart A B) = B := by
  funext k
  have h : (fun t : Fin 3 => tupleChart A B (k, t)) = su2Chart (B k * (A k)⁻¹) := rfl
  rw [genFamily, h, su2Curve_su2Chart (hB k), inv_mul_cancel_right]

/-- The parameter of a tuple depends continuously on the tuple, where the scalar parts are
positive. -/
theorem continuousOn_tupleChart (A : ι → specialUnitaryGroup (Fin 2) ℂ) :
    ContinuousOn (tupleChart A)
      {B : ι → specialUnitaryGroup (Fin 2) ℂ | ∀ k, 0 < ((B k * (A k)⁻¹).1 0 0).re} := by
  refine continuousOn_pi.2 fun p => ?_
  have hU : Continuous fun B : ι → specialUnitaryGroup (Fin 2) ℂ => (B p.1 * (A p.1)⁻¹).1 :=
    continuous_subtype_val.comp ((continuous_apply p.1).mul continuous_const)
  have hentry : ∀ i j : Fin 2, Continuous
      fun B : ι → specialUnitaryGroup (Fin 2) ℂ => (B p.1 * (A p.1)⁻¹).1 i j :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp hU)
  have hnum : Continuous
      fun B : ι → specialUnitaryGroup (Fin 2) ℂ => su2Coord (B p.1 * (A p.1)⁻¹).1 p.2 := by
    have h3 : Continuous
        fun B : ι → specialUnitaryGroup (Fin 2) ℂ => su2Coord (B p.1 * (A p.1)⁻¹).1 := by
      refine continuous_pi fun t => ?_
      fin_cases t
      · exact Complex.continuous_im.comp (hentry 0 0)
      · exact Complex.continuous_re.comp (hentry 0 1)
      · exact Complex.continuous_im.comp (hentry 0 1)
    exact (continuous_apply p.2).comp h3
  have hden : Continuous
      fun B : ι → specialUnitaryGroup (Fin 2) ℂ => ((B p.1 * (A p.1)⁻¹).1 0 0).re :=
    Complex.continuous_re.comp (hentry 0 0)
  exact hnum.continuousOn.div hden.continuousOn fun B hB => (hB p.1).ne'

/-- The set of tuples near `A` on which the parameter is defined is open. -/
theorem isOpen_setOf_forall_re_pos [Finite ι] (A : ι → specialUnitaryGroup (Fin 2) ℂ) :
    IsOpen {B : ι → specialUnitaryGroup (Fin 2) ℂ | ∀ k, 0 < ((B k * (A k)⁻¹).1 0 0).re} := by
  have h : {B : ι → specialUnitaryGroup (Fin 2) ℂ | ∀ k, 0 < ((B k * (A k)⁻¹).1 0 0).re} =
      ⋂ k, {B : ι → specialUnitaryGroup (Fin 2) ℂ | 0 < ((B k * (A k)⁻¹).1 0 0).re} := by
    ext B
    simp
  rw [h]
  refine isOpen_iInter_of_finite fun k => ?_
  have hU : Continuous fun B : ι → specialUnitaryGroup (Fin 2) ℂ => (B k * (A k)⁻¹).1 :=
    continuous_subtype_val.comp ((continuous_apply k).mul continuous_const)
  have hc : Continuous
      fun B : ι → specialUnitaryGroup (Fin 2) ℂ => ((B k * (A k)⁻¹).1 0 0).re :=
    Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 0).comp hU))
  exact isOpen_lt continuous_const hc

end Family

end SU2Rep
