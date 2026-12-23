import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Degree of maps of the three-cube that move in a one-parameter family

Regard `ℝ⁴` as `ℝ × ℝ³`, time and space. Given a `C²` map `V : ℝ⁴ → ℝ³` and a weight `φ` on `ℝ³`,
pull the closed form `φ dx₀ dx₁ dx₂` back along `V`. Its coefficients are the signed `3 × 3` minors
of the Jacobian of `V` times `φ ∘ V`, and they make up a divergence-free vector field, `field V φ`.
Suppose `φ ∘ V` is zero on the side of the box `[0, 1] × [-1, 1]³`. Then the time component has the
same integral over both ends of the box, by the divergence theorem (`integral_top_eq_bottom`).

When `φ` is a bump at the origin (`bump`), the integral measures the local degree of a slice there.
Two tools extend the argument to families that are only continuous: smooth maps approximate them
uniformly (`exists_smooth_near`), and the space coordinates of `ℝ⁴` retract on the cube
(`cubePoint`).
-/

noncomputable section

open Set Function MeasureTheory

namespace KauffmanBracketSanity

namespace Degree3

open Matrix

/-! ### Determinants and minors -/

/-- The differential of the determinant at `A`, evaluated on `B`: sum over the columns of the
determinant of `A` with that one column taken from `B`. -/
def ddet (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ℝ :=
  ∑ c, det (A.updateCol c (B.col c))

/-- Along a differentiable path of matrices, the determinant has derivative `ddet`. -/
theorem hasDerivAt_det {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {M' : Matrix (Fin 3) (Fin 3) ℝ} {s : ℝ}
    (entry : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) s) :
    HasDerivAt (fun t => (M t).det)
      (ddet (M s) M') s := by
  -- the product rule for the term of a single permutation
  have leibniz : ∀ σ : Equiv.Perm (Fin 3), HasDerivAt (fun t => ∏ r, M t (σ r) r)
      (∑ l, ∏ r, (M s).updateCol l (M'.col l) (σ r) r) s := by
    intro σ
    refine (HasDerivAt.fun_finsetProd fun r _ => entry (σ r) r).congr_deriv ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_eq_mul, mul_comm,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), updateCol_self]
    refine congrArg _ (Finset.prod_congr rfl fun r hr => ?_)
    exact Eq.symm (updateCol_ne (Finset.ne_of_mem_erase hr))
  simp only [ddet, det_apply']
  rw [Finset.sum_comm]
  apply HasDerivAt.fun_sum
  intro σ _
  refine HasDerivAt.congr_deriv ((leibniz σ).const_mul _) ?_
  rw [Finset.mul_sum]

/-- Delete column `j` of a `3 × 4` array to get a square matrix. -/
def minor (D : Fin 3 → Fin 4 → ℝ) (j : Fin 4) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  of fun r c => D r (j.succAbove c)

/-- The pointwise identity behind the vanishing divergence. Here `D` stands for the first
derivatives of a map and `H` for its second derivatives, which are symmetric; `g` and `w` stand for
the differential and the value of a function on the target. The derivatives of the weighted minors
then have alternating sum zero. -/
theorem div_identity (D : Fin 3 → Fin 4 → ℝ)
    (H : Fin 3 → Fin 4 → Fin 4 → ℝ)
    (swap : ∀ r i j, H r i j = H r j i)
    (g : Fin 3 → ℝ) (w : ℝ) :
    ∑ j : Fin 4, (-1) ^ (j : ℕ) *
      ((∑ r, g r * D r j) * (minor D j).det +
        w * ddet (minor D j)
          (of fun r c => H r (j.succAbove c) j)) = 0 := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, ddet, minor,
    det_fin_three, updateCol_apply, col_apply, of_apply]
  simp [Fin.succAbove, Fin.lt_def]
  -- put the two differentiation indices in increasing order
  have swap₁₀ := fun r => swap r 1 0
  have swap₂₀ := fun r => swap r 2 0
  have swap₂₁ := fun r => swap r 2 1
  have swap₃₀ := fun r => swap r 3 0
  have swap₃₁ := fun r => swap r 3 1
  have swap₃₂ := fun r => swap r 3 2
  simp only [swap₁₀, swap₂₀, swap₂₁, swap₃₀, swap₃₁, swap₃₂]
  ring

/-! ### The pulled-back form as a vector field -/

/-- The partial derivatives of a map `ℝ⁴ → ℝ³`, as a `3 × 4` array. -/
def jac (F : (Fin 4 → ℝ) → Fin 3 → ℝ)
    (pt : Fin 4 → ℝ) :
    Fin 3 → Fin 4 → ℝ := fun r c =>
  fderiv ℝ F pt (Pi.single c 1) r

/-- Component `j` is the minor of the Jacobian of `F` without column `j`, with its sign and with
weight `w ∘ F`. -/
def field (F : (Fin 4 → ℝ) → Fin 3 → ℝ)
    (w : (Fin 3 → ℝ) → ℝ) (j : Fin 4)
    (pt : Fin 4 → ℝ) : ℝ :=
  (-1) ^ (j : ℕ) *
    (w (F pt) * (minor (jac F pt) j).det)

variable {V : (Fin 4 → ℝ) → Fin 3 → ℝ}
variable {φ : (Fin 3 → ℝ) → ℝ}

/-- For a `C²` map each Jacobian entry has a differential, read off from the second derivative of
the map. -/
theorem hasFDerivAt_jac (smooth : ContDiff ℝ 2 V)
    (pt : Fin 4 → ℝ) (r : Fin 3) (c : Fin 4) :
    HasFDerivAt (fun z => jac V z r c)
      (((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 3 => ℝ) r).comp
        (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ)
          (Pi.single c (1 : ℝ)))).comp
        (fderiv ℝ (fderiv ℝ V) pt)) pt := by
  let readOff := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) r).comp
    (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ)
      (Pi.single c (1 : ℝ) : Fin 4 → ℝ))
  have once : ContDiff ℝ 1 (fderiv ℝ V) := smooth.fderiv_right (by norm_num)
  have twice := (once.differentiable one_ne_zero pt).hasFDerivAt
  exact readOff.hasFDerivAt.comp pt twice

/-- Every component of the field is differentiable. -/
theorem differentiable_field (smooth : ContDiff ℝ 2 V)
    (weight : ContDiff ℝ 1 φ) (j : Fin 4) :
    Differentiable ℝ (field V φ j) := by
  have entries : ∀ r c, Differentiable ℝ fun z => jac V z r c := by
    intro r c z
    exact HasFDerivAt.differentiableAt (hasFDerivAt_jac smooth z r c)
  have minors : Differentiable ℝ fun z => (minor (jac V z) j).det := by
    simp only [minor, of_apply, det_fin_three]
    fun_prop
  have outside := weight.differentiable one_ne_zero
  have inside := smooth.differentiable two_ne_zero
  have weighted : Differentiable ℝ fun z => φ (V z) := outside.comp inside
  show Differentiable ℝ fun z =>
    (-1 : ℝ) ^ (j : ℕ) * (φ (V z) * (minor (jac V z) j).det)
  exact (weighted.mul minors).const_mul _

/-- The summand of the divergence that belongs to index `j`, computed by the product rule. -/
theorem fderiv_field_apply (smooth : ContDiff ℝ 2 V)
    (weight : ContDiff ℝ 1 φ) (j : Fin 4) (pt : Fin 4 → ℝ) :
    fderiv ℝ (field V φ j) pt (Pi.single j 1) =
      (-1) ^ (j : ℕ) *
        ((∑ r, fderiv ℝ φ (V pt) (Pi.single r 1) * jac V pt r j) *
            (minor (jac V pt) j).det +
          φ (V pt) * ddet (minor (jac V pt) j)
            (of fun r c => fderiv ℝ (fderiv ℝ V) pt
              (Pi.single j 1) (Pi.single (j.succAbove c) 1) r)) := by
  set axis : Fin 4 → ℝ := Pi.single j 1
  -- the image of the axis vector, in coordinates of the target
  have expand : fderiv ℝ V pt axis = ∑ r, jac V pt r j • (Pi.single r 1 : Fin 3 → ℝ) := by
    ext m
    simp [Pi.single_apply, Finset.sum_apply, jac, axis]
  -- the two factors, differentiated along the line through `pt`
  have minorRule := hasDerivAt_det (s := 0)
    (M := fun t : ℝ => minor (jac V (pt + t • axis)) j)
    (M' := of fun r c =>
      fderiv ℝ (fderiv ℝ V) pt axis (Pi.single (j.succAbove c) 1) r)
    fun r c => HasFDerivAt.hasLineDerivAt
      (hasFDerivAt_jac smooth pt r (j.succAbove c)) axis
  have outside := (weight.differentiable one_ne_zero (V pt)).hasFDerivAt
  have inside := (smooth.differentiable two_ne_zero pt).hasFDerivAt
  have weightRule := HasFDerivAt.hasLineDerivAt (outside.comp pt inside) axis
  have productRule := (weightRule.mul minorRule).const_mul ((-1 : ℝ) ^ (j : ℕ))
  have total := HasFDerivAt.hasLineDerivAt
    (differentiable_field smooth weight j pt).hasFDerivAt axis
  rw [total.unique productRule]
  simp only [Function.comp_apply, zero_smul, add_zero, ContinuousLinearMap.comp_apply, expand,
    map_sum, map_smul, smul_eq_mul, mul_comm (fderiv ℝ φ _ _)]

/-- The divergence of the field is zero everywhere. -/
theorem divergence_field (smooth : ContDiff ℝ 2 V)
    (weight : ContDiff ℝ 1 φ) (pt : Fin 4 → ℝ) :
    ∑ j, fderiv ℝ (field V φ j) pt
      (Pi.single j 1) = 0 := by
  have mixed := (smooth.contDiffAt (x := pt)).isSymmSndFDerivAt (by simp)
  refine (Finset.sum_congr rfl fun j _ => fderiv_field_apply smooth weight j pt).trans ?_
  exact div_identity (jac V pt)
    (fun r a b => fderiv ℝ (fderiv ℝ V) pt
      (Pi.single b 1) (Pi.single a 1) r)
    (fun r _ _ => congrFun (mixed _ _) r) _ _

/-- The least corner of `[0, 1] × [-1, 1]³`. The greatest corner is the constant `1`. -/
def lo4 :
    Fin 4 → ℝ :=
  Fin.cons 0 (-1)

/-- Take a point of a face of the box and insert an admissible value for the missing coordinate:
the result is in the box. -/
theorem insertNth_mem_box (j : Fin 4) (t : ℝ)
    (ht : lo4 j ≤ t ∧ t ≤ 1) (p : Fin 3 → ℝ)
    (hp : p ∈ Icc (lo4 ∘ j.succAbove)
      ((1 : Fin 4 → ℝ) ∘ j.succAbove)) :
    Fin.insertNth j t p ∈ Icc lo4 1 := by
  refine ⟨Fin.le_insertNth_iff.mpr ?_, Fin.insertNth_le_iff.mpr ?_⟩
  exacts [⟨ht.1, hp.1⟩, ⟨ht.2, hp.2⟩]

/-- The time component of the field has equal integrals over the ends of the box, provided that
`φ ∘ V` is zero on the side. -/
theorem integral_top_eq_bottom (smooth : ContDiff ℝ 2 V)
    (weight : ContDiff ℝ 1 φ)
    (quiet : ∀ z ∈ Icc lo4 1, ∀ r : Fin 3,
      z r.succ = -1 ∨ z r.succ = 1 → φ (V z) = 0) :
    ∫ p in Icc (-1 : Fin 3 → ℝ) 1,
        field V φ 0 (Fin.insertNth 0 1 p) =
      ∫ p in Icc (-1 : Fin 3 → ℝ) 1,
        field V φ 0 (Fin.insertNth 0 0 p) := by
  -- the faces across the space axes contribute nothing
  have sides : ∀ (r : Fin 3) (t : ℝ), (t = -1 ∨ t = 1) →
      ∫ p in Icc (lo4 ∘ r.succ.succAbove)
          ((1 : Fin 4 → ℝ) ∘ r.succ.succAbove),
        field V φ r.succ (Fin.insertNth r.succ t p) = 0 := by
    intro r t ht
    have bounds : lo4 r.succ ≤ t ∧ t ≤ 1 := by
      rcases ht with rfl | rfl <;> norm_num [lo4]
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
    have vanish := quiet _ (insertNth_mem_box r.succ t bounds p hp) r (by simpa using ht)
    simp [field, vanish]
  have corners : lo4 ≤ 1 := Fin.cases zero_le_one fun _ => by simp [lo4]
  have regular := differentiable_field smooth weight
  have free := divergence_field smooth weight
  have balance := integral_divergence_of_hasFDerivAt_off_countable' lo4 1 corners (field V φ)
    (fun j z => fderiv ℝ (field V φ j) z)
    ∅ countable_empty
    (fun j => (regular j).continuous.continuousOn)
    (fun z _ j => (regular j z).hasFDerivAt)
    (by
      simp only [free]
      exact integrableOn_zero)
  simp only [free, integral_zero] at balance
  have top : ∀ r : Fin 3, (1 : Fin 4 → ℝ) r.succ = 1 := fun _ => rfl
  rw [Fin.sum_univ_succ] at balance
  rw [Finset.sum_eq_zero fun r _ => by
    rw [sides r _ (Or.inr (top r)), sides r _ (Or.inl (by simp [lo4])), sub_self],
    add_zero] at balance
  -- what is left is the difference of the two ends
  have low : lo4 ∘ (0 : Fin 4).succAbove = -1 := funext fun r => by simp [lo4]
  have high : (1 : Fin 4 → ℝ) ∘ (0 : Fin 4).succAbove = 1 := rfl
  rw [low, high] at balance
  exact sub_eq_zero.1 balance.symm

/-- A step along a space axis can be made before or after the time coordinate is inserted. -/
theorem insertNth_add_single (t h : ℝ)
    (p : Fin 3 → ℝ) (r : Fin 3) :
    Fin.insertNth (α := fun _ => ℝ) 0 t p +
        h • (Pi.single r.succ 1 : Fin 4 → ℝ) =
      Fin.insertNth (α := fun _ => ℝ) 0 t
        (p + h • Pi.single r 1) := by
  refine funext fun n => ?_
  cases n using Fin.cases <;>
    simp [Pi.single_apply, Fin.insertNth_zero',
      (Fin.succ_ne_zero r).symm]

/-! ### Bump functions at the origin -/

/-- A smooth nonnegative function on `ℝ³` that lives on the sup-norm ball of radius `ρ`. -/
def bump (ρ : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  expNegInvGlue (ρ ^ 2 - ∑ j, p j ^ 2)

/-- `bump ρ` is of class `C¹`. -/
theorem contDiff_bump (ρ : ℝ) : ContDiff ℝ 1 (bump ρ) := by
  have squares : ContDiff ℝ 1 fun p : Fin 3 → ℝ => ∑ j, p j ^ 2 :=
    ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).pow 2
  exact (expNegInvGlue.contDiff (n := 1)).comp (contDiff_const.sub squares)

/-- `bump ρ` is zero at all vectors of norm `ρ` or more. -/
theorem bump_eq_zero {ρ : ℝ} (pos : 0 < ρ)
    {p : Fin 3 → ℝ} (far : ρ ≤ ‖p‖) :
    bump ρ p = 0 := by
  have large : ¬ ∀ j, ‖p j‖ < ρ := fun small => far.not_gt ((pi_norm_lt_iff pos).2 small)
  obtain ⟨j, hj⟩ := not_forall.1 large
  have size : ρ ≤ |p j| := not_lt.1 hj
  have square : ρ ^ 2 ≤ p j ^ 2 := (pow_le_pow_left₀ pos.le size 2).trans_eq (sq_abs _)
  have total : p j ^ 2 ≤ ∑ i, p i ^ 2 :=
    Finset.single_le_sum (f := fun i => p i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  exact expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (square.trans total))

/-- `bump ρ` takes no negative value. -/
theorem bump_nonneg (ρ : ℝ) (p : Fin 3 → ℝ) :
    0 ≤ bump ρ p :=
  expNegInvGlue.nonneg (ρ ^ 2 - ∑ j, p j ^ 2)

/-- For positive `ρ`, the value of `bump ρ` at the origin is positive. -/
theorem bump_zero_pos {ρ : ℝ} (pos : 0 < ρ) : 0 < bump ρ 0 := by
  refine expNegInvGlue.pos_of_pos ?_
  simpa using pow_pos pos 2

/-- A vector of sup norm less than one is a point of the cube `[-1, 1]³`. -/
theorem mem_cube_of_norm_lt {p : Fin 3 → ℝ}
    (small : ‖p‖ < 1) :
    p ∈ Icc (-1 : Fin 3 → ℝ) 1 := by
  have each : ∀ j, -1 ≤ p j ∧ p j ≤ 1 := fun j =>
    abs_le.1 ((norm_le_pi_norm p j).trans small.le)
  exact ⟨fun j => (each j).1, fun j => (each j).2⟩

/-! ### Smoothing a continuous family -/

/-- The `C²` functions, as a subalgebra of the continuous real functions on `ℝ⁴`. -/
def smoothSubalgebra :
    Subalgebra ℝ C(Fin 4 → ℝ, ℝ) where
  carrier := {f | ContDiff ℝ 2 f}
  mul_mem' {f g} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :=
    show ContDiff ℝ 2 fun z => f z * g z from hf.mul hg
  add_mem' {f g} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :=
    show ContDiff ℝ 2 fun z => f z + g z from hf.add hg
  algebraMap_mem' a := show ContDiff ℝ 2 fun _ => a from contDiff_const

/-- On a compact set, `C²` maps approximate a continuous map uniformly. This is the
Stone–Weierstrass theorem in each coordinate. -/
theorem exists_smooth_near (G : (Fin 4 → ℝ) → Fin 3 → ℝ)
    (cont : Continuous G) {S : Set (Fin 4 → ℝ)}
    (compact : IsCompact S) {δ : ℝ} (pos : 0 < δ) :
    ∃ Q : (Fin 4 → ℝ) → Fin 3 → ℝ,
      ContDiff ℝ 2 Q ∧ ∀ z ∈ S, ‖Q z - G z‖ < δ := by
  -- the coordinate functions already separate points
  have separates : smoothSubalgebra.SeparatesPoints := by
    intro a b hab
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hab
    refine ⟨_, ⟨⟨fun z => z j, continuous_apply j⟩, ?_, rfl⟩, hj⟩
    exact contDiff_apply (n := 2) ℝ ℝ j
  choose q smooth near using fun r : Fin 3 =>
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints separates
      ⟨fun z => G z r,
        (continuous_apply r).comp cont⟩
      compact pos
  refine ⟨fun z r => q r z, contDiff_pi.2 fun r => smooth r, fun z hz => ?_⟩
  exact (pi_norm_lt_iff pos).2 fun r => near r z hz

/-- The retraction of the real line on `[-1, 1]`. -/
def clamp (a : ℝ) : ℝ :=
  max (-1) (min a 1)

/-- `clamp` fixes the interval `[-1, 1]`. -/
theorem clamp_of_mem {a : ℝ}
    (inside : a ∈ Icc (-1 : ℝ) 1) :
    clamp a = a := by
  rw [clamp, min_eq_left inside.2, max_eq_right inside.1]

/-- Forget the time coordinate of a point of `ℝ⁴` and clamp the other three to the cube. -/
def cubePoint (pt : Fin 4 → ℝ) :
    Icc (-1 : ℝ × ℝ × ℝ) 1 :=
  have bounds : ∀ a, -1 ≤ clamp a ∧ clamp a ≤ 1 := fun a =>
    ⟨le_max_left _ _,
      max_le (by norm_num) (min_le_right _ _)⟩
  ⟨(clamp (pt 1), clamp (pt 2),
      clamp (pt 3)),
    ⟨(bounds _).1, (bounds _).1, (bounds _).1⟩, (bounds _).2, (bounds _).2, (bounds _).2⟩

/-- The map `cubePoint` to the cube is continuous. -/
theorem continuous_cubePoint :
    Continuous cubePoint := by
  unfold cubePoint clamp
  fun_prop

/-- The vector in `Fin 3 → ℝ` with the entries of a given triple. -/
def toFin3 (w : ℝ × ℝ × ℝ) :
    Fin 3 → ℝ :=
  ![w.1, w.2.1, w.2.2]

/-- The passage from triples to vectors is continuous. -/
theorem continuous_toFin3 :
    Continuous toFin3 := by
  unfold toFin3
  fun_prop

/-- Triples with the same vector are equal. -/
theorem toFin3_injective : Injective toFin3 := by
  intro a b same
  exact Prod.ext (congrFun same 0) (Prod.ext (congrFun same 1) (congrFun same 2))

/-- Replace the time coordinate of a point of `ℝ⁴` by `t`. -/
def slice (t : ℝ) (pt : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  Fin.insertNth 0 t (Fin.tail pt)

/-- Dropping the time coordinate is a `C²` map. -/
theorem contDiff_tail : ContDiff ℝ 2 fun z : Fin 4 → ℝ => (Fin.tail z : Fin 3 → ℝ) := by
  refine contDiff_pi.2 fun r => ?_
  exact contDiff_apply ℝ ℝ r.succ

/-- Resetting the time coordinate to a constant `t` is a `C²` map of `ℝ⁴` to itself. -/
theorem contDiff_slice (t : ℝ) :
    ContDiff ℝ 2 (slice t) := by
  rw [contDiff_pi]
  intro n
  cases n using Fin.cases with
  | zero =>
    have time : ∀ z, slice t z 0 = t := fun z => by simp [slice]
    simp only [time]
    exact contDiff_const
  | succ r =>
    have space : ∀ z, slice t z r.succ = z r.succ := fun z => by simp [slice, Fin.tail]
    simp only [space]
    exact contDiff_apply ℝ ℝ r.succ

end Degree3

end KauffmanBracketSanity
