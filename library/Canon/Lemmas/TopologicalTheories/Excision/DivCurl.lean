/-
The operator of a divergence and a self-dual curl on the four-torus.
-/
import Canon.Lemmas.TopologicalTheories.Excision.PeriodicLaplace

/-!
# The divergence and the self-dual curl of periodic quadruples

On quadruples of periodic functions of four variables the divergence and the three components of
twice the self-dual part of the exterior derivative form an operator whose composite with its
transpose, in both orders, is the flat Laplacian.  It is onto up to constants and only constants
are in its kernel.

## Main results

* `EllipticTorus.exists_divCurl_eq`: a solution exists up to constants.
* `EllipticTorus.eq_const_of_divCurl_eq`: with constant right-hand side only constants solve it.
-/

open scoped ContDiff

noncomputable section

namespace EllipticTorus

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A quadruple of smooth periodic functions. -/
def IsSmoothPeriodic (F : Fin 4 → (Fin 4 → ℝ) → W) : Prop :=
  ∀ k, IsPeriodic (F k) ∧ ContDiff ℝ ∞ (F k)

/-! ### The constant coefficient operator -/

/-- The divergence and the three components of twice the self-dual part of the exterior
derivative. -/
def divCurl (F : Fin 4 → (Fin 4 → ℝ) → W) : Fin 4 → (Fin 4 → ℝ) → W :=
  ![fun x => partialAlong 0 (F 0) x + partialAlong 1 (F 1) x + partialAlong 2 (F 2) x +
      partialAlong 3 (F 3) x,
    fun x => partialAlong 0 (F 1) x - partialAlong 1 (F 0) x + partialAlong 2 (F 3) x -
      partialAlong 3 (F 2) x,
    fun x => partialAlong 0 (F 2) x - partialAlong 2 (F 0) x + partialAlong 3 (F 1) x -
      partialAlong 1 (F 3) x,
    fun x => partialAlong 0 (F 3) x - partialAlong 3 (F 0) x + partialAlong 1 (F 2) x -
      partialAlong 2 (F 1) x]

/-- Its transpose, up to a sign. -/
def divCurlAdj (w : Fin 4 → (Fin 4 → ℝ) → W) : Fin 4 → (Fin 4 → ℝ) → W :=
  ![fun x => partialAlong 0 (w 0) x - partialAlong 1 (w 1) x - partialAlong 2 (w 2) x -
      partialAlong 3 (w 3) x,
    fun x => partialAlong 1 (w 0) x + partialAlong 0 (w 1) x + partialAlong 3 (w 2) x -
      partialAlong 2 (w 3) x,
    fun x => partialAlong 2 (w 0) x - partialAlong 3 (w 1) x + partialAlong 0 (w 2) x +
      partialAlong 1 (w 3) x,
    fun x => partialAlong 3 (w 0) x + partialAlong 2 (w 1) x - partialAlong 1 (w 2) x +
      partialAlong 0 (w 3) x]

/-- Derivatives of sums. -/
theorem partialAlong_add {f g : (Fin 4 → ℝ) → W} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 4) (x : Fin 4 → ℝ) :
    partialAlong i (fun y => f y + g y) x = partialAlong i f x + partialAlong i g x := by
  simp [partialAlong, fderiv_fun_add (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x)]

/-- Derivatives of differences. -/
theorem partialAlong_sub {f g : (Fin 4 → ℝ) → W} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 4) (x : Fin 4 → ℝ) :
    partialAlong i (fun y => f y - g y) x = partialAlong i f x - partialAlong i g x := by
  simp [partialAlong, fderiv_fun_sub (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x)]

/-- Derivatives of multiples. -/
theorem partialAlong_const_smul {f : (Fin 4 → ℝ) → W} (hf : ContDiff ℝ ∞ f) (r : ℝ) (i : Fin 4)
    (x : Fin 4 → ℝ) : partialAlong i (fun y => r • f y) x = r • partialAlong i f x := by
  simp [partialAlong, fderiv_fun_const_smul (hf.differentiable (by simp) x)]

/-- Derivatives of constants. -/
theorem partialAlong_const (c : W) (i : Fin 4) (x : Fin 4 → ℝ) :
    partialAlong i (fun _ => c) x = 0 := by
  simp [partialAlong]

/-- Second derivatives commute. -/
theorem partialAlong_comm {f : (Fin 4 → ℝ) → W} (hf : ContDiff ℝ ∞ f) (i j : Fin 4)
    (x : Fin 4 → ℝ) :
    partialAlong i (partialAlong j f) x = partialAlong j (partialAlong i f) x := by
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have e : ∀ k l, partialAlong k (partialAlong l f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single k 1) (Pi.single l 1) := fun k l => by
    show fderiv ℝ (fun y => fderiv ℝ f y (Pi.single l 1)) x _ = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [e, e]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)).eq _ _

/-- The composite with the transpose is the Laplacian. -/
theorem divCurl_divCurlAdj {w : Fin 4 → (Fin 4 → ℝ) → W} (hw : IsSmoothPeriodic w)
    (k : Fin 4) (x : Fin 4 → ℝ) :
    divCurl (divCurlAdj w) k x = ∑ i, partialAlong i (partialAlong i (w k)) x := by
  have h := fun i j => contDiff_partialAlong (hw j).2 i
  have c10 := fun j => partialAlong_comm (hw j).2 1 0 x
  have c20 := fun j => partialAlong_comm (hw j).2 2 0 x
  have c30 := fun j => partialAlong_comm (hw j).2 3 0 x
  have c21 := fun j => partialAlong_comm (hw j).2 2 1 x
  have c31 := fun j => partialAlong_comm (hw j).2 3 1 x
  have c32 := fun j => partialAlong_comm (hw j).2 3 2 x
  fin_cases k <;>
    simp (disch := fun_prop) [divCurl, divCurlAdj, Fin.sum_univ_four, partialAlong_add,
      partialAlong_sub, c10, c20, c30, c21, c31, c32] <;> abel

/-- So is the composite in the other order. -/
theorem divCurlAdj_divCurl {F : Fin 4 → (Fin 4 → ℝ) → W} (hF : IsSmoothPeriodic F)
    (k : Fin 4) (x : Fin 4 → ℝ) :
    divCurlAdj (divCurl F) k x = ∑ i, partialAlong i (partialAlong i (F k)) x := by
  have h := fun i j => contDiff_partialAlong (hF j).2 i
  have c10 := fun j => partialAlong_comm (hF j).2 1 0 x
  have c20 := fun j => partialAlong_comm (hF j).2 2 0 x
  have c30 := fun j => partialAlong_comm (hF j).2 3 0 x
  have c21 := fun j => partialAlong_comm (hF j).2 2 1 x
  have c31 := fun j => partialAlong_comm (hF j).2 3 1 x
  have c32 := fun j => partialAlong_comm (hF j).2 3 2 x
  fin_cases k <;>
    simp (disch := fun_prop) [divCurl, divCurlAdj, Fin.sum_univ_four, partialAlong_add,
      partialAlong_sub, c10, c20, c30, c21, c31, c32] <;> abel

/-- The transpose keeps smooth periodic functions. -/
theorem isSmoothPeriodic_divCurlAdj {w : Fin 4 → (Fin 4 → ℝ) → W}
    (hw : IsSmoothPeriodic w) : IsSmoothPeriodic (divCurlAdj w) := by
  have hp : ∀ i j x (n : Fin 4 → ℤ),
      partialAlong i (w j) (x + fun m => (n m : ℝ)) = partialAlong i (w j) x := fun i j x n => by
    have e : (fun y => w j (y + fun m => (n m : ℝ))) = w j := funext fun y => (hw j).1 y n
    show fderiv ℝ (w j) _ _ = fderiv ℝ (w j) x _
    rw [← fderiv_comp_add_right (f := w j) (fun m => (n m : ℝ)), e]
  have h := fun i j => contDiff_partialAlong (hw j).2 i
  intro k
  refine ⟨fun x n => ?_, ?_⟩
  · fin_cases k <;> simp [divCurlAdj, hp]
  · fin_cases k <;> simp [divCurlAdj] <;> fun_prop

/-- So does the operator. -/
theorem isSmoothPeriodic_divCurl {F : Fin 4 → (Fin 4 → ℝ) → W} (hF : IsSmoothPeriodic F) :
    IsSmoothPeriodic (divCurl F) := by
  have hp : ∀ i j x (n : Fin 4 → ℤ),
      partialAlong i (F j) (x + fun m => (n m : ℝ)) = partialAlong i (F j) x := fun i j x n => by
    have e : (fun y => F j (y + fun m => (n m : ℝ))) = F j := funext fun y => (hF j).1 y n
    show fderiv ℝ (F j) _ _ = fderiv ℝ (F j) x _
    rw [← fderiv_comp_add_right (f := F j) (fun m => (n m : ℝ)), e]
  have h := fun i j => contDiff_partialAlong (hF j).2 i
  intro k
  refine ⟨fun x n => ?_, ?_⟩
  · fin_cases k <;> simp [divCurl, hp]
  · fin_cases k <;> simp [divCurl] <;> fun_prop

variable [FiniteDimensional ℝ W]

/-- Up to constants the equation has a smooth periodic solution. -/
theorem exists_divCurl_eq {g : Fin 4 → (Fin 4 → ℝ) → W} (hg : IsSmoothPeriodic g) :
    ∃ (m : Fin 4 → W) (F : Fin 4 → (Fin 4 → ℝ) → W), IsSmoothPeriodic F ∧
      ∀ k x, divCurl F k x = g k x - m k := by
  choose m w hp hd he using fun k => exists_laplace_eq_sub (hg k).1 (hg k).2
  exact ⟨m, divCurlAdj w, isSmoothPeriodic_divCurlAdj fun k => ⟨hp k, hd k⟩,
    fun k x => by rw [divCurl_divCurlAdj fun k => ⟨hp k, hd k⟩, he]⟩

/-- A solution for constants is constant, and the constants are zero. -/
theorem eq_const_of_divCurl_eq {F : Fin 4 → (Fin 4 → ℝ) → W} (hF : IsSmoothPeriodic F)
    {m : Fin 4 → W} (h : ∀ k x, divCurl F k x = m k) :
    (∀ k x, F k x = F k 0) ∧ m = 0 := by
  have e : divCurl F = fun k _ => m k := funext fun k => funext fun x => h k x
  have hc : ∀ k x, F k x = F k 0 := fun k x =>
    eq_of_laplace_eq_zero (hF k).1 (hF k).2 (fun y => by
      rw [← divCurlAdj_divCurl hF, e]
      fin_cases k <;> simp [divCurlAdj, partialAlong_const]) x 0
  refine ⟨hc, funext fun k => ?_⟩
  rw [← h k 0, show F = fun k _ => F k 0 from funext fun k => funext (hc k)]
  fin_cases k <;> simp [divCurl, partialAlong_const]

end EllipticTorus

end
