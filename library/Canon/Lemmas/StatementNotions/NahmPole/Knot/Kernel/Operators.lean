/-
The flat complex connection of a diagonal model knot solution and its homogeneous sections.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Kernel.Primitive
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The operators at a diagonal model

At a model knot solution in the gauge where it is diagonal on the weight vectors, the linearised
equations are written with `𝒟₁ = ∂̄' - ∂̄'p`, `𝒟₂ = M`, `𝒟₃ = ∂_y - ∂_y p` and their adjoints,
`∂̄' = ∂₁ + i ∂₂`, `M = e^p E ζ^n e^(-p)`.

## Main results

* `KapustinWitten.KnotKernel.eq_zero_of_bochner`: a homogeneous section vanishing at the edge with
  `Δ v = |∇p|² v + 2 i (p₂ v₁ - p₁ v₂) + N`, `Re ⟨v, N⟩ ≥ 0`, is zero.
-/

noncomputable section

open Set Filter Matrix
open scoped Topology

namespace KapustinWitten.KnotKernel

/-- The partial derivative along an axis. -/
def pd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Coord → V) (μ : Fin 4)
    (z : Coord) : V :=
  fderiv ℝ g z (Pi.single μ 1)

section Calculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Coord → V}

/-- The partial derivative is the derivative along the line. -/
theorem hasDerivAt_pd {m : WithTop ℕ∞} (hg : ContDiffOn ℝ m g upper) (hm : m ≠ 0) {z : Coord}
    (hz : z ∈ upper) (μ : Fin 4) :
    HasDerivAt (fun t => g (Function.update z μ t)) (pd g μ z) (z μ) :=
  ((hg.contDiffAt (isOpen_upper.mem_nhds hz)).differentiableAt hm).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (z μ) (hasDerivAt_update z μ (z μ)) (Function.update_eq_self μ z).symm

/-- Partial derivatives of twice differentiable functions. -/
theorem contDiffOn_pd (hg : ContDiffOn ℝ 2 g upper) (μ : Fin 4) :
    ContDiffOn ℝ 1 (pd g μ) upper :=
  (hg.fderiv_of_isOpen isOpen_upper (by norm_num)).clm_apply contDiffOn_const

/-- Second partial derivatives commute. -/
theorem pd_comm (hg : ContDiffOn ℝ 2 g upper) {z : Coord} (hz : z ∈ upper) (μ ν : Fin 4) :
    pd (pd g ν) μ z = pd (pd g μ) ν z := by
  have hg' := hg.contDiffAt (isOpen_upper.mem_nhds hz)
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg'.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e : ∀ μ ν : Fin 4, pd (pd g ν) μ z =
      fderiv ℝ (fderiv ℝ g) z (Pi.single μ 1) (Pi.single ν 1) := fun μ ν => by
    show fderiv ℝ (fun y => fderiv ℝ g y (Pi.single ν 1)) z _ = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp [ContinuousLinearMap.flip_apply]
  rw [e, e]
  exact (hg'.isSymmSndFDerivAt (by simp)).eq _ _

/-- Along lines in the half space functions equal on the half space agree near the point. -/
theorem eventually_line_upper {z : Coord} (hz : z ∈ upper) (μ : Fin 4) :
    ∀ᶠ t in 𝓝 (z μ), Function.update z μ t ∈ upper :=
  ((continuous_const (y := z)).update μ continuous_id).continuousAt.preimage_mem_nhds
    (isOpen_upper.mem_nhds (by simpa using hz))

/-- Lines through a point off the axis are off the axis nearby. -/
theorem eventually_line_offAxis {z : Coord} (hz : z ∈ offAxis) (μ : Fin 4) :
    ∀ᶠ t in 𝓝 (z μ), Function.update z μ t ∈ offAxis :=
  ((continuous_const (y := z)).update μ continuous_id).continuousAt.preimage_mem_nhds
    (isOpen_offAxis.mem_nhds (by simpa using hz))

end Calculus

/-- A section over the half space, homogeneous of degree `d`, invariant along the knot and of order
`√y` at the edge. -/
structure IsHomogeneous {ι : Type*} (d : ℝ) (v : Coord → ι → ℂ) : Prop where
  /-- It is twice continuously differentiable. -/
  contDiff : ∀ i, ContDiffOn ℝ 2 (fun z => v z i) upper
  /-- It is invariant along the knot. -/
  inv : ∀ z ∈ upper, ∀ t, v (Function.update z 0 t) = v z
  /-- It is homogeneous. -/
  hom : ∀ c : ℝ, 0 < c → ∀ z ∈ upper, v (c • z) = c ^ d • v z
  /-- The order at the edge. -/
  edge : ∃ δ > 0, ∃ C, ∀ z ∈ upper, radSq z = 1 → z 3 < δ → ∀ i, ‖v z i‖ ≤ C * √(z 3)

/-- The raising operator `e^p E ζ^n e^(-p)`. -/
def raiseMatrix {ι : Type*} (m : ι → ℤ) (p : ι → Coord → ℝ) (E : Matrix ι ι ℂ) (z : Coord) :
    Matrix ι ι ℂ :=
  Matrix.of fun a b => (Real.exp (p a z - p b z) : ℂ) * E a b *
    ((z 1 : ℂ) + Complex.I * z 2) ^ (m a - m b).toNat

/-- The data of a model knot solution that is diagonal on weight vectors: the degrees `k`, the
charges `m`, the logarithms `p` and the raising matrix `E`. -/
structure ModelData (ι : Type*) [Fintype ι] where
  /-- The degrees. -/
  k : ι → ℤ
  /-- The charges. -/
  m : ι → ℤ
  /-- The logarithms of the complex gauge transformation. -/
  p : ι → Coord → ℝ
  /-- The raising matrix. -/
  E : Matrix ι ι ℂ
  /-- The charge has the sign of the degree. -/
  sign : ∀ i, (k i = 0 → m i = 0) ∧ (0 < k i → 0 ≤ m i) ∧ (k i < 0 → m i ≤ 0)
  /-- The logarithms are twice continuously differentiable. -/
  contDiff : ∀ i, ContDiffOn ℝ 2 (p i) upper
  /-- They are invariant along the knot. -/
  inv : ∀ i, ∀ z ∈ upper, ∀ t, p i (Function.update z 0 t) = p i z
  /-- They are homogeneous. -/
  hom : ∀ i, ∀ c : ℝ, 0 < c → ∀ z ∈ upper, p i (c • z) = p i z - Real.log c * (k i + m i)
  /-- Their behaviour at the edge. -/
  edge : ∃ δ > 0, ∃ C, ∀ i, ∀ z ∈ upper, radSq z = 1 → z 3 < δ →
    |p i z + k i * Real.log (z 3)| ≤ C
  /-- The matrix raises the degree by one without lowering the charge. -/
  support : ∀ i j, E i j ≠ 0 → k i = k j + 1 ∧ m j ≤ m i
  /-- The moment map equation. -/
  moment : ∀ z ∈ upper, ∀ (v : ι → ℂ) (i : ι),
    2 * ((∑ a : Fin 3, pd (pd (p i) a.succ) a.succ z : ℝ) : ℂ) * v i =
      (raiseMatrix m p E z *ᵥ ((raiseMatrix m p E z)ᴴ *ᵥ v)) i -
      ((raiseMatrix m p E z)ᴴ *ᵥ (raiseMatrix m p E z *ᵥ v)) i

namespace ModelData

variable {ι : Type*} [Fintype ι] (Mo : ModelData ι)

/-- The holomorphic matrix. -/
def holo (z : Coord) : Matrix ι ι ℂ :=
  Matrix.of fun a b => Mo.E a b * ((z 1 : ℂ) + Complex.I * z 2) ^ (Mo.m a - Mo.m b).toNat

/-- Its derivative in the complex coordinate, in the unitary frame. -/
def raiseDeriv (z : Coord) : Matrix ι ι ℂ :=
  Matrix.of fun a b => (Real.exp (Mo.p a z - Mo.p b z) : ℂ) * Mo.E a b *
    ((Mo.m a - Mo.m b).toNat * ((z 1 : ℂ) + Complex.I * z 2) ^ ((Mo.m a - Mo.m b).toNat - 1))

/-- The operator `𝒟₂`. -/
abbrev raise (z : Coord) : Matrix ι ι ℂ := raiseMatrix Mo.m Mo.p Mo.E z

/-- The adjoint of `𝒟₂`. -/
abbrev lower (z : Coord) : Matrix ι ι ℂ := (Mo.raise z)ᴴ

/-- `∂̄' p`. -/
def dbar (i : ι) (z : Coord) : ℂ := pd (Mo.p i) 1 z + Complex.I * pd (Mo.p i) 2 z

/-- `∂' p`. -/
def del (i : ι) (z : Coord) : ℂ := pd (Mo.p i) 1 z - Complex.I * pd (Mo.p i) 2 z

/-- The Laplacian of a logarithm. -/
def lap (i : ι) (z : Coord) : ℝ := ∑ a : Fin 3, pd (pd (Mo.p i) a.succ) a.succ z

/-- The operator `𝒟₁`. -/
def op₁ (v : Coord → ι → ℂ) (z : Coord) (i : ι) : ℂ :=
  pd (fun u => v u i) 1 z + Complex.I * pd (fun u => v u i) 2 z - Mo.dbar i z * v z i

/-- The adjoint of `𝒟₁`. -/
def op₁' (v : Coord → ι → ℂ) (z : Coord) (i : ι) : ℂ :=
  -(pd (fun u => v u i) 1 z - Complex.I * pd (fun u => v u i) 2 z) - Mo.del i z * v z i

/-- The operator `𝒟₃`. -/
def op₃ (v : Coord → ι → ℂ) (z : Coord) (i : ι) : ℂ :=
  pd (fun u => v u i) 3 z - pd (Mo.p i) 3 z * v z i

/-- The adjoint of `𝒟₃`. -/
def op₃' (v : Coord → ι → ℂ) (z : Coord) (i : ι) : ℂ :=
  -pd (fun u => v u i) 3 z - pd (Mo.p i) 3 z * v z i

/-- The moment map equation for the operators. -/
theorem raise_lower {z : Coord} (hz : z ∈ upper) (v : ι → ℂ) (i : ι) :
    2 * (Mo.lap i z : ℂ) * v i = (Mo.raise z *ᵥ (Mo.lower z *ᵥ v)) i -
      (Mo.lower z *ᵥ (Mo.raise z *ᵥ v)) i :=
  Mo.moment z hz v i

/-- The pairing of a matrix with its adjoint. -/
theorem re_pairing (A : Matrix ι ι ℂ) (v w : ι → ℂ) :
    ∑ i, (starRingEnd ℂ (v i) * (Aᴴ *ᵥ w) i).re = ∑ i, (starRingEnd ℂ ((A *ᵥ v) i) * w i).re := by
  simp only [← Complex.re_sum, Matrix.mulVec, dotProduct, map_sum, Finset.mul_sum, Finset.sum_mul,
    Matrix.conjTranspose_apply, map_mul, Complex.star_def]
  rw [Finset.sum_comm]
  refine congrArg Complex.re (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_)
  ring

/-- The terms of order zero in the Bochner formula are non-negative. -/
theorem potential_nonneg {z : Coord} (hz : z ∈ upper) (v : ι → ℂ) :
    0 ≤ ∑ i, (starRingEnd ℂ (v i) *
        (-(Mo.lap i z : ℂ) * v i + (Mo.raise z *ᵥ (Mo.lower z *ᵥ v)) i)).re ∧
    0 ≤ ∑ i, (starRingEnd ℂ (v i) *
        ((Mo.lap i z : ℂ) * v i + (Mo.lower z *ᵥ (Mo.raise z *ᵥ v)) i)).re := by
  set M := Mo.raise z
  have hl : Mo.lower z = Mᴴ := rfl
  have e1 : ∀ i, -(Mo.lap i z : ℂ) * v i + (M *ᵥ (Mo.lower z *ᵥ v)) i =
      ((M *ᵥ (Mo.lower z *ᵥ v)) i + (Mo.lower z *ᵥ (M *ᵥ v)) i) / 2 := fun i => by
    linear_combination -(Mo.raise_lower hz v i) / 2
  have e2 : ∀ i, (Mo.lap i z : ℂ) * v i + (Mo.lower z *ᵥ (M *ᵥ v)) i =
      ((M *ᵥ (Mo.lower z *ᵥ v)) i + (Mo.lower z *ᵥ (M *ᵥ v)) i) / 2 := fun i => by
    linear_combination (Mo.raise_lower hz v i) / 2
  simp only [e1, e2, and_self, mul_div_assoc', mul_add, Complex.div_ofNat_re, Complex.add_re,
    ← Finset.sum_div, Finset.sum_add_distrib]
  simp only [hl]
  have hA := re_pairing Mᴴ v (Mᴴ *ᵥ v)
  rw [Matrix.conjTranspose_conjTranspose] at hA
  rw [re_pairing M v (M *ᵥ v), hA]
  simp only [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact div_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
    (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)) two_pos.le

/-- The derivative along a line of the raising operator applied to a section. -/
theorem hasDerivAt_raise_mulVec {z : Coord} (hz : z ∈ upper) (v : Coord → ι → ℂ)
    (hv : ∀ i, ContDiffOn ℝ 2 (fun u => v u i) upper) (μ : Fin 4) (i : ι) :
    HasDerivAt (fun t => (Mo.raise (Function.update z μ t) *ᵥ v (Function.update z μ t)) i)
      (((Pi.single μ 1 : Coord) 1 + Complex.I * (Pi.single μ 1 : Coord) 2) *
          (Mo.raiseDeriv z *ᵥ v z) i + pd (Mo.p i) μ z * (Mo.raise z *ᵥ v z) i +
        (Mo.raise z *ᵥ fun j => pd (fun u => v u j) μ z - pd (Mo.p j) μ z * v z j) i) (z μ) := by
  have hc : ∀ ν : Fin 4, HasDerivAt (fun t => ((Function.update z μ t ν : ℝ) : ℂ))
      (((Pi.single μ 1 : Coord) ν : ℝ) : ℂ) (z μ) := fun ν =>
    (hasDerivAt_pi.1 (hasDerivAt_update z μ (z μ)) ν).ofReal_comp
  have hj : ∀ j, HasDerivAt
      (fun t => Mo.raise (Function.update z μ t) i j * v (Function.update z μ t) j) _ (z μ) :=
          fun j =>
    (((((hasDerivAt_pd (Mo.contDiff i) two_ne_zero hz μ).sub
      (hasDerivAt_pd (Mo.contDiff j) two_ne_zero hz μ)).exp.ofReal_comp).mul_const (Mo.E i j)).mul
        (((hc 1).add ((hc 2).const_mul Complex.I)).pow (Mo.m i - Mo.m j).toNat)).mul
      (hasDerivAt_pd (hv j) two_ne_zero hz μ)
  refine (HasDerivAt.fun_sum fun j _ => hj j).congr_deriv ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, raise,
    raiseMatrix, raiseDeriv, Matrix.of_apply, Function.update_eq_self, Pi.sub_apply, Pi.add_apply,
        Pi.mul_apply, Pi.pow_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

end ModelData

/-- A function continuous on the half space that vanishes off the axis vanishes. -/
theorem eq_zero_of_offAxis {g : Coord → ℂ} (hg : ContinuousOn g upper)
    (h0 : ∀ w ∈ offAxis, g w = 0) {z : Coord} (hz : z ∈ upper) : g z = 0 := by
  by_cases hr : 0 < radSq z
  · exact h0 z ⟨hz, hr⟩
  obtain ⟨e1, -⟩ : z 1 = 0 ∧ z 2 = 0 := by
    constructor <;> nlinarith [not_lt.1 hr, sq_nonneg (z 1), sq_nonneg (z 2)]
  have he : Function.update z 1 (0 : ℝ) = z := by rw [← e1, Function.update_eq_self]
  have hc : Tendsto (fun t : ℝ => g (Function.update z 1 t)) (𝓝[≠] 0) (𝓝 (g z)) := by
    have := ((hg.continuousAt (isOpen_upper.mem_nhds hz)).comp_of_eq
      ((continuous_const (y := z)).update 1 continuous_id).continuousAt (x := (0 : ℝ)) he).tendsto
    simp only [Function.comp_apply, id, he] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hc (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
    fun t (ht : t ≠ 0) => (h0 _ ⟨?_, ?_⟩).symm))
  · simpa [upper] using hz
  · simpa [radSq] using add_pos_of_pos_of_nonneg
      (lt_of_le_of_ne (sq_nonneg t) (pow_ne_zero 2 ht).symm) (sq_nonneg (z 2))

/-- A section off the axis, homogeneous of degree `e` with `e (e + 1) ≤ 3/4`, of order `√y` at the
edge and bounded near the axis, that satisfies the Bochner formula with a non-negative term of
order zero, is zero. -/
theorem eq_zero_of_bochner {ι : Type*} [Fintype ι] {e : ℝ} (he : e * (e + 1) ≤ 3 / 4)
    {v : Coord → ι → ℂ} {d s : Fin 3 → Coord → ι → ℂ} {q : Fin 3 → ι → Coord → ℝ}
    (hcont : ∀ i, ContinuousOn (fun z => v z i) offAxis)
    (hinv : ∀ z ∈ offAxis, ∀ t, v (Function.update z 0 t) = v z)
    (hhom : ∀ c : ℝ, 0 < c → ∀ z ∈ offAxis, v (c • z) = c ^ e • v z)
    (hd : ∀ (a : Fin 3) i, ∀ z ∈ offAxis,
      HasDerivAt (fun t => v (Function.update z a.succ t) i) (d a z i) (z a.succ))
    (hs : ∀ (a : Fin 3) i, ∀ z ∈ offAxis,
      HasDerivAt (fun t => d a (Function.update z a.succ t) i) (s a z i) (z a.succ))
    (hN : ∀ z ∈ offAxis, 0 ≤ ∑ i, (starRingEnd ℂ (v z i) * (∑ a, s a z i -
      (∑ a, q a i z ^ 2 : ℝ) * v z i -
        2 * Complex.I * (q 1 i z * d 0 z i - q 0 i z * d 1 z i))).re)
    (hedge : ∃ δ > 0, ∃ C, ∀ z ∈ offAxis, radSq z = 1 → z 3 < δ → ∀ i, ‖v z i‖ ≤ C * √(z 3))
    (haxis : ∃ C, ∀ z ∈ offAxis, z 3 = 1 → radSq z < 1 → ∀ i, ‖v z i‖ ≤ C) :
    ∀ z ∈ offAxis, v z = 0 := by
  have hscale : ∀ z ∈ offAxis, ∀ r : ℝ, 0 < r → r⁻¹ • z ∈ offAxis ∧
      radSq (r⁻¹ • z) = radSq z / r ^ 2 ∧ ∀ i, ‖v z i‖ = r ^ e * ‖v (r⁻¹ • z) i‖ := by
    intro z hz r hr
    have h2 : radSq (r⁻¹ • z) = radSq z / r ^ 2 := by
      simp [radSq, mul_pow, inv_pow, div_eq_inv_mul, mul_add]
    have hu : r⁻¹ • z ∈ offAxis := ⟨mul_pos (inv_pos.2 hr) hz.1,
      (div_pos hz.2 (pow_pos hr 2)).trans_eq h2.symm⟩
    refine ⟨hu, h2, fun i => ?_⟩
    have := congrFun (hhom r hr _ hu) i
    rw [smul_inv_smul₀ hr.ne'] at this
    rw [this, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  have hpow : ∀ r : ℝ, 1 / 2 ≤ r → r ≤ 1 → r ^ e ≤ 1 + (1 / 2 : ℝ) ^ e := fun r h1 h2 => by
    rcases le_total 0 e with h | h
    · exact (Real.rpow_le_one (by linarith) h2 h).trans (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) h1 h).trans
        (le_add_of_nonneg_left zero_le_one)
  have key := eq_zero_of_subharmonic (f := fun z => ∑ i, Complex.normSq (v z i)) he
    (D := fun a z => 2 * ∑ i, (starRingEnd ℂ (v z i) * d a z i).re)
    (S := fun a z => 2 * ∑ i, (Complex.normSq (d a z i) + (starRingEnd ℂ (v z i) * s a z i).re))
    (fun z _ => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
    (continuousOn_finsetSum _ fun i _ => Complex.continuous_normSq.comp_continuousOn (hcont i))
    (fun z hz t => by simp only [hinv z hz t])
    (fun c hc z hz => by
      simp [hhom c hc z hz, Complex.normSq_mul, Finset.mul_sum, Real.rpow_mul hc.le, mul_comm 2 e,
          sq])
    (fun a z hz => ?_) (fun a z hz => ?_) (fun z hz => ?_) ?_ ?_
  · intro z hz
    funext i
    exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun j _ => Complex.normSq_nonneg _).1 (key z hz) i (Finset.mem_univ _))
  · have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt _ (hd a i z hz)).mul
        (hd a i z hz))
    refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    · simp [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp [Complex.normSq_apply]
  · have h := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt _ (hd a i z hz)).mul
        (hs a i z hz))).const_mul 2
    refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    · simp [Finset.mul_sum, Complex.normSq_apply]
    · simp
  · let w : Fin 3 → ι → ℂ := fun a i => ![d 0 z i - Complex.I * q 1 i z * v z i,
      d 1 z i + Complex.I * q 0 i z * v z i, d 2 z i] a
    have hw : ∀ a i, (starRingEnd ℂ (v z i) * d a z i).re =
        (starRingEnd ℂ (v z i) * w a i).re := fun a i => by
      fin_cases a <;> simp [w] <;> ring
    have hcs : ∀ a, (2 * ∑ i, (starRingEnd ℂ (v z i) * w a i).re) ^ 2 ≤
        4 * (∑ i, Complex.normSq (v z i)) * ∑ i, Complex.normSq (w a i) := fun a => by
      have h1 : |∑ i, (starRingEnd ℂ (v z i) * w a i).re| ≤ ∑ i, ‖v z i‖ * ‖w a i‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj]))
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v z i‖) (fun i => ‖w a i‖)
      simp only [Complex.normSq_eq_norm_sq]
      nlinarith [sq_abs (∑ i, (starRingEnd ℂ (v z i) * w a i).re),
        pow_le_pow_left₀ (abs_nonneg _) h1 2]
    have hdiag : ∑ a, ∑ i, Complex.normSq (w a i) ≤
        ∑ a, ∑ i, (Complex.normSq (d a z i) + (starRingEnd ℂ (v z i) * s a z i).re) := by
      rw [Finset.sum_comm, Finset.sum_comm (f := fun a i => _ + _)]
      refine le_of_le_of_eq (le_add_of_nonneg_right ?_) (b := (∑ i, ∑ a, Complex.normSq (w a i)) +
        ((∑ i, (starRingEnd ℂ (v z i) * (∑ a, s a z i - (∑ a, q a i z ^ 2 : ℝ) * v z i -
          2 * Complex.I * (q 1 i z * d 0 z i - q 0 i z * d 1 z i))).re) +
            ∑ i, q 2 i z ^ 2 * Complex.normSq (v z i))) ?_
      · exact add_nonneg (hN z hz) (Finset.sum_nonneg fun i _ =>
          mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
      · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [w, Fin.sum_univ_three, Complex.normSq_apply, sq]
        ring
    simp only [hw, ← Finset.mul_sum]
    refine (Finset.sum_le_sum fun a _ => hcs a).trans ?_
    rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left hdiag
      (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (v z i) : (0 : ℝ) ≤ ∑ i, Complex.normSq _)
    linarith
  · intro ε hε
    obtain ⟨δ, hδ, C, hC⟩ := hedge
    set C' := (Fintype.card ι : ℝ) * ((1 + (1 / 2 : ℝ) ^ e) * max C 0 * 2) ^ 2
    refine ⟨min (min (1 / 2) (δ / 2)) (ε / (C' + 1)), by positivity, fun z hz hR hlt => ?_⟩
    simp only [lt_min_iff] at hlt
    have hy := hz.1
    set r := √(radSq z)
    have hr2 : radSq z = 1 - z 3 ^ 2 := by simp only [distSq] at hR; simp only [radSq]; linarith
    have hr : 0 < r := Real.sqrt_pos.2 hz.2
    have hr1 : r ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
    have hr0 : 1 / 2 ≤ r := by
      rw [Real.le_sqrt' (by norm_num)]; nlinarith [hlt.1.1]
    obtain ⟨hu, h2, hv⟩ := hscale z hz r hr
    rw [Real.sq_sqrt hz.2.le, div_self hz.2.ne'] at h2
    have h3 : (r⁻¹ • z) 3 ≤ 2 * z 3 := by
      rw [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by rw [inv_le_comm₀ hr two_pos]; linarith) hy.le
    calc ∑ i, Complex.normSq (v z i) ≤ ∑ _i : ι, ((1 + (1 / 2 : ℝ) ^ e) * max C 0 * 2) ^ 2 *
        z 3 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Complex.normSq_eq_norm_sq]
          have hb : ‖v z i‖ ≤ (1 + (1 / 2 : ℝ) ^ e) * max C 0 * 2 * √(z 3) := by
            rw [hv i, mul_assoc _ (2 : ℝ), mul_assoc]
            refine mul_le_mul (hpow r hr0 hr1) ((hC _ hu h2 (by linarith [hlt.1.2]) i).trans ?_)
              (norm_nonneg _) (by positivity)
            refine mul_le_mul (le_max_left _ _) ?_ (Real.sqrt_nonneg _) (le_max_right _ _)
            refine (Real.sqrt_le_sqrt h3).trans ?_
            rw [Real.sqrt_mul two_pos.le]
            exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩)
              (Real.sqrt_nonneg _)
          exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq
            (by rw [mul_pow, Real.sq_sqrt hy.le])
      _ = C' * z 3 := by simp [C', mul_assoc]
      _ ≤ ε := by
          have := hlt.2; rw [lt_div_iff₀ (by positivity)] at this; nlinarith
  · obtain ⟨C, hC⟩ := haxis
    refine ⟨1 / 4, by norm_num,
      (Fintype.card ι : ℝ) * ((1 + (1 / 2 : ℝ) ^ e) * max C 0) ^ 2, fun z hz hR hlt => ?_⟩
    have hy := hz.1
    have hy2 : z 3 ^ 2 = 1 - radSq z := by simp only [distSq] at hR; simp only [radSq]; linarith
    simp only [radSq] at hy2
    have hy0 : 1 / 2 ≤ z 3 := by nlinarith
    have hy1 : z 3 ≤ 1 := by nlinarith
    obtain ⟨hu, h2, hv⟩ := hscale z hz _ hy
    have h3 : (z 3)⁻¹ * z 3 = 1 := inv_mul_cancel₀ hy.ne'
    have hr : radSq ((z 3)⁻¹ • z) < 1 := by
      rw [h2, div_lt_one (by positivity)]; simp only [radSq]; nlinarith
    calc ∑ i, Complex.normSq (v z i) ≤ ∑ _i : ι, ((1 + (1 / 2 : ℝ) ^ e) * max C 0) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [Complex.normSq_eq_norm_sq, hv i]
            refine pow_le_pow_left₀ (by positivity) (mul_le_mul (hpow _ hy0 hy1)
              ((hC _ hu (by simpa using h3) hr i).trans (le_max_left _ _)) (norm_nonneg _)
              (by positivity)) 2
      _ = _ := by simp

end KapustinWitten.KnotKernel

end
