/-
Moving orthonormal triples of vectors of three-space over a manifold with a frame.
-/
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The angular velocity of a moving orthonormal triple

Let `e` be a smooth frame of a manifold without boundary, with structure functions `c`, and let
`R 0, R 1, R 2 : M → Fin 3 → ℝ` be a smooth moving orthonormal triple of vectors of three-space:
the rows of a map from `M` to the orthogonal group.

* `Manifold.angularVelocity e R k`: the angular velocity `w k` of the triple along the field
  `e k`, half the sum of the cross products `(e k (R j)) × R j`; it is the vector with
  `e k (R i) = R i × w k` (`Manifold.frameDeriv_eq_cross_angularVelocity`).
* `Manifold.frameDeriv_angularVelocity_sub`: the structure equation of Maurer and Cartan,
  `e k (w l) - e l (w k) - ∑ m, c k l m • w m = -(w k × w l)`.
* `Manifold.frameDeriv_dotProduct_rows`: for a smooth field `n` of vectors of three-space, the
  field `n'` of the components `R i · n` has the derivatives with the components of
  `e k n + w k × n`.
* `Manifold.dotProduct_cross_frameDeriv_rows`: if the triple has determinant one and `n` is a
  field of unit vectors, then
  `n' · (e k n' × e l n') = n · (e k n × e l n) - (e k (β l) - e l (β k) - ∑ m, c k l m * β m)`
  with `β k = n · w k`.  The left side and the first term on the right are the values on
  `(e k, e l)` of the pull-backs of the area form of the unit sphere by `n'` and by `n`, and the
  last term is the value of the exterior derivative of the one-form with the components `β k`:
  the two pull-backs differ by an exact form.

The rules of calculus for the derivative along a frame field of the cross product and of the dot
product of two functions are proved on the way (`Manifold.frameDeriv_fun_cross`,
`Manifold.frameDeriv_fun_dotProduct`).
-/

open Set Matrix
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Algebra

variable {r : Fin 3 → Fin 3 → ℝ}

/-- An orthonormal triple of vectors of three-space spans it: every vector is the sum of its
components along the triple. -/
theorem sum_dotProduct_smul_of_orthonormal
    (hr : ∀ i j, r i ⬝ᵥ r j = if i = j then 1 else 0) (v : Fin 3 → ℝ) :
    ∑ i, (r i ⬝ᵥ v) • r i = v := by
  have h1 : (Matrix.of r) * (Matrix.of r)ᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hr i j
  have h2 : (Matrix.of r)ᵀ * Matrix.of r = 1 := mul_eq_one_comm.mp h1
  ext m
  have h3 := congrFun (congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A *ᵥ v) h2) m
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply, Finset.sum_mul] at h3
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h4 : ∑ y, ∑ x, r x y * v y * r x m = ∑ i, ∑ i_1, r i_1 m * r i_1 i * v i :=
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  rw [h4, h3]
  simp

/-- The cross product of `r × a` and `r × b` is the multiple of `r` by the triple product
`r · (a × b)`. -/
theorem cross_cross_self_left (r a b : Fin 3 → ℝ) :
    (r ⨯₃ a) ⨯₃ (r ⨯₃ b) = (r ⬝ᵥ (a ⨯₃ b)) • r := by
  simp_rw [cross_apply, vec3_dotProduct]
  ext i
  fin_cases i <;> simp <;> ring

/-- For an orthonormal triple `r`, the sum of the cross products of `r j × a` and `r j × b` is
`a × b`. -/
theorem sum_cross_cross_of_orthonormal
    (hr : ∀ i j, r i ⬝ᵥ r j = if i = j then 1 else 0) (a b : Fin 3 → ℝ) :
    ∑ j, (r j ⨯₃ a) ⨯₃ (r j ⨯₃ b) = a ⨯₃ b := by
  simp only [cross_cross_self_left]
  exact sum_dotProduct_smul_of_orthonormal hr _

/-- For an orthonormal triple `r` and vectors `d i` with `d i · r j + r i · d j = 0`, as the
derivatives of a moving orthonormal triple, each `d i` is the cross product of `r i` with half
the sum of the `d j × r j`. -/
theorem cross_half_sum_cross_of_orthonormal
    (hr : ∀ i j, r i ⬝ᵥ r j = if i = j then 1 else 0) {d : Fin 3 → Fin 3 → ℝ}
    (hd : ∀ i j, d i ⬝ᵥ r j + r i ⬝ᵥ d j = 0) (i : Fin 3) :
    r i ⨯₃ ((1 / 2 : ℝ) • ∑ j, d j ⨯₃ r j) = d i := by
  have h1 : ∀ j, r i ⨯₃ (d j ⨯₃ r j) = (r i ⬝ᵥ r j) • d j + (r j ⬝ᵥ d i) • r j := by
    intro j
    rw [cross_cross_eq_smul_sub_smul']
    have h2 : d j ⬝ᵥ r i = -(r j ⬝ᵥ d i) := by
      linarith [hd j i]
    rw [h2, neg_smul, sub_neg_eq_add]
  rw [map_smul, map_sum]
  simp only [h1, Finset.sum_add_distrib, sum_dotProduct_smul_of_orthonormal hr, hr]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← two_smul ℝ (d i), smul_smul]
  norm_num

/-- The triple product of the vectors of components of three vectors along a triple `r`: it is
the triple product of the three vectors times the determinant of `r`. -/
theorem dotProduct_cross_of_rows (r : Fin 3 → Fin 3 → ℝ) (a b c : Fin 3 → ℝ) :
    (fun i => r i ⬝ᵥ a) ⬝ᵥ ((fun i => r i ⬝ᵥ b) ⨯₃ (fun i => r i ⬝ᵥ c)) =
      (Matrix.of r).det * (a ⬝ᵥ (b ⨯₃ c)) := by
  rw [triple_product_eq_det, triple_product_eq_det]
  have h : ![fun i => r i ⬝ᵥ a, fun i => r i ⬝ᵥ b, fun i => r i ⬝ᵥ c] =
      (Matrix.of ![a, b, c]) * (Matrix.of r)ᵀ := by
    ext m i
    rw [Matrix.mul_apply]
    fin_cases m <;> simp [dotProduct, mul_comm]
  rw [h, Matrix.det_mul, Matrix.det_transpose, mul_comm]
  rfl

/-- The triple product `n · ((p + w × n) × (p' + w' × n))` for a unit vector `n` and vectors
`p`, `p'` orthogonal to it. -/
theorem dotProduct_cross_add_cross {n p p' w w' : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hp : n ⬝ᵥ p = 0) (hp' : n ⬝ᵥ p' = 0) :
    n ⬝ᵥ ((p + w ⨯₃ n) ⨯₃ (p' + w' ⨯₃ n)) =
      n ⬝ᵥ (p ⨯₃ p') + n ⬝ᵥ (w ⨯₃ w') + w ⬝ᵥ p' - w' ⬝ᵥ p := by
  simp only [dotProduct, Fin.sum_univ_three] at hn hp hp'
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply, cons_val_zero,
    cons_val_one, cons_val_two, head_cons, tail_cons]
  linear_combination (n 0 * (w 1 * w' 2 - w 2 * w' 1) + n 1 * (w 2 * w' 0 - w 0 * w' 2)
      + n 2 * (w 0 * w' 1 - w 1 * w' 0) + (w 0 * p' 0 + w 1 * p' 1 + w 2 * p' 2)
      - (w' 0 * p 0 + w' 1 * p 1 + w' 2 * p 2)) * hn
    - (w 0 * n 0 + w 1 * n 1 + w 2 * n 2) * hp' + (w' 0 * n 0 + w' 1 * n 1 + w' 2 * n 2) * hp

end Algebra

section Rules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}

/-- The Leibniz rule for the cross product of two differentiable functions. -/
theorem frameDeriv_fun_cross (e : ι → (x : M) → TangentSpace I x) (i : ι)
    {a b : M → Fin 3 → ℝ} {x : M} (ha : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) a x)
    (hb : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) b x) :
    frameDeriv e i (fun y => a y ⨯₃ b y) x =
      a x ⨯₃ frameDeriv e i b x + frameDeriv e i a x ⨯₃ b x :=
  (frameDeriv_fun_bilin e i (crossProduct (R := ℝ)).toContinuousBilinearMap ha hb).trans
    (add_comm _ _)

/-- The Leibniz rule for the dot product of two differentiable functions. -/
theorem frameDeriv_fun_dotProduct (e : ι → (x : M) → TangentSpace I x) (i : ι)
    {a b : M → Fin 3 → ℝ} {x : M} (ha : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) a x)
    (hb : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) b x) :
    frameDeriv e i (fun y => a y ⬝ᵥ b y) x =
      a x ⬝ᵥ frameDeriv e i b x + frameDeriv e i a x ⬝ᵥ b x :=
  (frameDeriv_fun_bilin e i (dotProductBilin ℝ ℝ (m := Fin 3) (A := ℝ)).toContinuousBilinearMap
    ha hb).trans (add_comm _ _)

/-- The cross product of two smooth functions is smooth. -/
theorem contMDiff_cross {a b : M → Fin 3 → ℝ} (ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => a y ⨯₃ b y :=
  contMDiff_bilin (crossProduct (R := ℝ)).toContinuousBilinearMap ha hb

/-- The dot product of two smooth functions is smooth. -/
theorem contMDiff_dotProduct {a b : M → Fin 3 → ℝ} (ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    ContMDiff I 𝓘(ℝ) ∞ fun y => a y ⬝ᵥ b y :=
  contMDiff_bilin (dotProductBilin ℝ ℝ (m := Fin 3) (A := ℝ)).toContinuousBilinearMap ha hb

end Rules

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The angular velocity along the field `e k` of a moving triple `R` of vectors of three-space:
half the sum of the cross products `(e k (R j)) × R j`.  For an orthonormal triple it is the
vector `w` with `e k (R i) = R i × w` (`Manifold.frameDeriv_eq_cross_angularVelocity`). -/
def angularVelocity (e : ι → (x : M) → TangentSpace I x) (R : Fin 3 → M → Fin 3 → ℝ) (k : ι)
    (x : M) : Fin 3 → ℝ :=
  (1 / 2 : ℝ) • ∑ j, frameDeriv e k (R j) x ⨯₃ R j x

variable {R : Fin 3 → M → Fin 3 → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [Fintype ι] in
/-- The derivative of a vector of a moving orthonormal triple is its cross product with the
angular velocity. -/
theorem frameDeriv_eq_cross_angularVelocity
    (hR : ∀ i, MDifferentiable I 𝓘(ℝ, Fin 3 → ℝ) (R i))
    (hRo : ∀ x i j, R i x ⬝ᵥ R j x = if i = j then 1 else 0) (k : ι) (i : Fin 3) (x : M) :
    frameDeriv e k (R i) x = R i x ⨯₃ angularVelocity e R k x := by
  refine (cross_half_sum_cross_of_orthonormal (hRo x) (d := fun j => frameDeriv e k (R j) x)
    ?_ i).symm
  intro i j
  have h := frameDeriv_fun_dotProduct e k (hR i x) (hR j x)
  have hc : (fun y => R i y ⬝ᵥ R j y) = fun _ => (if i = j then (1 : ℝ) else 0) :=
    funext fun y => hRo y i j
  rw [hc, frameDeriv_fun_const] at h
  linarith

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [Fintype ι] in
/-- The angular velocity of a smooth moving triple along a smooth field is smooth. -/
theorem contMDiff_angularVelocity
    (hE : ∀ k, ContMDiff I I.tangent ∞ fun x => (⟨x, e k x⟩ : TangentBundle I M))
    (hR : ∀ i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (R i)) (k : ι) :
    ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (angularVelocity e R k) := by
  unfold angularVelocity
  refine (contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ fun _ : M => (1 / 2 : ℝ)).smul
    (contMDiff_finsetSum fun j _ => ?_)
  exact contMDiff_cross (contMDiff_frameDeriv (hE k) (hR j)) (hR j)

/-- **The structure equation of the angular velocity.**  For a smooth moving orthonormal triple
of vectors of three-space over a manifold with a smooth frame `e`, the angular velocities
`w k` along the frame fields satisfy
`e k (w l) - e l (w k) - ∑ m, c k l m • w m = -(w k × w l)`, with `c` the structure functions of
the frame: the equation of Maurer and Cartan. -/
theorem frameDeriv_angularVelocity_sub (he : IsLocalFrameOn I E ∞ e univ)
    (hR : ∀ i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (R i))
    (hRo : ∀ x i j, R i x ⬝ᵥ R j x = if i = j then 1 else 0) (k l : ι) (x : M) :
    frameDeriv e k (angularVelocity e R l) x - frameDeriv e l (angularVelocity e R k) x
        - ∑ m, structureFunction he k l m x • angularVelocity e R m x =
      -(angularVelocity e R k x ⨯₃ angularVelocity e R l x) := by
  have hE : ∀ k, ContMDiff I I.tangent ∞ fun x => (⟨x, e k x⟩ : TangentBundle I M) :=
    fun k => contMDiffOn_univ.1 (he.contMDiffOn k)
  have hRd : ∀ i, MDifferentiable I 𝓘(ℝ, Fin 3 → ℝ) (R i) :=
    fun i => (hR i).mdifferentiable (by simp)
  have hdR : ∀ k i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (frameDeriv e k (R i)) :=
    fun k i => contMDiff_frameDeriv (hE k) (hR i)
  -- the derivative of the angular velocity
  have key : ∀ k l : ι, frameDeriv e k (angularVelocity e R l) x =
      (1 / 2 : ℝ) • ∑ j, (frameDeriv e l (R j) x ⨯₃ frameDeriv e k (R j) x
        + frameDeriv e k (frameDeriv e l (R j)) x ⨯₃ R j x) := by
    intro k l
    have h1 : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ)
        (fun y => ∑ j, frameDeriv e l (R j) y ⨯₃ R j y) x :=
      (contMDiff_finsetSum fun j _ => contMDiff_cross (hdR l j) (hR j)).mdifferentiable
        (by simp) x
    have h2 := frameDeriv_clm_apply e k ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) h1
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply] at h2
    unfold angularVelocity
    rw [h2, frameDeriv_finsetSum e k Finset.univ fun j _ =>
      (contMDiff_cross (hdR l j) (hR j)).mdifferentiable (by simp) x]
    congr 1
    exact Finset.sum_congr rfl fun j _ =>
      frameDeriv_fun_cross e k ((hdR l j).mdifferentiable (by simp) x) (hRd j x)
  -- the commutator of the second derivatives
  have hcomm : ∀ j, frameDeriv e k (frameDeriv e l (R j)) x
      - frameDeriv e l (frameDeriv e k (R j)) x =
        ∑ m, structureFunction he k l m x • frameDeriv e m (R j) x :=
    fun j => frameDeriv_frameDeriv_sub he k l (hR j) x
  -- the sum of the products of the first derivatives
  have hS : ∑ j, frameDeriv e l (R j) x ⨯₃ frameDeriv e k (R j) x =
      -(angularVelocity e R k x ⨯₃ angularVelocity e R l x) := by
    simp only [frameDeriv_eq_cross_angularVelocity hRd hRo]
    rw [sum_cross_cross_of_orthonormal (hRo x), cross_anticomm]
  have hT : ∑ j, (frameDeriv e k (frameDeriv e l (R j)) x
      - frameDeriv e l (frameDeriv e k (R j)) x) ⨯₃ R j x =
        (2 : ℝ) • ∑ m, structureFunction he k l m x • angularVelocity e R m x := by
    simp only [hcomm, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    rw [Finset.sum_comm]
    unfold angularVelocity
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring
  have hanti : ∑ j, frameDeriv e k (R j) x ⨯₃ frameDeriv e l (R j) x =
      -∑ j, frameDeriv e l (R j) x ⨯₃ frameDeriv e k (R j) x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => (cross_anticomm _ _).symm
  rw [key k l, key l k, ← hS]
  have hT' : ∑ j, frameDeriv e k (frameDeriv e l (R j)) x ⨯₃ R j x
      - ∑ j, frameDeriv e l (frameDeriv e k (R j)) x ⨯₃ R j x =
        (2 : ℝ) • ∑ m, structureFunction he k l m x • angularVelocity e R m x := by
    rw [← hT, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_sub, LinearMap.sub_apply]
  simp only [Finset.sum_add_distrib]
  rw [hanti]
  have h2 : ∑ m, structureFunction he k l m x • angularVelocity e R m x =
      (1 / 2 : ℝ) • (∑ j, frameDeriv e k (frameDeriv e l (R j)) x ⨯₃ R j x
      - ∑ j, frameDeriv e l (frameDeriv e k (R j)) x ⨯₃ R j x) := by
    rw [hT', smul_smul]
    norm_num
  rw [h2]
  module

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [Fintype ι] in
/-- The derivative of the components `R i · n` of a vector field `n` of three-space along a
moving orthonormal triple `R`: they are the components of `e k n + w k × n`, with `w` the
angular velocity. -/
theorem frameDeriv_dotProduct_rows
    (hR : ∀ i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (R i))
    (hRo : ∀ x i j, R i x ⬝ᵥ R j x = if i = j then 1 else 0) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (k : ι) (x : M) :
    frameDeriv e k (fun y i => R i y ⬝ᵥ n y) x =
      fun i => R i x ⬝ᵥ (frameDeriv e k n x + angularVelocity e R k x ⨯₃ n x) := by
  have hRd : ∀ i, MDifferentiable I 𝓘(ℝ, Fin 3 → ℝ) (R i) :=
    fun i => (hR i).mdifferentiable (by simp)
  have hnd : MDifferentiable I 𝓘(ℝ, Fin 3 → ℝ) n := hn.mdifferentiable (by simp)
  have hf : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (fun y i => R i y ⬝ᵥ n y) x :=
    (contMDiff_pi_space.2 fun i => contMDiff_dotProduct (hR i) hn).mdifferentiable (by simp) x
  funext i
  have h1 := frameDeriv_clm_apply e k
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) hf
  simp only [ContinuousLinearMap.proj_apply] at h1
  rw [← h1, frameDeriv_fun_dotProduct e k (hRd i x) (hnd x),
    frameDeriv_eq_cross_angularVelocity hRd hRo, dotProduct_add]
  congr 1
  rw [dotProduct_comm, triple_product_permutation]

/-- **The area form of a rotated unit field.**  Let `e` be a smooth frame of a manifold without
boundary with structure functions `c`, `R` a smooth moving orthonormal triple of vectors of
three-space with determinant one, with angular velocities `w k` along the frame fields, and `n`
a smooth field of unit vectors of three-space.  For the field `n'` of the components
`R i · n`, the rotated field,
`n' · (e k n' × e l n') = n · (e k n × e l n) - (e k (β l) - e l (β k) - ∑ m, c k l m * β m)`
with `β k = n · w k`: the pull-backs of the area form of the sphere by `n'` and by `n` differ by
the exterior derivative of the one-form with the components `-β k`. -/
theorem dotProduct_cross_frameDeriv_rows (he : IsLocalFrameOn I E ∞ e univ)
    (hR : ∀ i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (R i))
    (hRo : ∀ x i j, R i x ⬝ᵥ R j x = if i = j then 1 else 0)
    (hdet : ∀ x, (Matrix.of fun i => R i x).det = 1) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) (k l : ι) (x : M) :
    (fun i => R i x ⬝ᵥ n x) ⬝ᵥ (frameDeriv e k (fun y i => R i y ⬝ᵥ n y) x ⨯₃
        frameDeriv e l (fun y i => R i y ⬝ᵥ n y) x) =
      n x ⬝ᵥ (frameDeriv e k n x ⨯₃ frameDeriv e l n x)
        - (frameDeriv e k (fun y => n y ⬝ᵥ angularVelocity e R l y) x
          - frameDeriv e l (fun y => n y ⬝ᵥ angularVelocity e R k y) x
          - ∑ m, structureFunction he k l m x * (n x ⬝ᵥ angularVelocity e R m x)) := by
  have hE : ∀ k, ContMDiff I I.tangent ∞ fun x => (⟨x, e k x⟩ : TangentBundle I M) :=
    fun k => contMDiffOn_univ.1 (he.contMDiffOn k)
  have hRd : ∀ i, MDifferentiable I 𝓘(ℝ, Fin 3 → ℝ) (R i) :=
    fun i => (hR i).mdifferentiable (by simp)
  have hnd : MDifferentiable I 𝓘(ℝ, Fin 3 → ℝ) n := hn.mdifferentiable (by simp)
  have hwd : ∀ k, MDifferentiable I 𝓘(ℝ, Fin 3 → ℝ) (angularVelocity e R k) :=
    fun k => (contMDiff_angularVelocity hE hR k).mdifferentiable (by simp)
  -- the derivatives of `n` are orthogonal to `n`
  have hp : ∀ k, n x ⬝ᵥ frameDeriv e k n x = 0 := by
    intro k
    have h := frameDeriv_fun_dotProduct e k (hnd x) (hnd x)
    have hc : (fun y => n y ⬝ᵥ n y) = fun _ => (1 : ℝ) := funext hn1
    rw [hc, frameDeriv_fun_const, dotProduct_comm (frameDeriv e k n x)] at h
    linarith
  -- the left side
  rw [frameDeriv_dotProduct_rows hR hRo hn k x, frameDeriv_dotProduct_rows hR hRo hn l x,
    dotProduct_cross_of_rows, hdet x, one_mul,
    dotProduct_cross_add_cross (hn1 x) (hp k) (hp l)]
  -- the exterior derivative of `β`
  rw [frameDeriv_fun_dotProduct e k (hnd x) (hwd l x),
    frameDeriv_fun_dotProduct e l (hnd x) (hwd k x)]
  have hMC := frameDeriv_angularVelocity_sub he hR hRo k l x
  have h3 : n x ⬝ᵥ frameDeriv e k (angularVelocity e R l) x
      - n x ⬝ᵥ frameDeriv e l (angularVelocity e R k) x
      - ∑ m, structureFunction he k l m x * (n x ⬝ᵥ angularVelocity e R m x) =
        -(n x ⬝ᵥ (angularVelocity e R k x ⨯₃ angularVelocity e R l x)) := by
    rw [← dotProduct_neg, ← hMC, dotProduct_sub, dotProduct_sub, dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (angularVelocity e R k x) (frameDeriv e l n x),
    dotProduct_comm (angularVelocity e R l x) (frameDeriv e k n x)]
  linarith

end Calculus

end Manifold
