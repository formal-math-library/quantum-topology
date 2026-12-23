/-
The structure functions of a frame, in terms of another frame.
-/
import Canon.Lemmas.Manifold.FrameComparison.Volume
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# The structure functions of two frames

Let `e` and `e'` be two smooth frames with `e' i = ∑ k, A i k • e k`, where `A` is the matrix of
`e'` in `e` (`Manifold.frameMatrix`).  The bracket of vector fields is a derivation in each
argument over combinations whose coefficients are functions
(`Manifold.mlieBracket_sum_fun_smul_right`, `Manifold.mlieBracket_sum_fun_smul_left`), and so the
structure functions `c'` of `e'` are given by those of `e` and the derivatives of `A`
(`Manifold.sum_structureFunction_mul_frameMatrix`):
`∑ m, c' i j m * A m n = ∑ k l, A i k * A j l * c k l n + e' i (A j n) - e' j (A i n)`.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e e' : ι → (x : M) → TangentSpace I x}

/-- The bracket of a vector field with a combination of vector fields whose coefficients are
functions: `[V, ∑ l, g l • Y l] = ∑ l, ((V (g l)) • Y l + g l • [V, Y l])`. -/
theorem mlieBracket_sum_fun_smul_right {κ : Type*} (s : Finset κ)
    (V : (x : M) → TangentSpace I x) {g : κ → M → ℝ} {Y : κ → (x : M) → TangentSpace I x}
    {x : M} (hg : ∀ l, MDifferentiableAt I 𝓘(ℝ) (g l) x)
    (hY : ∀ l, MDifferentiableAt I I.tangent (fun y => (⟨y, Y l y⟩ : TangentBundle I M)) x) :
    VectorField.mlieBracket I V (fun y => ∑ l ∈ s, g l y • Y l y) x =
      ∑ l ∈ s, (mvfderiv I (g l) x (V x) • Y l x
        + g l x • VectorField.mlieBracket I V (Y l) x) := by
  classical
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) ENat.LEInfty.out
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun (VectorField.mlieBracket_zero_right (I := I) (W := V)) x
  | insert a s ha ih =>
    have h1 : MDifferentiableAt I I.tangent
        (fun y => (⟨y, g a y • Y a y⟩ : TangentBundle I M)) x := (hg a).smul_section (hY a)
    have h2 : MDifferentiableAt I I.tangent
        (fun y => (⟨y, ∑ l ∈ s, g l y • Y l y⟩ : TangentBundle I M)) x :=
      .sum_section fun l _ => (hg l).smul_section (hY l)
    have h3 := VectorField.mlieBracket_add_right (V := V) h1 h2
    have h4 := VectorField.mlieBracket_smul_right (V := V) (hg a) (hY a)
    simp only [Finset.sum_insert ha]
    rw [← ih, ← h4]
    exact h3

/-- The bracket of a combination of vector fields, whose coefficients are functions, with a
vector field: `[∑ k, f k • X k, W] = ∑ k, (-(W (f k)) • X k + f k • [X k, W])`. -/
theorem mlieBracket_sum_fun_smul_left {κ : Type*} (s : Finset κ)
    (W : (x : M) → TangentSpace I x) {f : κ → M → ℝ} {X : κ → (x : M) → TangentSpace I x}
    {x : M} (hf : ∀ k, MDifferentiableAt I 𝓘(ℝ) (f k) x)
    (hX : ∀ k, MDifferentiableAt I I.tangent (fun y => (⟨y, X k y⟩ : TangentBundle I M)) x) :
    VectorField.mlieBracket I (fun y => ∑ k ∈ s, f k y • X k y) W x =
      ∑ k ∈ s, (-(mvfderiv I (f k) x (W x) • X k x)
        + f k x • VectorField.mlieBracket I (X k) W x) := by
  rw [VectorField.mlieBracket_swap_apply, mlieBracket_sum_fun_smul_right s W hf hX,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [VectorField.mlieBracket_swap_apply (V := W), smul_neg, neg_add, neg_neg]

/-- **The structure functions of another frame.**  Let `e` and `e'` be two smooth frames and
let `A` be the matrix of `e'` in `e`, so that `e' i = ∑ k, A i k • e k`.  The structure functions
`c'` of `e'` are given by those of `e` and the derivatives of `A`:
`∑ m, c' i j m * A m n = ∑ k l, A i k * A j l * c k l n + e' i (A j n) - e' j (A i n)`. -/
theorem sum_structureFunction_mul_frameMatrix (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (i j n : ι) (x : M) :
    ∑ m, structureFunction he' i j m x * frameMatrix he e' x m n =
      ∑ k, ∑ l, frameMatrix he e' x i k * frameMatrix he e' x j l * structureFunction he k l n x
        + frameDeriv e' i (fun y => frameMatrix he e' y j n) x
        - frameDeriv e' j (fun y => frameMatrix he e' y i n) x := by
  classical
  have hx : x ∈ (univ : Set M) := mem_univ x
  have hA : ∀ a b, MDifferentiableAt I 𝓘(ℝ) (fun y => frameMatrix he e' y a b) x := fun a b =>
    (contMDiff_frameMatrix he he' a b x).mdifferentiableAt (by simp)
  have hE : ∀ l, MDifferentiableAt I I.tangent (fun y => (⟨y, e l y⟩ : TangentBundle I M)) x :=
    fun l => ((he.contMDiffOn l).contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
  have hi : e' i = fun y => ∑ k, frameMatrix he e' y i k • e k y :=
    funext fun y => (sum_frameMatrix_smul he e' i y).symm
  have hj : e' j = fun y => ∑ l, frameMatrix he e' y j l • e l y :=
    funext fun y => (sum_frameMatrix_smul he e' j y).symm
  -- the bracket of the new fields in terms of the old ones
  have h1 : VectorField.mlieBracket I (e' i) (e' j) x =
      ∑ l, (mvfderiv I (fun y => frameMatrix he e' y j l) x (e' i x) • e l x
        + frameMatrix he e' x j l • VectorField.mlieBracket I (e' i) (e l) x) := by
    conv_lhs => rw [hj]
    exact mlieBracket_sum_fun_smul_right Finset.univ (e' i)
      (g := fun l y => frameMatrix he e' y j l) (fun l => hA j l) hE
  have h2 : ∀ l, VectorField.mlieBracket I (e' i) (e l) x =
      ∑ k, (-(mvfderiv I (fun y => frameMatrix he e' y i k) x (e l x) • e k x)
        + frameMatrix he e' x i k • VectorField.mlieBracket I (e k) (e l) x) := by
    intro l
    conv_lhs => rw [hi]
    exact mlieBracket_sum_fun_smul_left Finset.univ (e l)
      (f := fun k y => frameMatrix he e' y i k) (fun k => hA i k) hE
  -- the left side is the coefficient of the bracket
  have hL : ∑ m, structureFunction he' i j m x * frameMatrix he e' x m n =
      he.coeff n x (VectorField.mlieBracket I (e' i) (e' j) x) := by
    conv_rhs => rw [he'.coeff_sum_eq (VectorField.mlieBracket I (e' i) (e' j)) hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  -- the derivative along `e' j` as a combination of the derivatives along the `e l`
  have hd : frameDeriv e' j (fun y => frameMatrix he e' y i n) x =
      ∑ l, frameMatrix he e' x j l * mvfderiv I (fun y => frameMatrix he e' y i n) x (e l x) := by
    unfold frameDeriv
    conv_lhs => rw [← sum_frameMatrix_smul he e' j x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul]
    rfl
  rw [hL, h1, map_sum, hd]
  simp only [map_add, map_smul, smul_eq_mul, h2, map_sum, map_neg, he.coeff_self hx,
    structureFunction]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_neg_distrib, Finset.mul_sum, mul_add, mul_neg]
  have hc : ∑ l, ∑ k, frameMatrix he e' x j l * (frameMatrix he e' x i k *
        he.coeff n x (VectorField.mlieBracket I (e k) (e l) x)) =
      ∑ k, ∑ l, frameMatrix he e' x i k * frameMatrix he e' x j l *
        he.coeff n x (VectorField.mlieBracket I (e k) (e l) x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hc]
  have hf : mvfderiv I (fun y => frameMatrix he e' y j n) x (e' i x) =
      frameDeriv e' i (fun y => frameMatrix he e' y j n) x := rfl
  rw [hf]
  ring

end Manifold
