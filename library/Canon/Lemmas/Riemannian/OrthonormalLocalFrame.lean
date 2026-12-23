/-
Smooth orthonormal local frames of a Riemannian vector bundle, by Gram-Schmidt.
-/
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Orthonormal local frames

The Gram-Schmidt process, carried out fibre by fibre on a local frame of a Riemannian vector
bundle of class `C^n`, gives an orthonormal local frame of the same class
(`IsLocalFrameOn.gramSchmidtNormed`).  In particular every point has a neighbourhood with such a
frame.
-/

open Bundle Set InnerProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] {n : ℕ∞ω} [IsContMDiffRiemannianBundle I n F V]
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
  {s : ι → (x : M) → V x} {u : Set M}

/-- Gram-Schmidt of sections of class `C^n` which are linearly independent at every point gives
sections of class `C^n`. -/
theorem contMDiffOn_gramSchmidt (hs : ∀ i, CMDiff[u] n (T% (s i)))
    (hli : ∀ x ∈ u, LinearIndependent ℝ fun i => s i x) (i : ι) :
    CMDiff[u] n (T% fun x => gramSchmidt ℝ (fun j => s j x) i) := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have hsum : CMDiff[u] n (T% fun x => ∑ j ∈ Finset.Iio i,
        (inner ℝ (gramSchmidt ℝ (fun k => s k x) j) (s i x) /
          inner ℝ (gramSchmidt ℝ (fun k => s k x) j) (gramSchmidt ℝ (fun k => s k x) j)) •
            gramSchmidt ℝ (fun k => s k x) j) := by
      refine ContMDiffOn.sum_section fun j hj => ?_
      have hj' := ih j (Finset.mem_Iio.1 hj)
      refine ContMDiffOn.smul_section ?_ hj'
      refine (((hj'.inner_bundle hj').inv₀ fun x hx =>
        inner_self_ne_zero.2 (gramSchmidt_ne_zero j (hli x hx))).smul
          (hj'.inner_bundle (hs i))).congr fun x _ => ?_
      rw [div_eq_inv_mul]
      rfl
    refine ((hs i).sub_section hsum).congr fun x _ => ?_
    congr 1
    rw [gramSchmidt_def]
    simp [Submodule.starProjection_singleton]

/-- Normalised Gram-Schmidt of sections of class `C^n` which are linearly independent at every
point gives sections of class `C^n`. -/
theorem contMDiffOn_gramSchmidtNormed (hs : ∀ i, CMDiff[u] n (T% (s i)))
    (hli : ∀ x ∈ u, LinearIndependent ℝ fun i => s i x) (i : ι) :
    CMDiff[u] n (T% fun x => gramSchmidtNormed ℝ (fun j => s j x) i) := by
  have h := contMDiffOn_gramSchmidt hs hli i
  refine ContMDiffOn.congr (ContMDiffOn.smul_section
    (f := fun x => (√(inner ℝ (gramSchmidt ℝ (fun j => s j x) i)
      (gramSchmidt ℝ (fun j => s j x) i)))⁻¹) ?_ h) fun x _ => ?_
  · intro x hx
    have hne : (0 : ℝ) < inner ℝ (gramSchmidt ℝ (fun j => s j x) i)
        (gramSchmidt ℝ (fun j => s j x) i) :=
      real_inner_self_pos.2 (gramSchmidt_ne_zero i (hli x hx))
    refine ContMDiffWithinAt.inv₀ ?_ (Real.sqrt_ne_zero'.2 hne)
    exact ((Real.contDiffAt_sqrt hne.ne').contMDiffAt.comp_contMDiffWithinAt x
      ((h.inner_bundle h) x hx))
  · congr 1
    rw [gramSchmidtNormed, norm_eq_sqrt_real_inner]
    rfl

/-- **Gram-Schmidt of a local frame**: the normalised Gram-Schmidt process makes a local frame of
class `C^n` orthonormal and keeps it a local frame of class `C^n`. -/
theorem IsLocalFrameOn.gramSchmidtNormed (hs : IsLocalFrameOn I F n s u) :
    IsLocalFrameOn I F n (fun i x => InnerProductSpace.gramSchmidtNormed ℝ (fun j => s j x) i) u ∧
      ∀ x ∈ u, Orthonormal ℝ fun i =>
        InnerProductSpace.gramSchmidtNormed ℝ (fun j => s j x) i := by
  have hli : ∀ x ∈ u, LinearIndependent ℝ fun i => s i x := fun x hx => hs.linearIndependent hx
  refine ⟨⟨fun {x} hx => gramSchmidtNormed_linearIndependent (hli x hx), fun {x} hx => ?_,
    fun i => contMDiffOn_gramSchmidtNormed hs.contMDiffOn hli i⟩,
    fun x hx => gramSchmidtNormed_orthonormal (hli x hx)⟩
  rw [span_gramSchmidtNormed_range, span_gramSchmidt]
  exact hs.generating hx
