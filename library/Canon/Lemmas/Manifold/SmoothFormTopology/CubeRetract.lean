/-
Closed manifolds as smooth retracts in the unit cube.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.Analysis.EllipticTorus.Periodization
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.SmoothRetraction

/-!
# Closed manifolds as retracts in the unit cube

A nonempty closed manifold is a smooth retract of an open set of a Euclidean space, and it may be
put into the open unit cube.

## Main definitions

* `Manifold.CubeRetract n X`: the embedding, the retraction and a cut-off function.

## Main results

* `Manifold.CubeRetract.nonempty`: closed manifolds have one.
* `Manifold.CubeRetract.contDiff_cut_mul`: the forms of the manifold, carried over to the cube.
* `Manifold.CubeRetract.pullback_value`: back on the manifold they are the given forms.
-/

open Set EllipticTorus
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- A manifold as a smooth retract of an open set, with a cut-off function that is supported in
the open set and in the open unit cube and is one on the manifold. -/
structure CubeRetract (n : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] where
  /-- The dimension of the cube. -/
  dim : ℕ
  /-- The embedding. -/
  emb : X → Fin dim → ℝ
  /-- The retraction. -/
  proj : (Fin dim → ℝ) → X
  /-- The open set on which the retraction is smooth. -/
  tube : Set (Fin dim → ℝ)
  /-- The cut-off function. -/
  cut : (Fin dim → ℝ) → ℝ
  isOpen_tube : IsOpen tube
  contMDiff_emb : ContMDiff (𝓡 n) 𝓘(ℝ, Fin dim → ℝ) ∞ emb
  contMDiffOn_proj : ContMDiffOn 𝓘(ℝ, Fin dim → ℝ) (𝓡 n) ∞ proj tube
  proj_emb : ∀ x, proj (emb x) = x
  contDiff_cut : ContDiff ℝ ∞ cut
  tsupport_cut : tsupport cut ⊆ tube ∩ openCube (Fin dim)
  cut_emb : ∀ x, cut (emb x) = 1

namespace CubeRetract

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X]

/-- A nonempty closed manifold is a retract in the unit cube. -/
theorem nonempty [CompactSpace X] [T2Space X] [Nonempty X] : Nonempty (CubeRetract n X) := by
  obtain ⟨N, ι, U, r, hι, hU, hr, hιU, hrι⟩ := exists_smooth_retraction (n := n) (M := X)
  obtain ⟨S, hS⟩ := (isCompact_range hι.continuous).isBounded.exists_pos_norm_le
  let L := EuclideanSpace.equiv (Fin N) ℝ
  let emb (x : X) : Fin N → ℝ := (4 * S)⁻¹ • L (ι x) + fun _ => 1 / 2
  let A (y : Fin N → ℝ) : EuclideanSpace ℝ (Fin N) := L.symm ((4 * S) • (y - fun _ => 1 / 2))
  have hS0 : 4 * S ≠ 0 := by linarith [hS.1]
  have hA : ContDiff ℝ ∞ A := L.symm.contDiff.comp (contDiff_const_smul _ |>.comp
    (contDiff_id.sub contDiff_const))
  have hAe (x : X) : A (emb x) = ι x := by
    simp only [A, emb, add_sub_cancel_right, smul_inv_smul₀ hS0, L.symm_apply_apply]
  have hemb : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ emb :=
    (((contDiff_const_smul (4 * S)⁻¹).comp L.contDiff).add contDiff_const).contMDiff.comp hι
  have hcube (x : X) : emb x ∈ openCube (Fin N) := fun i _ => by
    have h := abs_le.1 ((PiLp.norm_apply_le (ι x) i).trans (hS.2 _ (mem_range_self x)))
    have he : emb x i = (4 * S)⁻¹ * ι x i + 1 / 2 := rfl
    have h1 : (4 * S)⁻¹ * S = 1 / 4 := by field_simp [hS.1.ne']
    have h2 : 0 < (4 * S)⁻¹ := by have := hS.1; positivity
    rw [he]
    constructor <;> nlinarith
  obtain ⟨χ, hχ, -, hχs, -, W, -, hW, hχ1⟩ := DiracSystem.exists_cutoff
    (isCompact_range hemb.continuous) ((hU.preimage hA.continuous).inter
      (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo))
    (by rintro _ ⟨x, rfl⟩; exact ⟨by rw [mem_preimage, hAe]; exact hιU x, hcube x⟩)
  exact ⟨{
    dim := N
    emb := emb
    proj := r ∘ A
    tube := A ⁻¹' U
    cut := χ
    isOpen_tube := hU.preimage hA.continuous
    contMDiff_emb := hemb
    contMDiffOn_proj := hr.comp hA.contMDiff.contMDiffOn fun y hy => hy
    proj_emb := fun x => by rw [Function.comp_apply, hAe, hrι]
    contDiff_cut := hχ
    tsupport_cut := hχs
    cut_emb := fun x => hχ1 _ (hW (mem_range_self x)) }⟩

variable (R : CubeRetract n X) {q : ℕ}

/-- The value of the pull-back of a form along the retraction on constant vectors. -/
def value (α : (x : X) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) (v : Fin q → Fin R.dim → ℝ)
    (y : Fin R.dim → ℝ) : ℝ :=
  pullback 𝓘(ℝ, Fin R.dim → ℝ) (𝓡 n) R.proj α y v

/-- The value of a smooth form is smooth on the tube. -/
theorem contDiffOn_value {α : (x : X) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 n) α) (v : Fin q → Fin R.dim → ℝ) :
    ContDiffOn ℝ ∞ (R.value α v) R.tube := by
  intro y hy
  have h := contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, Fin R.dim → ℝ)) (I' := 𝓡 n)
    (f := R.proj) (x := y) (η := α) (by
      filter_upwards [R.isOpen_tube.mem_nhds hy] with z hz
      exact R.contMDiffOn_proj.contMDiffAt (R.isOpen_tube.mem_nhds hz))
    ((hα (R.proj y)).contDiffAt ((isOpen_extChartAt_target _).mem_nhds
      (mem_extChartAt_target _))).contDiffWithinAt
  have hv : R.value α v = fun z => formInChartB 𝓘(ℝ, Fin R.dim → ℝ) y
      (pullback 𝓘(ℝ, Fin R.dim → ℝ) (𝓡 n) R.proj α) z v := by
    funext z
    have ht (w : Fin R.dim → ℝ) : tangentCoordChange 𝓘(ℝ, Fin R.dim → ℝ) y z z w = w := by
      simp
    exact congrArg (pullback 𝓘(ℝ, Fin R.dim → ℝ) (𝓡 n) R.proj α z) (funext fun i => (ht (v i)).symm)
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
  rw [hv]
  exact ((ContinuousAlternatingMap.apply ℝ (Fin R.dim → ℝ) ℝ v).contDiff.contDiffAt.comp y
    h).contDiffWithinAt

/-- Cut off, the value of a smooth form is a smooth function supported in the unit cube. -/
theorem contDiff_cut_mul {α : (x : X) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 n) α) (v : Fin q → Fin R.dim → ℝ) :
    ContDiff ℝ ∞ (fun y => R.cut y * R.value α v y) ∧
      tsupport (fun y => R.cut y * R.value α v y) ⊆ openCube (Fin R.dim) :=
  ⟨DiracSystem.contDiff_smul_of_contDiffOn R.isOpen_tube R.contDiff_cut
    (R.tsupport_cut.trans inter_subset_left) (R.contDiffOn_value hα v),
    tsupport_mul_subset_left.trans (R.tsupport_cut.trans inter_subset_right)⟩

omit [IsManifold (𝓡 n) ∞ X] in
/-- On the manifold the pull-back along the embedding gives the form back. -/
theorem pullback_value {α : (x : X) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ} (x : X)
    (w : Fin q → EuclideanSpace ℝ (Fin n)) :
    R.value α (fun i => mfderiv (𝓡 n) 𝓘(ℝ, Fin R.dim → ℝ) R.emb x (w i)) (R.emb x) = α x w := by
  have hx : R.emb x ∈ R.tube := (R.tsupport_cut (subset_tsupport _ (by
    rw [Function.mem_support, R.cut_emb]
    exact one_ne_zero))).1
  have hp : MDifferentiableAt 𝓘(ℝ, Fin R.dim → ℝ) (𝓡 n) R.proj (R.emb x) :=
    (R.contMDiffOn_proj.contMDiffAt (R.isOpen_tube.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := hasMFDerivAt_unique (hp.hasMFDerivAt.comp x
    (R.contMDiff_emb.mdifferentiableAt (by simp)).hasMFDerivAt)
    ((hasMFDerivAt_id x).congr_of_eventuallyEq (.of_forall R.proj_emb))
  have hc : (fun i => mfderiv 𝓘(ℝ, Fin R.dim → ℝ) (𝓡 n) R.proj (R.emb x)
      (mfderiv (𝓡 n) 𝓘(ℝ, Fin R.dim → ℝ) R.emb x (w i))) = w :=
    funext fun i => congrArg (fun L => L (w i)) h
  have key : ∀ x', x' = x → α x' w = α x w := by
    rintro _ rfl
    rfl
  exact (congrArg (α (R.proj (R.emb x))) hc).trans (key _ (R.proj_emb x))

end CubeRetract

end Manifold
