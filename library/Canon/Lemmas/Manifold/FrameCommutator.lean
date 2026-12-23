/-
The bracket of two vector fields differentiates functions as the commutator.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The bracket of vector fields as a commutator

On a manifold without boundary, the bracket `[X, Y]` of two smooth vector fields, Mathlib's
`VectorField.mlieBracket`, differentiates a smooth function `f` to `X (Y f) - Y (X f)`
(`Manifold.mfderiv_mlieBracket_apply`).  For a smooth frame `e` this reads
`e i (e j f) - e j (e i f) = ∑ k, c i j k • e k f` with the structure functions `c`
(`Manifold.frameDeriv_frameDeriv_sub`).  The proof reads the fields and the function in a chart,
where the statement is Mathlib's `VectorField.fderiv_apply_lieBracket`.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {ι : Type*} {X : ι → (x : M) → TangentSpace I x}

/-- **The bracket of two vector fields is the commutator of the derivatives.**  On a manifold
without boundary, for a family `X` of smooth vector fields and a smooth function `f`, the
derivative of `f` along the bracket `[X i, X j]` is `X i (X j f) - X j (X i f)`. -/
theorem mfderiv_mlieBracket_apply
    (hX : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, X i x⟩ : TangentBundle I M)) (i j : ι)
    {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (x : M) :
    mfderiv I 𝓘(ℝ, V) f x (VectorField.mlieBracket I (X i) (X j) x) =
      frameDeriv X i (frameDeriv X j f) x - frameDeriv X j (frameDeriv X i f) x := by
  set y₀ := extChartAt I x x with hy₀
  have hy : y₀ ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hxy : (extChartAt I x).symm y₀ = x := extChartAt_to_inv x
  have hT : (extChartAt I x).target ∈ 𝓝 y₀ :=
    (isOpen_extChartAt_target_of_boundaryless x).mem_nhds hy
  have hΦ : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x).symm y₀ :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt hT
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le h2
  -- the function and the fields read in the chart
  set F : E → V := f ∘ (extChartAt I x).symm with hF
  have hFs : ContDiffAt ℝ ∞ F y₀ := by
    have h := (hf ((extChartAt I x).symm y₀)).comp y₀ hΦ
    exact contMDiffAt_iff_contDiffAt.1 h
  have hXs : ∀ k, DifferentiableAt ℝ (chartVectorField (X k) x) y₀ := fun k =>
    ((contDiffOn_chartVectorField (hX k) x).contDiffAt hT).differentiableAt (by simp)
  -- derivatives along a field, read in the chart
  have hder : ∀ k, frameDeriv X k f ∘ (extChartAt I x).symm =ᶠ[𝓝 y₀]
      fun y => fderiv ℝ F y (chartVectorField (X k) x y) := by
    intro k
    filter_upwards [hT] with y hy'
    exact (fderiv_comp_extChartAt_symm_chartVectorField (X k) x hy'
      ((hf _).mdifferentiableAt (by simp))).symm
  have hcomm : ∀ k l, frameDeriv X k (frameDeriv X l f) x =
      fderiv ℝ (fun y => fderiv ℝ F y (chartVectorField (X l) x y)) y₀
        (chartVectorField (X k) x y₀) := by
    intro k l
    have h := fderiv_comp_extChartAt_symm_chartVectorField (X k) x hy (h := frameDeriv X l f)
      (((contMDiff_frameDeriv (hX l) hf) _).mdifferentiableAt (by simp))
    rw [hxy] at h
    rw [← (hder l).fderiv_eq, h]
    rfl
  -- the bracket read in the chart
  have hpull := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := I)
    (f := (extChartAt I x).symm) (V := X i) (W := X j) (x₀ := y₀) (n := ∞)
    ((hX i).mdifferentiableAt (by simp)) ((hX j).mdifferentiableAt (by simp)) hΦ h2
  have hE : ∀ Z W : (x : E) → TangentSpace 𝓘(ℝ, E) x,
      VectorField.mlieBracket 𝓘(ℝ, E) Z W = VectorField.lieBracket ℝ Z W := by
    intro Z W
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    exact VectorField.lieBracketWithin_univ
  have hbr : chartVectorField (VectorField.mlieBracket I (X i) (X j)) x y₀ =
      VectorField.lieBracket ℝ (chartVectorField (X i) x) (chartVectorField (X j) x) y₀ :=
    hpull.trans (congrFun (hE _ _) y₀)
  have h3 := fderiv_comp_extChartAt_symm_chartVectorField
    (VectorField.mlieBracket I (X i) (X j)) x hy (h := f) ((hf _).mdifferentiableAt (by simp))
  rw [hxy] at h3
  rw [← h3, hbr, hcomm i j, hcomm j i]
  exact VectorField.fderiv_apply_lieBracket (F := V) hFs h2 (hXs j) (hXs i)

variable [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- **The structure functions are the coefficients of the commutators of the frame fields.**
For a smooth frame `e` on a manifold without boundary and a smooth function `f`,
`e i (e j f) - e j (e i f) = ∑ k, c i j k • e k f`. -/
theorem frameDeriv_frameDeriv_sub (he : IsLocalFrameOn I E ∞ e univ) (i j : ι) {f : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (x : M) :
    frameDeriv e i (frameDeriv e j f) x - frameDeriv e j (frameDeriv e i f) x =
      ∑ k, structureFunction he i j k x • frameDeriv e k f x := by
  rw [← mfderiv_mlieBracket_apply (fun k => contMDiffOn_univ.1 (he.contMDiffOn k)) i j hf x]
  unfold frameDeriv structureFunction
  conv_lhs => rw [he.coeff_sum_eq (VectorField.mlieBracket I (e i) (e j)) (mem_univ x)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => map_smul _ _ _

end Manifold
