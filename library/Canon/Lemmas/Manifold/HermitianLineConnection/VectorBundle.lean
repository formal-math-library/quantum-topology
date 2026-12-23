/-
The Hermitian metric of the complex vector bundle of a Hermitian line bundle.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Lemmas.Manifold.ChernWeil.LineCurvature
import Canon.Lemmas.Manifold.HermitianLineConnection.UnitBundle

/-!
# Hermitian line bundles with connection forms as vector bundles with unitary connection

A `Manifold.HermitianLineConnection` gives unit frames and their connection forms.  Its vector
bundle `Manifold.HermitianLineConnection.core` has a Hermitian metric for which the frames are unit
vectors, and the connection is unitary.

* `Manifold.HermitianLineConnection.prequantumConnection`: the connection, with its curvature.
-/

open Bundle Set
open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.HermitianLineConnection

variable {E H M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {B : HermitianLineConnection I M}

variable (B) in
/-- The fibres of the vector bundle, with their metric. -/
def HermitianFiber (x : M) : Type := B.core.Fiber x

instance (x : M) : NormedAddCommGroup (B.HermitianFiber x) := inferInstanceAs (NormedAddCommGroup ℂ)

instance (x : M) : InnerProductSpace ℂ (B.HermitianFiber x) :=
  inferInstanceAs (InnerProductSpace ℂ ℂ)

instance : TopologicalSpace (TotalSpace ℂ B.HermitianFiber) :=
  inferInstanceAs (TopologicalSpace B.core.TotalSpace)

instance : FiberBundle ℂ B.HermitianFiber := (B.core.fiberBundle : FiberBundle ℂ B.core.Fiber)

instance : VectorBundle ℝ ℂ B.HermitianFiber :=
  (B.core.vectorBundle : VectorBundle ℝ ℂ B.core.Fiber)

instance : ContMDiffVectorBundle ∞ ℂ B.HermitianFiber I :=
  VectorBundleCore.instContMDiffVectorBundle B.core

variable {i : B.Index} {σ τ : (x : M) → B.HermitianFiber x} {x : M}

/-- The inner product in a frame. -/
theorem inner_eq_coordinate (hi : x ∈ B.domain i) :
    ⟪σ x, τ x⟫_ℂ = conj (coordinate (B := B) i σ x) * coordinate (B := B) i τ x := by
  let a : ℂ := σ x
  let b : ℂ := τ x
  let t := B.transition (B.core.indexAt x) i x
  have h1 : t * conj t = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_transition (B.core.mem_baseSet_at x) hi, one_pow, Complex.ofReal_one]
  change inner ℂ a b = conj (t * a) * (t * b)
  rw [RCLike.inner_apply, map_mul]
  linear_combination (-(conj a * b)) * h1

/-- A section is smooth if and only if its coordinates are. -/
theorem contMDiff_iff_coordinate :
    (ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x)) ↔
      ∀ i, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (coordinate (B := B) i σ) (B.domain i) := by
  refine ⟨fun h i x hi => ?_, fun h x => ?_⟩
  · exact (((B.core.localTriv i).contMDiffAt_section_iff hi).1 (h x)).contMDiffWithinAt
  · have hi : x ∈ B.domain (B.core.indexAt x) := B.core.mem_baseSet_at x
    exact ((B.core.localTriv _).contMDiffAt_section_iff hi).2
      ((h _).contMDiffAt ((B.isOpen_domain _).mem_nhds hi))

/-- **The connection of a Hermitian line bundle is unitary**, and its curvature is `-√-1 Ω` if
`Ω / 2π` is that of the connection forms. -/
def prequantumConnection [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hw : B.HasCurvature w)
    {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hΩ : ∀ x u v, w x ![u, v] = Ω x u v / (2 * Real.pi)) :
    PrequantumConnection I B.HermitianFiber Ω where
  cov := B.connection.toCovariantDerivative
  contMDiff_cov := B.connection.contMDiff
  finrank_eq_one _ := Module.finrank_self ℂ
  contMDiff_smul c σ hσ := by
    rw [contMDiff_iff_coordinate] at hσ ⊢
    intro i
    have h := coordinate_smul (B := B) (i := i) (σ := σ) fun _ => c
    exact ((ContinuousLinearMap.mul ℝ ℂ c).contMDiff.comp_contMDiffOn (hσ i)).congr
      fun x _ => congrFun h x
  cov_smul c σ hσ x v := by
    refine (congrArg (fun T : E →L[ℝ] ℂ => T v) (covDeriv_smul (B := B) (f := fun _ => c)
      mdifferentiableAt_const ((hσ x).mdifferentiableAt (by simp)))).trans ?_
    have h : mvfderiv I (fun _ : M => c) x v = 0 :=
      congrArg (fun T : E →L[ℝ] ℂ => T v) mfderiv_const
    exact (congrArg (fun z : ℂ => c * (show ℂ from B.covDeriv σ x v) + z * (show ℂ from σ x))
      h).trans (by rw [zero_mul, add_zero]; rfl)
  contMDiff_inner σ τ hσ hτ x := by
    have hi : x ∈ B.domain (B.core.indexAt x) := B.core.mem_baseSet_at x
    have h1 := (contMDiff_iff_coordinate.1 hσ _).contMDiffAt ((B.isOpen_domain _).mem_nhds hi)
    have h2 := (contMDiff_iff_coordinate.1 hτ _).contMDiffAt ((B.isOpen_domain _).mem_nhds hi)
    refine ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp x
      ((Complex.conjCLE.contDiff.contMDiff.contMDiffAt.comp x h1).prodMk_space
        h2)).congr_of_eventuallyEq ?_
    filter_upwards [(B.isOpen_domain _).mem_nhds hi] with y hy using inner_eq_coordinate hy
  cov_inner σ τ hσ hτ x v := by
    have hi : x ∈ B.domain (B.core.indexAt x) := B.core.mem_baseSet_at x
    set i := B.core.indexAt x
    have h1 := mdifferentiableAt_coordinate (B := B) ((hσ x).mdifferentiableAt (by simp)) hi
    have h2 := mdifferentiableAt_coordinate (B := B) ((hτ x).mdifferentiableAt (by simp)) hi
    have h3 := (Complex.conjCLE.toContinuousLinearMap.hasMFDerivAt.comp x h1.hasMFDerivAt).mul
      h2.hasMFDerivAt
    refine (congrArg (fun T : E →L[ℝ] ℂ => T v) (h3.congr_of_eventuallyEq (f₁ := fun y =>
      ⟪σ y, τ y⟫_ℂ) (Filter.eventually_of_mem ((B.isOpen_domain _).mem_nhds hi) fun y hy =>
        inner_eq_coordinate hy)).mfderiv).trans ?_
    let a := coordinate (B := B) i σ x
    let b := coordinate (B := B) i τ x
    let da := mvfderiv I (coordinate (B := B) i σ) x v
    let db := mvfderiv I (coordinate (B := B) i τ) x v
    let L := linearForm (B := B) i x v
    have ha : a = σ x := coordinate_indexAt
    have hb : b = τ x := coordinate_indexAt
    have hL : conj L = -L := by
      change conj (linearForm (B := B) i x v) = -linearForm (B := B) i x v
      rw [linearForm_apply, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    change conj a * db + b * conj da = inner ℂ (da + a * L) (show ℂ from τ x) +
      inner ℂ (show ℂ from σ x) (db + b * L)
    rw [← ha, ← hb]
    simp only [RCLike.inner_apply, map_add, map_mul]
    linear_combination (-(b * conj a)) * hL
  curvature σ X Y hσ hX hY x := by
    obtain ⟨K, hK⟩ := ChernWeil.exists_isCurvature (𝕂 := ℂ) B.connection.hasLeibniz
      B.connection.contMDiff
    have h1 := hK ⊤ X Y σ hX.contMDiffOn hY.contMDiffOn hσ.contMDiffOn x trivial
    refine Eq.trans (h1.symm.trans (apply_of_isCurvature hw hK x (X x) (Y x) (σ x))) ?_
    refine congrArg (fun z : ℂ => z * (show ℂ from σ x)) ?_
    rw [hΩ]
    push_cast
    field_simp

end Manifold.HermitianLineConnection
