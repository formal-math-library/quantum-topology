/-
The index of a Dirac operator is not positive when `d⁺` has enough range.
-/
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.GraphCompact
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.WeitzenbockInequality
import Canon.Lemmas.Riemannian.Global.BallVolume

/-!
# The index bound of a Dirac operator from the monopole map

The fields of a spin-c structure in cut-off frames satisfy the hypotheses of the index bound of
the Seiberg–Witten map: the inequality of Weitzenböck and the compactness of the graph of the
Dirac operator.  So the kernel is no bigger than the cokernel as soon as a space of one-forms is
bounded by the action of `d⁺` and this action reaches the truncated quadratic maps.

## Main result

* `Manifold.SpincStructureFour.SpinorAtlas.finrank_ker_le_finrank_coker_of_range`.
-/

open Bundle Module Set MeasureTheory SeibergWitten
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  {E V W U : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {S T R : Type*} [AddCommGroup S] [Module ℂ S] [Module ℝ S] [IsScalarTower ℝ ℂ S]
  [AddCommGroup T] [Module ℂ T] [Module ℝ T] [IsScalarTower ℝ ℂ T] [AddCommGroup R] [Module ℝ R]

/-- The index bound of the Seiberg–Witten map for a complex operator, without curvature of the
base connection and with the one-forms restricted to a subspace. -/
theorem finrank_complex_ker_le_coker (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (ι : S →ₗ[ℝ] C(X, V)) (κ : T →ₗ[ℝ] C(X, W)) (iA : R →ₗ[ℝ] C(X, E)) (D : S →ₗ[ℂ] T)
    (dp : R →ₗ[ℝ] C(X, U)) (B : C(X, E →L[ℝ] V →L[ℝ] W)) (Q : C(X, V →L[ℝ] V →L[ℝ] U))
    (Ω : Submodule ℝ R) {c c₀ s C : ℝ} (hι : Function.Injective ι)
    (hmul : ∀ a φ, ∃ t : T, ∀ x, κ t x = B x (iA a x) (ι φ x))
    (hc : 0 < c) (hQ : ∀ φ x, c * ‖ι φ x‖ ^ 4 ≤ ‖Q x (ι φ x) (ι φ x)‖ ^ 2)
    (hc₀ : 0 < c₀)
    (hweitz : ∀ a φ, c₀ * ‖classes 4 μ ι φ‖ ^ 2 +
        ⟪classes 2 μ dp a, fieldMul μ Q (classes 4 μ ι φ) (classes 4 μ ι φ)⟫ ≤
      ‖classes 2 μ κ (D φ) + fieldMul μ B (classes 4 μ iA a) (classes 4 μ ι φ)‖ ^ 2 +
        s * ‖classes 2 μ ι φ‖ ^ 2)
    (hcompact : ∀ r : ℝ, TotallyBounded
      (classes 2 μ ι '' {φ | ‖classes 2 μ ι φ‖ ≤ r ∧ ‖classes 2 μ κ (D φ)‖ ≤ r}))
    (hbound : ∀ a ∈ Ω, ‖classes 4 μ iA a‖ ≤ C * ‖classes 2 μ dp a‖)
    (hσ : ∀ φ, ContinuousMap.toLp 2 μ ℝ (truncationMap Q (ι φ)) ∈
      (Ω.map (classes 2 μ dp)).topologicalClosure)
    [Module.Finite ℂ (T ⧸ LinearMap.range D)] :
    finrank ℂ (LinearMap.ker D) ≤ finrank ℂ (T ⧸ LinearMap.range D) := by
  have hfin : Module.Finite ℝ (T ⧸ LinearMap.range D) := Module.Finite.trans ℂ _
  let e := Submodule.Quotient.restrictScalarsEquiv ℝ (LinearMap.range D)
  have : Module.Finite ℝ (T ⧸ LinearMap.range (D.restrictScalars ℝ)) := by
    rw [LinearMap.range_restrictScalars]
    exact Module.Finite.equiv e.symm
  have h := finrank_ker_le_finrank_coker μ ι κ (iA.comp Ω.subtype) (D.restrictScalars ℝ)
    (dp.comp Ω.subtype) B Q 0 (c := c) (C := C) hι (fun a φ => hmul a φ) hc hQ hc₀
    (fun a φ => by rw [map_zero, zero_add]; exact hweitz a φ) hcompact (fun a => hbound a a.2)
    (by rw [map_zero]; exact Submodule.zero_mem _) fun φ => Submodule.topologicalClosure_mono
      (by rintro _ ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩) (hσ φ)
  rw [LinearMap.ker_restrictScalars, LinearMap.range_restrictScalars, e.finrank_eq] at h
  have h2 : 2 * finrank ℂ (LinearMap.ker D) ≤ 2 * finrank ℂ (T ⧸ LinearMap.range D) := by
    rw [← Complex.finrank_real_complex, finrank_mul_finrank, finrank_mul_finrank]
    exact h
  omega

end SeibergWitten

namespace Manifold.SpincStructureFour.SpinorAtlas

attribute [local instance] holderTriple_four fact_one_le_four

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (𝔄 : S.SpinorAtlas)

/-- **The index bound.**  If the action of `d⁺` bounds the one-forms of `Ω` in `L⁴` and its range
on them is dense enough to contain the truncated quadratic maps in its closure, the kernel of a
Dirac operator is no bigger than its cokernel. -/
theorem finrank_ker_le_finrank_coker_of_range [IsFiniteMeasure (Riemannian.volumeMeasure g)]
    [(Riemannian.volumeMeasure g).IsOpenPosMeasure] {A : DeterminantConnection S}
    {D : S.plusSections →ₗ[ℂ] S.minusSections} (hD : A.IsDiracOperator D)
    [Module.Finite ℂ (S.minusSections ⧸ LinearMap.range D)]
    (Ω : Submodule ℝ (smoothForms (𝓡 4) M 1)) {C : ℝ}
    (hbound : ∀ a ∈ Ω, ‖classes 4 (Riemannian.volumeMeasure g) 𝔄.formField a‖ ≤
      C * ‖classes 2 (Riemannian.volumeMeasure g) 𝔄.curvatureField a‖)
    (hσ : ∀ ψ : S.plusSections,
      ContinuousMap.toLp 2 (Riemannian.volumeMeasure g) ℝ
          (truncationMap 𝔄.quadField (𝔄.plusField ψ)) ∈
        (Ω.map (classes 2 (Riemannian.volumeMeasure g) (R := smoothForms (𝓡 4) M 1)
          𝔄.curvatureField)).topologicalClosure) :
    finrank ℂ (LinearMap.ker D) ≤ finrank ℂ (S.minusSections ⧸ LinearMap.range D) := by
  obtain ⟨c₀, s, hc₀, hweitz⟩ := 𝔄.exists_weitzenbock_le hD
  exact finrank_complex_ker_le_coker (Riemannian.volumeMeasure g) 𝔄.plusField 𝔄.minusField
    (R := smoothForms (𝓡 4) M 1) 𝔄.formField D 𝔄.curvatureField 𝔄.cliffordField 𝔄.quadField Ω
    (c := 1 / 16)
    𝔄.plusField_injective 𝔄.exists_cliffordField_eq_minusField (by norm_num)
    (fun φ x => (𝔄.norm_quadField_plusField φ x).ge) hc₀ hweitz (𝔄.totallyBounded_graph hD)
    hbound hσ

end Manifold.SpincStructureFour.SpinorAtlas
