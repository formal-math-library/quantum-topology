/-
The Fredholm property of an extension from its kernel and range.
-/
import Canon.Lemmas.Manifold.SobolevSection.Pairing
import Canon.Lemmas.Manifold.SobolevSection.FiniteModel

/-!
# Fredholm extensions

An extension `Hᵏ⁺ᵐ → Hᵏ` whose kernel is the smooth kernel of `D` and whose range is the
annihilator of the smooth kernel of a formal adjoint `D'`, both kernels being finite dimensional,
is Fredholm of index `dim ker D - dim ker D'`, whatever `k` is.

## Main results

* `Manifold.isFredholm_sobolevExtension`: the Fredholm property and the index.
-/

open Bundle MeasureTheory Module
open scoped Manifold ContDiff
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace 𝕜 (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F' W]

/-- An operator between spaces equivalent to Banach spaces, with finite dimensional kernel and
closed range of finite codimension, is Fredholm. -/
theorem isFredholm_of_models {H H' X Y : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [CompleteSpace H] [NormedAddCommGroup H'] [NormedSpace 𝕜 H'] [CompleteSpace H']
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [T2Space X] [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul 𝕜 Y] [T2Space Y] (e : H ≃L[𝕜] X) (f : H' ≃L[𝕜] Y)
    (v : X →L[𝕜] Y) (hker : FiniteDimensional 𝕜 v.ker) (hclosed : IsClosed (v.range : Set Y))
    (hcoker : FiniteDimensional 𝕜 (Y ⧸ v.range)) : IsFredholm v := by
  set u : H →L[𝕜] H' := (f.symm : Y →L[𝕜] H') ∘L v ∘L (e : H →L[𝕜] X) with hu
  have hv : (f : H' →L[𝕜] Y) ∘L u ∘L (e.symm : X →L[𝕜] H) = v := by ext x; simp [hu]
  have h1 : u.ker = v.ker.map (e.symm.toLinearEquiv : X →ₗ[𝕜] H) := by
    ext x
    rw [Submodule.mem_map_equiv]
    show f.symm (v (e x)) = 0 ↔ v (e x) = 0
    exact f.symm.toLinearEquiv.map_eq_zero_iff
  have h2 : v.range.map (f.symm.toLinearEquiv : Y →ₗ[𝕜] H') = u.range := by
    ext y
    rw [Submodule.mem_map_equiv]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨e.symm x, ?_⟩
      show f.symm (v (e (e.symm x))) = y
      rw [e.apply_symm_apply, show v x = f y from hx, f.symm_apply_apply]
    · rintro ⟨x, rfl⟩
      exact ⟨e x, (f.apply_symm_apply _).symm⟩
  have hc : IsClosed (u.range : Set H') := by
    have : (u.range : Set H') = f ⁻¹' (v.range : Set Y) := by
      ext y
      rw [← h2, SetLike.mem_coe, Submodule.mem_map_equiv]
      rfl
    exact this ▸ hclosed.preimage f.continuous
  have hk : FiniteDimensional 𝕜 u.ker :=
    h1 ▸ (e.symm.toLinearEquiv.submoduleMap v.ker).finiteDimensional
  have hq : FiniteDimensional 𝕜 (H' ⧸ u.range) :=
    (Submodule.Quotient.equiv v.range u.range f.symm.toLinearEquiv h2).finiteDimensional
  exact hv ▸ (EllipticFredholm.isFredholm_conj
    (FloerAnalysis.isFredholm_of_semiFredholm hk hc hq) e f).1

variable [FiniteDimensional 𝕜 F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  [FiniteDimensional 𝕜 F'] [∀ x, Module ℝ (W x)] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)]

/-- An extension with the smooth kernel as kernel and the annihilator of the kernel of the formal
adjoint as range is Fredholm, of index `dim ker D - dim ker D'`. -/
theorem isFredholm_sobolevExtension {k m N N' : ℕ}
    {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    {D' : contMDiffSections (𝓡 n) 𝕜 F' W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V}
    (Q : Fin N → SobolevTestOperator n 𝕜 F V (k + m))
    (hQ : ∀ P : SobolevTestOperator n 𝕜 F V (k + m), ∃ c : ℝ, ∀ s,
      ‖smoothFunToL2 g (P.1 s)‖ ≤ c * ∑ i, ‖smoothFunToL2 g ((Q i).1 s)‖)
    (Q' : Fin N' → SobolevTestOperator n 𝕜 F' W k)
    (hQ' : ∀ P : SobolevTestOperator n 𝕜 F' W k, ∃ c : ℝ, ∀ s,
      ‖smoothFunToL2 g (P.1 s)‖ ≤ c * ∑ i, ‖smoothFunToL2 g ((Q' i).1 s)‖)
    [FiniteDimensional 𝕜 (LinearMap.ker D)] [FiniteDimensional 𝕜 (LinearMap.ker D')]
    (A : sobolevSections g 𝕜 F V (k + m) →L[𝕜] sobolevSections g 𝕜 F' W k)
    (hker : LinearMap.ker A.toLinearMap = (LinearMap.ker D).map (toSobolevSections g (k + m)))
    (hrange : LinearMap.range A.toLinearMap = sobolevAnnihilator g k (LinearMap.ker D')) :
    IsFredholm A ∧ A.toLinearMap.index =
      (finrank 𝕜 (LinearMap.ker D) : ℤ) - finrank 𝕜 (LinearMap.ker D') := by
  obtain ⟨e, -⟩ := exists_finiteSobolevModel g Q hQ
  obtain ⟨f, -⟩ := exists_finiteSobolevModel g Q' hQ'
  have : CompleteSpace (finiteSobolevModel g Q) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : CompleteSpace (finiteSobolevModel g Q') :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let k₁ : LinearMap.ker D ≃ₗ[𝕜] LinearMap.ker A.toLinearMap :=
    ((LinearMap.ker D).equivMapOfInjective _ (toSobolevSections_injective g (k + m))).trans
      (LinearEquiv.ofEq _ _ hker.symm)
  obtain ⟨hfin, hdim⟩ := finrank_quotient_sobolevAnnihilator g k (LinearMap.ker D')
  let q₁ := Submodule.quotEquivOfEq _ _ hrange
  have hcl : IsClosed (sobolevAnnihilator g k (LinearMap.ker D') :
      Set (sobolevSections g 𝕜 F' W k)) := by
    simp only [sobolevAnnihilator, Submodule.coe_iInf]
    exact isClosed_iInter fun t => (sobolevPairing g k t.1).isClosed_ker
  refine ⟨isFredholm_of_models e f A (Module.Finite.equiv k₁) (hrange ▸ hcl)
    (Module.Finite.equiv q₁.symm), ?_⟩
  rw [LinearMap.index_eq_finrank_sub, ← k₁.finrank_eq, q₁.finrank_eq, hdim]

end Manifold
