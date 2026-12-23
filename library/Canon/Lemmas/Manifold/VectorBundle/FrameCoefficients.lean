/-
Coefficients of a section in a local basis of sections of a complex vector bundle.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Notation
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Coefficients in a local basis of sections

Let `s_1, …, s_n` be sections of a complex vector bundle over a real manifold which form a basis
of the fibres near a point `x`.  If the `s_j` and a section `σ = Σ_j c_j s_j` are of class `C^k`
at `x`, then so are the complex-valued coefficients `c_j`
(`Bundle.contMDiffAt_coeff_of_basis`): in a trivialisation the coefficients are the image of `σ`
under the inverse of the matrix of the `s_j`.
-/

open Bundle
open scoped Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℂ F V]
  {ι : Type*} [Fintype ι]

/-- **Coefficients in a local basis of sections.**  Let `s_1, …, s_n` be sections of a complex
vector bundle over a real manifold which are of class `C^k` at `x` and form a basis of the fibre
at every point near `x`.  If a section `σ` of class `C^k` at `x` is written `σ = Σ_j c_j s_j`
near `x`, then the complex-valued functions `c_j` are of class `C^k` at `x`. -/
theorem Bundle.contMDiffAt_coeff_of_basis {n : WithTop ℕ∞} {s : ι → (x : M) → V x}
    {σ : (x : M) → V x} {c : ι → M → ℂ} {x : M} (hs : ∀ i, CMDiffAt n (T% (s i)) x)
    (hb : ∀ᶠ y in 𝓝 x, LinearIndependent ℂ (fun i => s i y) ∧
      Submodule.span ℂ (Set.range fun i => s i y) = ⊤)
    (hσ : CMDiffAt n (T% σ) x) (hc : ∀ᶠ y in 𝓝 x, σ y = ∑ j, c j y • s j y) (j : ι) :
    ContMDiffAt I 𝓘(ℝ, ℂ) n (c j) x := by
  classical
  set e := trivializationAt F V x with he
  have hbase : ∀ᶠ y in 𝓝 x, y ∈ e.baseSet :=
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x)
  -- the map `c ↦ Σ_j c_j • z`, as a continuous linear function of `z`
  let L : ι → F →L[ℝ] ((ι → ℂ) →L[ℝ] F) := fun j =>
    ((ContinuousLinearMap.compL ℝ (ι → ℂ) ℂ F).flip
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) j)).comp
      (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F).flip
  -- the matrix of the sections in the trivialisation
  let Φ : M → (ι → ℂ) →L[ℝ] F := fun y => ∑ j, L j (e ⟨y, s j y⟩).2
  have hΦ_apply : ∀ (y : M) (a : ι → ℂ), Φ y a = ∑ j, a j • (e ⟨y, s j y⟩).2 := by
    intro y a
    simp [Φ, L]
  have hΦ : ContMDiffAt I 𝓘(ℝ, (ι → ℂ) →L[ℝ] F) n Φ x := by
    have h1 : ∀ j, ContMDiffAt I 𝓘(ℝ, (ι → ℂ) →L[ℝ] F) n
        (fun y => L j (e ⟨y, s j y⟩).2) x := fun j =>
      (L j).contMDiff.contMDiffAt.comp x ((contMDiffAt_section x).1 (hs j))
    exact contMDiffAt_finsetSum fun j _ => h1 j
  have hT : ContMDiffAt I 𝓘(ℝ, F) n (fun y => (e ⟨y, σ y⟩).2) x := (contMDiffAt_section x).1 hσ
  -- near `x` the matrix is invertible
  have hinv : ∀ᶠ y in 𝓝 x, ∃ Q : (ι → ℂ) ≃L[ℝ] F, (Q : (ι → ℂ) →L[ℝ] F) = Φ y := by
    filter_upwards [hb, hbase] with y hy hye
    let b := Module.Basis.mk hy.1 hy.2.ge
    let Q₀ : (ι → ℂ) ≃ₗ[ℂ] F :=
      b.equivFun.symm ≪≫ₗ (e.continuousLinearEquivAt ℂ y hye).toLinearEquiv
    refine ⟨(Q₀.restrictScalars ℝ).toContinuousLinearEquiv, ?_⟩
    ext a
    rw [hΦ_apply]
    show (e.continuousLinearEquivAt ℂ y hye) (b.equivFun.symm a) = _
    rw [Module.Basis.equivFun_symm_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Module.Basis.mk_apply]
    rfl
  obtain ⟨Qx, hQx⟩ := hinv.self_of_nhds
  have hinvΦ : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] (ι → ℂ)) n
      (fun y => ContinuousLinearMap.inverse (Φ y)) x := by
    have h1 : ContDiffAt ℝ n ContinuousLinearMap.inverse (Φ x) :=
      hQx ▸ contDiffAt_map_inverse Qx
    exact h1.contMDiffAt.comp x hΦ
  have hcoef : ContMDiffAt I 𝓘(ℝ, ι → ℂ) n
      (fun y => ContinuousLinearMap.inverse (Φ y) (e ⟨y, σ y⟩).2) x := hinvΦ.clm_apply hT
  have hj : ContMDiffAt I 𝓘(ℝ, ℂ) n
      (fun y => ContinuousLinearMap.inverse (Φ y) (e ⟨y, σ y⟩).2 j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) j).contMDiff.contMDiffAt.comp x hcoef
  refine hj.congr_of_eventuallyEq ?_
  filter_upwards [hinv, hc, hbase] with y hQ hcy hye
  obtain ⟨Q, hQ⟩ := hQ
  have hTy : (e ⟨y, σ y⟩).2 = Φ y (fun j => c j y) := by
    rw [hΦ_apply, hcy]
    have h2 := map_sum (e.continuousLinearEquivAt ℂ y hye) (fun j => c j y • s j y) Finset.univ
    simp only [map_smul] at h2
    exact h2
  rw [hTy, ← hQ, ContinuousLinearMap.inverse_equiv]
  simp
