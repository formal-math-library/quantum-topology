/-
The Fourier coefficients of a section supported in a patch.
-/
import Canon.Lemmas.Analysis.EllipticTorus.CutoffKernel
import Canon.Lemmas.Analysis.DifferentialOperator.PartialDeriv
import Canon.Lemmas.Manifold.EllipticPatch.Basic
import Canon.Lemmas.Manifold.EllipticPatch.Complex

/-!
# Coefficients of sections in a patch

A section with compact support in a patch is read in the cube in complex coordinates; its Fourier
coefficients have all their Sobolev norms finite.

## Main definitions

* `EllipticPatch.Patch.SupportedIn`: compact support in the patch.
* `EllipticPatch.Patch.cread`: the reading in complex coordinates.
* `EllipticPatch.Patch.coeffs`: its Fourier coefficients.

## Main results

* `EllipticPatch.Patch.deriv_coeffs`: derivatives of coefficients.
-/

open Bundle Set Function MeasureTheory EllipticTorus
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace EllipticPatch

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {e : Trivialization F (π F V)} [MemTrivializationAtlas e] (P : Patch n M)

/-- The section vanishes outside a compact subset of the patch. -/
def Patch.SupportedIn (s : ∀ x, V x) : Prop :=
  ∃ K : Set M, IsCompact K ∧ K ⊆ P.chart.source ∧ ∀ x, x ∉ K → s x = 0

variable (𝕜) (e) in
/-- The reading of a section in complex coordinates. -/
def Patch.cread (s : ∀ x, V x) : (Fin n → ℝ) → CoordSpace 𝕜 F :=
  fun y => cplx 𝕜 F (P.read e s y)

variable (𝕜) (e) in
/-- The Fourier coefficients of a section read in the patch. -/
def Patch.coeffs (s : ∀ x, V x) : (Fin n → ℤ) → CoordSpace 𝕜 F := coeff (P.cread 𝕜 e s)

variable {P}

variable [T2Space M] (he : P.chart.source ⊆ e.baseSet)
include he

/-- The complex reading of a supported smooth section is smooth with support in the cube. -/
theorem Patch.contDiff_cread {s : ∀ x, V x}
    (hs : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ fun x => TotalSpace.mk' F x (s x))
    (hsupp : P.SupportedIn s) :
    ContDiff ℝ ∞ (P.cread 𝕜 e s) ∧ tsupport (P.cread 𝕜 e s) ⊆ P.chart.target ∧
      tsupport (P.cread 𝕜 e s) ⊆ openCube (Fin n) := by
  obtain ⟨K, hK, hKP, h0⟩ := hsupp
  obtain ⟨h1, -, h3⟩ := P.contDiff_read he hs hK hKP h0
  have hsub : tsupport (P.cread 𝕜 e s) ⊆ P.chart.target :=
    ((tsupport_comp_subset (cplx 𝕜 F).map_zero _).trans h3).trans fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      exact P.chart.map_source (hKP hx)
  exact ⟨(cplx 𝕜 F).contDiff.comp h1, hsub, hsub.trans P.target_subset⟩

/-- The derivatives of the coefficients are the coefficients of the derivatives of the reading. -/
theorem Patch.deriv_coeffs {s : ∀ x, V x}
    (hs : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ fun x => TotalSpace.mk' F x (s x))
    (hsupp : P.SupportedIn s) (α : Fin n → ℕ) :
    EllipticTorus.deriv α (P.coeffs 𝕜 e s) = coeff (multiPartial α (P.cread 𝕜 e s)) := by
  obtain ⟨hd, -, hc⟩ := P.contDiff_cread (𝕜 := 𝕜) he hs hsupp
  exact (coeff_multiPartial_of_tsupport α hc hd).symm

/-- All norms of the coefficients are finite. -/
theorem Patch.sobNorm_coeffs_ne_top {s : ∀ x, V x}
    (hs : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ fun x => TotalSpace.mk' F x (s x))
    (hsupp : P.SupportedIn s) (k : ℤ) : sobNorm k (P.coeffs 𝕜 e s) ≠ ⊤ := by
  obtain ⟨hd, -, hc⟩ := P.contDiff_cread (𝕜 := 𝕜) he hs hsupp
  rw [Patch.coeffs, ← coeff_periodize hc]
  exact sobNorm_coeff_ne_top k (isPeriodic_periodize _) (contDiff_periodize hc hd)

/-- The reading of a sum. -/
theorem Patch.coeffs_add {s t : ∀ x, V x}
    (hs : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ fun x => TotalSpace.mk' F x (s x))
    (hsS : P.SupportedIn s)
    (ht : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ fun x => TotalSpace.mk' F x (t x))
    (htS : P.SupportedIn t) :
    P.coeffs 𝕜 e (s + t) = P.coeffs 𝕜 e s + P.coeffs 𝕜 e t := by
  have hadd : P.cread 𝕜 e (s + t) = P.cread 𝕜 e s + P.cread 𝕜 e t := by
    funext y
    simp only [Patch.cread, Pi.add_apply, ← map_add]
    congr 1
    by_cases hy : y ∈ P.chart.target
    · rw [P.read_of_mem _ hy, P.read_of_mem _ hy, P.read_of_mem _ hy, Pi.add_apply]
      exact (e.linear ℝ (he (P.chart.map_target hy))).map_add _ _
    · simp [Patch.read, hy]
  rw [Patch.coeffs, hadd]
  exact coeff_add (integrableOn_unitCube (P.contDiff_cread (𝕜 := 𝕜) he hs hsS).1.continuous)
    (integrableOn_unitCube (P.contDiff_cread (𝕜 := 𝕜) he ht htS).1.continuous)

end EllipticPatch
