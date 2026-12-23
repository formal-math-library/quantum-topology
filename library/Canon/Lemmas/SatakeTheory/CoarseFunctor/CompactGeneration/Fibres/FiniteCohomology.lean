import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finitely generated cohomology over a noetherian ring

Over a noetherian ring, commutative or not, finite generation of cohomology passes along short exact
sequences of complexes.  Finitely generated cohomology is spanned by finitely many cocycles.

## Main results

* `SatakeTheory.CoarseFunctor.Fibres.exists_cocycle_span`: spanning cocycles.
* `SatakeTheory.CoarseFunctor.Fibres.surjective_homologyMap_iff`: maps onto on cohomology.
* `SatakeTheory.CoarseFunctor.Fibres.finite_homology_X₁`: short exact sequences.
-/

universe t v

open CategoryTheory

namespace SatakeTheory.CoarseFunctor.Fibres

variable {Λ : Type t} [Ring Λ]

theorem finite_of_exact [IsNoetherianRing Λ] {S : ShortComplex (ModuleCat.{v} Λ)} (hS : S.Exact)
    [Module.Finite Λ S.X₁] [Module.Finite Λ S.X₃] : Module.Finite Λ S.X₂ := by
  have h₁ : Module.Finite Λ (LinearMap.ker S.g.hom) := by
    rw [← hS.moduleCat_range_eq_ker]
    infer_instance
  have h₂ : Module.Finite Λ (S.X₂ ⧸ LinearMap.ker S.g.hom) :=
    Module.Finite.equiv S.g.hom.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker S.g.hom)

/-- The cohomology at a finitely generated module is finitely generated. -/
theorem finite_homology [IsNoetherianRing Λ] (S : ShortComplex (ModuleCat.{v} Λ))
    [Module.Finite Λ S.X₂] : Module.Finite Λ S.homology := by
  have : Module.Finite Λ S.moduleCatLeftHomologyData.H :=
    inferInstanceAs (Module.Finite Λ (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles))
  exact Module.Finite.equiv S.moduleCatHomologyIso.toLinearEquiv.symm

/-- **Finitely many cocycles span finitely generated cohomology** up to coboundaries. -/
theorem exists_cocycle_span (S : ShortComplex (ModuleCat.{v} Λ)) [Module.Finite Λ S.homology] :
    ∃ (m : ℕ) (z : Fin m → S.X₂), (∀ j, S.g (z j) = 0) ∧
      ∀ x : S.X₂, S.g x = 0 → ∃ (r : Fin m → Λ) (y : S.X₁), x = ∑ j, r j • z j + S.f y := by
  have : Module.Finite Λ (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    Module.Finite.equiv (M := S.homology) S.moduleCatHomologyIso.toLinearEquiv
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' Λ
    (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)
  choose z hz using fun j => Submodule.mkQ_surjective _ (f fun i => if j = i then 1 else 0)
  refine ⟨m, fun j => z j, fun j => (z j).2, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := hf (Submodule.mkQ _ ⟨x, hx⟩)
  have h : Submodule.mkQ (LinearMap.range S.moduleCatToCycles) (⟨x, hx⟩ - ∑ j, r j • z j) = 0 := by
    rw [map_sub, ← hr, map_sum, sub_eq_zero, LinearMap.pi_apply_eq_sum_univ f r]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hz]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨y, hy⟩ := h
  refine ⟨r, y, ?_⟩
  have h := congrArg (LinearMap.ker S.g.hom).subtype hy
  rw [map_sub, map_sum] at h
  exact sub_eq_iff_eq_add'.1 h.symm

theorem exists_iCycles_eq {S : ShortComplex (ModuleCat.{v} Λ)} {x : S.X₂} (hx : S.g x = 0) :
    ∃ c : S.cycles, S.iCycles c = x :=
  let k : S.moduleCatLeftHomologyData.K := (⟨x, hx⟩ : LinearMap.ker S.g.hom)
  ⟨S.moduleCatCyclesIso.inv k, ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles k⟩

theorem g_iCycles {S : ShortComplex (ModuleCat.{v} Λ)} (c : S.cycles) : S.g (S.iCycles c) = 0 :=
  ConcreteCategory.congr_hom S.iCycles_g c

theorem homologyπ_eq_iff {S : ShortComplex (ModuleCat.{v} Λ)} {c c' : S.cycles} :
    S.homologyπ c = S.homologyπ c' ↔ ∃ y, S.iCycles c = S.iCycles c' + S.f y := by
  have hπ (c : S.cycles) : S.homologyι (S.homologyπ c) = S.pOpcycles (S.iCycles c) :=
    ConcreteCategory.congr_hom S.homology_π_ι c
  rw [← ((ModuleCat.mono_iff_injective S.homologyι).1 inferInstance).eq_iff, hπ, hπ,
    S.moduleCat_pOpcycles_eq_iff]
  exact exists_congr fun y => eq_comm.trans sub_eq_iff_eq_add'

/-- A map is onto on cohomology exactly if cocycles come from cocycles, up to coboundaries. -/
theorem surjective_homologyMap_iff {S₁ S₂ : ShortComplex (ModuleCat.{v} Λ)} (φ : S₁ ⟶ S₂) :
    Function.Surjective (ShortComplex.homologyMap φ) ↔
      ∀ x, S₂.g x = 0 → ∃ x₁ y, S₁.g x₁ = 0 ∧ x = φ.τ₂ x₁ + S₂.f y := by
  have h₁ := (ModuleCat.epi_iff_surjective S₁.homologyπ).1 inferInstance
  have h₂ := (ModuleCat.epi_iff_surjective S₂.homologyπ).1 inferInstance
  have hφ (c : S₁.cycles) : ShortComplex.homologyMap φ (S₁.homologyπ c) =
      S₂.homologyπ (ShortComplex.cyclesMap φ c) :=
    ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality φ) c
  have hi (c : S₁.cycles) : S₂.iCycles (ShortComplex.cyclesMap φ c) = φ.τ₂ (S₁.iCycles c) :=
    ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φ) c
  refine ⟨fun h x hx => ?_, fun h c => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_iCycles_eq hx
    obtain ⟨c, hc⟩ := h (S₂.homologyπ x)
    obtain ⟨c, rfl⟩ := h₁ c
    obtain ⟨y, hy⟩ := homologyπ_eq_iff.1 (hc.symm.trans (hφ c))
    exact ⟨S₁.iCycles c, y, g_iCycles c, hy.trans (congrArg (· + _) (hi c))⟩
  · obtain ⟨x, rfl⟩ := h₂ c
    obtain ⟨x₁, y, hx₁, hx⟩ := h (S₂.iCycles x) (g_iCycles x)
    obtain ⟨x₁, rfl⟩ := exists_iCycles_eq hx₁
    exact ⟨S₁.homologyπ x₁, (hφ x₁).trans (homologyπ_eq_iff.2
      ⟨y, hx.trans (congrArg (· + _) (hi x₁).symm)⟩).symm⟩

variable {ι : Type*} {c : ComplexShape ι} [IsNoetherianRing Λ]
  {S : ShortComplex (HomologicalComplex (ModuleCat.{v} Λ) c)} (hS : S.ShortExact)

include hS

/-- **Finite generation of the cohomology of the first term** of a short exact sequence. -/
theorem finite_homology_X₁ (h₂ : ∀ i, Module.Finite Λ (S.X₂.homology i))
    (h₃ : ∀ i, Module.Finite Λ (S.X₃.homology i)) (i : ι) :
    Module.Finite Λ (S.X₁.homology i) := by
  by_cases hi : ∃ j, c.Rel j i
  · obtain ⟨j, hij⟩ := hi
    have := h₂ i
    have := h₃ j
    exact finite_of_exact (hS.homology_exact₁ j i hij)
  · have := hS.mono_f
    have := h₂ i
    have := HomologicalComplex.mono_homologyMap_of_mono_of_not_rel S.f i (by simpa using hi)
    exact Module.Finite.of_injective (HomologicalComplex.homologyMap S.f i).hom
      ((ModuleCat.mono_iff_injective _).1 this)

end SatakeTheory.CoarseFunctor.Fibres
