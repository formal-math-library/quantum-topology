/-
Finite generation of cohomology for quotients by central regular families.
-/
import Canon.Lemmas.Homology.FiniteExt
import Canon.Lemmas.RingTheory.ExtAlgebra.FiniteGeneration
import Canon.Lemmas.RingTheory.RegularQuotientExt.HasGenerators
import Canon.Lemmas.RingTheory.RegularQuotientExt.Iterate

/-!
# Cohomology of a Hopf algebra presented as a regular quotient

Let an augmented algebra `A` map onto a Hopf algebra `H`, compatibly with the counit, with kernel
spanned by a finite central regular family, and let the trivial module of `A` have finite `Ext`.
Then the cohomology algebra of `H` is finitely generated and `Ext(M, M)` is a finite module over
it for every finite-dimensional `M`.

## Main results

* `Bialgebra.finiteGeneration_of_regularQuotient`.
-/

noncomputable section

universe u

open CategoryTheory Abelian CentralRegular
open scoped ModuleCat

namespace Bialgebra

variable {k A H : Type u} [Field k] [Ring A] [Algebra k A] [Ring H] [HopfAlgebra k H]

/-- The restriction of a finite-dimensional module is finite-dimensional. -/
theorem finiteDimensional_restrictScalars (π : A →ₐ[k] H) (V : ModuleCat.{u} H)
    [FiniteDimensional k V] :
    FiniteDimensional k ((ModuleCat.restrictScalars π.toRingHom).obj V) :=
  LinearEquiv.finiteDimensional (V := V) (V₂ := (ModuleCat.restrictScalars π.toRingHom).obj V)
    { toFun := fun v => v
      invFun := fun v => v
      map_add' := fun _ _ => rfl
      map_smul' := fun r v => (congrArg (fun h : H => h • v) (π.commutes r)).symm }

/-- **Finite generation of cohomology of a regular quotient.** -/
theorem finiteGeneration_of_regularQuotient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Subalgebra.center k A) (hreg : IsRegularFamily f) (π : A →ₐ[k] H)
    (hπ : IsQuotientBy f π Finset.univ)
    (hbase : ModuleCat.HasFiniteExt k
      ((counitAlgHom k H).comp π).augmentationModule) :
    Algebra.FiniteType k (CohomologyAlgebra k H) ∧
      ∀ M : ModuleCat.{u} H, FiniteDimensional k M →
        ∃ (m : ℕ) (g : Fin m → ExtAlgebra M), ∀ x : ExtAlgebra M,
          ∃ a : Fin m → CohomologyAlgebra k H, x = ∑ i, extAction M (a i) * g i := by
  let g : ModuleCat.of H H ⟶ trivialModule k H :=
    ModuleCat.ofHom (X := H) (Y := trivialModule k H) (counitAlgHom k H).augmentationLinearMap
  have : Epi g := (ModuleCat.epi_iff_surjective _).2 fun c =>
    ⟨algebraMap k H (trivialModuleEquiv k H c),
      (counitAlgHom k H).commutes (trivialModuleEquiv k H c)⟩
  have hcomm : ∀ a b : Ext.{u} (trivialModule k H) (trivialModule k H) 2,
      a.comp b (rfl : 2 + 2 = 4) = b.comp a rfl := by
    intro a b
    have h := of_mul_of_comm b a
    rw [show (-1 : k) ^ (2 * 2) = 1 by norm_num, one_smul, ExtAlgebra.of_mul_of,
      ExtAlgebra.of_mul_of] at h
    exact DirectSum.of_injective (2 + 2) h
  have hA : ModuleCat.HasFiniteExt k
      ((ModuleCat.restrictScalars π.toRingHom).obj (trivialModule k H)) :=
    hbase.of_iso (Iso.refl _)
  obtain ⟨c, hc⟩ := exists_classes_extFiniteUnder g hreg hπ hcomm
  have hgen : ∀ V : ModuleCat.{u} H, FiniteDimensional k V →
      HasGenerators (Algebra.adjoin k (Set.range fun i => ExtAlgebra.of 2 (c i))) V := by
    intro V hV
    have := finiteDimensional_restrictScalars π V
    obtain ⟨hfin, N, hN⟩ := hA _ this
    exact (hc V (.of_finite _ N hfin fun n hn x =>
      @Subsingleton.elim _ (hN n hn) x 0)).hasGenerators
  refine ⟨finiteType_cohomologyAlgebra_of_hasGenerators
    (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
    (hgen _ (trivialModuleEquiv k H).symm.finiteDimensional), fun M hM => ?_⟩
  exact exists_generators_extAlgebra M (hgen (homObj k M M) inferInstance)

end Bialgebra
