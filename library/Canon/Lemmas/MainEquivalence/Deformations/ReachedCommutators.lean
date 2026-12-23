import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility
import Canon.Lemmas.ClassicalLanglands.Representation.RegularRepresentation
import Canon.Lemmas.MainEquivalence.Deformations.SimpleParts
import Canon.Lemmas.MainEquivalence.Deformations.UniversalDerivation

/-!
# Natural derivations that reach the commutators

A natural derivation of the representations of a reductive group reaches the commutators of the Lie
algebra, if it is not zero on the simple parts of the adjoint representation on which the
commutators act.

## Main results

* `LieAlgebra.exists_lieIdeal_isCompl_of_radical_eq_center`: ideals of reductive Lie algebras have
  complements.
* `SatakeTheory.MainEquivalence.NaturalDerivation.reaches_lie_of_forall_simple`
-/

noncomputable section

universe u

open CategoryTheory FDComod HopfAlgebra MonoidalCategory

namespace LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The ideals of a reductive Lie algebra have complements. -/
theorem exists_lieIdeal_isCompl_of_radical_eq_center {k : Type*} [Field k] [CharZero k] {g : Type*}
    [LieRing g] [LieAlgebra k g] [Module.Finite k g] (h : radical k g = center k g)
    (I : LieIdeal k g) : ∃ J : LieIdeal k g, IsCompl I J := by
  have : Module.Finite k (ad k g).range :=
    inferInstanceAs (Module.Finite k ((ad k g).range : Submodule k (Module.End k g)))
  have := hasTrivialRadical_range_ad_of_radical_eq_center h
  obtain ⟨J, hJ⟩ := IsKilling.exists_isCompl_lieSubmodule k (ad k g).range
    { (I : Submodule k g) with
      lie_mem := fun {x v} hv => by
        obtain ⟨y, rfl⟩ := (ad k g).surjective_rangeRestrict x
        exact I.lie_mem (x := y) hv }
  refine ⟨{ (J : Submodule k g) with
    lie_mem := fun {x v} hv => J.lie_mem (x := (ad k g).rangeRestrict x) hv }, ?_⟩
  rw [← LieSubmodule.isCompl_toSubmodule] at hJ ⊢
  exact hJ

end LieAlgebra

namespace SatakeTheory.MainEquivalence.NaturalDerivation

variable {k A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)] {Q : FDComod.{u, u} k A}

/-- A natural derivation of representations of a reductive group that is not zero on the simple
parts of the adjoint representation on which the commutators act **reaches the commutators**. -/
theorem reaches_lie_of_forall_simple (hA : IsReductive k A)
    {w : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) Q}
    (h : ∀ (M : FDComod.{u, u} k A) [Simple M] (i : M ⟶ adjointComodule k A) [Mono i],
      (∃ ξ ξ' : PointDerivation k A, M.lieAction ⁅ξ, ξ'⁆ ≠ 0) → w.app M ≠ 0)
    (ξ ξ' : PointDerivation k A) : w.Reaches ⁅ξ, ξ'⁆ := by
  suffices hw : ∀ ξ ξ' : PointDerivation k A, ⁅ξ, ξ'⁆ ∈ w.valueIdeal from hw ξ ξ'
  have := hA.isSemisimple_comod
  have : Module.Finite k (PointDerivation k A) := (adjointComodule k A).isFinite
  obtain ⟨J, hJ⟩ := LieAlgebra.exists_lieIdeal_isCompl_of_radical_eq_center hA.radical_eq_center
    w.valueIdeal
  let f : adjointComodule k A ⟶ adjointComodule k A ⊗ Q := w.app _
  have hIJ {ξ η : PointDerivation k A} (hξ : ξ ∈ w.valueIdeal) (hη : η ∈ J) : ⁅ξ, η⁆ = 0 := by
    have h₁ : ⁅ξ, η⁆ ∈ w.valueIdeal ⊓ J := ⟨lie_mem_left k _ _ ξ η hξ, lie_mem_right k _ _ ξ η hη⟩
    rwa [hJ.inf_eq_bot, LieSubmodule.mem_bot] at h₁
  have hf {η : PointDerivation k A} (hη : η ∈ J) : Hom.toLinearMap f η = 0 := by
    refine (TensorProduct.equivFinsuppOfBasisRight (Module.Free.chooseBasis k Q)).injective
      (Finsupp.ext fun j => ?_)
    obtain ⟨ξ, hξ⟩ := w.exists_lieAction_eq ((Module.Free.chooseBasis k Q).coord j)
    have h₂ := (hξ (adjointComodule k A) η).trans ((lieAction_adjointComodule ξ η).trans
      (hIJ ⟨_, hξ⟩ hη))
    rw [map_zero, TensorProduct.equivFinsuppOfBasisRight_apply]
    exact h₂
  have hcomm {M N : FDComod k A} (g : M ⟶ N) (ζ : PointDerivation k A) (m : M) :
      Hom.toLinearMap g (M.lieAction ζ m) = N.lieAction ζ (Hom.toLinearMap g m) :=
    LinearMap.congr_fun (act_comm (PointDerivation.toForm k A ζ) g) m
  have hι : Mono (kernelι f) := mono_of_injective (kernelι_injective f)
  -- the commutators act as zero on the kernel
  have hK (ξ ξ' : PointDerivation k A) (v : kernel f) : (kernel f).lieAction ⁅ξ, ξ'⁆ v = 0 := by
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject (kernel f)
    have hS' (j : Fin n) (m : S j) : (S j).lieAction ⁅ξ, ξ'⁆ m = 0 := by
      by_contra hm
      have : Simple (S j) := hS j
      have : Mono (b.ι j) := inferInstance
      let i : S j ⟶ adjointComodule k A := b.ι j ≫ e.inv ≫ kernelι f
      have hi : Mono i := inferInstance
      refine h (S j) i ⟨ξ, ξ', fun h₀ => hm (LinearMap.congr_fun h₀ m)⟩ ?_
      have h₁ : i ≫ f = w.app (S j) ≫ i ▷ Q := w.naturality _
      have h₂ : Mono (i ▷ Q) := mono_of_injective
        (Module.Flat.rTensor_preserves_injective_linearMap _ (injective_of_mono i))
      have h₃ : i ≫ f = 0 := by
        simp only [i, Category.assoc, kernelι_comp, Limits.comp_zero]
      exact Limits.zero_of_comp_mono _ (h₁.symm.trans h₃)
    refine injective_of_mono e.hom (((hcomm e.hom _ v).trans ?_).trans (map_zero _).symm)
    generalize Hom.toLinearMap e.hom v = m
    have hm := LinearMap.congr_fun (congrArg Hom.toLinearMap (Limits.IsBilimit.total hb)) m
    rw [toLinearMap_sum, LinearMap.sum_apply] at hm
    refine (congrArg _ hm.symm).trans ((map_sum _ _ _).trans (Finset.sum_eq_zero fun j _ => ?_))
    exact (hcomm (b.ι j) _ _).symm.trans ((congrArg _ (hS' j _)).trans (map_zero _))
  intro ξ ξ'
  obtain ⟨x, hx, y, hy, rfl⟩ := (LieSubmodule.mem_sup _ _ ξ).1
    (hJ.sup_eq_top ▸ LieSubmodule.mem_top ξ)
  obtain ⟨x', hx', y', hy', rfl⟩ := (LieSubmodule.mem_sup _ _ ξ').1
    (hJ.sup_eq_top ▸ LieSubmodule.mem_top ξ')
  have h₀ : ⁅y, y'⁆ = 0 := by
    have h₁ : ⁅y, y'⁆ ∈ LieAlgebra.center k (PointDerivation k A) ⊓
        LieAlgebra.derivedSeries k (PointDerivation k A) 1 := by
      refine ⟨(LieModule.mem_maxTrivSubmodule k _ _ _).2 fun ζ => ?_, ?_⟩
      · obtain ⟨z, hz, j, hj, rfl⟩ := (LieSubmodule.mem_sup _ _ ζ).1
          (hJ.sup_eq_top ▸ LieSubmodule.mem_top ζ)
        have h₂ := congrArg (Hom.toLinearMap (kernelι f)) (hK y y' ⟨j, hf hj⟩)
        have h₃ : ⁅⁅y, y'⁆, j⁆ = 0 := (lieAction_adjointComodule ⁅y, y'⁆ j).symm.trans
          ((hcomm (kernelι f) _ _).symm.trans (h₂.trans (map_zero _)))
        rw [add_lie, hIJ hz (lie_mem_left k _ _ y y' hy), ← lie_skew, h₃, neg_zero, add_zero]
      · rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          LieAlgebra.derivedSeriesOfIdeal_zero]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    rwa [(LieAlgebra.isCompl_center_derivedSeries_of_radical_eq_center
      hA.radical_eq_center).inf_eq_bot, LieSubmodule.mem_bot] at h₁
  have h₁ : ⁅y, x'⁆ = 0 := by rw [← lie_skew, hIJ hx' hy, neg_zero]
  rw [lie_add, add_lie, add_lie, h₀, h₁, hIJ hx hy', add_zero, add_zero, add_zero]
  exact lie_mem_left k _ _ x x' hx

end SatakeTheory.MainEquivalence.NaturalDerivation
