/-
The reduced homology of a space is its homology relative to a contractible subspace.
-/
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.SingularHomology.PairTools
import Canon.Lemmas.SingularHomology.ReducedValues

/-!
# Reduced homology and the homology of a pair

## Main results

* `AlgebraicTopology.reducedSingularHomologyZeroIsoKernel`: in degree zero the reduced homology is
  the kernel of the augmentation.
* `AlgebraicTopology.relativeHomology.nonempty_reducedSingularHomology_linearEquiv`: the reduced
  homology of a space is its homology relative to a contractible subspace.
-/

universe u

open CategoryTheory Limits AlgebraicTopology

namespace AlgebraicTopology

variable (R : Type u) [CommRing R] {X : Type u} [TopologicalSpace X]

/-- In degree zero the reduced homology is the kernel of the augmentation. -/
noncomputable def reducedSingularHomologyZeroIsoKernel (Y : TopCat.{u}) {U : ModuleCat.{u} R}
    (e : ModuleCat.of R R ≅ U) :
    TopCat.reducedSingularHomology R Y 0 ≅ kernel (Y.singularHomology₀ε U) :=
  TopCat.reducedSingularHomologyZeroIso R Y ≪≫
    kernel.mapIso _ (Sigma.desc fun _ => 𝟙 U) (Sigma.mapIso fun _ => e) e (by ext; simp) ≪≫
    (kernelIsIsoComp ((TopCat.toSSet.obj Y).homology₀Iso U).hom _).symm

/-- **Reduced homology and the homology of a pair.**  The reduced homology of a space is its
homology relative to a contractible subspace. -/
theorem relativeHomology.nonempty_reducedSingularHomology_linearEquiv {A B : Set X} (h : B ⊆ A)
    [ContractibleSpace B] (n : ℕ) :
    Nonempty (TopCat.reducedSingularHomology R (TopCat.of A) n ≃ₗ[R]
      relativeHomology R A B h n) := by
  let U := ModuleCat.of R (ULift.{u} R)
  let e : ModuleCat.of R R ≅ U := ULift.moduleEquiv.symm.toModuleIso
  obtain ⟨εA, εB, hε, hB, e₀⟩ : ∃ (εA : (singularChainComplexB R A).homology 0 ⟶ U)
      (εB : (singularChainComplexB R B).homology 0 ⟶ U),
      (∀ b, εA.hom ((inclusionHomologyMap R A B h 0).hom b) = εB.hom b) ∧
        Function.Bijective εB.hom ∧
        Nonempty (TopCat.reducedSingularHomology R (TopCat.of A) 0 ≅ kernel εA) :=
    ⟨(TopCat.of A).singularHomology₀ε U, (TopCat.of B).singularHomology₀ε U, fun b =>
      congrArg (fun f => f.hom b) (singularHomologyFunctor_map_singularHomology₀ε
        (C := ModuleCat.{u} R)
        (TopCat.ofHom (restrictPair (ContinuousMap.id X) fun _ hx => h hx)) U),
      ConcreteCategory.bijective_of_isIso ((TopCat.of B).singularHomology₀ε U),
      ⟨reducedSingularHomologyZeroIsoKernel R (TopCat.of A) e⟩⟩
  have hi (b) (hb : (inclusionHomologyMap R A B h 0).hom b = 0) : b = 0 :=
    hB.1 (by rw [← hε, hb, map_zero, map_zero])
  obtain _ | n := n
  · refine ⟨(e₀.some ≪≫ ModuleCat.kernelIsoKer _).toLinearEquiv.trans (LinearEquiv.ofBijective
      ((relativeHomology.fromAbsolute R A B h 0).hom.domRestrict _) ⟨?_, ?_⟩)⟩
    · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      obtain ⟨b, hb⟩ := (relativeHomology.fromAbsolute_eq_zero_iff R A B h 0 a.1).1 ha
      have hb0 : b = 0 := hB.1 (by rw [← hε, hb, map_zero, LinearMap.mem_ker.1 a.2])
      exact Subtype.ext (by rw [← hb, hb0, map_zero, ZeroMemClass.coe_zero])
    · intro z
      obtain ⟨a, ha⟩ : ∃ a, (relativeHomology.fromAbsolute R A B h 0).hom a = z :=
        (ModuleCat.epi_iff_surjective _).1
          (pairShortComplex_shortExact R A B h).epi_homologyMap_g_zero z
      obtain ⟨b, hb⟩ := hB.2 (εA.hom a)
      refine ⟨⟨a - (inclusionHomologyMap R A B h 0).hom b, ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker, map_sub, hε, hb, sub_self]
      · rw [LinearMap.domRestrict_apply, map_sub,
          (relativeHomology.fromAbsolute_eq_zero_iff R A B h 0 _).2 ⟨b, rfl⟩, sub_zero, ha]
  · have hn (m) (b : (singularChainComplexB R B).homology (m + 1)) : b = 0 :=
      (ModuleCat.isZero_iff_subsingleton.1 (isZero_singularHomologyFunctor_of_contractibleSpace
        (C := ModuleCat.{u} R) U m.succ_ne_zero B)).elim _ _
    refine ⟨(TopCat.reducedSingularHomologySuccIso R (TopCat.of A) n ≪≫
      ((singularHomologyFunctor (ModuleCat.{u} R) (n + 1)).mapIso e).app
        (TopCat.of A)).toLinearEquiv.trans (LinearEquiv.ofBijective
          (relativeHomology.fromAbsolute R A B h (n + 1)).hom ⟨?_, fun z => ?_⟩)⟩
    · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      obtain ⟨b, rfl⟩ := (relativeHomology.fromAbsolute_eq_zero_iff R A B h (n + 1) a).1 ha
      rw [hn n b, map_zero]
    · refine (relativeHomology.boundary_eq_zero_iff R A B h n z).1 ?_
      obtain _ | n := n
      exacts [hi _ ((relativeHomology.inclusionHomologyMap_eq_zero_iff R A B h 0 _).2 ⟨z, rfl⟩),
        hn n _]

end AlgebraicTopology
