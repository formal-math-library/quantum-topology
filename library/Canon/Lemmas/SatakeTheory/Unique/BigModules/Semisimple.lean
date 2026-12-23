/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.Unique.BigModules.Holonomic
import Canon.Lemmas.LanglandsStatement.Satake.SemisimpleLevel

/-!
# Big Satake modules are semisimple

Where the Satake category is semisimple at the levels, the intersection cohomology modules are
projective among the big Satake modules: a map to a quotient factors through a coherent submodule
of the module, which is a sum of such modules. As they also generate, a map of big Satake modules
is an isomorphism as soon as it is bijective on the maps from them.

## Main results

* `SatakeTheory.IsBigSatakeModule.exists_lift`
* `SatakeTheory.IsBigSatakeModule.isIso_of_bijective`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  MatrixRealisation Opposite TopologicalSpace

namespace SatakeTheory

/-- The preimage of a non-zero subobject under an epimorphism maps to it, not by zero. -/
theorem exists_kernel_hom_ne_zero {C : Type*} [Category* C] [Abelian C] {M M' L : C} (q : M ⟶ M')
    [Epi q] (g : L ⟶ M') [Mono g] (hg : g ≠ 0) :
    ∃ r : kernel (q ≫ cokernel.π g) ⟶ L, r ≫ g = kernel.ι (q ≫ cokernel.π g) ≫ q ∧ r ≠ 0 := by
  have hr := Abelian.monoLift_comp g (kernel.ι (q ≫ cokernel.π g) ≫ q)
    (by rw [Category.assoc, kernel.condition])
  refine ⟨_, hr, fun h0 => hg ?_⟩
  have hl : pullback.fst q g ≫ q ≫ cokernel.π g = 0 := by
    rw [pullback.condition_assoc, cokernel.condition, comp_zero]
  have h1 : pullback.snd q g = 0 := by
    rw [← cancel_mono g, zero_comp, ← pullback.condition,
      ← kernel.lift_ι (q ≫ cokernel.π g) _ hl, Category.assoc, ← hr, h0, zero_comp, comp_zero]
  rw [← cancel_epi (pullback.snd q g), h1, zero_comp, zero_comp]

attribute [local instance] smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H} {N : ℕ}
  {M M' L : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

include hG

/-- **Intersection cohomology modules are projective among the big Satake modules.** -/
theorem IsBigSatakeModule.exists_lift (hdec : ρ.IsSumOfIntersectionCohomologyAtLevels P)
    (hM : IsBigSatakeModule ρ P N M) (hM' : isQuasicoherentDModule (ρ.latticeAmbient N k) M')
    (q : M ⟶ M') [Epi q] {ν : X →+ ℤ} (hν : P.IsDominant ν)
    (hL : ρ.IsIntersectionCohomology P N ν L) (g : L ⟶ M') : ∃ h : L ⟶ M, h ≫ q = g := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := ρ.isProper_latticeAmbient N k
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsNoetherian (ρ.latticeAmbient N k).left := { }
  by_cases hg : g = 0
  · exact ⟨0, by rw [hg, zero_comp]⟩
  have hLs := IsIntersectionCohomology.isSimpleDModule hG P ρ hν hL
  have : Mono g := by
    obtain ⟨hLq, _⟩ := hLs
    let g' : (⟨L, hLq⟩ : DModule (ρ.latticeAmbient N k)) ⟶ ⟨M', hM'⟩ := ObjectProperty.homMk g
    have : Mono g' := mono_of_nonzero_from_simple fun h => hg (congrArg (fun q => q.hom) h)
    exact inferInstanceAs (Mono ((isQuasicoherentDModule _).ι.map g'))
  obtain ⟨r, hr, hr0⟩ := exists_kernel_hom_ne_zero q g hg
  have hE : isQuasicoherentDModule (ρ.latticeAmbient N k) (kernel (q ≫ cokernel.π g)) :=
    isQuasicoherentDModule_kernel _ hM.1 (isQuasicoherentDModule_cokernel g hLs.1 hM')
  obtain ⟨N', i, _, hN', hi⟩ := exists_isCoherentDModule_comp_ne_zero hE hr0
  obtain ⟨n, l, S, b, hS, rfl, ⟨hb⟩⟩ :=
    hdec N N' (((hM.of_mono (kernel.ι _) hE).of_mono i hN'.1).isSatakeModule hG hN')
  obtain ⟨a, ha⟩ : ∃ a, b.ι a ≫ i ≫ r ≠ 0 := by
    by_contra! h
    refine hi ?_
    rw [← Category.id_comp (i ≫ r), ← CategoryTheory.Limits.IsBilimit.total hb,
      Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun a _ => by rw [Category.assoc, h, comp_zero]
  have := IsIntersectionCohomology.isIso_of_ne_zero hG P ρ (hS a).1 hν (hS a).2 hL ha
  exact ⟨inv (b.ι a ≫ i ≫ r) ≫ b.ι a ≫ i ≫ kernel.ι _, by
    simp only [Category.assoc, ← hr, IsIso.inv_comp_eq]⟩

/-- **A map of big Satake modules that is bijective on the maps from the intersection cohomology
modules is an isomorphism.** -/
theorem IsBigSatakeModule.isIso_of_bijective (hdec : ρ.IsSumOfIntersectionCohomologyAtLevels P)
    (hM : IsBigSatakeModule ρ P N M) (hM' : IsBigSatakeModule ρ P N M') (f : M ⟶ M')
    (hf : ∀ (ν : X →+ ℤ)
      (L : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))),
      P.IsDominant ν → ρ.IsIntersectionCohomology P N ν L →
        Function.Bijective fun g : L ⟶ M => g ≫ f) :
    IsIso f := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have : Mono f := by
    refine Preadditive.mono_of_isZero_kernel f (by_contra fun h0 => ?_)
    have hK := isQuasicoherentDModule_kernel f hM.1 hM'.1
    obtain ⟨ν, L, hν, hL, g, hg⟩ := (hM.of_mono (kernel.ι f) hK).exists_hom_ne_zero hG h0
    refine hg ?_
    rw [← cancel_mono (kernel.ι f), zero_comp]
    exact (hf ν L hν hL).1 (by simp)
  have : Epi f := by
    have hC := isQuasicoherentDModule_cokernel f hM.1 hM'.1
    refine Preadditive.epi_of_isZero_cokernel f (by_contra fun h0 => ?_)
    obtain ⟨ν, L, hν, hL, g, hg⟩ := (hM'.of_epi (cokernel.π f) hC).exists_hom_ne_zero hG h0
    obtain ⟨h, rfl⟩ := hM'.exists_lift hG hdec hC (cokernel.π f) hν hL g
    obtain ⟨h', rfl⟩ := (hf ν L hν hL).2 h
    exact hg (by simp)
  exact isIso_of_mono_of_epi f

end SatakeTheory
