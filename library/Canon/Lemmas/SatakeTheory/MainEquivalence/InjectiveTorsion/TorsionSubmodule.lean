import Canon.Lemmas.SatakeTheory.MainEquivalence.InjectiveTorsion.TorsionQuotient

/-!
# The torsion of an injective module

Let `J` be an injective module over the differential operators of a smooth algebra, and let `T` be
the submodule of the elements killed by a power of an ideal.  In the derived category `T` and `J`
receive the same maps from the complexes with torsion cohomology.

## Main result

* `SatakeTheory.MainEquivalence.exists_torsion_injective`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry Limits Pretriangulated

/-- If there are no maps from a complex to the quotient of an object in any degree, then the maps to
the object factor uniquely through the subobject. -/
theorem DerivedCategory.bijective_comp_map_of_shortExact {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {S : ShortComplex C} (hS : S.ShortExact) {N : DerivedCategory C}
    (h : ∀ (n : ℤ) (u : N ⟶ (singleFunctor C n).obj S.X₃), u = 0) :
    Function.Bijective fun u : N ⟶ (singleFunctor C 0).obj S.X₁ =>
      u ≫ (singleFunctor C 0).map S.f := by
  have hT := hS.singleTriangle_distinguished
  refine ⟨fun u v huv => ?_, fun v => ?_⟩
  · obtain ⟨(w : N ⟶ ((singleFunctor C 0).obj S.X₃)⟦(-1 : ℤ)⟧), hw⟩ :=
      Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (u - v)
        ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 huv))
    let e : ((singleFunctor C 0).obj S.X₃)⟦(-1 : ℤ)⟧ ≅ (singleFunctor C 1).obj S.X₃ :=
      ((singleFunctors C).shiftIso (-1) 1 0 rfl).app S.X₃
    have h₀ : w = 0 := zero_of_comp_mono e.hom (h 1 _)
    exact sub_eq_zero.1 (hw.trans ((congrArg (· ≫ _) h₀).trans zero_comp))
  · obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₂ _ hT v (h 0 _)
    exact ⟨w, hw.symm⟩

namespace SatakeTheory.MainEquivalence

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **The torsion of an injective module** receives the same maps from complexes with torsion
cohomology as the module. -/
theorem exists_torsion_injective (I : Ideal A) (J : ModuleCat.{u} (differentialOperators k A))
    [Injective J] : ∃ (T : ModuleCat.{u} (differentialOperators k A)) (ι : T ⟶ J), Mono ι ∧
      (∀ x : J, x ∈ Set.range ι.hom ↔
        ∃ q : ℕ, ∀ f ∈ I ^ q, (mulOperator f : differentialOperators k A) • x = 0) ∧
      ∀ N : DerivedCategory (ModuleCat.{u} (differentialOperators k A)),
        (∀ (i : ℤ) (x : (DerivedCategory.homologyFunctor
            (ModuleCat.{u} (differentialOperators k A)) i).obj N),
          ∃ q : ℕ, ∀ f ∈ I ^ q, (mulOperator f : differentialOperators k A) • x = 0) →
        Function.Bijective fun u : N ⟶ (DerivedCategory.singleFunctor _ 0).obj T =>
          u ≫ (DerivedCategory.singleFunctor _ 0).map ι := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨S, rfl⟩ := IsNoetherian.noetherian I
  have hσ := LinearMap.shortExact_shortComplexKer (torsionPart S J).mkQ_surjective
  have hπ (x : J) : x ∈ LinearMap.ker (torsionPart S J).mkQ ↔ ∃ q : ℕ,
      ∀ f ∈ Ideal.span (S : Set A) ^ q, (mulOperator f : differentialOperators k A) • x = 0 := by
    rw [(torsionPart S J).ker_mkQ, mem_torsionPart]
  have := hσ.epi_g
  exact ⟨_, _, hσ.mono_f, fun x => (Set.ext_iff.1 Subtype.range_coe x).trans (hπ x), fun N hN =>
    DerivedCategory.bijective_comp_map_of_shortExact hσ fun n u =>
      hom_eq_zero_of_torsion _ hN (torsionPart S J).mkQ.shortComplexKer.g hπ n u⟩

end SatakeTheory.MainEquivalence

end
