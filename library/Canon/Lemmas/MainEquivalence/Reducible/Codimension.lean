import Canon.Lemmas.MainEquivalence.Crystals.NoetherianHomology
import Canon.Lemmas.MainEquivalence.Reducible.EtaleImage
import Canon.Lemmas.MainEquivalence.Reducible.PowerRegular

/-!
# Maps out of complexes with supports of large codimension

Let a complex of modules over the differential operators of a smooth algebra be supported on the
zeros of `c` functions, which are a regular sequence on a module `N` in all powers. If the complex
lives in degrees less than `c`, it has no maps to `N`: it has none to fractions, so the maps to `N`
are those to the local cohomology of `N` with supports, of a degree less.

## Main results

* `SatakeTheory.MainEquivalence.eq_zero_of_isPowerRegular`
-/

universe w w' v v' u u'

noncomputable section

open CategoryTheory Limits Pretriangulated DerivedGeometry DerivedGeometry.SmoothCrystals
open RingTheory.Sequence

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An object without maps to the second object of a triangle, whose suspension has none to the
third, has none to the first. -/
theorem eq_zero_of_distinguished {T : Triangle C} (hT : T ∈ distTriang C) {K : C}
    (h₂ : ∀ φ : K ⟶ T.obj₂, φ = 0) (h₃ : ∀ φ : K⟦(1 : ℤ)⟧ ⟶ T.obj₃, φ = 0) (φ : K ⟶ T.obj₁) :
    φ = 0 := by
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ hT (φ⟦(1 : ℤ)⟧' ) (by
    rw [← Functor.map_comp, h₂ (φ ≫ T.mor₁), Functor.map_zero])
  rw [h₃ g, zero_comp] at hg
  exact (shiftFunctor C (1 : ℤ)).map_injective (hg.trans (Functor.map_zero _ _ _).symm)

end CategoryTheory.Pretriangulated

namespace CategoryTheory.Adjunction

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A] {B : Type u'}
  [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]

/-- A complex that an exact functor takes to zero has no maps to the values of a right adjoint. -/
theorem eq_zero_of_isZero_mapDerivedCategory {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (adj : F ⊣ G) {K : DerivedCategory A}
    (hK : IsZero (F.mapDerivedCategory.obj K)) (N : B) (n : ℤ)
    (φ : K ⟶ (DerivedCategory.singleFunctor A n).obj (G.obj N)) : φ = 0 := by
  let e := (G.mapDerivedCategorySingleFunctor n).app N
  have h : φ ≫ e.inv = 0 :=
    (adj.mapDerived.homEquiv K _).symm.injective (hK.eq_of_src _ _)
  exact (cancel_mono e.inv).1 (h.trans zero_comp.symm)

end CategoryTheory.Adjunction

namespace SatakeTheory.MainEquivalence

attribute [local instance] functionsModule

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  [∀ n, Module.Finite A (PrincipalParts k A n)] [∀ n, Module.Projective A (PrincipalParts k A n)]
  [HasDerivedCategory.{w} (ModuleCat.{u} (differentialOperators k A))]

/-- **Complexes with supports of large codimension**: a complex of modules over the operators in
degrees less than `c` that is supported on the zeros of `c` functions has no maps to a module on
which these functions are a regular sequence in all powers. -/
theorem eq_zero_of_isPowerRegular {fs : List A} {N : ModuleCat.{u} (differentialOperators k A)}
    (hN : IsPowerRegular N fs)
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} (hb : K.IsLE (fs.length - 1))
    (hK : ∀ f ∈ fs, ∀ n, IsZero ((inverseImage k A (Localization.Away f)).obj
      ((DerivedCategory.homologyFunctor _ n).obj K)))
    (φ : K ⟶ (DerivedCategory.singleFunctor _ 0).obj N) : φ = 0 := by
  induction fs generalizing N K with
  | nil =>
    have : K.IsLE (-1) := hb
    exact DerivedCategory.TStructure.t.zero φ (-1) 0 (by lia)
  | cons f fs ih =>
    have : Algebra.FormallyEtale A (Localization.Away f) :=
      Algebra.FormallyEtale.of_isLocalization (Submonoid.powers f)
    let F := inverseImage k A (Localization.Away f)
    let G := etaleImage k A (Localization.Away f)
    let adj : F ⊣ G := inverseImageAdjunction k A (Localization.Away f)
    obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImage (k := k) (R := A)
      (S := Localization.Away f)
    have : PreservesLimitsOfSize.{0, 0} G := adj.rightAdjoint_preservesLimits
    have := PreservesLimitsOfSize.preservesFiniteLimits G
    have : IsLocalizedModule (Submonoid.powers f) (functionsMap (adj.unit.app N)) :=
      isLocalizedModule_unit (B := Localization.Away f) (Submonoid.powers f) N
    -- the module in its fractions
    let T := ShortComplex.mk (adj.unit.app N) (cokernel.π (adj.unit.app N)) (cokernel.condition _)
    have : Mono (adj.unit.app N) := (ModuleCat.mono_iff_injective _).2 fun x y hxy => by
      obtain ⟨⟨_, c, rfl⟩, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers f)
        (f := functionsMap (adj.unit.app N)) hxy
      exact hN.isSMulRegular.pow c hc
    have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    refine eq_zero_of_distinguished hT.singleTriangle_distinguished (K := K) ?_ (fun ψ => ?_) φ
    · let _ := HasDerivedCategory.standard
        (ModuleCat.{u} (differentialOperators k (Localization.Away f)))
      exact adj.eq_zero_of_isZero_mapDerivedCategory (DerivedCategory.isZero_of_homology fun n =>
        (hK f List.mem_cons_self n).of_iso ((F.mapDerivedHomologyIso n).app K)) (F.obj N) 0
    · refine ih (hN.of_fractions (i := functionsMap T.f) (p := functionsMap T.g)
        ((ModuleCat.epi_iff_surjective T.g).1 hT.epi_g)
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).1 hT.exact)) ?_
        (fun g hg n => ?_) ψ
      · have : K.IsLE fs.length := by simpa using hb
        exact DerivedCategory.TStructure.t.isLE_shift K fs.length 1 (fs.length - 1) (by lia)
      · exact (hK g (List.mem_cons_of_mem f hg) (1 + n)).of_iso (Functor.mapIso _
          (((DerivedCategory.homologyFunctor _ 0).shiftIso 1 n (1 + n) rfl).app K))

end SatakeTheory.MainEquivalence

end
