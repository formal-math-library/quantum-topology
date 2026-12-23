import Canon.Lemmas.FurtherNotions.Chromatographic.Subcategory
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedTriangulated
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Subcomplexes

/-!
# The hypercohomology spectral sequence of a filtered complex

Let `A` be an abelian category with enough injectives. A bounded below complex with a finite
filtration by subcomplexes is a filtered object of the bounded below derived category of `A`. The
hypercohomology objects of an additive functor are the cohomology of its values on injective
resolutions. The spectral sequence of the filtration goes from the hypercohomology of the graded
pieces to that of the complex.

## Main results

* `WebsterWilliamson.SpectralObject.nonempty_hypercohomology_iso`
* `WebsterWilliamson.SpectralObject.exists_hypercohomologySequence`
-/

open CategoryTheory Limits Triangulated HomotopyCategory

noncomputable section

namespace WebsterWilliamson.SpectralObject

variable {A B : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [EnoughInjectives A]
  [Category* B] [Abelian B] [HasDerivedCategory B] (T : A ⥤ B) [T.Additive]

attribute [local instance] Functor.rightDerivedPlusCommShift
  Functor.isTriangulated_rightDerivedFunctorPlus

/-- The values of the derived functor have the cohomology of `T J` for every injective resolution
`J`. -/
theorem nonempty_hypercohomology_iso {X : DerivedCategory.Plus A} {J : CochainComplex A ℤ}
    (hJ : CochainComplex.plus A J) [∀ n, Injective (J.X n)] (e : X.obj ≅ DerivedCategory.Q.obj J)
    (n : ℤ) : Nonempty ((T.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B 0).obj
      (X⟦n⟧) ≅ ((T.mapHomologicalComplex _).obj J).homology n) := by
  let J' : HomotopyCategory.Plus A := (HomotopyCategory.Plus.quotient A).obj ⟨J, hJ⟩
  have (n : ℤ) : Injective (J'.obj.as.X n) := inferInstanceAs (Injective (J.X n))
  let e' : X ≅ DerivedCategory.Plus.Qh.obj J' :=
    DerivedCategory.Plus.ι.preimageIso (e ≪≫ ((DerivedCategory.quotientCompQhIso A).app J).symm)
  refine ⟨(DerivedCategory.Plus.homologyFunctor B 0).mapIso
      ((T.rightDerivedFunctorPlus.commShiftIso n).app X) ≪≫
    ((DerivedCategory.Plus.homologyFunctor B 0).shiftIso n 0 n (add_zero n)).app _ ≪≫
    (DerivedCategory.Plus.homologyFunctor B n).mapIso (T.rightDerivedFunctorPlus.mapIso e' ≪≫
      (asIso (T.rightDerivedFunctorPlusUnit.app J')).symm) ≪≫ ?_⟩
  exact (DerivedCategory.homologyFunctorFactorsh B n).app _ ≪≫
    (homologyFunctor B (.up ℤ) n).mapIso ((T.mapHomotopyCategoryFactors _).app J) ≪≫
      (homologyFunctorFactors B (.up ℤ) n).app _

/-- **The hypercohomology spectral sequence.** Let the subcomplexes `K i` be a finite filtration of
a bounded below complex `K ⊤`, and `T` an additive functor. The complex with its filtration is a
filtered object of the bounded below derived category. For this object and the derived functor of
`T`, the first page of `filtrationSpectralSequence` is the hypercohomology of the quotients
`K (-p) / K (-p - 1)`, and the spectral sequence converges to the hypercohomology of `K ⊤`. Here the
hypercohomology is the cohomology of `T J` for any injective resolution `J`. -/
theorem exists_hypercohomologySequence (K : EInt ⥤ CochainComplex A ℤ)
    [hK : ∀ {i j : EInt} (f : i ⟶ j), Mono (K.map f)] {a b : ℤ} (ha : IsZero (K.obj a))
    (hb : IsIso (K.map (homOfLE (le_top : (b : EInt) ≤ ⊤))))
    (hp : CochainComplex.plus A (K.obj ⊤)) :
    ∃ h hW E, E = (filtrationSpectralSequence (FurtherNotions.liftSpectralObject
        (((spectralObjectMappingCone A).mapTriangulatedFunctor DerivedCategory.Qh).precomp K)
        DerivedCategory.TStructure.t.plus h) hW
        (T.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B 0)).1 ∧
      (∀ (p q : ℤ) {J : CochainComplex A ℤ}, CochainComplex.plus A J → (∀ n, Injective (J.X n)) →
        ∀ g : cokernel (K.map (homOfLE (WithBotTop.coe_le_coe.2 (sub_one_lt (-p)).le))) ⟶ J,
          QuasiIso g → Nonempty ((E.page 1).X (p, q) ≅
            ((T.mapHomologicalComplex _).obj J).homology (p + q))) ∧
      ∀ {J : CochainComplex A ℤ}, CochainComplex.plus A J → (∀ n, Injective (J.X n)) →
        ∀ g : K.obj ⊤ ⟶ J, QuasiIso g →
          ConvergesTo E fun n ↦ ((T.mapHomologicalComplex _).obj J).homology n := by
  let S := ((spectralObjectMappingCone A).mapTriangulatedFunctor DerivedCategory.Qh).precomp K
  obtain ⟨m, hm⟩ := hp
  have hm' (i : EInt) : (K.obj i).IsStrictlyGE m :=
    have := hK (homOfLE (le_top : i ≤ ⊤))
    (CochainComplex.isStrictlyGE_iff _ _).2 fun n hn ↦ IsZero.of_mono
      ((K.map (homOfLE (le_top : i ≤ ⊤))).f n) (CochainComplex.isZero_of_isStrictlyGE _ m n hn)
  have h (D : ComposableArrows EInt 1) : DerivedCategory.TStructure.t.plus (S.ω₁.obj D) :=
    have := hm' (D.obj 0)
    have := hm' (D.obj 1)
    (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient A).obj
      ⟨CochainComplex.mappingCone (K.map (D.map' 0 1)), m - 1,
        CochainComplex.isStrictlyGE_mappingCone _ m m _⟩)).property
  let W := FurtherNotions.liftSpectralObject S DerivedCategory.TStructure.t.plus h
  have e {i j : EInt} (hij : i ≤ j) : (W.quotient hij).obj ≅
      DerivedCategory.Q.obj (cokernel (K.map (homOfLE hij))) :=
    ((spectralObjectMappingCone A).mapTriangulatedFunctor DerivedCategory.Qh).ω₁.mapIso
      (K.mapComposableArrowsObjMk₁Iso (homOfLE hij)) ≪≫ coneIso (K.map (homOfLE hij))
  have hz {i j : EInt} (hij : i ≤ j) (_ : IsIso (K.map (homOfLE hij))) : IsZero (W.quotient hij) :=
    (IsZero.iff_id_eq_zero _).2 (DerivedCategory.Plus.ι.map_injective
      (((DerivedCategory.Q.map_isZero (isZero_cokernel_of_epi _)).of_iso (e hij)).eq_of_src _ _))
  have h₀ {i : EInt} (hi : i ≤ a) : IsZero (K.obj i) :=
    have := hK (homOfLE hi)
    ha.of_mono (K.map (homOfLE hi))
  refine ⟨h, ⟨a, b, fun i hi ↦ hz _ ((h₀ bot_le).isIso (h₀ (WithBotTop.coe_le_coe.2 hi)) _),
    fun i hi ↦ hz _ ?_⟩, _, rfl, fun p q J hJ _ g _ ↦ ?_, fun {J} hJ _ g _ ↦ ?_⟩
  · have := hK (homOfLE (le_top : (i : EInt) ≤ ⊤))
    have : Epi (K.map (homOfLE (le_top : (i : EInt) ≤ ⊤))) :=
      epi_of_epi_fac (K.map_comp (homOfLE (WithBotTop.coe_le_coe.2 hi)) (homOfLE le_top)).symm
    exact isIso_of_mono_of_epi _
  · obtain ⟨e₁⟩ := nonempty_page_one_iso W
      (T.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B 0) p q
    obtain ⟨e₂⟩ := nonempty_hypercohomology_iso T (X := W.graded (-p)) hJ
      (e _ ≪≫ asIso (DerivedCategory.Q.map g)) (p + q)
    exact ⟨e₁ ≪≫ e₂⟩
  · exact (filtrationSpectralSequence W _ _).2.2.of_iso fun n ↦ nonempty_hypercohomology_iso T hJ
      (e (bot_le : ⊥ ≤ (⊤ : EInt)) ≪≫ DerivedCategory.Q.mapIso (cokernelIsoOfEq
        ((h₀ bot_le).eq_of_src _ _) ≪≫ cokernelZeroIsoTarget) ≪≫
          asIso (DerivedCategory.Q.map g)) n

end WebsterWilliamson.SpectralObject
