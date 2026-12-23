import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationExamples
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Filtered complexes and the pages of their spectral sequences

A filtration of a complex of injective objects by subcomplexes gives a filtration of an object of
the homotopy category. An additive functor takes the graded pieces to complexes whose cohomology is
the first page of the spectral sequence.

## Main results

* `WebsterWilliamson.SpectralObject.nonempty_page_one_iso`: the first page of the spectral sequence
  of a filtration.
* `WebsterWilliamson.SpectralObject.nonempty_page_iso_of_isZero`: a spectral sequence with only one
  column.
* `WebsterWilliamson.SpectralObject.nonempty_mappingCone_iso`: the cohomology of a quotient of two
  complexes of injective objects.
* `WebsterWilliamson.SpectralObject.nonempty_E_precomp_iso`: a filtration with a new numbering of
  the steps.
* `WebsterWilliamson.SpectralObject.exists_homotopyCategory`: an example.
-/

open CategoryTheory Limits Pretriangulated ComposableArrows Triangulated HomotopyCategory

noncomputable section

namespace WebsterWilliamson.SpectralObject

/-- The first page of the spectral sequence of a filtration consists of the values on the graded
pieces. -/
theorem nonempty_page_one_iso {C A : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* A]
    [Abelian A] (W : SpectralObject C EInt) (H : C ⥤ A) [H.IsHomological] (p q : ℤ) :
    letI := Functor.ShiftSequence.tautological H ℤ
    Nonempty ((((W.mapHomologicalFunctor H).spectralSequence
      Abelian.SpectralObject.coreE₁).page 1).X (p, q) ≅ H.obj ((W.graded (-p))⟦p + q⟧)) := by
  obtain ⟨e⟩ := nonempty_gradedComplex_X_iso W p
  let := Functor.ShiftSequence.tautological H ℤ
  exact ⟨firstPageIso W H p q ≪≫
    H.mapIso ((shiftFunctor C q).mapIso e ≪≫ ((shiftFunctorAdd C p q).app _).symm)⟩

/-- If the first page has only one column that is not zero, then so have all pages, and this column
is the same on all of them. -/
theorem nonempty_page_iso_of_isZero {A : Type*} [Category* A] [Abelian A]
    (S : CohomologicalSpectralSequence A 1) {p : ℤ}
    (h : ∀ p' ≠ p, ∀ q, IsZero ((S.page 1).X (p', q))) (r : ℤ) (hr : 1 ≤ r) :
    (∀ p' ≠ p, ∀ q, IsZero ((S.page r).X (p', q))) ∧
      ∀ q, Nonempty ((S.page r).X (p, q) ≅ (S.page 1).X (p, q)) := by
  induction r, hr using Int.leInduction with
  | base => exact ⟨h, fun q ↦ ⟨Iso.refl _⟩⟩
  | succ r hr ih =>
    refine ⟨fun p' hp' q ↦ ?_, fun q ↦ ?_⟩
    · exact (((S.page r).sc (p', q)).isZero_homology_of_isZero_X₂ (ih.1 p' hp' q)).of_iso
        (S.iso r (r + 1) (p', q)).symm
    · obtain ⟨e⟩ := ih.2 q
      have h₁ : ((S.page r).sc (p, q)).f = 0 := by
        by_cases hp : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel
            ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (p, q)) (p, q)
        · refine (ih.1 ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (p, q)).1 ?_ _).eq_of_src _ _
          have := congrArg Prod.fst hp
          dsimp at this
          lia
        · exact (S.page r).shape _ _ hp
      have h₂ : ((S.page r).sc (p, q)).g = 0 := by
        by_cases hp : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel (p, q)
            ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).next (p, q))
        · refine (ih.1 ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).next (p, q)).1 ?_ _).eq_of_tgt _ _
          have := congrArg Prod.fst hp
          dsimp at this
          lia
        · exact (S.page r).shape _ _ hp
      exact ⟨(S.iso r (r + 1) (p, q)).symm ≪≫
        (ShortComplex.HomologyData.ofZeros _ h₁ h₂).left.homologyIso ≪≫ e⟩

section Injective

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B] (T : A ⥤ B) [T.Additive]

/-- An additive functor keeps a short exact sequence of complexes exact if the first complex
consists of injective objects. -/
theorem shortExact_map {K L : CochainComplex A ℤ} (f : K ⟶ L) [Mono f] [∀ n, Injective (K.X n)] :
    ((ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).map
      (T.mapHomologicalComplex (.up ℤ))).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have h₀ : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
    ⟨ShortComplex.exact_cokernel f⟩
  have h : ((ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).map
      (HomologicalComplex.eval A (.up ℤ) n)).ShortExact := h₀.map_of_exact _
  have : Injective ((ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).map
      (HomologicalComplex.eval A (.up ℤ) n)).X₁ := inferInstanceAs (Injective (K.X n))
  exact (h.splittingOfInjective.map T).shortExact

/-- The cohomology of a complex is that of its shifts in degree zero. -/
theorem nonempty_homology_iso (L : CochainComplex A ℤ) (n : ℤ) :
    Nonempty ((T.mapHomotopyCategory _ ⋙ homologyFunctor B _ 0).obj
      (((quotient A (.up ℤ)).obj L)⟦n⟧) ≅ ((T.mapHomologicalComplex _).obj L).homology n) :=
  ⟨(homologyFunctor B _ 0).mapIso (((T.mapHomotopyCategory _).commShiftIso n).app _) ≪≫
    ((homologyFunctor B (.up ℤ) 0).isoShift n).app _ ≪≫
      (homologyFunctor B (.up ℤ) n).mapIso ((T.mapHomotopyCategoryFactors _).app L) ≪≫
        (homologyFunctorFactors B (.up ℤ) n).app _⟩

/-- For complexes of injective objects, the cone of an inclusion and the quotient give the same
cohomology after every additive functor. -/
theorem nonempty_mappingCone_iso {K L : CochainComplex A ℤ} (f : K ⟶ L) [Mono f]
    [∀ n, Injective (K.X n)] (n : ℤ) :
    Nonempty ((T.mapHomotopyCategory _ ⋙ homologyFunctor B _ 0).obj
      (((quotient A (.up ℤ)).obj (CochainComplex.mappingCone f))⟦n⟧) ≅
        ((T.mapHomologicalComplex _).obj (cokernel f)).homology n) := by
  have := CochainComplex.mappingCone.quasiIso_descShortComplex (shortExact_map T f)
  obtain ⟨e⟩ := nonempty_homology_iso T (CochainComplex.mappingCone f) n
  exact ⟨e ≪≫ (HomologicalComplex.homologyFunctor B _ n).mapIso
    (CochainComplex.mappingCone.mapHomologicalComplexIso f T) ≪≫
      isoOfQuasiIsoAt (CochainComplex.mappingCone.descShortComplex
        ((ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).map
          (T.mapHomologicalComplex (.up ℤ)))) n⟩

/-- The graded pieces of a filtered complex are cones. -/
theorem nonempty_graded_precomp_iso (K : EInt ⥤ CochainComplex A ℤ) (i : ℤ) :
    Nonempty (((spectralObjectMappingCone A).precomp K).graded i ≅ (quotient A (.up ℤ)).obj
      (CochainComplex.mappingCone (K.map (homOfLE (WithBotTop.coe_le_coe.2 (sub_one_lt i).le))))) :=
  ⟨(spectralObjectMappingCone A).ω₁.mapIso (K.mapComposableArrowsObjMk₁Iso _)⟩

end Injective

section Precomp

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {ι ι' : Type*} [Category* ι]
  [Category* ι'] (W : SpectralObject C ι) (F : ι' ⥤ ι)

/-- The boundary maps of a filtration with a new numbering of the steps. -/
theorem precomp_δ {i j k : ι'} (f : i ⟶ j) (g : j ⟶ k) :
    (W.precomp F).δ f g ≫ (W.ω₁.map (F.mapComposableArrowsObjMk₁Iso f).hom)⟦(1 : ℤ)⟧' =
      W.ω₁.map (F.mapComposableArrowsObjMk₁Iso g).hom ≫ W.δ (F.map f) (F.map g) := by
  let φ := (F.mapComposableArrowsObjMk₂Iso f g).hom
  have e₁ : W.ω₁.map ((functorArrows ι 1 2 2).map φ) = 𝟙 _ :=
    (congrArg W.ω₁.map (show (functorArrows ι 1 2 2).map φ = 𝟙 _ by cat_disch)).trans
      (W.ω₁.map_id _)
  have e₂ : (W.ω₁.map ((functorArrows ι 0 1 2).map φ))⟦(1 : ℤ)⟧' = 𝟙 _ :=
    (congrArg (W.ω₁ ⋙ shiftFunctor C (1 : ℤ)).map
      (show (functorArrows ι 0 1 2).map φ = 𝟙 _ by cat_disch)).trans
        ((W.ω₁ ⋙ shiftFunctor C (1 : ℤ)).map_id _)
  have h : W.δ'.app ((F.mapComposableArrows 2).obj (mk₂ f g)) = W.δ (F.map f) (F.map g) :=
    ((congrArg (_ ≫ ·) e₂).trans (Category.comp_id _)).symm.trans
      ((W.δ'.naturality φ).symm.trans ((congrArg (· ≫ _) e₁).trans (Category.id_comp _)))
  have h₀ : (W.precomp F).δ f g = W.ω₁.map (F.mapComposableArrowsObjMk₁Iso g).hom ≫
      W.δ (F.map f) (F.map g) ≫ (W.ω₁.map (F.mapComposableArrowsObjMk₁Iso f).inv)⟦(1 : ℤ)⟧' :=
    congrArg (W.ω₁.map (F.mapComposableArrowsObjMk₁Iso g).hom ≫ · ≫
      (W.ω₁ ⋙ shiftFunctor C (1 : ℤ)).map (F.mapComposableArrowsObjMk₁Iso f).inv) h
  have key {X Y Z Z' : C} (a : X ⟶ Y) (d : Y ⟶ Z) (b : Z' ≅ Z) :
      (a ≫ d ≫ b.inv) ≫ b.hom = a ≫ d := by simp
  exact (congrArg (· ≫ _) h₀).trans (key _ _
    ((W.ω₁ ⋙ shiftFunctor C (1 : ℤ)).mapIso (F.mapComposableArrowsObjMk₁Iso f)))

/-- The objects from which the pages are built, for a filtration with a new numbering of the
steps. -/
theorem nonempty_E_precomp_iso {A : Type*} [Category* A] [Abelian A] (H : C ⥤ A) [H.IsHomological]
    [H.ShiftSequence ℤ] {i j k l : ι'} (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ l) (n₀ n₁ n₂ : ℤ)
    (h₁ : n₀ + 1 = n₁) (h₂ : n₁ + 1 = n₂) :
    Nonempty (((W.precomp F).mapHomologicalFunctor H).E f g h n₀ n₁ n₂ ≅
      (W.mapHomologicalFunctor H).E (F.map f) (F.map g) (F.map h) n₀ n₁ n₂) := by
  let e {i j : ι'} (f : i ⟶ j) (n : ℤ) : (((W.precomp F).mapHomologicalFunctor H).H n).obj (mk₁ f) ≅
      ((W.mapHomologicalFunctor H).H n).obj (mk₁ (F.map f)) :=
    (H.shift n).mapIso (W.ω₁.mapIso (F.mapComposableArrowsObjMk₁Iso f))
  have he {i j k : ι'} (f : i ⟶ j) (g : j ⟶ k) (n n' : ℤ) (hn : n + 1 = n') :
      ((W.precomp F).mapHomologicalFunctor H).δ f g n n' hn ≫ (e f n').hom =
        (e g n).hom ≫ (W.mapHomologicalFunctor H).δ (F.map f) (F.map g) n n' hn :=
    (H.shiftMap_comp ((W.precomp F).δ f g) (W.ω₁.map (F.mapComposableArrowsObjMk₁Iso f).hom) n n'
      (by lia)).symm.trans ((congrArg (H.shiftMap · n n' (by lia)) (precomp_δ W F f g)).trans
        (H.shiftMap_comp' _ _ n n' (by lia)))
  exact ⟨ShortComplex.homologyMapIso (ShortComplex.isoMk (e h n₀) (e g n₁) (e f n₂)
    (he g h n₀ n₁ h₁).symm (he f g n₁ n₂ h₂).symm)⟩

end Precomp

/-- A finite filtration with only one graded piece, in the position `v`. It has cohomology only in
degree zero. -/
theorem exists_homotopyCategory (v : ℤ) :
    ∃ W : SpectralObject (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)) EInt,
      (∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
        ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) ∧ (∀ i ≠ v, IsZero (W.graded i)) ∧
        ∀ n : ℤ, IsZero ((homologyFunctor (ModuleCat.{0} ℚ) (.up ℤ) 0).obj ((W.graded v)⟦n⟧)) ↔
          n ≠ 0 := by
  let L := (HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) 0).obj (ModuleCat.of ℚ ℚ)
  obtain ⟨W, -, hW, ⟨e⟩, h⟩ := exists_single ((quotient (ModuleCat.{0} ℚ) (.up ℤ)).obj L) v
  refine ⟨W, hW, h, fun n ↦ ?_⟩
  have e' : (homologyFunctor (ModuleCat.{0} ℚ) (.up ℤ) 0).obj ((W.graded v)⟦n⟧) ≅ L.homology n :=
    (homologyFunctor (ModuleCat.{0} ℚ) (.up ℤ) 0).mapIso ((shiftFunctor _ n).mapIso e) ≪≫
      ((homologyFunctor (ModuleCat.{0} ℚ) (.up ℤ) 0).isoShift n).app _ ≪≫
        (homologyFunctorFactors _ (.up ℤ) n).app L
  rw [e'.isZero_iff]
  refine ⟨?_, fun hn ↦ (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (HomologicalComplex.exactAt_single_obj _ _ _ _ hn)⟩
  rintro h₀ rfl
  have := ((HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0
    (ModuleCat.of ℚ ℚ)).isZero_iff).1 h₀
  exact one_ne_zero (congrArg (fun f ↦ f.hom (1 : ℚ)) (this.eq_of_src (𝟙 (ModuleCat.of ℚ ℚ)) 0))

end WebsterWilliamson.SpectralObject
