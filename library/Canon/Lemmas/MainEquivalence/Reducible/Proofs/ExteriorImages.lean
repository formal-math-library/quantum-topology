import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.UnitImages
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RegroupedProducts

/-!
# Direct images of integrals of exterior products

Let `Z` be a product `S × L` with a perfect stack `S`, and consider the integral over the tuples of
points of a proper curve of an exterior product of a sheaf on `L`, a sheaf on `S`, both with values
in the tuples, and a crystal.  Its direct image to `L` is the integral of the first sheaf, times a
crystal.  This is natural in all factors and for maps between the tuples.

## Main definitions

* `SatakeTheory.MainEquivalence.regroupPoints`: the two products of three prestacks.
* `SatakeTheory.MainEquivalence.exteriorIntegralArrow`: the universal arrow of the integral.

## Main results

* `SatakeTheory.MainEquivalence.exists_pushedIntegrals`: the direct images.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

section Points

variable {k : Type u} [Field k] {S L Z : Prestack k} (e : Z ≅ prod S L) {p : Z ⟶ L} {q : Z ⟶ S}
  (hp : e.hom ≫ prod.snd S L = p) (hq : e.hom ≫ prod.fst S L = q) (Y : Prestack k)

/-- The two products of three prestacks. -/
def regroupPoints : prod S (prod L Y) ⟶ prod Z Y :=
  prod.lift (prod.map (𝟙 S) (prod.fst L Y) ≫ e.inv) (prod.snd S (prod L Y) ≫ prod.snd L Y)

theorem regroupPoints_fst :
    regroupPoints e Y ≫ prod.fst Z Y = prod.map (𝟙 S) (prod.fst L Y) ≫ e.inv :=
  prod.lift_fst _ _

theorem regroupPoints_snd :
    regroupPoints e Y ≫ prod.snd Z Y = prod.snd S (prod L Y) ≫ prod.snd L Y :=
  prod.lift_snd _ _

include hp in
theorem regroupPoints_first : regroupPoints e Y ≫ prod.map p (𝟙 Y) = prod.snd S (prod L Y) := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, prod.map_fst, ← Category.assoc, regroupPoints_fst, Category.assoc, ← hp,
      Iso.inv_hom_id_assoc, prod.map_snd]
  · rw [Category.assoc, prod.map_snd, Category.comp_id, regroupPoints_snd]

include hq in
theorem regroupPoints_second :
    regroupPoints e Y ≫ prod.map q (𝟙 Y) = prod.map (𝟙 S) (prod.snd L Y) := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, prod.map_fst, ← Category.assoc, regroupPoints_fst, Category.assoc, ← hq,
      Iso.inv_hom_id_assoc, prod.map_fst, prod.map_fst]
  · rw [Category.assoc, prod.map_snd, Category.comp_id, regroupPoints_snd, prod.map_snd]

theorem regroupPoints_naturality {Y' : Prestack k} (f : Y' ⟶ Y) :
    prod.map (𝟙 S) (prod.map (𝟙 L) f) ≫ regroupPoints e Y =
      regroupPoints e Y' ≫ prod.map (𝟙 Z) f := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, regroupPoints_fst, Category.assoc, prod.map_fst, Category.comp_id,
      regroupPoints_fst, ← Category.assoc, prod.map_map, prod.map_fst, Category.comp_id,
      Category.comp_id]
  · rw [Category.assoc, regroupPoints_snd, Category.assoc, prod.map_snd, ← Category.assoc,
      prod.map_snd, ← Category.assoc, regroupPoints_snd, Category.assoc, Category.assoc,
      prod.map_snd]

instance isIso_regroupPoints : IsIso (regroupPoints e Y) := by
  let r := prod.lift (prod.fst Z Y ≫ e.hom ≫ prod.fst S L) (prod.map (e.hom ≫ prod.snd S L) (𝟙 Y))
  have h₁ : r ≫ prod.fst S (prod L Y) = prod.fst Z Y ≫ e.hom ≫ prod.fst S L := prod.lift_fst _ _
  have h₂ : r ≫ prod.snd S (prod L Y) = prod.map (e.hom ≫ prod.snd S L) (𝟙 Y) := prod.lift_snd _ _
  have h₃ : r ≫ prod.map (𝟙 S) (prod.fst L Y) = prod.fst Z Y ≫ e.hom := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.map_fst, Category.comp_id, h₁, Category.assoc]
    · rw [Category.assoc, prod.map_snd, ← Category.assoc, h₂, prod.map_fst, Category.assoc]
  refine ⟨r, prod.hom_ext ?_ ?_, prod.hom_ext ?_ ?_⟩
  · rw [Category.assoc, h₁, ← Category.assoc, regroupPoints_fst, Category.assoc,
      Iso.inv_hom_id_assoc, prod.map_fst, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, h₂, regroupPoints_first e rfl, Category.id_comp]
  · rw [Category.assoc, regroupPoints_fst, ← Category.assoc, h₃, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [Category.assoc, regroupPoints_snd, ← Category.assoc, h₂, prod.map_snd, Category.comp_id,
      Category.id_comp]

end Points

variable {k : Type u} [Field k] [CharZero k] {S L Z : Prestack k}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

section Arrows

variable (e : Z ≅ prod S L) {p : Z ⟶ L} {q : Z ⟶ S} (hp : e.hom ≫ prod.snd S L = p)
  (hq : e.hom ≫ prod.fst S L = q) {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- The universal arrow of the integral of an exterior product. -/
def exteriorIntegralArrow (A : sheafColours (prod L (tuplesDeRham X ι)))
    (C : sheafColours (prod S (tuplesDeRham X ι))) (P : sheafColours (tuplesDeRham X ι)) :
    (colourPullback (prod.snd S (prod L (tuplesDeRham X ι)))).obj A ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L (tuplesDeRham X ι)))).obj
        (C ⊗ (colourPullback (prod.snd _ _)).obj P) ⟶
      (colourPullback (prod.map (𝟙 S) (prod.fst L (tuplesDeRham X ι)))).obj
        ((colourPullback e.inv).obj (exteriorIntegral p q A C P)) :=
  moveArrow (regroupPoints_first e hp _) (regroupPoints_second e hq _) (regroupPoints_fst e _)
    ((regroupFactors (prod.map p (𝟙 _)) ((prod.map_snd q (𝟙 _)).trans (Category.comp_id _))
      A C P).inv ≫ (integrateAdjunction X Z ι).unit.app _)

theorem isUniversalArrowTo_exteriorIntegralArrow (A : sheafColours (prod L (tuplesDeRham X ι)))
    (C : sheafColours (prod S (tuplesDeRham X ι))) (P : sheafColours (tuplesDeRham X ι)) :
    (colourPullback (prod.map (𝟙 S) (prod.fst L (tuplesDeRham X ι)))).IsUniversalArrowTo
      (exteriorIntegralArrow e hp hq A C P) :=
  isUniversalArrowTo_moveArrow _ _ _ ((Functor.IsUniversalArrowTo.precomp_iff _ _).2
    fun N => ((integrateAdjunction X Z ι).homEquiv _ N).bijective)

theorem tensorHom_comp_exteriorIntegralArrow {A A' : sheafColours (prod L (tuplesDeRham X ι))}
    (φ : A ⟶ A') {C C' : sheafColours (prod S (tuplesDeRham X ι))} (ψ : C ⟶ C')
    {P P' : sheafColours (tuplesDeRham X ι)} (χ : P ⟶ P') :
    ((colourPullback (prod.snd S (prod L (tuplesDeRham X ι)))).map φ ⊗ₘ
      (colourPullback (prod.map (𝟙 S) (prod.snd L (tuplesDeRham X ι)))).map
        (ψ ⊗ₘ (colourPullback (prod.snd _ _)).map χ)) ≫ exteriorIntegralArrow e hp hq A' C' P' =
      exteriorIntegralArrow e hp hq A C P ≫ (colourPullback (prod.map (𝟙 S) (prod.fst L _))).map
        ((colourPullback e.inv).map ((integrate X Z ι).map
          (((colourPullback (prod.map p (𝟙 _))).map φ ⊗ₘ
            (colourPullback (prod.map q (𝟙 _))).map ψ) ⊗ₘ
              (colourPullback (prod.snd _ _)).map χ))) :=
  tensorHom_comp_moveArrow _ _ _ (comp_inv_comp_unit (integrateAdjunction X Z ι)
    (tensorHom_comp_regroupFactors (prod.map p (𝟙 _))
      ((prod.map_snd q (𝟙 _)).trans (Category.comp_id _)) φ ψ χ))

/-- Arrows of integrals restrict along maps of tuples. -/
theorem tensorHom_comp_restrict_exteriorIntegralArrow (f : tuplesDeRham X κ ⟶ tuplesDeRham X ι)
    {A' : sheafColours (prod L (tuplesDeRham X κ))} {A : sheafColours (prod L (tuplesDeRham X ι))}
    (φ : A' ⟶ (colourPullback (prod.map (𝟙 L) f)).obj A)
    {C' : sheafColours (prod S (tuplesDeRham X κ))} {C : sheafColours (prod S (tuplesDeRham X ι))}
    (ψ : C' ⟶ (colourPullback (prod.map (𝟙 S) f)).obj C) (P : sheafColours (tuplesDeRham X ι))
    {h₃ h₄ h₅} :
    ((colourPullback (prod.snd S (prod L (tuplesDeRham X κ)))).map φ ⊗ₘ
      (colourPullback (prod.map (𝟙 S) (prod.snd L (tuplesDeRham X κ)))).map
        ((ψ ⊗ₘ eqToHom (colourPullback_obj_comm (prod.map_snd _ _).symm P)) ≫
          μ (colourPullback (prod.map (𝟙 S) f)) _ _)) ≫
      restrictPairing (prod.map (𝟙 S) (prod.map (𝟙 L) f)) (exteriorIntegralArrow e hp hq A C P)
        h₃ h₄ h₅ =
    exteriorIntegralArrow e hp hq A' C' ((colourPullback f).obj P) ≫
      (colourPullback (prod.map (𝟙 S) (prod.fst L _))).map ((colourPullback e.inv).map
        (integralMap f ((pairValues p q f φ ψ ⊗ₘ
          eqToHom (colourPullback_obj_comm (prod.map_snd _ _).symm P)) ≫
            μ (colourPullback (prod.map (𝟙 Z) f)) _ _))) := by
  refine tensorHom_comp_restrict_moveArrow _ _ _ _ _ _ (regroupPoints_naturality e _ f)
    (prodMap_square p f).symm (prodMap_square q f).symm (prodMap_id_fst Z f) ?_
  exact (tensorHom_comp_restrict_regroupFactors (prod.map p (𝟙 _)) _ _ (prodMap_square p f).symm
    (prodMap_square q f).symm (prod.map_snd _ _).symm (prod.map_snd _ _).symm φ ψ P _ _).trans
      ((congrArg (_ ≫ ·) (unit_comp_integralMap _).symm).trans (Category.assoc _ _ _).symm)

end Arrows

/-- **Direct images of integrals of exterior products** are integrals. -/
theorem exists_pushedIntegrals (hS : IsPerfectArtinStack S) (e : Z ≅ prod S L) {p : Z ⟶ L}
    {q : Z ⟶ S} (hp : e.hom ≫ prod.snd S L = p) (hq : e.hom ≫ prod.fst S L = q)
    {R : sheafColours Z ⥤ sheafColours L} (adj : colourPullback p ⊣ R) :
    ∃ (D : ∀ {ι : Type u} [Fintype ι], sheafColours (prod S (tuplesDeRham X ι)) →
          sheafColours (tuplesDeRham X ι) → sheafColours (tuplesDeRham X ι))
      (ρ : ∀ {ι : Type u} [Fintype ι] (A : sheafColours (prod L (tuplesDeRham X ι)))
        (C : sheafColours (prod S (tuplesDeRham X ι))) (P : sheafColours (tuplesDeRham X ι)),
          (integrate X L ι).obj (A ⊗ (colourPullback (prod.snd _ _)).obj (D C P)) ≅
            R.obj (exteriorIntegral p q A C P)),
      (∀ {ι : Type u} [Fintype ι] {A A' : sheafColours (prod L (tuplesDeRham X ι))} (φ : A ⟶ A')
        {C C' : sheafColours (prod S (tuplesDeRham X ι))} (ψ : C ⟶ C')
        {P P' : sheafColours (tuplesDeRham X ι)} (χ : P ⟶ P'), ∃ δ : D C P ⟶ D C' P',
          (integrate X L ι).map (φ ⊗ₘ (colourPullback (prod.snd _ _)).map δ) ≫ (ρ A' C' P').hom =
            (ρ A C P).hom ≫ R.map ((integrate X Z ι).map
              (((colourPullback (prod.map p (𝟙 _))).map φ ⊗ₘ
                (colourPullback (prod.map q (𝟙 _))).map ψ) ⊗ₘ
                  (colourPullback (prod.snd _ _)).map χ))) ∧
      ∀ {ι κ : Type u} [Fintype ι] [Fintype κ] (f : tuplesDeRham X κ ⟶ tuplesDeRham X ι)
        {A' : sheafColours (prod L (tuplesDeRham X κ))}
        {A : sheafColours (prod L (tuplesDeRham X ι))}
        (φ : A' ⟶ (colourPullback (prod.map (𝟙 L) f)).obj A)
        {C' : sheafColours (prod S (tuplesDeRham X κ))}
        {C : sheafColours (prod S (tuplesDeRham X ι))}
        (ψ : C' ⟶ (colourPullback (prod.map (𝟙 S) f)).obj C) (P : sheafColours (tuplesDeRham X ι)),
        ∃ δ : D C' ((colourPullback f).obj P) ⟶ (colourPullback f).obj (D C P),
          (integrate X L κ).map (𝟙 A' ⊗ₘ (colourPullback (prod.snd _ _)).map δ) ≫
              integralMap f ((φ ⊗ₘ eqToHom (colourPullback_obj_eq (prod.map_snd _ _).symm
                (D C P))) ≫ μ (colourPullback _) _ _) ≫ (ρ A C P).hom =
            (ρ A' C' _).hom ≫ R.map (integralMap f ((pairValues p q f φ ψ ⊗ₘ
              eqToHom (colourPullback_obj_eq (prod.map_snd _ _).symm P)) ≫
                μ (colourPullback _) _ _)) := by
  have w : e.inv ≫ p = prod.snd S L := by rw [← hp, Iso.inv_hom_id_assoc]
  let c (M : sheafColours Z) : (colourPullback (prod.snd S L)).obj (R.obj M) ⟶
    (colourPullback e.inv).obj M := restrictImage w (adj.counit.app M)
  have hc (M) : IsDirectImage _ (c M) := (isDirectImage_counit adj M).restrictImage_of_isIso w
  have hc' {M M' : sheafColours Z} (θ : M ⟶ M') :
      (colourPullback (prod.snd S L)).map (R.map θ) ≫ c M' = c M ≫ (colourPullback e.inv).map θ :=
    map_comp_restrictImage w (adj.counit.naturality θ)
  have hD (ι : Type u) [Fintype ι] (b : sheafColours (prod S (tuplesDeRham X ι))) :=
    exists_isDirectImage hS (tuplesDeRham X ι) b
  choose D ε hε using hD
  have hα (ι : Type u) [Fintype ι] (A : sheafColours (prod L (tuplesDeRham X ι)))
      (C : sheafColours (prod S (tuplesDeRham X ι))) (P : sheafColours (tuplesDeRham X ι)) :=
    exists_pushedArrow hS (Tori.isUniversallyLeftAdjointable_prodFst_tuplesDeRham X ι) (hε ι _)
      (hc _) (isUniversalArrowTo_exteriorIntegralArrow e hp hq A C P)
  choose α hα hu using hα
  have hρ (ι : Type u) [Fintype ι] (A : sheafColours (prod L (tuplesDeRham X ι)))
      (C : sheafColours (prod S (tuplesDeRham X ι))) (P : sheafColours (tuplesDeRham X ι)) :
      IsIso (((integrateAdjunction X L ι).homEquiv _ _).symm (α ι A C P)) := by
    exact isIso_homEquiv_symm _ (hu ι A C P)
  refine ⟨fun {ι} _ C P => D ι (C ⊗ (colourPullback (prod.snd _ _)).obj P),
    fun {ι} _ A C P => @asIso _ _ _ _ _ (hρ ι A C P), fun {ι} _ {A A'} φ {C C'} ψ {P P'} χ => ?_,
    fun {ι κ} _ _ f {A' A} φ {C' C} ψ P => ?_⟩
  · exact exists_integrate_map_comp hS (hε ι _) (hc _) (hα ι A' C' P') (hα ι A C P) (hc' _)
      (tensorHom_comp_exteriorIntegralArrow e hp hq φ ψ χ)
  · have h₁ : prod.map (𝟙 S) (prod.snd L _) ≫ prod.map (𝟙 S) f =
        prod.map (𝟙 S) (prod.map (𝟙 L) f) ≫ prod.map (𝟙 S) (prod.snd L _) := by
      rw [prod.map_map, prod.map_map, prod.map_snd]
    have h₂ : prod.map (𝟙 S) (prod.map (𝟙 L) f) ≫ prod.map (𝟙 S) (prod.fst L _) =
        prod.map (𝟙 S) (prod.fst L _) := by
      rw [prod.map_map, prodMap_id_fst, Category.id_comp]
    exact exists_integralMap_comp hS f (hε ι _) (hc _) (hα ι A C P) (hα κ A' C' _) (hc' _)
      (tensorHom_comp_restrict_exteriorIntegralArrow e hp hq f φ ψ P
        (h₃ := colourPullback_obj_comm (prod.map_snd _ _).symm A)
        (h₄ := colourPullback_obj_comm h₁ _) (h₅ := (colourPullback_obj_of_comp h₂ _).symm))

end SatakeTheory.MainEquivalence

end
