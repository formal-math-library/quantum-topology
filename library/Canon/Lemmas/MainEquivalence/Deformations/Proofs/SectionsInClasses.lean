import Canon.Lemmas.MainEquivalence.Deformations.CoadjointTraces
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.AffineCoefficients
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.IdentifiedPullbacks
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SystemVectors
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ThickenedOperators
import Canon.Lemmas.MainEquivalence.Deformations.PulledCoefficients
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.VanishingTraces
import Canon.Lemmas.SatakeTheory.Existence.Duals.ChevalleyDual

/-!
# Sections that die in the classes of deformations

The classes of the sheaves on a product along a first-order thickening are a natural map with
coefficients.  On the sheaves of representations it comes from the universal derivation and one map
`κ` of its coefficients.  So a section of the coadjoint representation whose traces vanish along the
thickening is killed by `κ`.

## Main results

* `SatakeTheory.MainEquivalence.SplitThickening.exists_naturalClasses`: the classes of all sheaves.
* `SatakeTheory.MainEquivalence.comp_mapOnFamily_eq_zero`: sections whose traces vanish.
-/

universe u

open CategoryTheory MonoidalCategory SSet AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori
  SatakeTheory.CoarseFunctor HopfAlgebra

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

namespace SplitThickening

variable {A : Type*} [Category* A] [MonoidalCategory A] {O Z Y Y' : Prestack k}
  {D : SplitThickening hm O} {f : O ⟶ Z} {T : ColoursQCoh hm Z} {Q : A} {w : ∀ M, M ⟶ M ⊗ Q}

/-- The classes that the operators of a functor give, along a map of the second factor. -/
theorem GivesClassOver.exists_isDeformationClass
    {κ : (pullbackColourMap hm f ⋙ pullbackColourMap hm D.incl).obj T ⟶ D.triangle.degree}
    {V : A ⥤ ColoursQCoh hm (prod Z Y)} [V.Monoidal]
    {γ : V.obj Q ⟶ (pullbackColourMap hm (prod.fst Z Y)).obj T}
    (h : ∀ M, D.GivesClassOver f κ Y (withCoefficients V (w M) γ)) (g : Y' ⟶ Y) :
    ∃ i : (pullbackColourMap hm (prod.map (𝟙 Z) g)).obj
        ((pullbackColourMap hm (prod.fst Z Y)).obj T) ⟶
          (pullbackColourMap hm (prod.fst Z Y')).obj T,
      (∃ e, i = eqToHom e) ∧ ∀ M, IsDeformationClass (D.triangleProd Y') (D.constants Y')
        (M := (pullbackColourMap hm (prod.map f (𝟙 Y'))).obj
          ((pullbackColourMap hm (prod.map (𝟙 Z) g)).obj (V.obj M)))
        (withCoefficients (V ⋙ pullbackColourMap hm (prod.map (𝟙 Z) g) ⋙
          pullbackColourMap hm (prod.map f (𝟙 Y')) ⋙ pullbackColourMap hm (D.inclProd Y')) (w M)
            ((pullbackColourMap hm (prod.map (𝟙 Z) g) ⋙ pullbackColourMap hm (prod.map f (𝟙 Y')) ⋙
              pullbackColourMap hm (D.inclProd Y')).map γ ≫ (pullbackColourMap hm
                (prod.map f (𝟙 Y')) ⋙ pullbackColourMap hm (D.inclProd Y')).map i ≫
                  D.coefficients f κ Y')) := by
  have e := (exists_pullbackColourMapOfEq_app hm (prodMap_id_fst Z g) T).choose.symm
  obtain ⟨i, hi⟩ := exists_eq (a' := eqToHom e)
  refine ⟨i, ⟨e, hi⟩, fun M => GivesClass.isDeformationClass_comp ?_⟩
  rw [hi]
  exact (h M).map (g := g) rfl e

/-- **The classes of all sheaves** on a product along a thickening are a natural map with
coefficients.  On the images of a functor it is given by the operators of the functor, and sections
that are killed there are killed by the coefficients. -/
theorem exists_naturalClasses {S B : Prestack k} {ρ : S ⟶ Z} {u : D.closed ⟶ S}
    (hu : u ≫ ρ = D.incl ≫ f) (hu' : InfinityCat.IsEquivalence (Hom.points u))
    {L : ColoursQCoh hm S} (l : (pullbackColourMap hm u).obj L ≅ D.triangle.degree)
    {κ : (pullbackColourMap hm ρ).obj T ⟶ L} {W : A ⥤ ColoursQCoh hm B} [W.Monoidal]
    {r : prod Z Y ⟶ B}
    {γ : (W ⋙ pullbackColourMap hm r).obj Q ⟶ (pullbackColourMap hm (prod.fst Z Y)).obj T}
    (hκ : ∀ M, D.GivesClassOver f (restrictedCoefficients hu l.hom κ) Y
      (withCoefficients (W ⋙ pullbackColourMap hm r) (w M) γ)) {g : Y' ⟶ Y} [IsIso g]
    {m : prod S Y' ⟶ B} (hm' : prod.map (𝟙 S) g ≫ prod.map ρ (𝟙 Y) ≫ r = m) {d : prod O Y' ⟶ B}
    (hd : prod.map f (𝟙 Y') ≫ prod.map (𝟙 Z) g ≫ r = d)
    (hmd : prod.map u (𝟙 Y') ≫ m = D.inclProd Y' ≫ d) :
    ∃ (x : pullbackColourMap hm (D.inclProd Y') ⟶
        pullbackColourMap hm (D.inclProd Y') ⋙ tensorRight (D.triangleProd Y').degree)
      (a : (W ⋙ pullbackColourMap hm d ⋙ pullbackColourMap hm (D.inclProd Y')).obj Q ⟶
        (D.triangleProd Y').degree), (∀ M, x.app ((pullbackColourMap hm d).obj (W.obj M)) =
          withCoefficients (W ⋙ pullbackColourMap hm d ⋙ pullbackColourMap hm (D.inclProd Y'))
            (w M) a) ∧
      ∀ s : 𝟙_ _ ⟶ (pullbackColourMap hm (prod.map ρ (𝟙 Y))).obj
          ((pullbackColourMap hm r).obj (W.obj Q)),
        (restrictVector (colourPullbacks hm) hmd (restrictVector (colourPullbacks hm) hm'
          (s ≫ ((colourPullbacks hm).comp rfl).hom.app (W.obj Q))) ≫
            ((colourPullbacks hm).comp rfl).inv.app (W.obj Q)) ≫ a = 0 →
          s ≫ mapOnFamily ρ γ ≫ (pullbackColourMap hm (prod.fst _ _)).map κ = 0 := by
  have := fun B A => D.isIso_projectionMap_prod Y' B A
  choose x hx using fun N => exists_isDeformationClass (T := D.triangleProd Y')
    (R := D.constants Y') N
  obtain ⟨i, hi, h⟩ := GivesClassOver.exists_isDeformationClass hκ g
  have h₀ (M : A) := (hx _).unique (h M)
  obtain ⟨v, _, hv⟩ : AreIdentified (pullbackColourMap hm r ⋙
      pullbackColourMap hm (prod.map (𝟙 Z) g) ⋙ pullbackColourMap hm (prod.map f (𝟙 Y')))
        (pullbackColourMap hm d) := areIdentified_colourPullback₃ hd
  refine ⟨{ app := x, naturality M N f := ((hx M).naturality (hx N) f).symm }, _, fun M =>
    app_eq_withCoefficients_of_iso (W := W) (V := pullbackColourMap hm r) v _ (h₀ M),
    fun s hs => ?_⟩
  have h₂ : (pullbackColourMap hm (prod.map f (𝟙 Y')) ⋙ pullbackColourMap hm (D.inclProd Y')).map
      i ≫ D.coefficients f (restrictedCoefficients hu l.hom κ) Y' =
      ((pullbackColourMap hm (prod.map f (𝟙 Y')) ⋙ pullbackColourMap hm (D.inclProd Y')).map i ≫
        (pullbackColourMap hm (D.inclProd Y')).map
          ((pullbackSquare hm (prod.map_fst f (𝟙 Y')).symm).hom.app T) ≫ (D.square Y').hom.app _ ≫
            (pullbackColourMap hm (prod.fst D.closed Y')).map ((pullbackSquare hm hu).hom.app T)) ≫
        (pullbackColourMap hm u ⋙ pullbackColourMap hm (prod.fst D.closed Y')).map κ ≫
          ((pullbackColourMap hm (prod.fst D.closed Y')).mapIso l ≪≫ D.degreeIso Y').hom := by
    simp only [coefficients, restrictedCoefficients, Functor.map_comp, Category.assoc,
      Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom]
  rw [h₂] at hs
  let b : prod D.closed Y' ⟶ prod S Y := prod.map u (𝟙 Y') ≫ prod.map (𝟙 S) g
  have hb : ((colourPullbacks hm).map b).IsEquivalence := by
    have h₁ := isEquivalence_pullbackColourMap hm _ (isEquivalence_prodMap hu' Y')
    have : IsIso (prod.map (𝟙 S) g) := ⟨prod.map (𝟙 S) (inv g),
      by rw [prod.map_id_comp, IsIso.hom_inv_id, prod.map_id_id],
      by rw [prod.map_id_comp, IsIso.inv_hom_id, prod.map_id_id]⟩
    have h₂ := isEquivalence_pullbackColourMap_of_isIso hm (prod.map (𝟙 S) g)
    exact Functor.isEquivalence_of_iso (F := pullbackColourMap hm (prod.map (𝟙 S) g) ⋙
      pullbackColourMap hm (prod.map u (𝟙 Y'))) ((colourPullbacks hm).comp rfl)
  have : ((colourPullbacks hm).map b).PreservesZeroMorphisms :=
    preservesZeroMorphisms_pullbackColourMap hm _
  have w₃ : b ≫ prod.map ρ (𝟙 Y) = D.inclProd Y' ≫ prod.map f (𝟙 Y') ≫ prod.map (𝟙 Z) g := by
    simp only [b, prodMap_comp_prodMap, Category.comp_id, Category.id_comp, hu]
  have w₄ : b ≫ prod.fst S Y = prod.fst D.closed Y' ≫ u := by
    rw [Category.assoc, prodMap_id_fst, prod.map_fst]
  have hy := exists_eqToHom_map (pullbackColourMap hm (D.inclProd Y'))
    (exists_eqToHom_inv (i := v.app (W.obj Q)) (hv _))
  have hz := exists_eqToHom_comp (exists_eqToHom_map (pullbackColourMap hm
    (prod.map f (𝟙 Y')) ⋙ pullbackColourMap hm (D.inclProd Y')) hi) (exists_eqToHom_comp
      (exists_eqToHom_map (pullbackColourMap hm (D.inclProd Y'))
        (pullbackSquare_hom_app hm (prod.map_fst f (𝟙 Y')).symm T)) (exists_eqToHom_comp
          (pullbackSquare_hom_app hm (prod.map_fst D.incl (𝟙 Y')).symm
            ((pullbackColourMap hm f).obj T))
          (exists_eqToHom_map (pullbackColourMap hm (prod.fst D.closed Y'))
            (pullbackSquare_hom_app hm hu T))))
  rw [mapOnFamily, Category.assoc]
  have hx := pullbackSquare_hom_app hm (prod.map_fst ρ (𝟙 Y)).symm T
  exact comp_eq_zero_of_restrict (isStrict_colourPullbacks hm) (r := r) (p := prod.map ρ (𝟙 Y))
    (g := prod.map (𝟙 S) g) (u' := prod.map u (𝟙 Y')) (i := D.inclProd Y')
    (j := prod.map f (𝟙 Y')) (g' := prod.map (𝟙 Z) g) (m := m) (d := d) (q₁ := prod.fst Z Y)
    (q := prod.fst S Y) (q₀ := prod.fst D.closed Y') (ρ := ρ) (u := u) (b := b) rfl hmd hm' w₃ w₄ s
    (N := W.obj Q) (T := T) (L := L) (γ := γ) (κ := κ) hx (y := _) hy (z := _) hz
    ((pullbackColourMap hm (prod.fst D.closed Y')).mapIso l ≪≫ D.degreeIso Y') hs

end SplitThickening

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}
  {G : (TrivialTorsors.sections k H : SSet.{u + 1}) ⟶ (QCohTensor BG : SSet.{u + 1})}

/-- **Sections whose traces vanish along a thickening** die in its classes. -/
theorem comp_mapOnFamily_eq_zero (hH : IsReductive k H) (hG : IsRealisation η G)
    {w : NaturalDerivation (𝟭 (FDComod.{u, u} k H)) (coadjointComodule k H)} (hw : w.IsUniversal)
    {S : Prestack k} {ρ : S ⟶ localSystems X BG} {T : ColoursQCoh hm (localSystems X BG)}
    {γ : (ColourProduct.pointValues X hG.sheaves).obj (coadjointComodule k H) ⟶
      (LanglandsSpectral.colourPullback (forgetTuple X BG PUnit)).obj T} {O : Prestack k}
    (D : SplitThickening hm O) {f : O ⟶ localSystems X BG} {u : D.closed ⟶ S}
    (hu : u ≫ ρ = D.incl ≫ f) (hu' : InfinityCat.IsEquivalence (Hom.points u))
    {L : ColoursQCoh hm S} (l : (pullbackColourMap hm u).obj L ≅ D.triangle.degree)
    {κ : (pullbackColourMap hm ρ).obj T ⟶ L}
    (hκ : ∀ U, D.GivesClassOver f (restrictedCoefficients hu l.hom κ) (tuplesDeRham X PUnit)
      (withCoefficients (ColourProduct.pointValues X hG.sheaves) (w.app U) γ))
    {g : schemeDeRham X ⟶ tuplesDeRham X PUnit.{u + 1}} (hg : g ≫ entryPoint X PUnit.unit = 𝟙 _)
    (s : 𝟙_ _ ⟶ (pullbackColourMap hm (prod.map ρ (𝟙 _))).obj
      ((pullbackColourMap hm (restrictToTuple X BG PUnit.{u + 1} ≫
        entryValue X BG PUnit.unit)).obj (hG.sheaves.obj (coadjointComodule k H))))
    (hs : ∀ {L' : ColoursQCoh hm (prod D.closed (schemeDeRham X))}
      (κ' : pullbackColourMap hm (prod.map D.incl (𝟙 (schemeDeRham X))) ⟶
        pullbackColourMap hm (prod.map D.incl (𝟙 _)) ⋙ tensorRight L'),
        TracesVanish hm hG (systemVector ρ hg s) hu κ') :
    s ≫ mapOnFamily ρ γ ≫ (pullbackColourMap hm (prod.fst _ _)).map κ = 0 := by
  obtain ⟨V, t, hV⟩ := hw.exists_coefficientTrace_eq.{u + 1, u + 1} hH
  have : IsIso (entryPoint X (PUnit.unit : PUnit.{u + 1})) := isIso_entryPoint_default X
  have : IsIso g := by
    have : IsIso (g ≫ entryPoint X PUnit.unit.{u + 1}) := hg ▸ inferInstance
    exact IsIso.of_isIso_comp_right g (entryPoint X PUnit.unit.{u + 1})
  have hd : prod.map f (𝟙 (schemeDeRham X)) ≫ prod.map (𝟙 (localSystems X BG)) g ≫
      restrictToTuple X BG PUnit.{u + 1} ≫ entryValue X BG PUnit.unit =
        prod.map f (𝟙 _) ≫ universalMap X BG := by
    rw [← prodMap_restrictToTuple f hg, ← Category.assoc, ← prodMap_square, Category.assoc]
  obtain ⟨x, a, h₁, h₂⟩ := SplitThickening.exists_naturalClasses hu hu' l (W := hG.sheaves)
    hκ (prodMap_restrictToTuple ρ hg) hd (prodMap_universalMap_eq hu)
  obtain ⟨V', _, -⟩ := exists_exactPairing_dual V
  let W := hG.sheaves ⋙ pullbackColourMap hm (prod.map f (𝟙 _) ≫ universalMap X BG) ⋙
    pullbackColourMap hm (prod.map D.incl (𝟙 (schemeDeRham X)))
  let := Functor.Monoidal.mapExactPairing W V V'
  have h₃ := hs x t (W.obj V')
  rw [h₁] at h₃
  exact h₂ s ((hV W a _ _).symm.trans h₃)

end SatakeTheory.MainEquivalence

end
