import Canon.Lemmas.Algebra.SimplicialModules.Grothendieck
import Canon.Lemmas.Algebra.SimplicialModules.HomotopyConstantCone
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Stable
import Canon.Lemmas.FurtherTheory.InfinityCat.StableReflection
import Canon.Lemmas.InfinityCat.ColimitsOfReplacement
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Models.FurtherTheory.DerivedInfinityCategory.ChainLocalization

/-!
# Complexes of simplicial modules form a stable infinity-category

The replacement by the total complex of the cotensors makes every localisation of the complexes of
modules over a simplicial ring at the total quasi-isomorphisms a reflective subcategory of the
derived infinity-category of simplicial modules: that of the objects whose homology presheaves have
bijective operators.  These are closed under cofibres and fibres, so such a localisation is stable
and has small colimits.

## Main definitions and results

* `FurtherTheory.SimplicialModules.homotopyConstant`: the objects of the subcategory.
* `FurtherTheory.SimplicialModules.exists_reflection_totalQuasiIsos_localisation`.
* `FurtherTheory.SimplicialModules.isStableCategory_totalQuasiIsos_localisation`.
* `FurtherTheory.SimplicialModules.isCocomplete_totalQuasiIsos_localisation`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  CobordismGeneral.Localisation EnrichedDGCategory SimplicialDifferential
  FurtherTheory.DerivedInfinityCategory
open InfinityCat.DerivedHo

namespace FurtherTheory.SimplicialModules

variable (A : SimplicialObject CommRingCat.{u})

/-- The objects of the derived infinity-category with homotopy-constant homology. -/
def homotopyConstant :
    Set ((derivedInfinityCategory (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))) _⦋0⦌) :=
  {x | ∀ n, HasBijectiveOperators ((derivedUnderlying _ x).homology n)}

variable {A}

/-- The condition on the homology in terms of the cochain complex. -/
theorem mem_homotopyConstant_iff_complexOf
    (x : (derivedInfinityCategory (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))) _⦋0⦌) :
    x ∈ homotopyConstant A ↔ ∀ i, HasBijectiveOperators ((complexOf x).homology i) :=
  ⟨fun h i => HasBijectiveOperators.of_iso (homologyReindexIso _ i (-i) rfl).symm (h (-i)),
    fun h n => HasBijectiveOperators.of_iso (homologyReindexIso _ (-n) n (neg_neg n)) (h (-n))⟩

/-- Homotopy-constant homology is invariant under isomorphisms. -/
theorem homotopyConstant_of_iso
    {x y : (derivedInfinityCategory (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))) _⦋0⦌}
    (e : hoObj x ≅ hoObj y) (hx : x ∈ homotopyConstant A) : y ∈ homotopyConstant A :=
  fun n => HasBijectiveOperators.of_iso (nonempty_homology_iso ⟨e⟩ n).some (hx n)

/-- Zero objects have homotopy-constant homology. -/
theorem homotopyConstant_of_isZeroVertex
    {x : (derivedInfinityCategory (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))) _⦋0⦌}
    (hx : IsZeroVertex (derivedInfinityCategory
      (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))) x) :
    x ∈ homotopyConstant A := by
  refine (mem_homotopyConstant_iff_complexOf x).2 fun i p p' θ => ?_
  have hz := (exactAt_of_isZeroVertex hx i).isZero_homology
  have : ∀ q, Subsingleton (((complexOf x).homology i).obj q) := fun q =>
    ModuleCat.subsingleton_of_isZero ((PresheafOfModules.evaluation.{u}
      (A ⋙ forget₂ CommRingCat RingCat) q).map_isZero hz)
  exact ⟨fun a b _ => Subsingleton.elim (h := this p) a b,
    fun b => ⟨0, Subsingleton.elim (h := this p') _ b⟩⟩

/-- The cofibre of a map in the derived infinity-category has the homology of the mapping cone. -/
theorem exists_homology_iso_mappingCone {P : Type*} [Category* P] [Abelian P]
    {z : (Δ[1] : SSet) ⊗ Δ[1] ⟶ derivedInfinityCategory P}
    (hz : IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)))
    (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    ∃ φ : complexOf (z.app _ (unitSquareVertex 0 0)) ⟶ complexOf (z.app _ (unitSquareVertex 1 0)),
      ∀ i, Nonempty ((complexOf (z.app _ (unitSquareVertex 1 1))).homology i ≅
        (CochainComplex.mappingCone φ).homology i) := by
  have := quasicategory_derivedInfinityCategory P
  obtain ⟨φ, hφ⟩ := exists_eq_chainEdge ((unitSquareEdge 0 0 1 0).map z)
  obtain ⟨z', htop, hz', hpo', hiso⟩ := hasConeCofibres_derived _
    ((unitSquareEdge 0 0 1 0).map z) φ hφ
  obtain ⟨e⟩ := nonempty_iso_corner_of_isPushoutSquare hz hz' htop hpo hpo'
  exact ⟨φ, fun i => ⟨homologyReindexIso _ i (-i) rfl ≪≫
    (nonempty_homology_iso ⟨e⟩ (-i)).some ≪≫ (homologyReindexIso _ i (-i) rfl).symm ≪≫
      (hiso i).some⟩⟩

/-- **A localisation of complexes of simplicial modules at total quasi-isomorphisms is the
reflective subcategory of the objects with homotopy-constant homology**: the right adjoint is
fully faithful with these objects as essential image, and the left adjoint sends a replacement of
a complex to the image of the complex. -/
theorem exists_reflection_totalQuasiIsos_localisation {D : SSet.QCat.{u + 1}}
    {j : nerve (ModuleComplex A) ⟶ D.obj}
    (hj : IsLocalizationAt (nerveEdges (totalQuasiIsos A)) j) :
    ∃ (hq : Quasicategory (derivedInfinityCategory
        (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))))
      (L : (⟨derivedInfinityCategory (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)),
          hq⟩ : SSet.QCat.{u + 1}) ⟶ D)
      (G : D ⟶ (⟨derivedInfinityCategory
        (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)), hq⟩ : SSet.QCat.{u + 1})),
      (∃ adj : InfinityCat.Adjunction L G, IsIso adj.homotopyCategoryAdjunction.counit) ∧
      (∀ x, x ∈ homotopyConstant A ↔ ∃ d, Nonempty (hoObj (G.hom.app _ d) ≅ hoObj x)) ∧
      ∀ M : ModuleComplex A, ∃ (x : (derivedInfinityCategory
          (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))) _⦋0⦌)
        (i : reindexUp _ M ⟶ complexOf x),
        QuasiIso i ∧ Nonempty (hoObj (L.hom.app _ x) ≅ hoObj (j.app _ (ComposableArrows.mk₀ M))) := by
  have : IsGrothendieckAbelian.{u}
      (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :=
    isGrothendieckAbelian _
  let P := PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{u} P
  let q : nerve (ModuleComplex A) ⟶ derivedInfinityCategory P := nerveMap R ≫ derivedOfFibrant P
  have hloc := isLocalizationAt_derivedOfFibrant P
  have hq : IsLocalizationAt
      (nerveEdges (HomologicalComplex.quasiIso P (ComplexShape.down ℤ))) q := by
    let β : 𝟭 (IsFibrantComplex P).FullSubcategory ⟶ (IsFibrantComplex P).ι ⋙ R :=
      { app := fun X ↦ ObjectProperty.homMk (η.app X.obj)
        naturality := fun X Y f ↦ by ext : 1; exact η.naturality f.hom }
    refine isLocalizationAt_nerveMap_comp_of_deformation hloc R (IsFibrantComplex P).ι
      (fun X Y f hf => ?_) (fun _ _ _ h ↦ h) η (fun M ↦ (hη M).2) β (fun X ↦ (hη X.obj).2)
    have := (hη X).2
    have := (hη Y).2
    have : QuasiIso f := hf
    have h : f ≫ η.app Y = η.app X ≫ (R.map f).hom := η.naturality f
    have : QuasiIso (η.app X ≫ (R.map f).hom) := h ▸ inferInstance
    exact (quasiIso_of_comp_left (η.app X) (R.map f).hom :)
  have := (isStableCategory_derivedInfinityCategory P).quasicategory
  let LA : SSet.QCat.{u + 1} := ⟨derivedInfinityCategory P, inferInstance⟩
  obtain ⟨L, G, hL, hG, ⟨adj⟩⟩ := exists_adjunction_of_replacements (R := 𝟭 (ModuleComplex A))
    (M := 𝟭 (ModuleComplex A)) (LA := LA) (LB := D) (i := ObjectProperty.homMk q)
    (j := ObjectProperty.homMk j) hq hj Adjunction.id (𝟙 _) (𝟙 _) (toCotensorTotal A)
    (fun a => MorphismProperty.id_mem _ a) (fun a => MorphismProperty.id_mem _ a)
    totalQuasiIsos_toCotensorTotal (fun x y f hf => quasiIso_le_totalQuasiIsos _ hf)
    (fun x y f hf => quasiIso_cotensorTotal_map hf)
    (fun a => quasiIso_le_totalQuasiIsos _ (MorphismProperty.id_mem _ a))
    (fun a => quasiIso_le_totalQuasiIsos _ (MorphismProperty.id_mem _ a))
    quasiIso_toCotensorTotal_cotensorTotal
  have : Quasicategory D.obj := D.property
  have hid : AreNaturallyEquivalent (G.hom ≫ L.hom) (𝟙 D.obj) := by
    refine areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hj D.property ?_)
    have e₁ := natEquiv_comp_right (areNaturallyEquivalent_iff_natEquiv.1 hG) L.hom
    have e₂ := natEquiv_comp_left (nerveMap (cotensorTotal A ⋙ 𝟭 (ModuleComplex A)))
      (areNaturallyEquivalent_iff_natEquiv.1 hL)
    have e₃ := natEquiv_nerveMap_comp_of_app (loc := j) hj.1 (toCotensorTotal A)
      totalQuasiIsos_toCotensorTotal
    exact natEquiv_trans e₁ (natEquiv_trans e₂ (natEquiv_symm e₃))
  obtain ⟨m⟩ := hid.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_id] at m
  have hc : IsIso adj.homotopyCategoryAdjunction.counit :=
    adj.homotopyCategoryAdjunction.isIso_counit_of_iso m
  -- the values of the right adjoint
  have hval : ∀ M : ModuleComplex A,
      Nonempty (hoObj (G.hom.app _ (j.app _ (ComposableArrows.mk₀ M))) ≅
        hoObj (q.app _ (ComposableArrows.mk₀ ((cotensorTotal A).obj M)))) := fun M => by
    obtain ⟨e⟩ := vertexIso_app_of_areNaturallyEquivalent (A := nerve (ModuleComplex A)) hG
      (ComposableArrows.mk₀ M)
    have h : (nerveMap (cotensorTotal A ⋙ 𝟭 (ModuleComplex A))).app (op ⦋0⦌) (ComposableArrows.mk₀ M) =
        ComposableArrows.mk₀ ((cotensorTotal A).obj M) := ComposableArrows.ext₀ rfl
    exact ⟨e ≪≫ eqToIso (congrArg (fun z => hoObj (q.app _ z)) h)⟩
  have hhom : ∀ (M : ModuleComplex A) (n : ℤ), Nonempty (M.homology n ≅
      (derivedUnderlying P (q.app _ (ComposableArrows.mk₀ M))).homology n) := fun M n =>
    have : QuasiIso (η.app M) := (hη M).2
    have := (quasiIsoAt_iff_isIso_homologyMap (η.app M) n).1 inferInstance
    ⟨@asIso _ _ _ _ (HomologicalComplex.homologyMap (η.app M) n) this⟩
  have hmem : ∀ d, G.hom.app _ d ∈ homotopyConstant A := by
    intro d
    obtain ⟨x, ⟨e⟩⟩ := exists_vertexIso_of_isLocalizationAt hj d
    obtain ⟨M, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨e'⟩ := hval M
    refine homotopyConstant_of_iso ((SSet.hoFunctor.map G.hom).toFunctor.mapIso e) (homotopyConstant_of_iso
      e'.symm fun n => HasBijectiveOperators.of_iso (hhom _ n).some ?_)
    exact hasBijectiveOperators_homology_iff.2
      (fun _ _ θ => isHomologyEquiv_cotensorTotal_map M θ) n
  refine ⟨_, L, G, ⟨adj, hc⟩, fun x => ⟨fun hx => ?_, fun ⟨d, ⟨e⟩⟩ => ?_⟩, fun M => ?_⟩
  · let M := derivedUnderlying P x
    let M' : (IsFibrantComplex P).FullSubcategory :=
      ⟨M, isFibrantComplex_derivedUnderlying x⟩
    have hM : (derivedOfFibrant P).app (op ⦋0⦌) (nerveEquiv.symm M') = x := vertex_ext rfl
    have : QuasiIso (η.app M) := (hη M).2
    let f : Edge (X := nerve (IsFibrantComplex P).FullSubcategory) (nerveEquiv.symm M')
        (nerveEquiv.symm (R.obj M)) := nerve.edgeMk (ObjectProperty.homMk (η.app M))
    obtain ⟨e₁⟩ := nonempty_hoIso_of_edge (f.map (derivedOfFibrant P))
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' (f.map (derivedOfFibrant P)).edge) rfl
        (isInvertibleEdge_mk' (hloc.1 f.edge (hη M).2)))
    have hu : QuasiIso ((toCotensorTotal A).app M) := quasiIso_toCotensorTotal hx
    let g := (nerve.edgeMk ((toCotensorTotal A).app M)).map q
    obtain ⟨e₂⟩ := nonempty_hoIso_of_edge g
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' g.edge) rfl
        (isInvertibleEdge_mk' (hq.1 _ hu)))
    obtain ⟨e₀⟩ := hval M
    have hR : q.app (op ⦋0⦌) (nerveEquiv.symm M) =
        (derivedOfFibrant P).app (op ⦋0⦌) (nerveEquiv.symm (R.obj M)) :=
      congrArg ((derivedOfFibrant P).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl : (nerveMap R).app (op ⦋0⦌) (nerveEquiv.symm M) =
          nerveEquiv.symm (R.obj M))
    have e : hoObj (G.hom.app _ (j.app _ (ComposableArrows.mk₀ M))) ≅ hoObj x :=
      e₀ ≪≫ e₂.symm ≪≫ eqToIso (congrArg hoObj hR) ≪≫ e₁.symm ≪≫ eqToIso (congrArg hoObj hM)
    exact ⟨_, ⟨e⟩⟩
  · exact homotopyConstant_of_iso e (hmem d)
  · exact ⟨q.app _ (ComposableArrows.mk₀ M),
      (ChainComplex.cochainComplexEquivalence P).functor.map (η.app M),
      (quasiIso_cochainComplexEquivalence_functor_map_iff _).2 (hη M).2,
      vertexIso_app_of_areNaturallyEquivalent (A := nerve (ModuleComplex A)) hL
        (ComposableArrows.mk₀ M)⟩

/-- **A localisation of complexes of simplicial modules at total quasi-isomorphisms is stable.** -/
theorem isStableCategory_totalQuasiIsos_localisation {D : SSet.QCat.{u + 1}}
    {j : nerve (ModuleComplex A) ⟶ D.obj}
    (hj : IsLocalizationAt (nerveEdges (totalQuasiIsos A)) j) : IsStableCategory D.obj := by
  obtain ⟨hq, L, G, ⟨adj, _⟩, hmem, -⟩ := exists_reflection_totalQuasiIsos_localisation hj
  have hS := isStableCategory_derivedInfinityCategory
    (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))
  obtain ⟨v, hv⟩ := hS.exists_zero
  refine isStableCategory_of_reflection adj hS (P := homotopyConstant A) hmem
    ⟨v, homotopyConstant_of_isZeroVertex hv, hv⟩ (fun z hz hpo h₀ h₁ => ?_) fun z hz hpb h₁ h₂ => ?_
  · obtain ⟨φ, hi⟩ := exists_homology_iso_mappingCone hz hpo
    exact (mem_homotopyConstant_iff_complexOf _).2 fun i =>
      HasBijectiveOperators.of_iso (hi i).some.symm
        (hasBijectiveOperators_homology_mappingCone φ
          ((mem_homotopyConstant_iff_complexOf _).1 h₀)
          ((mem_homotopyConstant_iff_complexOf _).1 h₁) i)
  · obtain ⟨φ, hi⟩ := exists_homology_iso_mappingCone hz
      ((isPullbackSquare_iff_isPushoutSquare hS z hz).1 hpb)
    exact (mem_homotopyConstant_iff_complexOf _).2 fun i =>
      hasBijectiveOperators_homology_of_mappingCone φ
        ((mem_homotopyConstant_iff_complexOf _).1 h₁)
        (fun i => HasBijectiveOperators.of_iso (hi i).some
          ((mem_homotopyConstant_iff_complexOf _).1 h₂ i)) i

/-- **A localisation of complexes of simplicial modules at total quasi-isomorphisms has small
colimits.** -/
theorem isCocomplete_totalQuasiIsos_localisation {D : SSet.QCat.{u + 1}}
    {j : nerve (ModuleComplex A) ⟶ D.obj}
    (hj : IsLocalizationAt (nerveEdges (totalQuasiIsos A)) j) : SSet.IsCocomplete.{u} D.obj := by
  let P := PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)
  have : IsGrothendieckAbelian.{u} P := isGrothendieckAbelian _
  have := D.property
  have := quasicategory_derivedInfinityCategory P
  obtain ⟨q, hq⟩ := exists_isLocalizationAt_derivedInfinityCategory.{u} P
  let D₀ : SSet.QCat.{u + 1} := ⟨derivedInfinityCategory P, inferInstance⟩
  exact isCocomplete_of_hasColimitsOfShape fun L hL => hasColimitsOfShape_of_replacement
    (W := HomologicalComplex.quasiIso _ (ComplexShape.down ℤ)) (LA := D₀) (LB := D)
    (i := ObjectProperty.homMk q) (j := ObjectProperty.homMk j) hq hj (toCotensorTotal A)
    quasiIso_le_totalQuasiIsos (fun _ _ _ hf => quasiIso_cotensorTotal_map hf)
    totalQuasiIsos_toCotensorTotal quasiIso_toCotensorTotal_cotensorTotal
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_derivedInfinityCategory.{u} _) hL)

end FurtherTheory.SimplicialModules
