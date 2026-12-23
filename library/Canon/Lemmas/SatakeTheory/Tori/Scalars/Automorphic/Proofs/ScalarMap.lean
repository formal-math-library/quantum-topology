import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.MovedScalars
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.LabelColimits
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.LabelTransports
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.PlainScalars
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.TwistedFamily
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Proofs.VertexRestriction

/-!
# The map of the automorphic family that makes colours of the scalars

For a reductive group the objects of the automorphic family are transported to the operators with a
further label of the module, and these are read as objects whose scalars are colours.

## Main results

* `SatakeTheory.exists_movesScalars`
-/

universe v u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- **Transports of a coCartesian fibration keep coCartesian edges.** -/
theorem IsTransportOf.isCoCartesianEdge {O D : Type u} [Category.{0} O] [Category.{0} D]
    {K Y : SSet.{u}} {q : Y ⟶ nerve O} {F G : D ⥤ O} {α : F ⟶ G} {t : K ⟶ nerve D} {s e : K ⟶ Y}
    (h : IsTransportOf q α t s e) (hq : InnerFibration q) {a : K _⦋1⦌}
    (ha : IsCoCartesianEdge q (s.app _ a)) : IsCoCartesianEdge q (e.app _ a) := by
  obtain ⟨P, -, rfl, rfl, hP⟩ := h
  exact isCoCartesianEdge_app_end hq P a ha hP

/-- **A map to a pulled back family preserves small colimits** over a vertex if the map to the given
family does. -/
theorem preservesSmallColimits_fibreMap_of_snd {A S T Y : SSet.{u}} {g : S ⟶ T} {q : A ⟶ T}
    {p : Y ⟶ S} {f : Y ⟶ pullback g q} (hf : f ≫ pullback.fst _ _ = p) {a : Y ⟶ A}
    (ha : f ≫ pullback.snd _ _ = a) (w : a ≫ q = p ≫ g) (s : S _⦋0⦌)
    [Quasicategory (fibre q (g.app _ s) : SSet.{u})]
    (h : SSet.PreservesSmallColimits.{v} (fibreMapOver g a w s)) :
    SSet.PreservesSmallColimits.{v} (InfinityCat.fibreMap f hf s) := by
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback g q).flip (s := s) rfl
  have := quasicategory_of_iso e.symm
  have he' : fibreMapOver g a w s ≫ e.inv = InfinityCat.fibreMap f hf s := by
    rw [Iso.comp_inv_eq, ← cancel_mono (fibre q _).ι, Category.assoc, he, InfinityCat.fibreMap,
      Subcomplex.lift_ι_assoc, Category.assoc, ha, fibreMapOver, Subcomplex.lift_ι]
  exact he' ▸ PresentableObj.preservesSmallColimits_comp h
    (isEquivalence_of_isIso e.inv).preservesSmallColimits

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

section Colimits

variable (c : ColourPoints χ hχ)
  {T m : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶ (globalAutomorphicFamily χ hχ : SSet)}
  (hT : IsTransportOf (globalAutomorphicFamily.proj χ hχ) toFurtherLabel
    (globalAutomorphicFamily.proj χ hχ) (𝟙 _) T)
  {f : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶
    pullback (nerveMap furtherLabel) (correspondenceFamily.proj (globalOperations χ hχ)
      (globalAlgebras χ hχ) (moduleFamilyProj k))}
  (hf : f ≫ pullback.fst _ _ = globalAutomorphicFamily.proj χ hχ)
  (hf' : f ≫ pullback.snd _ _ = T ≫ (globalAutomorphicFamily χ hχ).ι)
  (hm : m ≫ (globalAutomorphicFamily χ hχ).ι = f ≫ c.family)
include hf hm

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Objects whose scalars become colours lie over the operators whose scalars are colours. -/
theorem comp_proj_of_family : m ≫ globalAutomorphicFamily.proj χ hχ =
    globalAutomorphicFamily.proj χ hχ ≫ nerveMap asColours :=
  (hm =≫ globalProjection χ hχ).trans ((congrArg (f ≫ ·) (correspondenceFamily.span_proj
    labelPositions (moduleFamilyProj k) c.map c.map_operation c.map_base)).trans
      (hf =≫ nerveMap asColours))

include hH hT hf'

/-- **Making colours of the scalars preserves small colimits** over every operator. -/
theorem preservesSmallColimits_of_family (s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{u}
      (fibreMapOver (nerveMap asColours) m (comp_proj_of_family c hf hm) s) := by
  have := innerFibration_globalProjection hH χ hχ
  have := quasicategory_fibre (globalProjection χ hχ) ((nerveMap furtherLabel).app _ s)
  have (t : _) : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ) t : SSet.{u + 1}) :=
    quasicategory_fibre_fullSubfamily (q := globalProjection χ hχ)
  have w : (T ≫ (globalAutomorphicFamily χ hχ).ι) ≫ globalProjection χ hχ =
      globalAutomorphicFamily.proj χ hχ ≫ nerveMap furtherLabel :=
    (Category.assoc _ _ _).trans hT.comp_eq
  have e : fibreMapOver (nerveMap furtherLabel) T hT.comp_eq s ≫ InfinityCat.fibreMap
      (p := globalAutomorphicFamily.proj χ hχ) (q := globalProjection χ hχ)
        (globalAutomorphicFamily χ hχ).ι rfl _ =
      fibreMapOver (nerveMap furtherLabel) (T ≫ (globalAutomorphicFamily χ hχ).ι) w s := by
    refine (cancel_mono (fibre (globalProjection χ hχ) _).ι).1 ?_
    rw [Category.assoc, fibreMapOver, fibreMapOver, InfinityCat.fibreMap, Subcomplex.lift_ι,
      Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc]
  have h := PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_fibreMap_of_snd hf hf' w s (e ▸
      PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_toFurtherLabel hH hT s)
        (preservesSmallColimits_globalAutomorphicFamily_ι hH χ hχ _)))
    (preservesSmallColimits_span_moduleFamilyProj labelPositions c.map c.map_operation c.map_base s)
  refine preservesSmallColimits_of_comp_fullSubfamily (q := globalProjection χ hχ)
    (Eq.mpr (congrArg _ ((cancel_mono (fibre (globalProjection χ hχ) _).ι).1 ?_)) h)
  exact (Category.assoc _ _ _).trans ((_ ≫= Subcomplex.lift_ι _ _).trans
    ((Category.assoc _ _ _).symm.trans ((Subcomplex.lift_ι _ _ =≫ _).trans
      ((Category.assoc _ _ _).trans ((_ ≫= hm).trans ((Category.assoc _ _ _).symm.trans
        ((Subcomplex.lift_ι _ _ =≫ _).symm.trans ((Category.assoc _ _ _).trans
          ((_ ≫= Subcomplex.lift_ι _ _).symm.trans (Category.assoc _ _ _).symm)))))))))

end Colimits

include hH in
/-- **The scalars of the automorphic family become colours.** -/
theorem exists_movesScalars : ∃ m : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶
    (globalAutomorphicFamily χ hχ : SSet.{u + 1}), MovesScalars m := by
  have hA := isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨c, hc, h₁, h₂⟩ := exists_colourPoints hH χ hχ
  obtain ⟨g, hg, hge⟩ := c.exists_twistedFamily hH h₁ h₂
  obtain ⟨T, hT⟩ := exists_isTransportOf hA toFurtherLabel (𝟙 _)
    (globalAutomorphicFamily.proj χ hχ) (Category.id_comp _)
  let n : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶
      pullback (nerveMap furtherLabel) (globalAutomorphicFamily.proj χ hχ) :=
    pullback.lift (globalAutomorphicFamily.proj χ hχ) T hT.comp_eq.symm
  let i := subfamilyInclusion (nerveMap furtherLabel) (globalProjection χ hχ)
    (globalAutomorphicFamily χ hχ)
  have hf : (n ≫ i) ≫ pullback.fst _ _ = globalAutomorphicFamily.proj χ hχ := by
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
  have hf' : (n ≫ i) ≫ pullback.snd _ _ = T ≫ (globalAutomorphicFamily χ hχ).ι := by
    rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  have hm : (n ≫ g) ≫ (globalAutomorphicFamily χ hχ).ι = (n ≫ i) ≫ c.family := by
    rw [Category.assoc, hg, Category.assoc]
  have hk := (hm =≫ globalHeckeSheaves.keepColours χ hχ).symm.trans (Category.assoc _ _ _)
  have hs : n ≫ pullback.snd _ _ = T := pullback.lift_snd _ _ _
  exact ⟨n ≫ g, comp_proj_of_family c hf hm,
    fun e he => hge _ ((ConcreteCategory.congr_hom (NatTrans.congr_app hs _) e).symm ▸
      hT.isCoCartesianEdge hA.1 he),
    preservesSmallColimits_of_family hH c hT hf hf' hm, isTransportOf_addLabel hc hT hf hf' hm,
    hk ▸ isTransportOf_forgetBase hH c hT hf hf', hk ▸ isTransportOf_dropColours hH c hT hf hf'⟩

end SatakeTheory

end
