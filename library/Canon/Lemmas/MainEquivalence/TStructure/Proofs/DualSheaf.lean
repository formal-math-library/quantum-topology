import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LocalSystemsBound
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorArrows

/-!
# Dual sheaves

Let `M` be a sheaf on a perfect Artin stack `Y` over a field `k` of characteristic zero.  There is a
sheaf `M'` such that the maps `E ⟶ M'` are the linear forms on the global sections of `E ⊗ M`.  If
`M'` is bounded below, then `M` is bounded above: for the sections of the pullback of `M` to an
affine scheme over `Y` are those of its product with the pushforward of the structure sheaf.

## Main results

* `SatakeTheory.MainEquivalence.exists_subsingleton_hom_iff`: the dual sheaf.
* `SatakeTheory.MainEquivalence.exists_mem_connectiveFrom_of_dual`: bounds.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial MonoidalCategory
  SSet InfinityCat InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne CategoryTheory.Triangulated.CompactThick SatakeTheory.CoarseFunctor
open SatakeTheory.DerivedFoundations

noncomputable section

namespace SatakeTheory.MainEquivalence

section Shifts

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [HasCoproducts.{w} C] {O V : C}

/-- A coproduct of shifts of a compact object without maps between different shifts of itself has
maps from this object if and only if it has maps to it. -/
theorem subsingleton_hom_iff_of_isColimit (hc : factorsFiniteSums.{w} C O)
    (hO : ∀ a b : ℤ, a ≠ b → ∀ f : O⟦a⟧ ⟶ O⟦b⟧, f = 0) {J : Type w} {n : J → ℤ}
    {i : ∀ j, O⟦n j⟧ ⟶ V} (hi : IsColimit (Cofan.mk V i)) :
    Subsingleton (V ⟶ O) ↔ Subsingleton (O ⟶ V) := by
  let z : O⟦(0 : ℤ)⟧ ≅ O := (shiftFunctorZero C ℤ).app O
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key (f : O ⟶ V) : f = 0 := by
      let e : V ≅ ∐ fun j => O⟦n j⟧ := hi.coconePointUniqueUpToIso (coproductIsCoproduct _)
      obtain ⟨s, hs⟩ := hc (fun j => O⟦n j⟧) (f ≫ e.hom)
      refine (cancel_mono e.hom).1 (hs.symm.trans (Eq.trans ?_ zero_comp.symm))
      rw [sigmaRestrict, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      suffices (f ≫ e.hom) ≫ sigmaProj _ j = 0 by rw [← Category.assoc, this, zero_comp]
      by_cases hj : n j = 0
      · have hz : e.hom ≫ sigmaProj (fun j => O⟦n j⟧) j = 0 := by
          let z' : O⟦n j⟧ ≅ O := eqToIso (by rw [hj]) ≪≫ z
          exact (cancel_mono z'.hom).1 (Subsingleton.elim _ _)
        rw [Category.assoc, hz, comp_zero]
      · exact (cancel_epi z.hom).1 ((hO _ _ (Ne.symm hj) _).trans comp_zero.symm)
    exact ⟨fun f g => (key f).trans (key g).symm⟩
  · have key (f : V ⟶ O) : f = 0 := by
      refine Cofan.IsColimit.hom_ext hi _ _ fun j => ?_
      change i j ≫ f = i j ≫ 0
      rw [comp_zero]
      by_cases hj : n j = 0
      · have hz : i j = 0 := by
          let z' : O ≅ O⟦n j⟧ := z.symm ≪≫ eqToIso (by rw [hj])
          exact (cancel_epi z'.hom).1 (Subsingleton.elim _ _)
        rw [hz, zero_comp]
      · exact (cancel_mono z.inv).1 ((hO _ _ hj _).trans zero_comp.symm)
    exact ⟨fun f g => (key f).trans (key g).symm⟩

end Shifts

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k}

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh
  preadditiveColours hasShiftColours hasZeroObjectColours additiveShiftColours
  pretriangulatedColours commShiftLeftColours commShiftRightColours isTriangulatedRightColours
  commShiftPullback isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours
  preservesCoproducts_tensorRight

/-- Over a field there are maps from the unit if and only if there are maps to it. -/
theorem subsingleton_hom_unit_iff (V : ColoursQCoh hm (point k)) :
    Subsingleton (V ⟶ 𝟙_ _) ↔ Subsingleton (𝟙_ _ ⟶ V) := by
  obtain ⟨O, hO, _, ⟨ρ, hρ⟩, hc, hgen, hsh⟩ := exists_scalars_structureSheaf_point hm
  let E := hoToColours hm (point k)
  have : E.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm (point k))
  obtain ⟨e⟩ : Nonempty (E.obj O ≅ 𝟙_ _) := hO ▸ nonempty_objColour_iso_unit
    (C := qcohMonoidal hm (point k)) ((isUnitVertex_structureSheaf (point k)).isUnitObject
      (isSymmetricMonoidal_qcohProj hm (point k)))
  have : HasCoproducts.{u} (hoFunctor.obj (underlyingSSet (qcohMonoidal hm (point k)))) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh (point k))
  obtain ⟨J, n, i, ⟨hi⟩⟩ := exists_isColimit_shifts hρ hc hgen hsh (E.objPreimage V)
  let F := Functor.FullyFaithful.ofFullyFaithful E
  let v : E.obj (E.objPreimage V) ≅ V := E.objObjPreimageIso V
  exact (F.homEquiv.trans (v.homCongr e)).symm.subsingleton_congr.trans
    ((subsingleton_hom_iff_of_isColimit hc hsh hi).trans
      (F.homEquiv.trans (e.homCongr v)).subsingleton_congr)

/-- **Dual sheaves** on a perfect Artin stack. -/
theorem exists_subsingleton_hom_iff (hY : IsPerfectArtinStack Y) (M : ColoursQCoh hm Y) :
    ∃ M' : ColoursQCoh hm Y, ∀ E, Subsingleton (E ⟶ M') ↔ Subsingleton (𝟙_ _ ⟶ E ⊗ M) := by
  obtain ⟨S₀, a₀, hS⟩ := exists_pushforward_toPoint hm Y hY.2.1 hY.2.2
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hm (point k)) (D := qcohMonoidal hm Y)
    (isSymMonFunctor_pullback hm (toPoint Y)) a₀
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (toPoint Y))
  let Γ := (pullbackColourMap hm (toPoint Y)).rightAdjoint
  have hΓ : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) Γ := fun J =>
    preservesCoproducts_colourRightAdjoint (C := qcohMonoidal hm (point k))
      (D := qcohMonoidal hm Y) (isSymMonFunctor_pullback hm (toPoint Y)) (isCocomplete_qcoh Y) a₀ hS
      adj J
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : Γ.IsTriangulated := adj.isTriangulated_rightAdjoint
  have := locallySmallColours hm hY
  have := locallySmallColours hm (isPerfectArtinStack_pointPrestack k)
  obtain ⟨L, x, hx, hdet⟩ := exists_dualisable_generators hm hY
  have hx' (l) : factorsFiniteSums.{u} (ColoursQCoh hm Y) (x l) := by
    obtain ⟨P, ⟨_⟩⟩ := hx l 0
    exact (factorsFiniteSums.{u} _).prop_of_iso ((shiftFunctorZero _ ℤ).app (x l))
      (factorsFiniteSums_of_exactPairing hY _ P)
  obtain ⟨M', ε, h⟩ := exists_corepresentation (F := tensorRight M ⋙ Γ) x hx' hdet (𝟙_ _)
  refine ⟨M', fun E => ?_⟩
  refine (Equiv.ofBijective _ (h E)).subsingleton_congr.trans
    ((subsingleton_hom_unit_iff _).trans (Equiv.subsingleton_congr ?_))
  exact (adj.homEquiv (𝟙_ _) (E ⊗ M)).symm.trans
    (Functor.Monoidal.εIso (pullbackColourMap hm (toPoint Y))).symm.homFromEquiv

/-- A shift of the structure sheaf is the shift of the unit. -/
theorem nonempty_iso_unit_shift {n : ℤ} {K : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : IsShift (QCoh Y : SSet.{u + 1}) n (structureSheaf Y) K) :
    Nonempty ((hoToColours hm Y).obj (hoObj K) ≅ (𝟙_ (ColoursQCoh hm Y))⟦n⟧) := by
  let E := hoToColours hm Y
  let : E.CommShift ℤ := (chosenColours hm Y).commShift
  let O : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)) := hoObj (structureSheaf Y)
  obtain ⟨e⟩ : Nonempty (E.obj O ≅ 𝟙_ _) := nonempty_objColour_iso_unit
    (C := qcohMonoidal hm Y) ((isUnitVertex_structureSheaf Y).isUnitObject
      (isSymmetricMonoidal_qcohProj hm Y))
  obtain ⟨i⟩ := (isShift_iff (suspensionHoQCoh hm Y) (isStableCategory_qcoh Y) n _ K).1 h
  exact ⟨E.mapIso i.symm ≪≫ (E.commShiftIso n).app O ≪≫ (shiftFunctor _ n).mapIso e⟩

/-- **Sheaves with a dual that is bounded below** are bounded above. -/
theorem exists_mem_connectiveFrom_of_dual (hY : IsArtinStack Y)
    {M M' : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ E, Subsingleton (E ⟶ (hoToColours hm Y).obj (hoObj M')) ↔
      Subsingleton (𝟙_ _ ⟶ E ⊗ (hoToColours hm Y).obj (hoObj M)))
    (hM' : IsEventuallyCoconnective (connectiveSheaves Y) M') :
    ∃ n : ℤ, M ∈ connectiveFrom (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y) n := by
  have hT := isEquivalence_toAnimated k
  obtain ⟨n, hn⟩ := hM'
  have hn' := (mem_coconnectiveUpTo_iff (isTStructure_connectiveSheaves hY) n _).1 hn
  refine ⟨-n, mem_connectiveFrom_connectiveSheaves_iff.2 fun y => ?_⟩
  suffices ∀ m < -(n : ℤ), ∀ a, ((valueTuple Y M y).obj a).toDGModule.HomologyVanishes m from
    fun a m hm' => this m hm' a
  intro m hm'
  have := quasicategory_dgPoints Y
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  let S := pointSlice Y y.1.1
  let s : S ⟶ Y := pointSlice.toBase Y y.1.1
  have hs : leftFibrations (Hom.points s) := pointSlice.leftFibrations_points Y y.1.1
  have ha : IsAffineMorphism (Hom.points s) := isAffineMorphism_points_of_dgPointsMap s
    (isAffineMorphism_dgPointsMap_of_isStronglyInitial hT hY.2.1 s
      (pointSlice.leftFibrations_dgPointsMap Y y.1.1)
      ⟨_, HomInitial.isStronglyInitial_identity y.1.1⟩)
  obtain ⟨Γ, adj, hΓ⟩ := exists_affineProjection hm s hs ha
  obtain ⟨R, adjR, -, hR⟩ := exists_adjunction_of_isAffineMorphism ha
  let F := pullbackColourMap hm s
  let T := hoToColours hm S
  let T' := hoToColours hm Y
  have : T.IsEquivalence := isEquivalence_underlyingToColours _
  have : T'.IsEquivalence := isEquivalence_underlyingToColours _
  let sq : sheafPullback s ⋙ T ≅ T' ⋙ F := Tori.hoToColoursSquare hm s
  -- the right adjoints agree
  let i : T'.inv ⋙ sheafPullback s ⋙ T ≅ F :=
    Functor.isoWhiskerLeft _ sq ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight T'.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _
  let adj' := (T'.asEquivalence.symm.toAdjunction.comp
    (adjR.comp T.asEquivalence.toAdjunction)).ofNatIsoLeft i
  obtain ⟨K, hK⟩ := exists_isShift (isStableCategory_qcoh S) m (structureSheaf S)
  obtain ⟨K', hK'⟩ := exists_isShift (isStableCategory_qcoh S) (-m) (structureSheaf S)
  have hK := (hK K).2 ⟨Iso.refl _⟩
  have hK' := (hK' K').2 ⟨Iso.refl _⟩
  obtain ⟨κ⟩ := nonempty_iso_unit_shift (hm := hm) hK
  obtain ⟨κ'⟩ := nonempty_iso_unit_shift (hm := hm) hK'
  have e : Γ.obj ((𝟙_ (ColoursQCoh hm S))⟦-m⟧) ≅ T'.obj (R.obj (hoObj K')) :=
    (adj.rightAdjointUniq adj').app _ ≪≫
      T'.mapIso (R.mapIso (T.inv.mapIso κ'.symm ≪≫ (T.asEquivalence.unitIso.app (hoObj K')).symm))
  let A := F.obj (T'.obj (hoObj M))
  let B := (𝟙_ (ColoursQCoh hm S))⟦-m⟧
  have h₁ : Subsingleton (Γ.obj B ⟶ T'.obj (hoObj M')) := by
    refine (e.homFromEquiv.trans
      (Functor.FullyFaithful.ofFullyFaithful T').homEquiv.symm).subsingleton_congr.2 ?_
    refine hn' _ (mem_connectiveFrom_connectiveSheaves_iff.2 fun z b l hl => ?_)
    exact mem_connectiveFrom_connectiveSheaves_iff.1 (hR (-m) K' ⟨structureSheaf S, fun z b l hl =>
      homologyVanishes_structureSheaf_of_neg S z hl b, hK'⟩) z b l (by lia)
  have h₂ := (h _).1 h₁
  have h₃ : Subsingleton (𝟙_ (ColoursQCoh hm S) ⟶ A ⊗ B) := by
    have := hΓ (T'.obj (hoObj M)) B
    exact ((Functor.Monoidal.εIso F).symm.homFromEquiv.symm.trans ((adj.homEquiv _ _).trans
      ((asIso (adj.projectionMap (T'.obj (hoObj M)) B)).symm.homToEquiv.trans
        (β_ _ _).homToEquiv))).subsingleton_congr.2 h₂
  have h₄ : Subsingleton (hoObj K ⟶ hoObj ((underlyingPullback s).app _ M)) := by
    refine ((Functor.FullyFaithful.ofFullyFaithful T).homEquiv.trans
      ((κ.homCongr (sq.app (hoObj M))).trans
        (((shiftEquiv _ m).toAdjunction.homEquiv _ _).trans ?_))).subsingleton_congr.2 h₃
    exact (((tensorLeft A).commShiftIso (-m)).app (𝟙_ _) ≪≫
      (shiftFunctor _ (-m)).mapIso (ρ_ A)).symm.homToEquiv
  have h₅ := (subsingleton_hom_iff_homologyVanishes
    (pointSlice.isStronglyInitial_identityDGPoint Y y hT) hK).1 h₄
  rwa [valueTuple_pullback, pointSlice.dgPointsMap_identityDGPoint] at h₅

end SatakeTheory.MainEquivalence

end
