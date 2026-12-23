import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.ClosedApproximation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.DiagramTStructure

/-!
# Truncating coherent sheaves by compact ones

A coherent sheaf on a quasi-compact stack is bounded above.  If the stack is closed in a smooth
perfect stack, then the sheaf has a map from a compact object with cone below a given degree.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.2.

## Main results

* `SatakeTheory.MainEquivalence.exists_connectiveHo_shift`: coherent sheaves are bounded above.
* `SatakeTheory.MainEquivalence.exists_triangle_of_isCoherent`: compact approximations.
-/

universe u

open CategoryTheory Limits Pretriangulated Triangulated MonoidalCategory Simplicial Opposite SSet
  InfinityCat InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.Tori SatakeTheory.CoarseFunctor
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours

variable {k : Type u} [Field k] [CharZero k]

/-- **Coherent sheaves on a quasi-compact stack are bounded above.** -/
theorem exists_connectiveHo_shift {Y : Prestack k} {u : PUnit.{u + 2} → Y.points _⦋0⦌}
    (hu : IsSmoothAtlas Y u) {M : StableHomotopy (isStableCategory_qcoh Y)}
    (hM : M.as.as ∈ (supportedCoherent Y ⊤).obj (op ⦋0⦌)) :
    ∃ n : ℤ, connectiveHo Y (M⟦n⟧ : StableHomotopy (isStableCategory_qcoh Y)) := by
  have := pointSlice.quasicategory_base Y
  have := quasicategory_smoothPoints Y
  obtain ⟨w, j, hj⟩ := exists_dgPoint_model (isEquivalence_toAnimated k) (u ⟨⟩)
  have hw : IsSmoothPoint Y ((dgPoints.point Y).app _ w) :=
    IsSmoothPoint.of_isInvertibleEdge (hu.1 ⟨⟩) j hj
  have h := mem_supportedCoherent_top_iff.1 hM ⟨w, mem_smoothPoints_of_isSmoothPoint hw⟩
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ w)
  have e := valueTuple_eq_pointValue hR.symm M.as.as
  obtain ⟨⟨l, m, hl⟩, -⟩ := (congrArg (fun T : SemifreeTuple k =>
    ∀ a, (T.obj a).toDGModule.IsCoherent) e).mp h (0 : Fin 1)
  let := suspensionHasShift (isStableCategory_qcoh Y)
  refine ⟨-l, (connectiveSheaves_eq_atlasConnective hu).ge fun _ =>
    ⟨w, nonempty_iso_of_isInvertibleEdge j hj, fun a n hn =>
      (homologyVanishes_valueTuple_shift_iff (suspensionShiftIso (isStableCategory_qcoh Y)) M w (-l)
        n).2 ?_ a⟩⟩
  exact (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes _) e).mpr
    fun _ => hl _ (Or.inl (by lia))

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {U V : Prestack k}

/-- **Truncating coherent sheaves by compact ones.**  Let the stack be affine over a smooth perfect
stack, whose structure sheaf maps onto the pushforward of that of the stack with a kernel that has a
dual. -/
theorem exists_triangle_of_isCoherent (hU : IsPerfectArtinStack U)
    {u : PUnit.{u + 2} → U.points _⦋0⦌} (hu : IsSmoothAtlas U u) (hV : IsPerfectArtinStack V)
    (hs : IsSmoothStack V) {i : U ⟶ V} (hi : IsAffineMorphism (Hom.points i))
    {G : ColoursQCoh hm U ⥤ ColoursQCoh hm V} (adj : pullbackColourMap hm i ⊣ G)
    {Q : ColoursQCoh hm V}
    {q : G.obj ((pullbackColourMap hm i).obj (𝟙_ (ColoursQCoh hm V))) ⟶ Q⟦(1 : ℤ)⟧}
    {δ : Q⟦(1 : ℤ)⟧ ⟶ (𝟙_ (ColoursQCoh hm V))⟦(1 : ℤ)⟧}
    (h : Triangle.mk (adj.unit.app (𝟙_ (ColoursQCoh hm V))) q δ ∈ distTriang _)
    {Q' : ColoursQCoh hm V} [ExactPairing Q Q'] {Q₀ : StableHomotopy (isStableCategory_qcoh V)}
    (hQ₀ : connectiveHo V Q₀) (eQ : (toColours hm V).obj Q₀ ≅ Q)
    {t : TStructure (StableHomotopy (isStableCategory_qcoh U))}
    (ht : ∀ M, t.le 0 M ↔ connectiveHo U M) {M : StableHomotopy (isStableCategory_qcoh U)}
    (hM : M.as.as ∈ (supportedCoherent U ⊤).obj (op ⦋0⦌)) (n : ℤ) :
    ∃ (A B : StableHomotopy (isStableCategory_qcoh U)) (f : A ⟶ M) (g : M ⟶ B) (γ : B ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk f g γ ∈ distTriang _ ∧ factorsFiniteSums.{u} _ A ∧ t.le n B := by
  obtain ⟨s, hs'⟩ := exists_tStructure_colours hm t
  obtain ⟨t₀, ht₀, -⟩ := exists_tStructure_stableHomotopy (isStableCategory_qcoh V)
    (isTStructure_connectiveSheaves hV.1)
  obtain ⟨t', ht'⟩ := exists_tStructure_colours hm t₀
  let F := pullbackColourMap hm i
  let E := toColours hm U
  let : E.CommShift ℤ := (chosenColours hm U).commShift
  have : E.IsTriangulated := (chosenColours hm U).isTriangulated
  have hQ := factorsFiniteSums_of_exactPairing hV Q Q'
  have hO : factorsFiniteSums.{u} _ (G.obj (F.obj (𝟙_ _))) :=
    (factorsFiniteSums.{u} _).ext_of_isTriangulatedClosed₂ _ h
      (factorsFiniteSums_of_exactPairing hV (𝟙_ _) (𝟙_ _))
        ((factorsFiniteSums.{u} _).le_shift 1 _ hQ)
  obtain ⟨P₀, ⟨_⟩⟩ := exists_exactPairing_of_factorsFiniteSums hV
    ((factorsFiniteSums.{u} _).prop_of_iso (G.mapIso (Functor.Monoidal.εIso F).symm) hO)
  obtain ⟨P₁, ⟨_⟩⟩ := exists_exactPairing_pushforward hV.1 hs hi adj (P₀ := P₀) hM
  obtain ⟨m, hm'⟩ := exists_connectiveHo_shift hu hM
  have hm₁ : t.IsLE M m := by
    have : t.IsLE (M⟦m⟧) 0 := ⟨(ht _).2 hm'⟩
    exact t.isLE_of_shift M m m 0
  obtain ⟨A, B, f, g, γ, hT, hA, hB⟩ := exists_triangle_of_compact
    (fun M => (ht' M 0).trans (ht₀ M.as.as)) (fun M => (hs' M 0).trans (ht M)) hi adj hU hV h
    ((t'.le 0).prop_of_iso eQ ((ht' Q₀ 0).2 ((ht₀ _).2 hQ₀))) hQ
    (factorsFiniteSums_of_exactPairing hV _ P₁) ((hs' M m).2 hm₁.le) n
  let a := E.objObjPreimageIso A
  let f' : E.objPreimage A ⟶ M := E.preimage (a.hom ≫ f)
  obtain ⟨N, g', γ', hT'⟩ := distinguished_cocone_triangle f'
  let e := isoTriangleOfIso₁₂ _ _ (E.map_distinguished _ hT') hT a (Iso.refl _)
    ((Category.comp_id _).trans (E.map_preimage _))
  refine ⟨_, N, f', g', γ', hT', ?_, (hs' N n).1 ((s.le n).prop_of_iso (Triangle.π₃.mapIso e).symm
    hB)⟩
  have hC := isStableCategory_qcoh U
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  exact (isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hC (isCocomplete_qcoh U) _).1
    (isCardinalCompact_of_factorsFiniteSums ((factorsFiniteSums.{u} _).prop_of_iso a.symm hA))

end SatakeTheory.MainEquivalence

end
