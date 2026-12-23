import Canon.Lemmas.MainEquivalence.FiniteAction.Approximation
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.CoherentPushforward
import Canon.Lemmas.MainEquivalence.TStructure.ExactUpToKernel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.AffineBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.TransportedTStructure

/-!
# Approximation along closed maps

Let `i : U ⟶ V` be an affine map of perfect stacks, such that the structure sheaf of `V` maps onto
the pushforward of that of `U` with a compact kernel.  Then an object on `U` with compact
pushforward that is bounded above has a map from a compact object with cone below a given degree.

The monoidal homotopy category of sheaves has the t-structure of the homotopy category.  Tensor
products and pullbacks of connective sheaves are connective, and pushforward along an affine map
detects isomorphisms and is exact for the t-structures.

## Main results

* `SatakeTheory.CoarseFunctor.reflectsIsomorphisms_pushforward`,
  `SatakeTheory.CoarseFunctor.isTExact_pushforward`: affine pushforwards.
* `SatakeTheory.CoarseFunctor.exists_triangle_of_compact`: approximation.
-/

universe u

open CategoryTheory Limits Pretriangulated Triangulated MonoidalCategory Simplicial Opposite SSet
  InfinityCat InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.Tori
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open InfinityCat.SymmetricMonoidalInfinityCategory
open SatakeTheory.MainEquivalence (IsTExact)
open ZeroObject

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {U V : Prestack k}

variable (hm) in
/-- The t-structure on the monoidal homotopy category. -/
theorem exists_tStructure_colours (t : TStructure (StableHomotopy (isStableCategory_qcoh V))) :
    ∃ t' : TStructure (ColoursQCoh hm V), ∀ M n, t'.le n ((toColours hm V).obj M) ↔ t.le n M := by
  let : (toColours hm V).CommShift ℤ := (chosenColours hm V).commShift
  obtain ⟨t', h⟩ := exists_tStructure_of_equivalence t (toColours hm V)
    fun K n => ⟨((toColours hm V).commShiftIso n).app K⟩
  exact ⟨t', fun M n => (h M n).1⟩

/-- **Compact sheaves on a perfect Artin stack** have duals. -/
theorem exists_exactPairing_of_factorsFiniteSums (hV : IsPerfectArtinStack V)
    {P : ColoursQCoh hm V} (hP : factorsFiniteSums.{u} (ColoursQCoh hm V) P) :
    ∃ P', Nonempty (ExactPairing P P') := by
  obtain ⟨x, ⟨e⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hm V) P
  obtain ⟨P', ⟨_⟩⟩ := (isDualisable_iff_exactPairing (C := qcohMonoidal hm V)).1 ((hV.2.2 x).1
    (isCardinalCompact_of_factorsFiniteSums ((factorsFiniteSums.{u} _).prop_of_iso e.symm hP)))
  exact ⟨P', ⟨exactPairingCongrLeft e.symm⟩⟩

/-- **Affine pushforwards detect isomorphisms.** -/
theorem reflectsIsomorphisms_pushforward {i : U ⟶ V} (hi : IsAffineMorphism (Hom.points i))
    {G : ColoursQCoh hm U ⥤ ColoursQCoh hm V} (adj : pullbackColourMap hm i ⊣ G) :
    G.ReflectsIsomorphisms := by
  obtain ⟨R, a, hR, -⟩ := exists_adjunction_of_isAffineMorphism hi
  let R' : StableHomotopy (isStableCategory_qcoh U) ⥤ StableHomotopy (isStableCategory_qcoh V) := R
  have : R'.ReflectsIsomorphisms := hR
  obtain ⟨r⟩ := MainEquivalence.nonempty_pushforward_iso adj (R := R') a
  let E := (toColours hm U).asEquivalence
  exact reflectsIsomorphisms_of_iso (Functor.isoWhiskerLeft E.inverse r ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso G ≪≫ G.leftUnitor)

section

variable {t : TStructure (ColoursQCoh hm V)}
  (ht : ∀ M, t.le 0 ((toColours hm V).obj M) ↔ connectiveHo V M)

include ht

/-- Tensor products of connective sheaves are connective. -/
theorem le_tensor {A B : ColoursQCoh hm V} (hA : t.le 0 A) (hB : t.le 0 B) : t.le 0 (A ⊗ B) := by
  let E := toColours hm V
  let a := E.objObjPreimageIso A
  let b := E.objObjPreimageIso B
  let c := E.objObjPreimageIso (A ⊗ B)
  refine (t.le 0).prop_of_iso c ((ht _).2 (isConnectiveSheaf_of_iso_tensor
    (isSymmetricMonoidal_qcoh V) ((ht _).1 ((t.le 0).prop_of_iso a.symm hA))
      ((ht _).1 ((t.le 0).prop_of_iso b.symm hB)) ?_))
  exact c ≪≫ (a.symm ⊗ᵢ b.symm)

variable (i : U ⟶ V) {s : TStructure (ColoursQCoh hm U)}
    (hs : ∀ M, s.le 0 ((toColours hm U).obj M) ↔ connectiveHo U M)

include hs

/-- Pullbacks of connective sheaves are connective. -/
theorem le_pullback {A : ColoursQCoh hm V}
    (hA : t.le 0 A) : s.le 0 ((pullbackColourMap hm i).obj A) := by
  let a := (toColours hm V).objObjPreimageIso A
  exact (s.le 0).prop_of_iso ((toColoursPull hm i).app _ ≪≫ (pullbackColourMap hm i).mapIso a)
    ((hs _).2 (connectiveHo_pullback i ((ht _).1 ((t.le 0).prop_of_iso a.symm hA))))

variable {i} (hi : IsAffineMorphism (Hom.points i)) {G : ColoursQCoh hm U ⥤ ColoursQCoh hm V}
  (adj : pullbackColourMap hm i ⊣ G)

include hi adj

/-- **Affine pushforwards** keep both halves of the t-structures. -/
theorem isTExact_pushforward : IsTExact s t G := by
  obtain ⟨R, a, -, h⟩ := exists_adjunction_of_isAffineMorphism hi
  let R' : StableHomotopy (isStableCategory_qcoh U) ⥤ StableHomotopy (isStableCategory_qcoh V) := R
  obtain ⟨r⟩ := MainEquivalence.nonempty_pushforward_iso adj (R := R') a
  refine ⟨fun N hN => ⟨?_⟩, fun N hN => ?_⟩
  · let b := (toColours hm U).objObjPreimageIso N
    refine (t.le 0).prop_of_iso (r.app _ ≪≫ G.mapIso b) ((ht _).2 ?_)
    have hN' := (hs _).1 ((s.le 0).prop_of_iso b.symm hN.le)
    have h₀ := h 0 _ (mem_connectiveFrom_connectiveSheaves_iff.2 fun y b m hm => hN' y b m hm)
    exact fun y b m hm => mem_connectiveFrom_connectiveSheaves_iff.1 h₀ y b m hm
  · refine (t.isGE_iff_orthogonal (-1) 0 rfl _).2 fun X f hX => ?_
    have h₁ := t.isLE_shift X (-1) (-1) 0
    have h₂ : s.IsLE (((pullbackColourMap hm i).obj X)⟦(-1 : ℤ)⟧) 0 :=
      ⟨(s.le 0).prop_of_iso (((pullbackColourMap hm i).commShiftIso (-1 : ℤ)).app X)
        (le_pullback ht i hs h₁.le)⟩
    have := s.isLE_of_shift ((pullbackColourMap hm i).obj X) (-1) (-1) 0
    exact (adj.homEquiv _ _).symm.injective ((s.zero _ (-1) 0).trans (s.zero _ (-1) 0).symm)

/-- **Compact approximation along a closed map.** -/
theorem exists_triangle_of_compact (hU : IsPerfectArtinStack U) (hV : IsPerfectArtinStack V)
    {Q : ColoursQCoh hm V}
    {q : G.obj ((pullbackColourMap hm i).obj (𝟙_ (ColoursQCoh hm V))) ⟶ Q⟦(1 : ℤ)⟧}
    {δ : Q⟦(1 : ℤ)⟧ ⟶ (𝟙_ (ColoursQCoh hm V))⟦(1 : ℤ)⟧}
    (h : Triangle.mk (adj.unit.app (𝟙_ (ColoursQCoh hm V))) q δ ∈ distTriang _) (hQ : t.le 0 Q)
    (hO : factorsFiniteSums.{u} _ Q) {M : ColoursQCoh hm U}
    (hM : factorsFiniteSums.{u} _ (G.obj M)) {m : ℤ} (hm' : s.le m M) (n : ℤ) :
    ∃ (A B : ColoursQCoh hm U) (f : A ⟶ M) (g : M ⟶ B) (γ : B ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk f g γ ∈ distTriang _ ∧ factorsFiniteSums.{u} _ A ∧ s.le n B := by
  have := reflectsIsomorphisms_pushforward hi adj
  have hG := isTExact_pushforward ht hs hi adj
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  let F := pullbackColourMap hm i
  let P : ObjectProperty (ColoursQCoh hm V) := fun A => factorsFiniteSums.{u} _ A ∧ t.le 0 A
  have : P.IsClosedUnderIsomorphisms := ⟨fun e h => ⟨(factorsFiniteSums.{u} _).prop_of_iso e h.1,
    (t.le 0).prop_of_iso e h.2⟩⟩
  obtain ⟨R, ⟨a⟩⟩ := exists_adjunction_underlyingPullback hm exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory exists_adjunction_baseChange i
    (underlyingQCat (qcohMonoidal hm U)).property (underlyingQCat (qcohMonoidal hm V)).property
    hU hV
  have hproj (A) : IsIso (adj.projectionMap A (F.obj (𝟙_ _))) :=
    isIso_projectionMap (C := qcohMonoidal hm V) (D := qcohMonoidal hm U)
      (isSymMonFunctor_pullback hm i) a
      (satisfiesProjectionFormula_pullback hm (fun R => isSymmetricMonoidal_modProj R)
        exists_isPresentable_moduleCategory isStableCategory_moduleCategory
        (fun R K hK => isCompatibleWithColimitsOfShape_modProj R K hK) exists_adjunction_baseChange
        i hU hV a) adj A (F.obj (𝟙_ _))
  have h₀ (N) (hN : P (G.obj N)) : s.IsLE N 0 := by
    rw [s.isLE_iff_isZero_truncGT_obj]
    have hz := hG.isZero_obj_truncGT N 0 ⟨hN.2⟩
    have : IsIso (G.map (0 : (s.truncGT 0).obj N ⟶ 0)) :=
      ⟨0, hz.eq_of_src _ _, (G.map_isZero (isZero_zero _)).eq_of_src _ _⟩
    have := isIso_of_reflects_iso (0 : (s.truncGT 0).obj N ⟶ 0) G
    exact (isZero_zero _).of_iso (asIso (0 : (s.truncGT 0).obj N ⟶ 0))
  have h₁ (A) (hA : P A) : factorsFiniteSums.{u} (ColoursQCoh hm U) (F.obj A) := by
    obtain ⟨A', ⟨_⟩⟩ := exists_exactPairing_of_factorsFiniteSums hV hA.1
    let _ := Functor.Monoidal.mapExactPairing F A A'
    exact factorsFiniteSums_of_exactPairing hU _ (F.obj A')
  have h₂ (A B) (hA : P A) (hB : P B) : P (A ⊗ B) := by
    obtain ⟨A', ⟨_⟩⟩ := exists_exactPairing_of_factorsFiniteSums hV hA.1
    obtain ⟨B', ⟨_⟩⟩ := exists_exactPairing_of_factorsFiniteSums hV hB.1
    exact ⟨factorsFiniteSums_of_exactPairing hV _ (B' ⊗ A'), le_tensor ht hA.2 hB.2⟩
  have h₃ : P (G.obj (M⟦m⟧)) :=
    have : s.IsLE M m := ⟨hm'⟩
    ⟨(factorsFiniteSums.{u} _).prop_of_iso ((G.commShiftIso m).app M).symm
      ((factorsFiniteSums.{u} _).le_shift m _ hM), (hG.isLE _ (s.isLE_shift M m m 0)).le⟩
  obtain ⟨A, B, f, g, γ, hT, hA, hB⟩ := MainEquivalence.exists_triangle_of_adjunction adj h h₂
    ⟨hO, hQ⟩ hproj s h₀ (factorsFiniteSums.{u} (ColoursQCoh hm U)) h₁ (m - n).toNat h₃
  have := s.isLE_shift B (-(m - n).toNat) (-m) (m - (m - n).toNat) (by lia)
  let e : M⟦m⟧⟦-m⟧ ≅ M := (shiftFunctorCompIsoId _ m (-m) (by lia)).app M
  let T := (Triangle.shiftFunctor _ (-m)).obj (Triangle.mk f g γ)
  refine ⟨A⟦-m⟧, B⟦-m⟧, T.mor₁ ≫ e.hom, e.inv ≫ T.mor₂, T.mor₃, isomorphic_distinguished T
    (Triangle.shift_distinguished _ hT (-m)) _ (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _)
      ?_ ?_ ?_), (factorsFiniteSums.{u} _).le_shift (-m) _ hA,
    (s.isLE_of_le _ (m - (m - n).toNat) n).le⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (T.mor₁ ≫ ·) e.hom_inv_id).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  · exact Category.comp_id _
  · exact ((congrArg (T.mor₃ ≫ ·) ((shiftFunctor _ (1 : ℤ)).map_id _)).trans
      (Category.comp_id _)).trans (Category.id_comp _).symm

end

end SatakeTheory.CoarseFunctor

end
