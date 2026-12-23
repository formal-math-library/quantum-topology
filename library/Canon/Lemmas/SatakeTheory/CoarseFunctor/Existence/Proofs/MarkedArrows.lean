import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.PowerParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.ProperPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.SupportedTwists
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.MarkedPoint
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.PrestackProducts

/-!
# Sheaves over finite subsets with marks, near a point

Let `x` be a point of a proper curve `X`.  Sheaves over the finite subsets of `X` that contain `x`
are sheaves over those with marks, by the left adjoint of pullback.  On tuples some of whose entries
are marked, the maps out of a sheaf from the point `x` of the marked entries only see the subsets
that contain `x`.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.exists_adjunction_markPoint`: the left adjoint.
* `SatakeTheory.CoarseFunctor.bijective_comp_spreadMarked`: maps on tuples.
* `SatakeTheory.CoarseFunctor.bijective_comp_map_value`: the same for values that are sheaves on
  tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsStatement Opposite

noncomputable section

namespace SatakeTheory

/-- The marks of a tuple are some of its entries. -/
theorem tupleMarked_tuple {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))
    {ι κ : Type u} [Finite κ] [Nonempty κ] (u : ι → κ) :
    tupleMarked X u ≫ markedRan.tuple X ι = tuplesDiagonal X u := by
  let δ : marks (algebraPoints X) κ ⟶ marks (algebraPoints X) ι := { app _ := ↾fun x => x ∘ u }
  have h : tuplesDiagonal X u ≫ (tuplesMarks X ι).hom =
      (tuplesMarks X κ).hom ≫ (functorDeRham k).map δ :=
    ObjectProperty.hom_ext _ (elementsToDeRham_naturality (tupleMarks X κ).hom
      (tupleMarks X ι).hom (tupleDiagonal X u) δ rfl)
  have e := (functorDeRham k).map_comp (marksRange X u)
    ((subsetsWithMarks (algebraPoints X) ι).ι ≫ FunctorToTypes.prod.snd)
  refine (Category.assoc _ _ _).trans ((congrArg ((tuplesMarks X κ).hom ≫ ·)
    ((reassoc_of% e) (tuplesMarks X ι).inv).symm).trans ?_)
  exact ((reassoc_of% h) (tuplesMarks X ι).inv).symm.trans
    ((congrArg (_ ≫ ·) (tuplesMarks X ι).hom_inv_id).trans (Category.comp_id _))

namespace CoarseFunctor

open FramedFamily

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (W : Prestack k) (ι : Type u) [Finite ι] [Nonempty ι] (x : (algebraPoints X).sections)

/-- **Sheaves over the subsets that contain a point** are sheaves over those with marks: pullback
has a left adjoint, and pulled back it is the identity. -/
theorem exists_adjunction_markPoint :
    ∃ (L : qcohHo.obj (op ((spreads X W).obj (all x).obj)) ⥤ qcohHo.obj (op (markedSpread X W ι)))
      (adj : L ⊣ sheafPullback (markPoint W ι x)),
        ∀ M, IsIso ((sheafPullback (markPoint W ι x)).map (adj.counit.app M)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  have hx := leftFibrations_toTuples X (constantPoint ι x)
  have : Mono (constantPoint ι x).hom.left := by
    have : Mono ((constantPoint ι x).hom.left ≫ (tuplesDeRham X ι).obj.hom) := by
      rw [Over.w]
      exact inferInstanceAs (Mono (𝟙 _))
    exact mono_of_mono _ (tuplesDeRham X ι).obj.hom
  have sq := isPullback_markPoint W ι x
  have hp := (isUniversallyLeftAdjointable_toTuples X (constantPoint ι x)).of_isPullback hx sq.flip
  have hp' := MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq.flip hx
  have : Mono (markPoint W ι x).hom.left :=
    MorphismProperty.of_isPullback (P := .monomorphisms _) sq.flip ‹_›
  have := isRightAdjoint_sheafPullback _
    (isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hp)
  exact ⟨_, Adjunction.ofIsRightAdjoint _, isIso_map_counit_of_mono hp hp' _⟩

variable {W ι x} {κ : Type u} [Finite κ] [Nonempty κ] (u : ι → κ)

/-- **Maps out of a sheaf from a point** on tuples with marks only see the subsets that contain this
point. -/
theorem bijective_comp_spreadMarked {F : sheafColours (Prestack.point k)}
    {E : sheafColours (tuplesDeRham X ι)} {η : F ⟶ (colourPullback (constantPoint ι x)).obj E}
    (hη : (colourPullback (constantPoint ι x)).IsUniversalArrowTo η)
    {T : qcohHo.obj (op (spreadPrestack X W κ))} {n : SheafClasses (spreadPrestack X W κ)}
    (hT : toSkeleton ((toSheafColours _).obj T) =
      n * pullbackClass (spreadProj X W κ ≫ tuplesDiagonal X u) (toSkeleton E))
    {N M : qcohHo.obj (op (markedSpread X W ι))} (c : N ⟶ M)
    [IsIso ((sheafPullback (markPoint W ι x)).map c)] :
    Function.Bijective fun g : T ⟶ (sheafPullback (spreadMarked X W u)).obj N =>
      g ≫ (sheafPullback (spreadMarked X W u)).map c := by
  let r := spreadProj X W κ ≫ tuplesDiagonal X u
  have hx := leftFibrations_toTuples X (constantPoint ι x)
  have w : (strictPullback.fst r _ hx ≫ spreadMarked X W u) ≫ markedSpread.toRan X W ι ≫
      markedRan.tuple X ι = strictPullback.snd r _ hx ≫ constantPoint ι x := by
    rw [← strictPullback.condition, Category.assoc, ← Category.assoc (spreadMarked X W u),
      spreadMarked, markedSpread.lift_toRan, Category.assoc, tupleMarked_tuple]
  obtain ⟨g, hg, -⟩ := exists_hom_of_isPullback (isPullback_markPoint W ι x) _ _ w
  have : IsIso ((sheafPullback (strictPullback.fst r _ hx)).map
      ((sheafPullback (spreadMarked X W u)).map c)) := by
    have h : IsIso ((sheafPullback (markPoint W ι x) ⋙ sheafPullback g).map c) :=
      inferInstanceAs (IsIso ((sheafPullback g).map _))
    rw [sheafPullback_square hg] at h
    exact h
  exact bijective_comp_of_isIso_sheafPullback (isUniversallyLeftAdjointable_toTuples X _) hx
    (strictPullback.isPullback_points r _ hx).flip hη hT _

open SSet Simplicial SSet.Truncated InfinityCat in
/-- **Maps out of a sheaf from a point**, for values `V` of sheaves with marks that are restrictions
to tuples, up to an equivalence `E`. -/
theorem bijective_comp_map_value {C : SSet.{u + 1}}
    {E : (QCoh (spreadPrestack X W κ) : SSet.{u + 1}) ⟶ C} (hE : IsEquivalence E)
    {V : (QCoh (markedSpread X W ι) : SSet.{u + 1}) ⟶ C}
    (hV : V = underlyingPullback (spreadMarked X W u) ≫ E) {F : sheafColours (Prestack.point k)}
    {A : sheafColours (tuplesDeRham X ι)} {η : F ⟶ (colourPullback (constantPoint ι x)).obj A}
    (hη : (colourPullback (constantPoint ι x)).IsUniversalArrowTo η)
    {T : (QCoh (spreadPrestack X W κ) : SSet.{u + 1}) _⦋0⦌}
    {n : SheafClasses (spreadPrestack X W κ)}
    (hT : sheafClass T = n * pullbackClass (spreadProj X W κ ≫ tuplesDiagonal X u) (toSkeleton A))
    {t : C _⦋0⦌} (i : hoObj t ≅ hoObj (E.app _ T))
    {N M : (QCoh (markedSpread X W ι) : SSet.{u + 1}) _⦋0⦌} (c : Edge N M)
    (hc : IsIso ((sheafPullback (markPoint W ι x)).map (HomotopyCategory.homMk c.toTruncated))) :
    Function.Bijective fun g : hoObj t ⟶ hoObj (V.app _ N) =>
      g ≫ HomotopyCategory.homMk (c.map V).toTruncated := by
  subst hV
  have := isEquivalence_hoFunctor_map hE
  have h := Functor.FullyFaithful.ofFullyFaithful (hoFunctor.map E).toFunctor
  exact (h.bijective_comp_iff i _).2
    (bijective_comp_spreadMarked u hη hT (HomotopyCategory.homMk c.toTruncated))

end CoarseFunctor

end SatakeTheory

end
