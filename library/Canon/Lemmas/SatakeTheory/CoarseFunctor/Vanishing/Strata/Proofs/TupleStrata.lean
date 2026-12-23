import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.CoveredTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.DiagonalStrata
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.StrataExtensions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.TupleDegrees
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Generation
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses

/-!
# The t-structure by strata of crystals on tuples of points

Let `X` be a smooth proper curve.  The tuples of points of `X` indexed by a finite set are
stratified by which points coincide.  The crystals on the tuples that are connective on every
stratum are the connective part of a t-structure.  A crystal is in degrees at least one for it if
its restriction to every diagonal is so for the usual t-structure, that is, receives no maps from
connective crystals.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isUniversalArrowTo_tuplesDiagonal`: push-forward from a diagonal.
* `SatakeTheory.CoarseFunctor.isZero_of_tuplesDiagonal`: detection of zero crystals.
* `SatakeTheory.CoarseFunctor.exists_tStructure_tuplesStrata`: the t-structure.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat InfinityFoundations LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori
open CategoryTheory.Triangulated (TStructure)
open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {J K : Type u}
  [Fintype J] [IsProper X.hom]

/-- **Push-forward from a diagonal** of the tuples of points: it exists, and that of a connective
crystal is connective on the strata. -/
theorem exists_isUniversalArrowTo_tuplesDiagonal {f : J → K} (hf : Function.Surjective f)
    (M : qcohHo.obj (op (tuplesDeRham X K))) :
    ∃ (Z : qcohHo.obj (op (tuplesDeRham X J)))
      (a : M ⟶ (sheafPullback (tuplesDiagonal X f)).obj Z),
      (sheafPullback (tuplesDiagonal X f)).IsUniversalArrowTo a ∧
        (connectiveHo _ M → strataConnective (𝟙 _) Z) := by
  obtain ⟨e, he⟩ := exists_iso_constantOn (X := X) hf
  have := isEquivalence_sheafPullback_of_isIso e.hom
  have h := (congrArg sheafPullback he.symm).trans (sheafPullback_comp _ _)
  obtain ⟨Z, hZ, ⟨i⟩⟩ := exists_acyclicOver_restrictTo_iso (tuplesToPower X J)
    (cutOut_constantOn (Setoid.ker f)) ((sheafPullback e.hom).objPreimage M)
  let j : (sheafPullback (tuplesDiagonal X f)).obj Z ≅ M :=
    eqToIso (congrArg (fun F : _ ⥤ _ => F.obj Z) h) ≪≫ (sheafPullback e.hom).mapIso i ≪≫
      (sheafPullback e.hom).objObjPreimageIso M
  refine ⟨Z, j.inv, fun G => j.symm.homFromEquiv.symm.bijective.comp ?_,
    fun hM L g hg T s t ht => ?_⟩
  · have hr := hZ.bijective_map (cutOut_constantOn (Setoid.ker f)) G
    rw [h]
    exact ((Functor.FullyFaithful.ofFullyFaithful (sheafPullback e.hom)).map_bijective _ _).comp hr
  · by_cases hle : Setoid.ker f ≤ Setoid.ker g
    · let h' : K → L := g ∘ Function.surjInv hf
      have hh : h' ∘ f = g := funext fun i => hle (Function.surjInv_eq hf (f i))
      let d := t ≫ distinctInclusion X L ≫ tuplesDiagonal X h'
      have hs : s = d ≫ tuplesDiagonal X f := by
        rw [Category.assoc, Category.assoc, ← tuplesDiagonal_comp, hh, ht, Category.comp_id]
      have h₁ := connectiveHo_pullback d ((connectiveHo _).prop_of_iso j.symm hM)
      exact (congrArg (fun F : _ ⥤ _ => connectiveHo T (F.obj Z)) ((congrArg sheafPullback hs).trans
        (sheafPullback_comp _ _))).mpr h₁
    · have hs : s = t ≫ distinctInclusion X L ≫ tuplesDiagonal X g :=
        ((Category.comp_id s).symm.trans ht.symm)
      refine connectiveHo_of_isZero ((isZero_iff_forall_homologyVanishes _).2 fun y n =>
        hZ.sheafPullback_obj s y ?_ n)
      subst hs
      exact tuplesDiagonal_mem_avoidingOn hle ((vertex_mem_fullSubcomplex_iff _).1
        ((Hom.points t).app _ y.1.1).2)

variable [SmoothOfRelativeDimension 1 X.hom]

/-- **Crystals that are connective on the strata** are detected by connective crystals on the
diagonals. -/
theorem isZero_of_tuplesDiagonal {Z : qcohHo.obj (op (tuplesDeRham X J))}
    (hZ : strataConnective (𝟙 _) Z) (h : ∀ (r : Setoid J) N, connectiveHo _ N →
      Subsingleton (N ⟶ (sheafPullback (tuplesDiagonal X (Quotient.mk r))).obj Z)) : IsZero Z := by
  have : Finite (Setoid J) := Finite.of_injective (fun r : Setoid J => r.r)
    fun _ _ h => Setoid.ext fun i j => iff_of_eq (congrFun₂ h i j)
  have := Finite.to_wellFoundedGT (α := Setoid J)
  have key (r : Setoid J) :
      IsZero ((sheafPullback (tuplesDiagonal X (Quotient.mk r : J → Quotient r))).obj Z) := by
    induction r using WellFoundedGT.induction with | ind r ih => ?_
    have := Fintype.ofFinite (Quotient r)
    let d := tuplesDiagonal X (Quotient.mk r : J → Quotient r)
    let W := (sheafPullback d).obj Z
    have hS (s : Setoid (Quotient r)) (hs : ⊥ < s) : IsZero ((restrictTo
        (𝟙 _ ≫ tuplesToPower X (Quotient r)) (cutOut_constantOn s)).obj W) := by
      let g : J → Quotient s := Quotient.mk s ∘ Quotient.mk r
      let c : Quotient (Setoid.ker g) → Quotient s := Quotient.lift g fun _ _ h => h
      have hr : r < Setoid.ker g := ⟨fun _ _ hij => congrArg (Quotient.mk s) (Quotient.sound hij),
        fun hle => hs.not_ge fun a b hab => Quotient.inductionOn₂ a b (fun i j hij =>
          Quotient.sound (hle (Quotient.sound hij))) hab⟩
      have e : sheafPullback d ⋙ sheafPullback (tuplesDiagonal X (Quotient.mk s)) =
          sheafPullback (tuplesDiagonal X (Quotient.mk (Setoid.ker g))) ⋙
            sheafPullback (tuplesDiagonal X c) := by
        rw [← sheafPullback_comp, ← sheafPullback_comp, ← tuplesDiagonal_comp,
          ← tuplesDiagonal_comp]
        rfl
      obtain ⟨E, hE, hE'⟩ := exists_sheafPullback_tuplesDiagonal_eq (X := X) s
      refine (congrArg (fun t => IsZero ((restrictTo t (cutOut_constantOn s)).obj W))
        (Category.id_comp (tuplesToPower X (Quotient r)))).mpr ?_
      refine IsZero.of_full_of_faithful_of_isZero E _ ?_
      refine (congrArg (fun F : _ ⥤ _ => IsZero (F.obj W)) hE').mp
        ((congrArg (fun F : _ ⥤ _ => IsZero (F.obj Z)) e).mpr ?_)
      exact isZero_sheafPullback (tuplesDiagonal X c) (ih _ hr)
    obtain ⟨_, _, _, _, _, _, -, _, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
    obtain ⟨R, -, adj, hR, hR'⟩ := exists_pushforward_distinct_preimage
      (𝟙 (tuplesDeRham X (Quotient r)))
    have h₁ := @isIso_unit_of_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ adj hR hR' _ _ W
      fun K f hK => eq_zero_of_isZero_distinct _ hψ hS hK f
    have hj := hZ (f := (Quotient.mk r : J → Quotient r)) Quotient.mk_surjective
      (distinctInclusion X (Quotient r) ≫ d) (𝟙 _) (by rw [Category.id_comp, Category.comp_id])
    rw [sheafPullback_comp] at hj
    have haff := isAffineMorphism_dgPointsMap_distinct_preimage
      (𝟙 (tuplesDeRham X (Quotient r)))
    have h₂ := connectiveHo_of_couniversal (leftFibrations_dgPointsMap_subprestackMap _ _) haff
      (a := adj.counit.app _) (fun N => (adj.homEquiv N _).symm.bijective) hj
    have := h r W ((connectiveHo _).prop_of_iso (asIso (adj.unit.app W)).symm h₂)
    have hD := isStableCategory_qcoh (tuplesDeRham X (Quotient r))
    have := hD.quasicategory
    have hz := isZero_zero (qcohHo.obj (op (tuplesDeRham X (Quotient r))))
    exact hz.of_iso ⟨hz.from_ W, hz.to_ W, Subsingleton.elim _ _, hz.eq_of_src _ _⟩
  let o : Quotient (⊥ : Setoid J) → J := Quotient.out
  have ho : o ∘ Quotient.mk (⊥ : Setoid J) = id := funext fun i => Quotient.mk_out (s := ⊥) i
  have e : sheafPullback (tuplesDiagonal X (Quotient.mk (⊥ : Setoid J))) ⋙
      sheafPullback (tuplesDiagonal X o) = 𝟭 _ := by
    rw [← sheafPullback_comp, ← tuplesDiagonal_comp, ho, tuplesDiagonal_id, sheafPullback_id]
  have h₀ := isZero_sheafPullback (tuplesDiagonal X o) (key ⊥)
  exact (congrArg (fun F : _ ⥤ _ => IsZero (F.obj Z)) e).mp h₀

variable (X J) in
/-- **The t-structure of crystals that are connective on the strata.** -/
theorem exists_tStructure_tuplesStrata :
    ∃ s : TStructure (StableHomotopy (isStableCategory_qcoh (tuplesDeRham X J))),
      (∀ Z, s.le 0 Z ↔ strataConnective (𝟙 _) Z) ∧
        ∀ Z : qcohHo.obj (op (tuplesDeRham X J)), s.ge 1 Z ↔ ∀ (r : Setoid J) N, connectiveHo _ N →
          Subsingleton (N ⟶ (sheafPullback (tuplesDiagonal X (Quotient.mk r))).obj Z) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have := (isStableCategory_qcoh (tuplesDeRham X J)).quasicategory
  have hC : HasCoproducts.{u} (hoFunctor.obj (QCoh (tuplesDeRham X J) : SSet.{u + 1})) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (tuplesDeRham X J))) := hC
  choose t I h h₁ h₂ h₃ using fun r : Setoid J => exists_tStructure_tuples X (Quotient r)
  choose R hR hR' hR'' using fun r : Setoid J =>
    exists_isTriangulated_sheafPullback (tuplesDiagonal X (Quotient.mk r))
  choose c c' using hR'
  have hU (r : Setoid J)
      (M : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Quotient r)))) :
      ∃ (Z : _) (a : M ⟶ (R r).obj Z), (R r).IsUniversalArrowTo a ∧
        (connectiveHo _ M → strataConnective (𝟙 _) Z) := by
    rw [hR]
    exact exists_isUniversalArrowTo_tuplesDiagonal Quotient.mk_surjective M
  have (r : Setoid J) : (R r).IsRightAdjoint := Functor.IsUniversalArrowTo.isRightAdjoint
    fun M => let ⟨Z, a, ha, _⟩ := hU r M; ⟨Z, a, ha⟩
  have (r : Setoid J) := hR'' r (ULift.{u} ℕ)
  have (r : Setoid J) (i : I r) := (h₃ r i).1
  have (r : Setoid J) (i : I r) := (h₃ r i).2
  have H (r : Setoid J) (N : qcohHo.obj (op (tuplesDeRham X (Quotient r)))) : (t r).ge 1 N ↔
      ∀ M, connectiveHo _ M → Subsingleton (M ⟶ N) := by
    refine ⟨fun h M hM => ⟨fun f g => ?_⟩, fun h => ?_⟩
    · exact ((t r).zero' f ((h₁ r M).2 hM) h).trans ((t r).zero' g ((h₁ r M).2 hM) h).symm
    · exact (((t r).isGE_iff_orthogonal 0 1 rfl N).2 fun M f hM =>
        (h M ((h₁ r M).1 hM.le)).allEq _ _).ge
  let A : ObjectProperty (StableHomotopy (isStableCategory_qcoh (tuplesDeRham X J))) :=
    strataConnective (𝟙 (tuplesDeRham X J))
  have : A.IsClosedUnderIsomorphisms := isClosedUnderIsomorphisms_strataConnective
  have : A.IsTriangulatedClosed₂ := isTriangulatedClosed₂_strataConnective
  have (K : Type u) : A.IsClosedUnderColimitsOfShape (Discrete K) :=
    isClosedUnderColimitsOfShape_strataConnective K
  have hL (r : Setoid J) (M : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Quotient r))))
      (hM : (t r).le 0 M) : A ((R r).leftAdjoint.obj M) := by
    obtain ⟨Z, a, ha, hZ⟩ := hU r M
    have := ((Adjunction.ofIsRightAdjoint (R r)).isUniversalArrowTo_iff a).1 ha
    exact A.prop_of_iso (@asIso _ _ _ _ _ this).symm (hZ ((h₁ r M).1 hM))
  have key := exists_tStructure_of_adjunctions.{u} t (fun r => Adjunction.ofIsRightAdjoint (R r)) h₂
    (A := A) (fun Z hZ => strataConnective_shift hZ) hL
  obtain ⟨s, hs, hs'⟩ := key fun Z hZ h => isZero_of_tuplesDiagonal hZ fun r => by
    have := (H r _).1 (h r)
    rwa [hR] at this
  refine ⟨s, hs, fun Z => (hs' Z).trans (forall_congr' fun r => ?_)⟩
  rw [hR]
  exact H r _

end SatakeTheory.CoarseFunctor

end
