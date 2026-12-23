import Canon.Lemmas.FurtherTheory.TStructure.Degrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.AtlasBound

/-!
# Sheaves bounded below on stacks affine over another

Pushforward along an affine map does not lower degrees and detects isomorphisms, so a sheaf is
bounded below as soon as its pushforward is. If on a perfect Artin stack `Y` every sheaf that the
compact sheaves see as bounded below is bounded below, then so it is on every perfect Artin stack
affine over `Y`.

## Main results

* `SatakeTheory.CoarseFunctor.isEventuallyCoconnective_of_affinePushforward`

-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  CategoryTheory.Triangulated.CompactThick
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {T Y : Prestack k}

/-- The connective sheaves on an Artin stack are the connective part of a t-structure. -/
theorem isTStructure_connectiveSheaves (hY : IsArtinStack Y) :
    IsTStructure (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y)
      (rightOrthogonal (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y)) := by
  obtain ⟨P, Q, hPQ, hP⟩ := exists_isTStructure_eq_atlas (isEquivalence_toAnimated k)
    (isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack Y hY)
  exact isTStructure_connectiveSheaves_rightOrthogonal hY hPQ fun ι _ v hv => (hP ι v hv).1

/-- **A sheaf with bounded below pushforward along an affine map** is bounded below. -/
theorem isEventuallyCoconnective_of_affinePushforward (hT : IsArtinStack T) (hY : IsArtinStack Y)
    {g : T ⟶ Y} (hg : IsAffineMorphism (Hom.points g)) {R : qcohHo.obj (op T) ⥤ qcohHo.obj (op Y)}
    (adj : sheafPullback g ⊣ R) {M : (QCoh T : SSet.{u + 1}) _⦋0⦌}
    (h : IsEventuallyCoconnective (connectiveSheaves Y) (R.obj (hoObj M)).as.as) :
    IsEventuallyCoconnective (connectiveSheaves T) M := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨S, a, _, hS⟩ := exists_adjunction_of_isAffineMorphism hg
  have tT := isTStructure_connectiveSheaves hT
  have := (isStableCategory_qcoh T).quasicategory
  refine ⟨n, (DerivedFoundations.mem_coconnectiveUpTo_iff tT n _).2 fun x hx => ?_⟩
  obtain ⟨y, hy, f, hf⟩ := FurtherTheory.exists_coreflection tT (n + 1) M
  have h₁ (K : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
      (hK : K ∈ connectiveFrom (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y) (n + 1)) :
      Subsingleton (hoObj K ⟶ S.obj (hoObj y)) := by
    refine (a.homEquiv (hoObj K) (hoObj y)).subsingleton_congr.1 ?_
    refine (Equiv.ofBijective _ (hf ((underlyingPullback g).app _ K) ?_)).subsingleton_congr.2 ?_
    · refine mem_connectiveFrom_connectiveSheaves_iff.2 fun y b m hm => ?_
      exact (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes m)
        (valueTuple_pullback g K _)).mpr
          (fun b => mem_connectiveFrom_connectiveSheaves_iff.1 hK _ b m hm) b
    · exact (adj.homEquiv (hoObj K) (hoObj M)).subsingleton_congr.2
        ((DerivedFoundations.mem_coconnectiveUpTo_iff (isTStructure_connectiveSheaves hY) n _).1
          hn K hK)
  have h₂ : Subsingleton (S.obj (hoObj y) ⟶ S.obj (hoObj y)) := h₁ _ (hS _ y hy)
  obtain ⟨z, hz⟩ : HasZeroObject (qcohHo.obj (op T)) :=
    hasZeroObject_hoFunctor (C := (QCoh T : SSet.{u + 1})) (isStableCategory_qcoh _).exists_zero
  have : IsIso (S.map (hz.from_ (hoObj y))) := ⟨S.map (hz.to_ _), Subsingleton.elim _ _,
    (S.map_comp _ _).symm.trans ((congrArg S.map (hz.eq_of_src _ _)).trans (S.map_id z))⟩
  have : IsIso (hz.from_ (hoObj y)) := isIso_of_reflects_iso _ S
  exact (Equiv.ofBijective _ (hf x hx)).subsingleton_congr.1
    ⟨fun a b => (hz.of_iso (asIso (hz.from_ (hoObj y)))).eq_of_tgt a b⟩

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  hasCoproductsColours

end SatakeTheory.CoarseFunctor

end
