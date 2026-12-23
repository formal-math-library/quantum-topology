import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.Descent.RightLimit
import Canon.Lemmas.InfinityCat.Monadicity.TopDelta
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalBaseChange
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.VertexSubcomplex
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Monadicity.Comonadic

/-!
# The coaugmentation on coCartesian sections

Evaluation of the coCartesian sections over the orders with a marked greatest element at the
order with one element is an equivalence with `C⁰`, and through it and the evaluation at `[-1]`
the restriction to these sections is the coaugmentation `G`.  So the split objects of the
restriction have preserved realisations, or totalisations, when those of `G` do, and the
restriction is conservative when `G` is (Lurie, *Higher algebra*, proof of Corollary 4.7.5.3).
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

section Transfer

variable {A A' C C' : SSet.{u}} [Quasicategory A] [Quasicategory A'] [Quasicategory C]
  [Quasicategory C'] {G : C ⟶ C'} {res : A ⟶ A'} {e : A ⟶ C} {b : A' ⟶ C'}

omit [Quasicategory A'] in
/-- Preserved realisations of split objects pass along a square with equivalences as sides. -/
theorem hasPreservedRealization_of_square (he : IsEquivalence e) (hb : IsEquivalence b)
    (h : AreNaturallyEquivalent (e ≫ G) (res ≫ b))
    (hG : ∀ V : SimplicialObjectIn C, IsGSplit G V → HasPreservedRealization G V)
    (V : SimplicialObjectIn A) (hV : IsGSplit res V) : HasPreservedRealization res V := by
  obtain ⟨W, hW⟩ := hV
  obtain ⟨k, x, hk₀, hk, hkb⟩ := hasPreservedRealization_of_isEquivalence he h hG V
    ⟨W ≫ b, (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ b) hW).trans (Category.assoc _ _ _))⟩
  refine ⟨k, x, hk₀, hk, (hb.isColimitCocone_comp_iff ?_).1 ?_⟩
  · rw [← Category.assoc, hk.1, const_comp]
  · rw [Category.assoc]
    exact hkb

/-- Preserved totalisations of split objects pass along a square with equivalences as sides. -/
theorem hasPreservedTotalization_of_square (he : IsEquivalence e) (hb : IsEquivalence b)
    (h : AreNaturallyEquivalent (e ≫ G) (res ≫ b))
    (hG : ∀ V : CosimplicialObjectIn C, IsFSplit G V → HasPreservedTotalization G V)
    (V : CosimplicialObjectIn A) (hV : IsFSplit res V) : HasPreservedTotalization res V := by
  have : Quasicategory A.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory A'.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory C'.op := SSet.JoyalHorn.quasicategory_op
  refine (hasPreservedTotalization_iff_opposite res V).2
    (hasPreservedRealization_of_square he.op hb.op (G := opFunctor.map G) ?_ (fun W hW => ?_) _
      ((isGSplit_opSimplicialObject_iff res V).2 hV))
  · rw [← Functor.map_comp, ← Functor.map_comp]
    exact h.op.symm
  · obtain ⟨W, rfl⟩ := opSimplicialObject_surjective W
    exact (hasPreservedTotalization_iff_opposite G W).1
      (hG W ((isGSplit_opSimplicialObject_iff G W).1 hW))

omit [Quasicategory A'] [Quasicategory C] in
/-- Conservativity passes along a square with equivalences as sides. -/
theorem isConservative_of_square (he : IsEquivalence e)
    (h : AreNaturallyEquivalent (e ≫ G) (res ≫ b)) (hG : IsConservative G) : IsConservative res :=
  fun _ _ a ha => he.isInvertibleEdge_of_map a (hG _ (isInvertibleEdge_of_edge_eq
    (f := a.map (e ≫ G)) rfl ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent h a).2
      (isInvertibleEdge_of_edge_eq (f := a.map (res ≫ b)) rfl (ha.map b)))))

end Transfer

end SatakeTheory.RankOne.InfinityCat
