import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.NoPositions

/-!
# Modules without colours in the family over the sources of a map of colours

A module without colours has exactly one preimage of its colours under a map of colours.  So over
operators without colours the family over the sources of such a map is the automorphic family.

## Main results

* `SatakeTheory.existsUnique_satakeFamily_lift`: the preimage.
* `SatakeTheory.isPullback_satakeFamily`: the two families.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {W : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X W)
  {Y : FactorisationOperad.{u + 1}} (hY : (FactorisationOperad.toFinPtd.obj Y).card = 0)

include hS hY

/-- **Objects without colours lift in exactly one way** to the family over the sources of a map of
colours. -/
theorem existsUnique_satakeFamily_lift {K : SSet.{u + 1}}
    {f : K ⟶ (globalAutomorphicFamily χ hχ : SSet.{u + 1})}
    (hf : f ≫ globalAutomorphicFamily.proj χ hχ ≫ nerveMap HeckeActionOperad.algebraPart =
      SSet.const (ComposableArrows.mk₀ Y)) :
    ∃! f' : K ⟶ satakeFamily hχ S, f' ≫ pullback.fst _ _ = f := by
  obtain ⟨v, hv⟩ : ∃ v : (representationFamily X W) _⦋0⦌,
      (representationFamily.proj X W).app _ v = ComposableArrows.mk₀ Y :=
    exists_proj_eq_of_card_eq_zero _ _ _ hY
  have hsq : f ≫ globalAutomorphicFamily.keepColours χ hχ = SSet.const v ≫ S := by
    rw [← cancel_mono (automorphicFamily k H X).ι]
    refine hom_ext_of_card_eq_zero _ _ _ hY ?_ ?_
    · rw [← hf, ← globalAutomorphicFamily.keepColours_proj]
      rfl
    · refine Eq.trans ?_ ((const_comp v (representationFamily.proj X W)).trans (congrArg _ hv))
      rw [← hS]
      rfl
  refine ⟨pullback.lift f (SSet.const v) hsq, pullback.lift_fst _ _ _, fun g hg => ?_⟩
  refine pullback.hom_ext (hg.trans (pullback.lift_fst _ _ _).symm) ?_
  rw [pullback.lift_snd]
  refine hom_ext_of_card_eq_zero _ _ _ hY ?_ ((const_comp _ _).trans (congrArg _ hv))
  have h : pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S ≫
      representationFamily.proj X W = pullback.fst _ _ ≫
        globalAutomorphicFamily.proj χ hχ ≫ nerveMap HeckeActionOperad.algebraPart := by
    rw [← hS, ← pullback.condition_assoc, globalAutomorphicFamily.keepColours_proj]
  exact (Category.assoc _ _ _).trans ((g ≫= h).trans (((reassoc_of% hg) _).trans hf))

/-- **Over operators without colours** the family over the sources of a map of colours is the
automorphic family. -/
theorem isPullback_satakeFamily {P T : SSet.{u + 1}} {a : P ⟶ satakeFamily hχ S} {b : P ⟶ T}
    {t : T ⟶ nerve HeckeActionOperad.{u + 1}} (s : IsPullback a b (satakeFamily.proj hχ S) t)
    (ht : t ≫ nerveMap HeckeActionOperad.algebraPart = SSet.const (ComposableArrows.mk₀ Y)) :
    IsPullback (a ≫ pullback.fst _ _) b (globalAutomorphicFamily.proj χ hχ) t := by
  have h (c : PullbackCone (globalAutomorphicFamily.proj χ hχ) t) :
      ∃! f : c.pt ⟶ satakeFamily hχ S, f ≫ pullback.fst _ _ = c.fst :=
    existsUnique_satakeFamily_lift hS hY (by rw [c.condition_assoc, ht]; exact comp_const _ _)
  choose f hf hf' using h
  have hft (c) : f c ≫ satakeFamily.proj hχ S = c.snd ≫ t :=
    ((reassoc_of% hf c) _).trans c.condition
  refine ⟨⟨(Category.assoc _ _ _).trans s.w⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c => s.lift (f c) c.snd (hft c)) (fun c => ?_) (fun c => s.lift_snd _ _ _)
      fun c m h₁ h₂ => s.hom_ext ?_ (h₂.trans (s.lift_snd _ _ _).symm)⟩⟩
  · rw [s.lift_fst_assoc, hf]
  · rw [s.lift_fst]
    exact hf' c _ ((Category.assoc _ _ _).trans h₁)

end SatakeTheory
