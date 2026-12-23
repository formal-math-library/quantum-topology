import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImageBaseChange
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PushedClasses

/-!
# Direct images of classes of sheaves

Up to isomorphism the direct image of a sheaf along a map of prestacks depends on the class of the
sheaf alone. Along the projection from a product with a perfect stack it changes base. Let `N` and
`N'` be dual crystals on the de Rham prestack of a smooth proper scheme. Maps to the homology of a
product with `N'` along this factor are maps from `N` to the direct image along the other one.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.2.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsImageClass`: direct images of classes.
* `SatakeTheory.MainEquivalence.IsImageClass.pullback`: base change.
* `SatakeTheory.MainEquivalence.nonempty_homEquiv_of_isPushedClass`: maps to homology.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial SSet DerivedGeometry InfinityCat
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Vanishing SatakeTheory.Tori

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {P S L B C Y T : Prestack k}

/-- The class `e` is the **direct image of the class `f`** along `p`: sheaves of these classes are
joined by a couniversal arrow from the pullback along `p`. -/
def IsImageClass (p : P ⟶ S) (f : SheafClasses P) (e : SheafClasses S) : Prop :=
  ∃ (F : sheafColours P) (E : sheafColours S) (ε : (colourPullback p).obj E ⟶ F),
    IsDirectImage p ε ∧ toSkeleton F = f ∧ toSkeleton E = e

/-- **Direct images along perfect stacks change base.** -/
theorem IsImageClass.pullback (hL : IsPerfectArtinStack L) (v : B ⟶ C)
    {f : SheafClasses (prod L C)} {e : SheafClasses C} (h : IsImageClass (prod.snd L C) f e) :
    IsImageClass (prod.snd L B) (pullbackClass (prod.map (𝟙 L) v) f) (pullbackClass v e) := by
  obtain ⟨F, E, ε, hε, rfl, rfl⟩ := h
  exact ⟨_, _, _, hε.pullImage hL v, toSkeleton_colourPullback _ _, toSkeleton_colourPullback _ _⟩

/-- **Maps to the homology along a proper factor** of a product with a crystal are maps from the
dual crystal to the direct image along the other factor. -/
theorem nonempty_homEquiv_of_isPushedClass [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {q : S ⟶ T} (hq : IsPerfectCover q)
    {Q : ColoursQCoh hm S} (hQ : IsInverseDualising Q) {A A' : ColoursQCoh hm S} [ExactPairing A' A]
    {N N' : ColoursQCoh hm T} {η : A ⟶ (pullbackColourMap hm q).obj N}
    (hη : (pullbackColourMap hm q).IsUniversalArrowTo η)
    {η' : A' ⊗ Q ⟶ (pullbackColourMap hm q).obj N'}
    (hη' : (pullbackColourMap hm q).IsUniversalArrowTo η') {f : SheafClasses (prod Y T)}
    {M B : sheafColours Y} {U D : sheafColours T}
    (hM : IsPushedClass (prod.fst Y T) (f * pullbackClass (prod.snd Y T) (toSkeleton N'))
      (toSkeleton M)) (hD : IsImageClass (prod.snd Y T) f (toSkeleton D))
    {c : SheafClasses (point k)} (hB : toSkeleton B = pullbackClass (toPoint Y) c)
    (hU : toSkeleton U = toSkeleton N * pullbackClass (toPoint T) c) :
    Nonempty ((B ⟶ M) ≃ (U ⟶ D)) := by
  obtain ⟨F, D', ε, hε, rfl, hD'⟩ := hD
  obtain ⟨d⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hD'
  have hZ : IsIso (prod.lift (prod.fst Y T) (prod.snd Y T)) := by
    have : prod.lift (prod.fst Y T) (prod.snd Y T) = 𝟙 _ :=
      prod.hom_ext ((prod.lift_fst _ _).trans (Category.id_comp _).symm)
        ((prod.lift_snd _ _).trans (Category.id_comp _).symm)
    rw [this]
    infer_instance
  obtain ⟨E, θ, hθ⟩ := exists_couniversal_of_isPerfectCover (P' := A') hq hη hZ F
  obtain ⟨ζ, hζ⟩ := hQ.exists_isUniversalArrowTo hq hη hη' hZ hθ
  let n : sheafColours T := N
  let n' : sheafColours T := N'
  have hM' : IsPushedClass (prod.fst Y T)
      (toSkeleton (F ⊗ (colourPullback (prod.snd Y T)).obj n')) (toSkeleton M) := by
    rwa [Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback]
  obtain ⟨ζ', hζ'⟩ := hM'.exists_isUniversalArrowTo
  obtain ⟨a⟩ := nonempty_iso_of_isUniversalArrowTo (Iso.refl _) hζ hζ'
  obtain ⟨j⟩ : Nonempty ((colourPullback (prod.fst Y T)).obj B ⊗
      (colourPullback (prod.snd Y T)).obj n ≅ (colourPullback (prod.snd Y T)).obj U) := by
    refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ?_
    rw [Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback, toSkeleton_colourPullback,
      toSkeleton_colourPullback, hB, hU, map_mul, pullbackClass_pullbackClass,
      pullbackClass_pullbackClass, mul_comm, toPoint_ext (prod.fst Y T ≫ toPoint Y)]
  exact ⟨a.symm.homToEquiv.trans ((Equiv.ofBijective _ (hθ B)).trans (j.homFromEquiv.trans
    ((Equiv.ofBijective _ (hε U)).symm.trans d.homToEquiv)))⟩

end SatakeTheory.MainEquivalence

end
