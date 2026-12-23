import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.ProductDetect
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ProductEquivalences
import Canon.Lemmas.SatakeTheory.Tori.Characters.SplitFamily

/-!
# Weights of sheaves along a map

Sheaves on `pt/𝔾ₘ × D` are the families of sheaves on `D` indexed by the weights: the twists of
pullback from `D` by the powers of a line bundle are fully faithful with orthogonal images that
generate.  This property of a map passes to composites, so it holds for products of such stacks.

## Main definitions

* `SatakeTheory.Tori.HasWeightsAlong p c`: sheaves split along twists of pullback along `p`.
* `SatakeTheory.Tori.HasWeights B c`: they do for the projections from products with `B`.

## Main results

* `SatakeTheory.Tori.HasWeightsAlong.comp`: composites;
* `SatakeTheory.Tori.HasWeights.prod`: products;
* `SatakeTheory.Tori.HasWeights.of_isPointwiseEquivalence`: equivalent stacks.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open Limits (IsZero HasZeroObject)

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {B B' D W Y : Prestack k} {L L' : Type*}

/-- Sheaves on `Y` **split into weights** along `p : Y ⟶ D`: they are split by the twists of
pullback along `p` by any sheaves of the classes `c l`. -/
def HasWeightsAlong (p : Y ⟶ D) (c : L → SheafClasses Y) : Prop :=
  ∀ o : L → sheafColours Y, (∀ l, toSkeleton (o l) = c l) →
    IsSplitFamily fun l => colourPullback p ⋙ tensorRight (o l)

/-- Sheaves on products with `B` split into weights along the other projection, by twists with
sheaves on `B` of the classes `c l`. -/
def HasWeights (B : Prestack k) (c : L → SheafClasses B) : Prop :=
  ∀ ⦃Y D : Prestack k⦄ (q : Y ⟶ B) (p : Y ⟶ D), IsPointwiseEquivalence (prod.lift q p) →
    HasWeightsAlong p fun l => pullbackClass q (c l)

/-- The class of the pullback of an object of the monoidal homotopy category. -/
theorem toSkeleton_colourPullback (f : W ⟶ Y) (A : sheafColours Y) :
    toSkeleton ((colourPullback f).obj A) = pullbackClass f (toSkeleton A) :=
  have := quasicategory_dgAlgebra k
  RK1.toSkeleton_pullbackColourMap (isCoCartesianFamily_moduleFamilyProj k) f A

/-- Pulling a twist back and twisting again is twisting the composite pullback. -/
theorem nonempty_comp_tensorRight_iso {f : W ⟶ Y} {p : Y ⟶ D} {a : sheafColours Y}
    {b c : sheafColours W} (h : toSkeleton c = pullbackClass f (toSkeleton a) * toSkeleton b) :
    Nonempty ((colourPullback p ⋙ tensorRight a) ⋙ colourPullback f ⋙ tensorRight b ≅
      colourPullback (f ≫ p) ⋙ tensorRight c) := by
  obtain ⟨e⟩ : Nonempty ((colourPullback f).obj a ⊗ b ≅ c) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
      rw [Skeleton.toSkeleton_tensorObj, h, toSkeleton_colourPullback])
  exact ⟨(Functor.associator _ _ _) ≪≫ Functor.isoWhiskerLeft _
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (Functor.Monoidal.commTensorRight (colourPullback f) a).symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (tensorRightTensor _ _).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (colourMapComp (isSymmetricMonoidalFunctor_pullback p)
      (isSymmetricMonoidalFunctor_pullback f) (isSymmetricMonoidalFunctor_pullback (f ≫ p))
      (pullback_comp f p).symm) _ ≪≫
    Functor.isoWhiskerLeft _ ((curriedTensor _).flip.mapIso e)⟩

/-- Every class of sheaves is that of an object of the monoidal homotopy category. -/
theorem exists_toSkeleton_eq (c : L → SheafClasses Y) :
    ∃ o : L → sheafColours Y, ∀ l, toSkeleton (o l) = c l :=
  ⟨fun l => (Quotient.exists_rep (c l)).choose, fun l => (Quotient.exists_rep (c l)).choose_spec⟩

/-- The monoidal homotopy categories of sheaves have a zero object. -/
theorem hasZeroObject_sheafColours (Y : Prestack k) : HasZeroObject (sheafColours Y) := by
  have := (isStableCategory_qcoh Y).quasicategory
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  obtain ⟨z, hz⟩ := hasZeroObject_hoFunctor (isStableCategory_qcoh Y).exists_zero
  exact (IsZero.of_full_of_faithful_of_isZero (toSheafColours Y).inv _
    (hz.of_iso ((toSheafColours Y).asEquivalence.unitIso.app z).symm)).hasZeroObject

/-- Pullback along a pointwise equivalence is an equivalence. -/
theorem isEquivalence_colourPullback {f : W ⟶ Y} (hf : IsPointwiseEquivalence f) :
    (colourPullback f).IsEquivalence := by
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_moduleFamily k
  have := (isStableCategory_qcoh Y).quasicategory
  have := (isStableCategory_qcoh W).quasicategory
  exact isEquivalence_colourMap (isSymmetricMonoidalFunctor_pullback f)
    (isEquivalence_underlying_pullback_of_fibrewise f hf)

namespace HasWeightsAlong

/-- Weights may be indexed by another set. -/
theorem reindex {p : Y ⟶ D} {c : L → SheafClasses Y} (hp : HasWeightsAlong p c) (e : L' ≃ L)
    {c' : L' → SheafClasses Y} (hc : ∀ l, c' l = c (e l)) : HasWeightsAlong p c' := fun o ho =>
  ((hp (fun l => o (e.symm l)) fun l => by rw [ho, hc, e.apply_symm_apply]).reindex e).of_iso
    fun l => ⟨eqToIso (by rw [e.symm_apply_apply])⟩

/-- **Weights along composites.** -/
theorem comp {f : W ⟶ Y} {p : Y ⟶ D} {b : L' → SheafClasses W} {c : L → SheafClasses Y}
    (hf : HasWeightsAlong f b) (hp : HasWeightsAlong p c) :
    HasWeightsAlong (f ≫ p) fun l : L × L' => pullbackClass f (c l.1) * b l.2 := fun o ho => by
  obtain ⟨x, hx⟩ := exists_toSkeleton_eq c
  obtain ⟨y, hy⟩ := exists_toSkeleton_eq b
  exact ((hp x hx).comp (hf y hy)).of_iso fun l =>
    nonempty_comp_tensorRight_iso (by rw [ho, hx, hy])

end HasWeightsAlong

/-- Along an equivalence there is a single weight. -/
theorem hasWeightsAlong_of_isPointwiseEquivalence [Unique L] {f : W ⟶ Y}
    (hf : IsPointwiseEquivalence f) : HasWeightsAlong f fun _ : L => 1 := fun o ho => by
  have := isEquivalence_colourPullback hf
  have := hasZeroObject_sheafColours W
  exact (isSplitFamily_of_isEquivalence (I := L) (colourPullback f)).of_iso fun l => by
    obtain ⟨e⟩ : Nonempty (o l ≅ 𝟙_ _) := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (ho l)
    exact ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _
      ((rightUnitorNatIso _).symm ≪≫ (curriedTensor _).flip.mapIso e.symm)⟩

namespace HasWeights

variable {c : L → SheafClasses B} {c' : L' → SheafClasses B'}

/-- Weights may be indexed by another set. -/
theorem reindex (hB : HasWeights B c) (e : L' ≃ L) {b : L' → SheafClasses B}
    (hb : ∀ l, b l = c (e l)) : HasWeights B b := fun _ _ q p h =>
  (hB q p h).reindex e fun l => congrArg (pullbackClass q) (hb l)

/-- **Equivalent stacks have the same weights.** -/
theorem of_isPointwiseEquivalence (hB : HasWeights B c) {e : B' ⟶ B}
    (he : IsPointwiseEquivalence e) : HasWeights B' fun l => pullbackClass e (c l) :=
  fun Y D q p h => by
    have h' : prod.lift (q ≫ e) p = prod.lift q p ≫ prod.map e (𝟙 D) := prod.hom_ext
      (by rw [Category.assoc, prod.map_fst, prod.lift_fst, ← Category.assoc, prod.lift_fst])
      (by rw [Category.assoc, prod.map_snd, prod.lift_snd, Category.comp_id, prod.lift_snd])
    simp only [pullbackClass_pullbackClass]
    exact hB (q ≫ e) p (h' ▸ h.comp (he.prodMap D))

/-- **Weights on products.** -/
theorem prod (hB : HasWeights B c) (hB' : HasWeights B' c') :
    HasWeights (Prestack.prod B B') fun l : L × L' =>
      pullbackClass (prod.fst B B') (c l.1) * pullbackClass (prod.snd B B') (c' l.2) :=
  fun Y D q p h => by
    let f : Y ⟶ Prestack.prod B' D := prod.lift (q ≫ prod.snd B B') p
    have h₁ := (hB _ f (h.lift_assoc)).comp
      (hB' (prod.fst B' D) (prod.snd B' D) (by
        rw [show prod.lift (prod.fst B' D) (prod.snd B' D) = 𝟙 _ from
          prod.hom_ext (by rw [prod.lift_fst, Category.id_comp])
            (by rw [prod.lift_snd, Category.id_comp])]
        exact isPointwiseEquivalence_id _))
    rw [prod.lift_snd] at h₁
    refine h₁.reindex (Equiv.prodComm L L') fun l => ?_
    rw [map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass, mul_comm,
      pullbackClass_pullbackClass, prod.lift_fst]
    rfl

end HasWeights

end SatakeTheory.Tori

end
