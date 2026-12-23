import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ActedTorusStep
import Canon.Lemmas.MainEquivalence.LinearFunctions.Detection
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.Restriction
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.BaseChangedCounits

/-!
# Linear functions on a cover

Let `V ⟶ Y` be an affine map of prestacks.  Its functions, as a sheaf on `Y`, restrict to the
functions of its base changes.  They are the symmetric algebra of a sheaf if they are so after base
change to prestacks over `Y` whose inverse images detect isomorphisms.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.

## Main results

* `MainEquivalence.bijective_map_restrictFunctions`: functions after base change.
* `MainEquivalence.isSymmetricAlgebra_of_cover`: symmetric algebras are detected on a cover.
-/

universe u

open CategoryTheory MonoidalCategory Limits DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral SatakeTheory SatakeTheory.MainEquivalence Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

section Restriction

variable {R P T W Z : Prestack k} {g : R ⟶ P}

/-- **Functions after base change** of an affine left fibration. -/
theorem bijective_map_restrictFunctions (hg : SSet.leftFibrations (Hom.points g))
    (ha : IsAffineMorphism (Hom.points g)) {t : T ⟶ P} {w : W ⟶ T} {q : W ⟶ R}
    (sq : IsPullback (Hom.points q) (Hom.points w) (Hom.points g) (Hom.points t))
    (h : q ≫ g = w ≫ t) {b : sheafColours P} {β : (colourPullback g).obj b ⟶ 𝟙_ _}
    (hβ : ∀ N, Function.Bijective fun φ : N ⟶ b => (colourPullback g).map φ ≫ β)
    (N : sheafColours T) : Function.Bijective fun φ : N ⟶ (colourPullback t).obj b =>
      (colourPullback w).map φ ≫ restrictFunctions h β := by
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    ((Functor.Monoidal.εIso (colourPullback q)).symm.homToEquiv.bijective.comp
      (isCounit_baseChange hg ha h sq hβ N))
  simp [restrictFunctions, pulledArrow]

/-- Restriction through an isomorphism of inverse images. -/
theorem inv_app_comp_eq_restrictFunctions {m : R ⟶ P} {r : P ⟶ Z} {t : T ⟶ Z} {w : R ⟶ T}
    (h : m ≫ r = w ≫ t)
    {e : colourPullback r ⋙ colourPullback m ≅ colourPullback t ⋙ colourPullback w}
    (he : ∀ A, e.hom.app A = eqToHom (colourPullback_obj_eq h A)) {M : sheafColours Z}
    (α : (colourPullback r).obj M ⟶ 𝟙_ _) :
    e.inv.app M ≫ (colourPullback m).map α ≫ η (colourPullback m) = restrictFunctions h α := by
  have h : e.inv.app M = eqToHom (colourPullback_obj_eq h M).symm := by
    rw [← cancel_epi (e.hom.app M), Iso.hom_inv_id_app, he]
    simp
  rw [h]
  rfl

end Restriction

variable {Y V : Prestack k} {v : V ⟶ Y} {N b : sheafColours Y} {α : (colourPullback v).obj N ⟶ 𝟙_ _}
  {β : (colourPullback v).obj b ⟶ 𝟙_ _}

/-- **Symmetric algebras are detected on a cover.** -/
theorem isSymmetricAlgebra_of_cover
    (hβ : ∀ E, Function.Bijective fun φ : E ⟶ b => (colourPullback v).map φ ≫ β) {K : Type*}
    {U W : K → Prestack k} {j : ∀ i, U i ⟶ Y}
    (hj : ∀ {M M' : sheafColours Y} (φ : M ⟶ M'),
      (∀ i, IsIso ((colourPullback (j i)).map φ)) → IsIso φ)
    {n : ∀ i, W i ⟶ V} {r : ∀ i, W i ⟶ U i} (w : ∀ i, n i ≫ v = r i ≫ j i)
    (hβ' : ∀ i E, Function.Bijective fun φ : E ⟶ _ =>
      (colourPullback (r i)).map φ ≫ restrictFunctions (w i) β)
    (h : ∀ i, IsSymmetricAlgebra (colourPullback (r i)) (restrictFunctions (w i) α)
      (restrictFunctions (w i) β)) : IsSymmetricAlgebra (colourPullback v) α β := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let := RankOne.preadditiveColours hm Y
  choose e he he' using fun i => exists_colourPullback_square (w i)
  have := CoarseFunctor.isIdempotentComplete_colours hm Y
  have := CoarseFunctor.hasCoproductsColours hm Y
  have : HasColimitsOfShape (Discrete ℕ) (sheafColours Y) :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
  have (i : K) : PreservesColimitsOfShape (Discrete ℕ) (colourPullback (j i)) :=
    have := Tori.preservesCoproducts_pullbackColourMap (hq := hm) (j i) (ULift.{u} ℕ)
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{u}) _
  refine isSymmetricAlgebra_of_detect (fun n hn E => isIso_nsmul_id_sheafColours hn E) hβ e hj
    (fun i E => ?_) fun i => ?_
  · rw [inv_app_comp_eq_restrictFunctions (w i) (he' i)]
    exact hβ' i E
  · rw [inv_app_comp_eq_restrictFunctions (w i) (he' i),
      inv_app_comp_eq_restrictFunctions (w i) (he' i)]
    exact h i

end MainEquivalence

end
