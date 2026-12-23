import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.AffineTensor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ColourSlices
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.ConservativeProduct

/-!
# Exterior products of universal arrows

Let `p : P' ⟶ P` be a left fibration of prestacks and `η` a universal arrow from a sheaf on `P'` to
the pullback of a sheaf on `P`.  Then the exterior product of `η` with any sheaf on any prestack `Q`
is a universal arrow to pullback along `P' × Q ⟶ P × Q`.  Over an affine base this is base change
and generation by the structure sheaf, and universality is checked on the affine points of `Q`.  No
other arrow has to be universal: pullback along `p` needs no left adjoint.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 3.2.

## Main results

* `SatakeTheory.CoarseFunctor.isUniversalArrowTo_prodMap_tensor`
-/

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Opposite Simplicial SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsTheory LanglandsSpectral
open LanglandsSpectral.RankOne (pullbackColourMapComp exists_pullbackColourMapComp_app)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- **Base changes of arrows to pullbacks compose**, up to identifications of objects. -/
theorem exists_colourPullback_paste {X Y Z Y' X₁ Y₁ : Prestack k} {a : X ⟶ Y} {f : Y ⟶ Z}
    {b : X ⟶ Y'} {g : Y' ⟶ Z} {i : X₁ ⟶ X} {b₁ : X₁ ⟶ Y₁} {j : Y₁ ⟶ Y'} {a₁ : X₁ ⟶ Y} {g₁ : Y₁ ⟶ Z}
    (w : a ≫ f = b ≫ g) (w' : i ≫ b = b₁ ≫ j) (ha : i ≫ a = a₁) (hg : j ≫ g = g₁)
    (w₁ : a₁ ≫ f = b₁ ≫ g₁) {A : sheafColours Y} {R : sheafColours Z}
    (θ : A ⟶ (colourPullback f).obj R) :
    ∃ (m : (colourPullback i).obj ((colourPullback a).obj A) ≅ (colourPullback a₁).obj A)
      (n : (colourPullback g₁).obj R ≅ (colourPullback j).obj ((colourPullback g).obj R)),
      (colourPullback i).map ((colourPullback a).map θ ≫ eqToHom (colourPullback_obj_eq w R)) ≫
          eqToHom (colourPullback_obj_eq w' ((colourPullback g).obj R)) =
        m.hom ≫ ((colourPullback a₁).map θ ≫ eqToHom (colourPullback_obj_eq w₁ R)) ≫
          (colourPullback b₁).map n.hom := by
  subst ha hg
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨h₁, hκ₁⟩ := exists_pullbackColourMapComp_app hm i a A
  obtain ⟨h₂, hκ₂⟩ := exists_pullbackColourMapComp_app hm i a ((colourPullback f).obj R)
  obtain ⟨h₃, -⟩ := exists_pullbackColourMapComp_app hm j g R
  have hn := (pullbackColourMapComp hm i a).hom.naturality θ
  rw [hκ₁, hκ₂] at hn
  have hθ : (colourPullback i).map ((colourPullback a).map θ) =
      eqToHom h₁ ≫ (colourPullback (i ≫ a)).map θ ≫ eqToHom h₂.symm := by
    rw [← Category.assoc, ← hn, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl
  refine ⟨eqToIso h₁, eqToIso h₃.symm, ?_⟩
  rw [eqToIso.hom, eqToIso.hom, Functor.map_comp, hθ, eqToHom_map, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans]

/-- **Universal arrows are kept by products with an affine prestack.** -/
theorem isKeptUniversal_prodSnd {P' P T : Prestack k} {p : P' ⟶ P}
    (hp : SSet.leftFibrations (Hom.points p)) {x : (dgPoints T : SSet.{u + 1}) _⦋0⦌}
    (hx : IsStronglyInitial x) (w : prod.snd T P' ≫ p = prod.map (𝟙 T) p ≫ prod.snd T P)
    {M : qcohHo.obj (op P')} {N : qcohHo.obj (op P)} (η : M ⟶ (sheafPullback p).obj N)
    (hη : (sheafPullback p).IsUniversalArrowTo η) : IsKeptUniversal w η := by
  have := quasicategory_dgAlgebra k
  exact isUniversalArrowTo_push_of_pointwise
    (hasPointwisePushforward_prodSnd (isCoCartesianFamily_moduleFamilyProj k)
      (isPerfectArtinStack_of_isStronglyInitial hx) P) (leftFibrations_dgPointsMap _ hp)
    (isPullback_dgPoints_of_bases (isPullback_points_prodSnd T P) (isPullback_points_prodSnd T P')
      w.symm ((prod.map_fst _ _).trans (Category.comp_id _))) w.symm hη

/-- **Exterior products of universal arrows are universal.** -/
theorem isUniversalArrowTo_prodMap_tensor {P' P Q : Prestack k} {p : P' ⟶ P}
    (hp : SSet.leftFibrations (Hom.points p))
    {e : colourPullback p ⋙ colourPullback (prod.fst P' Q) ≅
      colourPullback (prod.fst P Q) ⋙ colourPullback (prod.map p (𝟙 Q))}
    (he : ∀ A, ∃ h, e.hom.app A = eqToHom h) {F : sheafColours P'} {E : sheafColours P}
    {η : F ⟶ (colourPullback p).obj E} (hη : (colourPullback p).IsUniversalArrowTo η)
    (K : sheafColours Q) :
    (colourPullback (prod.map p (𝟙 Q))).IsUniversalArrowTo
      (((colourPullback (prod.fst P' Q)).map η ≫ e.hom.app E) ▷
          (colourPullback (prod.map p (𝟙 Q))).obj ((colourPullback (prod.snd P Q)).obj K) ≫
        μ (colourPullback (prod.map p (𝟙 Q))) ((colourPullback (prod.fst P Q)).obj E)
          ((colourPullback (prod.snd P Q)).obj K)) := by
  have := quasicategory_dgAlgebra k
  refine isUniversalArrowTo_colourPullback_of_slices _ (prod.snd P Q) _ fun A t => ?_
  let T := pathReplacement t
  let π : T ⟶ Q := pathReplacement.proj t
  obtain ⟨x, hx⟩ := exists_isStronglyInitial_dgPoints_of_point (isEquivalence_toAnimated k)
    ⟨_, isStronglyInitial_incl_identityPoint t⟩
  let i : prod T P' ⟶ prod P' Q := prod.lift (prod.snd T P') (prod.fst T P' ≫ π)
  let j : prod T P ⟶ prod P Q := prod.lift (prod.snd T P) (prod.fst T P ≫ π)
  have hi : i ≫ prod.fst P' Q = prod.snd T P' := prod.lift_fst _ _
  have hj : j ≫ prod.fst P Q = prod.snd T P := prod.lift_fst _ _
  have hj' : j ≫ prod.snd P Q = prod.fst T P ≫ π := prod.lift_snd _ _
  have w₀ : prod.fst P' Q ≫ p = prod.map p (𝟙 Q) ≫ prod.fst P Q := (prod.map_fst _ _).symm
  have w₁ : prod.snd T P' ≫ p = prod.map (𝟙 T) p ≫ prod.snd T P := (prod.map_snd _ _).symm
  have w : i ≫ prod.map p (𝟙 Q) = prod.map (𝟙 T) p ≫ j := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hj, ← w₀, ← w₁, ← Category.assoc, hi]
    · rw [Category.assoc, Category.assoc, hj', prod.map_snd, Category.comp_id, prod.lift_snd,
        ← Category.assoc, prod.map_fst, Category.comp_id]
  have sq : IsPullback (dgPointsMap (prod.map (𝟙 T) p)) (dgPointsMap i) (dgPointsMap j)
      (dgPointsMap (prod.map p (𝟙 Q))) := by
    refine IsPullback.of_bot ?_ ?_ (isPullback_dgPoints_of_bases (isPullback_points_prodFst P Q)
      (isPullback_points_prodFst P' Q) w₀.symm ((prod.map_snd _ _).trans (Category.comp_id _)))
    · rw [← dgPointsMap_comp, ← dgPointsMap_comp, hi, hj]
      exact isPullback_dgPoints_of_bases (isPullback_points_prodSnd T P)
        (isPullback_points_prodSnd T P') w₁.symm ((prod.map_fst _ _).trans (Category.comp_id _))
    · rw [← dgPointsMap_comp, ← dgPointsMap_comp, w]
  refine ⟨_, _, _, i, j, prod.fst T P, w, sq, (isPullback_dgPoints_of_bases
    (isPullback_points_prodSnd P Q) (isPullback_points_prodFst T P) hj' (prod.lift_fst _ _)).flip,
    ?_⟩
  obtain ⟨α, _, hα⟩ := exists_colourPullback_square w
  obtain ⟨β, -, hβ⟩ := exists_colourPullback_square w₁
  have h₀ := isUniversalArrowTo_colourPullback_push w₁ (isKeptUniversal_prodSnd hp hx w₁) hη hβ
  obtain ⟨m, n, hmn⟩ := exists_colourPullback_paste w₀ w hi hj w₁ η
  rw [hβ, ← Functor.IsUniversalArrowTo.precomp_iff m.hom,
    ← Functor.IsUniversalArrowTo.postcomp_iff n.hom, Category.assoc, ← hmn, ← hα] at h₀
  obtain ⟨h, h'⟩ := he E
  have h₁ : (colourPullback (prod.map (𝟙 T) p)).IsUniversalArrowTo
      ((colourPullback i).map ((colourPullback (prod.fst P' Q)).map η ≫ e.hom.app E) ≫
        α.hom.app ((colourPullback (prod.fst P Q)).obj E)) := by
    rw [h']
    exact h₀
  have h₂ := isUniversalArrowTo_whiskerRight_of_affine
    (hm := isCoCartesianFamily_moduleFamilyProj k) hx (prod.map (𝟙 T) p) (prod.fst T P) h₁
      ((colourPullback π).obj K)
  have h₃ := (isUniversalArrowTo_map_tensor_iff α _ _).2 (isUniversalArrowTo_tensor_of_iso rfl rfl
    HEq.rfl (eqToIso (colourPullback_obj_eq hj'.symm K)) h₂)
  rw [hα] at h₃
  exact h₃

end SatakeTheory.CoarseFunctor
