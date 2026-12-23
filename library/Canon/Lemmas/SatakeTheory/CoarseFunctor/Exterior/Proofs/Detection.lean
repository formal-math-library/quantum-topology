import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ProductDetection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.CoverProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.TensoredArrows

/-!
# Exterior products detect zero

Let `T` have a perfect cover.  There is a small family of sheaves on `T` such that a sheaf on the
product of `T` with any prestack is zero as soon as it receives no maps from exterior products with
members of this family: the left adjoint of pullback to the cover carries dualisable sheaves that
detect zero to such a family.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.2.

## Main result

* `SatakeTheory.CoarseFunctor.IsPerfectCover.exists_detecting`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry DerivedGeometry.Prestack
  LanglandsTheory LanglandsSpectral SatakeTheory.Tori
open Limits (IsZero)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y T : Prestack k} {q : Y ⟶ T}

/-- A conservative pullback detects zero objects. -/
theorem isZero_of_isZero_sheafPullback (φ : Y ⟶ T) [(sheafPullback φ).ReflectsIsomorphisms]
    {M : qcohHo.obj (op T)} (hM : IsZero ((sheafPullback φ).obj M)) : IsZero M := by
  obtain ⟨_, _, _, _, _, _, -, hf, -⟩ := exists_triangulated_qcohHo (k := k)
  have := hf φ
  have h : JointlyReflectIsomorphisms fun _ : Unit => (qcohHo.map φ.op).toFunctor :=
    ⟨fun f h => have := h (); isIso_of_reflects_iso f (sheafPullback φ)⟩
  exact h.isZero_iff.2 fun _ => hM

/-- **Exterior products with a small family of sheaves** on a prestack with a perfect cover detect
zero on its product with any prestack. -/
theorem IsPerfectCover.exists_detecting (hq : IsPerfectCover q) :
    ∃ (L : Type u) (K : L → (QCoh T : SSet.{u + 1}) _⦋0⦌), ∀ {Z D : Prestack k} {t : Z ⟶ T}
      {p : Z ⟶ D}, IsIso (prod.lift t p) → ∀ W : (QCoh Z : SSet.{u + 1}) _⦋0⦌, (∀ l N M,
        sheafClass M = pullbackClass p (sheafClass N) * pullbackClass t (sheafClass (K l)) →
          Subsingleton (hoObj M ⟶ hoObj W)) → IsZero (hoObj W : qcohHo.obj (op Z)) := by
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  have hE (P : Prestack k) : (toSheafColours P).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor P)
  obtain ⟨L, x, -, -, hx, hdet⟩ := exists_dualisable_family hq.isPerfectArtinStack
  have : (colourPullback q).IsRightAdjoint := isRightAdjoint_colourPullback
    (isCoCartesianFamily_moduleFamilyProj k) hq.isUniversallyLeftAdjointable
  let y l := (colourPullback q).leftAdjoint.obj (x l)
  choose K hK using fun l => exists_sheafClass_eq (toSkeleton (y l))
  refine ⟨L, K, fun {Z D t p} hZ W hW => ?_⟩
  let b : prod Y D ⟶ Z := prod.map q (𝟙 D) ≫ inv (prod.lift t p)
  have hbt : b ≫ t = prod.fst Y D ≫ q := by
    rw [← prod.lift_fst t p, Category.assoc, IsIso.inv_hom_id_assoc, Prestack.prod.map_fst]
  have hbp : b ≫ p = prod.snd Y D := by
    rw [← prod.lift_snd t p, Category.assoc, IsIso.inv_hom_id_assoc, Prestack.prod.map_snd,
      Category.comp_id]
  have : (sheafPullback b).ReflectsIsomorphisms := by
    have : (sheafPullback q).ReflectsIsomorphisms := hq.reflectsIsomorphisms
    have := reflectsIsomorphisms_sheafPullback_prodMap_left q D
    have := (isPointwiseEquivalence_of_isIso (inv (prod.lift t p))).isEquivalence_qcohHo_map
    rw [sheafPullback_comp]
    infer_instance
  obtain ⟨e, -, he⟩ := exists_colourPullback_square hbt.symm
  have h l K := isUniversalArrowTo_pullback_tensor hq.isUniversallyLeftAdjointable
    hq.leftFibrations (isPullback_points_of_bases (isPullback_points_of_isIso hZ).flip
      (isPullback_points_prodFst Y D) hbt hbp).flip (fun A => ⟨_, he A⟩)
        ((Adjunction.ofIsRightAdjoint (colourPullback q)).isUniversalArrowTo_unit (x l)) K
  have hd := detectZero_of_isPerfectArtinStack hq.isPerfectArtinStack hx hdet
    (q := prod.fst Y D) (p := prod.snd Y D) (by
      rw [show prod.lift (prod.fst Y D) (prod.snd Y D) = 𝟙 _ from
        prod.hom_ext (by rw [prod.lift_fst, Category.id_comp])
          (by rw [prod.lift_snd, Category.id_comp])]
      exact isPointwiseEquivalence_id _) fun l => toSkeleton_colourPullback _ (x l)
  refine isZero_of_isZero_sheafPullback b (IsZero.of_full_of_faithful_of_isZero
    (toSheafColours (prod Y D)) _ (IsZero.of_iso (hd.isZero _ fun l N => ?_)
      ((underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback b)).app (hoObj W)).symm))
  obtain ⟨N', hN'⟩ := exists_sheafClass_eq (toSkeleton N)
  obtain ⟨M, hM⟩ := exists_sheafClass_eq
    (pullbackClass p (sheafClass N') * pullbackClass t (sheafClass (K l)))
  obtain ⟨i⟩ : Nonempty ((toSheafColours Z).obj (hoObj M) ≅
      (colourPullback t).obj (y l) ⊗ (colourPullback p).obj N) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
      rw [Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback, toSkeleton_colourPullback,
        mul_comm, ← hK, ← hN']
      exact hM)
  obtain ⟨j⟩ : Nonempty ((colourPullback (prod.snd Y D)).obj N ≅
      (colourPullback b).obj ((colourPullback p).obj N)) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
      rw [toSkeleton_colourPullback, toSkeleton_colourPullback, toSkeleton_colourPullback,
        pullbackClass_pullbackClass, hbp])
  exact ((β_ _ _ ≪≫ whiskerLeftIso _ j).homCongr (Iso.refl _)).subsingleton_congr.2
    ((((Functor.FullyFaithful.ofFullyFaithful (toSheafColours Z)).homEquiv.trans
      (i.homCongr (Iso.refl _))).trans (Equiv.ofBijective _ (h l _ _))).subsingleton_congr.1
        (hW l N' M hM))

end SatakeTheory.CoarseFunctor
