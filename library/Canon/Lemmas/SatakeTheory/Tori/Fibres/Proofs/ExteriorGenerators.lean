import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.SliceDetection
import Canon.Lemmas.InfinityCat.LocalObjects.CompactEnds
import Canon.Lemmas.InfinityCat.Proofs.GeneratedConservative
import Canon.Lemmas.InfinityCat.Stable.GenerationOrthogonal
import Canon.Lemmas.InfinityCat.Stable.OrthogonalDetects
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductPresentable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ColourClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Products

/-!
# Exterior products generate

Let `W` be a perfect Artin stack and `T` a prestack with a presentable category of sheaves, for
example the de Rham prestack of a power of a curve.  The exterior products of sheaves on `T` and on
`W` generate the sheaves on `T × W` under small colimits.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, proof of
Proposition 3.24.

## Main results

* `SatakeTheory.Tori.generatesUnderColimits_of_orthogonal`: a small family with zero orthogonal.
* `SatakeTheory.Tori.generatesUnderColimits_exteriorProducts`: exterior products generate.
-/

noncomputable section

universe w u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory
  InfinityCat InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open Limits (IsZero)

namespace SatakeTheory.Tori

section Stable

variable {C : SSet.{u}} [Quasicategory C]

/-- **A small family with zero orthogonal generates** a presentable stable infinity-category. -/
theorem generatesUnderColimits_of_orthogonal (hC : IsStableCategory C)
    (hP : InfinityCat.IsPresentable.{w} C) {ι : Type*} [Small.{w} ι] (r : ι → C _⦋0⦌)
    (h : ∀ Z : C _⦋0⦌, (∀ i, Subsingleton (hoObj (r i) ⟶ hoObj Z)) → IsZeroVertex C Z) :
    GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n)) (Set.range r) := by
  obtain ⟨κ, hκ, -, hκr⟩ := exists_cardinal_isCardinalCompact hP.sset r Cardinal.aleph0
  have : Small.{w} (Set.range r) := small_range r
  refine generatesUnderColimits_of_detecting hP.1 hP.2.1 hκ (Set.range r) ?_
    (detectsInvertible_of_orthogonal hC _ fun Z hZ => h Z fun i => hZ _ ⟨i, rfl⟩)
  rintro _ ⟨i, rfl⟩
  exact hκr i

/-- A presentable stable infinity-category has a small family with zero orthogonal. -/
theorem exists_orthogonal_family (hC : IsStableCategory C) (hP : InfinityCat.IsPresentable.{w} C) :
    ∃ (ι : Type w) (r : ι → C _⦋0⦌), ∀ Z : C _⦋0⦌,
      (∀ i, Subsingleton (hoObj (r i) ⟶ hoObj Z)) → IsZero (hoObj Z : hoFunctor.obj C) := by
  let _ : HasShift (hoFunctor.obj C) ℤ := suspensionHasShift hC
  let _ : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hC n
  let φ := suspensionShiftIso hC
  obtain ⟨κ, S, -, hS, -, hdet⟩ := InfinityCat.IsPresentable.exists_detecting hP.sset
  refine ⟨Shrink.{w} S × ULift.{w} ℤ, fun q =>
    (((hoObj ((equivShrink S).symm q.1).1 : hoFunctor.obj C))⟦q.2.down⟧).as.as, fun Z hZ => ?_⟩
  refine isZero_of_forall_hom_eq_zero_of_detectsInvertible φ hC hdet fun s hs n f => ?_
  have := hZ ⟨equivShrink S ⟨s, hs⟩, ⟨n⟩⟩
  simp only [Equiv.symm_apply_apply] at this
  exact this.elim f 0

/-- **Generators go to generators** along an equivalence. -/
theorem generatesUnderColimits_image {D : SSet.{u}} [Quasicategory D] {F : C ⟶ D}
    (hF : InfinityCat.IsEquivalence F) {S : Set (C _⦋0⦌)}
    (hS : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n)) S) :
    GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
      (F.app (op ⦋0⦌) '' S) := by
  intro P hP hcol hinv x
  have hpres := (preservesSmallColimits_iff F).1 (IsEquivalence.preservesSmallColimits.{w} hF)
  have h : ∀ c, P (F.app _ c) := hS (fun c => P (F.app _ c)) (fun s hs => hP _ ⟨s, hs, rfl⟩)
    (fun K h c hK hh hk => hcol K (h ≫ F) _ hK (hpres K hK h c hh) fun k => hk k)
    fun f hf => hinv (f.map F) (hf.map F)
  have := isEquivalence_hoFunctor_map hF
  obtain ⟨c, hc⟩ := Truncated.HomotopyCategory.mk_surjective
    ((hoFunctor.map F).toFunctor.objPreimage (hoObj x))
  obtain ⟨e, he⟩ := InfinityCat.exists_isInvertibleEdge_of_iso (a := F.app _ c) (b := x)
    (eqToIso (congrArg (hoFunctor.map F).toFunctor.obj hc) ≪≫
      (hoFunctor.map F).toFunctor.objObjPreimageIso (hoObj x))
  exact hinv e he (h c)

end Stable

variable {k : Type u} [Field k] [CharZero k] {T W : Prestack k}

/-- Sheaves on the product in the other order form a presentable infinity-category as well. -/
theorem isPresentable_qcoh_prod (hW : IsPerfectArtinStack W)
    {hT₀ : Quasicategory (QCoh T : SSet.{u + 1})}
    (hT : InfinityCat.IsPresentable.{u} (QCoh T : SSet.{u + 1}))
    {hP₀ : Quasicategory (QCoh (prod T W) : SSet.{u + 1})} :
    InfinityCat.IsPresentable.{u} (QCoh (prod T W) : SSet.{u + 1}) := by
  obtain ⟨hQ₀, hQ⟩ := exists_isPresentable_qcoh_prod hW hT
  let s := prod.lift (prod.snd T W) (prod.fst T W)
  let s' := prod.lift (prod.snd W T) (prod.fst W T)
  have h₁ : s ≫ s' = 𝟙 _ := prod.hom_ext
    (by rw [Category.assoc, prod.lift_fst, prod.lift_snd, Category.id_comp])
    (by rw [Category.assoc, prod.lift_snd, prod.lift_fst, Category.id_comp])
  have h₂ : s' ≫ s = 𝟙 _ := prod.hom_ext
    (by rw [Category.assoc, prod.lift_fst, prod.lift_snd, Category.id_comp])
    (by rw [Category.assoc, prod.lift_snd, prod.lift_fst, Category.id_comp])
  have : IsIso (underlyingPullback s) := ⟨underlyingPullback s',
    by rw [← underlyingPullback_comp, h₂, underlyingPullback_id],
    by rw [← underlyingPullback_comp, h₁, underlyingPullback_id]⟩
  exact (isEquivalence_of_isIso_map (underlyingPullback s)).isPresentable_iff.1 hQ

/-- **Exterior products generate** the sheaves on the product with a perfect Artin stack. -/
theorem generatesUnderColimits_exteriorProducts (hW : IsPerfectArtinStack W)
    {hT₀ : Quasicategory (QCoh T : SSet.{u + 1})}
    (hT : InfinityCat.IsPresentable.{u} (QCoh T : SSet.{u + 1})) :
    GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ n, Small.{u} (K.obj n))
      {M : (QCoh (prod T W) : SSet.{u + 1}) _⦋0⦌ | ∃ E N, sheafClass M =
        pullbackClass (prod.fst T W) (sheafClass E) *
          pullbackClass (prod.snd T W) (sheafClass N)} := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨c, hc₁, hc₂⟩ := CoarseFunctor.exists_iso_fibreProduct_point T W
  have hQ : ∀ Y : Prestack k, Quasicategory (QCoh Y : SSet.{u + 1}) :=
    fun Y => (underlyingQCat (qcohMonoidal hq Y)).property
  have := hQ (prod T W)
  have := hQ (fibreProduct (toPoint T) (toPoint W))
  let E := colourPullback hq c.hom
  have : E.IsEquivalence := by
    refine isEquivalence_colourMap (C := qcohMonoidal hq (prod T W))
      (D := qcohMonoidal hq (fibreProduct (toPoint T) (toPoint W))) _ ?_
    have : IsIso (underlyingPullback c.hom) := ⟨underlyingPullback c.inv,
      by rw [← underlyingPullback_comp, c.inv_hom_id, underlyingPullback_id],
      by rw [← underlyingPullback_comp, c.hom_inv_id, underlyingPullback_id]⟩
    exact isEquivalence_of_isIso (underlyingPullback c.hom)
  obtain ⟨ι, m, hm⟩ := exists_orthogonal_family (isStableCategory_qcoh T) hT
  obtain ⟨S, _, hS, hSdet⟩ := hW.2.1.exists_detectsInvertible
  obtain ⟨κ, n, hn, hndet⟩ := exists_dualisable_detecting (C := qcohMonoidal hq W)
    (isStableCategory_qcoh W) (isCocomplete_qcoh W)
    (fun _ hT => preservesColimitsInEachVariable_qcoh_of_field hq W hT) S
    (fun s hs => (hW.2.2 s).1 (hS s hs)) hSdet
  choose x hx using fun j : κ => exists_iso_colourAt (C := qcohMonoidal hq W) (n j)
  choose r hr using fun p : ι × κ => exists_sheafClass_eq
    (pullbackClass (prod.fst T W) (sheafClass (m p.1)) *
      pullbackClass (prod.snd T W) (sheafClass (x p.2)))
  refine (generatesUnderColimits_of_orthogonal (isStableCategory_qcoh _)
    (isPresentable_qcoh_prod hW hT) r fun Z hZ => ?_).mono ?_
  · have hU := fun Y => isEquivalence_underlyingToColours (qcohMonoidal hq Y)
    obtain ⟨z, hz⟩ := (isStableCategory_qcoh (prod T W)).exists_zero
    refine isZeroVertex_of_iso ((isZero_hoObj hz).iso (IsZero.of_full_of_faithful_of_isZero
      (underlyingToColours (qcohMonoidal hq (prod T W)) ⋙ E) (hoObj Z) ?_)) hz
    refine fibreProduct.isZero_of_exterior_products_leftFibration hq (toPoint W) hW
      (isPerfectArtinStack_pointPrestack k) (toPoint T) (leftFibrations_dgPointsMap _ T.property)
      (fun i => colourAt (qcohMonoidal hq T) (m i)) n hn (fun Y hY => ?_) hndet _ fun i j => ?_
    · obtain ⟨y, ⟨e⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hq T) Y
      let U := underlyingToColours (qcohMonoidal hq T)
      refine (IsZero.of_full_of_faithful_of_isZero U.inv (U.obj (hoObj y)) ((hm y fun i => ?_).of_iso
        (U.asEquivalence.unitIso.app (hoObj y)).symm)).of_iso e.symm
      exact ((Functor.FullyFaithful.ofFullyFaithful U).homEquiv.trans
        ((Iso.refl _).homCongr e)).subsingleton_congr.2 (hY i)
    · have h : toSkeleton (E.obj (colourAt (qcohMonoidal hq (prod T W)) (r (i, j)))) =
          toSkeleton ((colourPullback hq (fibreProduct.fst (toPoint T) (toPoint W))).obj
            (colourAt (qcohMonoidal hq T) (m i)) ⊗
              (colourPullback hq (fibreProduct.snd (toPoint T) (toPoint W))).obj (n j)) := by
        rw [Skeleton.toSkeleton_tensorObj, CoarseFunctor.toSkeleton_pullbackColourMap hq,
          CoarseFunctor.toSkeleton_pullbackColourMap hq,
          CoarseFunctor.toSkeleton_pullbackColourMap hq, ← hc₁, ← hc₂,
          ← pullbackClass_pullbackClass, ← pullbackClass_pullbackClass, ← map_mul]
        have h₂ : toSkeleton (n j) = sheafClass (x j) :=
          (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 (hx j)).symm
        rw [h₂]
        exact congrArg (pullbackClass c.hom) (hr (i, j))
      obtain ⟨e⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 h
      exact ((Functor.FullyFaithful.ofFullyFaithful (underlyingToColours
        (qcohMonoidal hq (prod T W)) ⋙ E)).homEquiv.trans
          (e.homCongr (Iso.refl _))).subsingleton_congr.1 (hZ (i, j))
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, _, hr p⟩

end SatakeTheory.Tori

end
