import Canon.Lemmas.CategoryTheory.Monoidal.TwistedAdjunctions
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.ICN.Proofs.PerfectEquivalences
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ProductUnit
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.WeightDetect

/-!
# Twisted pushforwards from the product with `pt/𝔾ₘ` detect

Let `D` be a perfect stack.  Exterior products of the powers of a generating line bundle on
`pt/𝔾ₘ`, tensored with sheaves on the point, and dualisable generators of `D` detect sheaves on
`pt/𝔾ₘ × D`, and such a product is a pullback from `D` twisted by a power of the line bundle.
So a sheaf is zero when the pushforwards to `D` of all its twists are.

## Main results

* `LanglandsSpectral.RK1.isZero_of_forall_pushforward_twist`: detection.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open CategoryTheory.Limits (IsZero)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

include hq in
/-- Every class is that of a colour of the given tensor structure. -/
theorem exists_colour_eq {Y : Prestack k} (c : SheafClasses Y) :
    ∃ A : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Y)), toSkeleton A = c :=
  Quotient.exists_rep c

/-- The class of the pullback of an object of the monoidal homotopy category. -/
theorem toSkeleton_pullbackColourMap {X Y : Prestack k} (f : X ⟶ Y)
    (A : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Y))) :
    toSkeleton ((pullbackColourMap hq f).obj A) = pullbackClass f (toSkeleton A) := by
  obtain ⟨a, ⟨i⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hq Y) A
  refine (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(pullbackColourMap hq f).mapIso i.symm ≪≫
    (underlyingToColoursIso (C := qcohMonoidal hq Y) (D := qcohMonoidal hq X)
      (isSymMonFunctor_pullback hq f)).app (hoObj a)⟩).trans ?_
  exact (pullbackClass_sheafClass f a).symm.trans
    (congrArg _ (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩))

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- The fibre product over the point with the components of the product. -/
theorem exists_iso_fibreProduct_prod' (Z D : Prestack k) :
    ∃ c : Prestack.fibreProduct (toPoint Z) (toPoint D) ≅ Prestack.prod Z D,
      c.hom ≫ Prestack.prod.fst Z D = fibreProduct.fst (toPoint Z) (toPoint D) ∧
        c.hom ≫ Prestack.prod.snd Z D = fibreProduct.snd (toPoint Z) (toPoint D) := by
  obtain ⟨c, hc₁, hc₂⟩ := exists_iso_fibreProduct_prod (W := D) (toPoint Z)
  let σ : Prestack.prod D Z ≅ Prestack.prod Z D :=
    { hom := Prestack.prod.lift (Prestack.prod.snd D Z) (Prestack.prod.fst D Z)
      inv := Prestack.prod.lift (Prestack.prod.snd Z D) (Prestack.prod.fst Z D)
      hom_inv_id := Prestack.prod.hom_ext (by simp only [Category.assoc, Category.id_comp,
        Prestack.prod.lift_fst, Prestack.prod.lift_snd])
        (by simp only [Category.assoc, Category.id_comp, Prestack.prod.lift_fst,
          Prestack.prod.lift_snd])
      inv_hom_id := Prestack.prod.hom_ext (by simp only [Category.assoc, Category.id_comp,
        Prestack.prod.lift_fst, Prestack.prod.lift_snd])
        (by simp only [Category.assoc, Category.id_comp, Prestack.prod.lift_fst,
          Prestack.prod.lift_snd]) }
  exact ⟨c ≪≫ σ, by rw [Iso.trans_hom, Category.assoc, Prestack.prod.lift_fst, hc₂],
    by rw [Iso.trans_hom, Category.assoc, Prestack.prod.lift_snd, hc₁]⟩

variable {Z D : Prestack k} {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}

include hq in
/-- **Twisted pushforwards detect**: an object over `Z × D` is zero when the right adjoint of
pullback from `D` kills all its twists by powers of a generating line bundle. -/
theorem isZero_of_forall_pushforward_twist (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    {L₁ : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : IsGeneratingLineBundle Z L₁)
    {g : (SheafClasses Z)ˣ} (hg : Units.val g = sheafClass L₁) (hD : IsPerfectArtinStack D)
    {Γ : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (Prestack.prod Z D))) ⥤
      Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq D))}
    (adjC : pullbackColourMap hq (Prestack.prod.snd Z D) ⊣ Γ)
    {o : ℤ → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (Prestack.prod Z D)))}
    (ho : ∀ d, toSkeleton (o d) = pullbackClass (Prestack.prod.fst Z D) (Units.val (g ^ d)))
    (W : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (Prestack.prod Z D))))
    (hW : ∀ d, IsZero (Γ.obj (W ⊗ o d))) : IsZero W := by
  obtain ⟨c, hc₁, hc₂⟩ := exists_iso_fibreProduct_prod' Z D
  let E := colourPullback hq c.hom
  have hQ : ∀ Y : Prestack k, Quasicategory (QCoh Y : SSet.{u + 1}) :=
    fun Y => (underlyingQCat (qcohMonoidal hq Y)).property
  have := hQ (Prestack.prod Z D)
  have := hQ (Prestack.fibreProduct (toPoint Z) (toPoint D))
  have : E.IsEquivalence := by
    refine isEquivalence_colourMap (C := qcohMonoidal hq (Prestack.prod Z D))
      (D := qcohMonoidal hq (Prestack.fibreProduct (toPoint Z) (toPoint D))) _ ?_
    have : IsIso (underlyingPullback c.hom) := ⟨underlyingPullback c.inv,
      by rw [← underlyingPullback_comp, c.inv_hom_id, underlyingPullback_id],
      by rw [← underlyingPullback_comp, c.hom_inv_id, underlyingPullback_id]⟩
    exact isEquivalence_of_isIso (underlyingPullback c.hom)
  obtain ⟨S, _, hS, hSdet⟩ := hD.2.1.exists_detectsInvertible
  obtain ⟨κ, n, hn, hndet⟩ := exists_dualisable_detecting (C := qcohMonoidal hq D)
    (isStableCategory_qcoh D) (isCocomplete_qcoh D)
    (fun _ hT => preservesColimitsInEachVariable_qcoh_of_field hq D hT) S
    (fun s hs => (hD.2.2 s).1 (hS s hs)) hSdet
  let m : {A : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Z)) //
      ∃ (d : ℤ) (s : (QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌),
        toSkeleton A = pullbackClass (toPoint Z) (sheafClass s) * Units.val (g ^ d)} → _ :=
    Subtype.val
  refine IsZero.of_full_of_faithful_of_isZero E W ?_
  refine fibreProduct.isZero_of_exterior_products_leftFibration hq (toPoint D) hD
    (isPerfectArtinStack_pointPrestack k) (toPoint Z) (leftFibrations_dgPointsMap _ Z.property)
    m n hn (fun W' hW' => ?_) hndet (E.obj W) fun i j => ?_
  · -- detection on the classifying stack
    obtain ⟨x, ⟨e⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hq Z) W'
    have := isEquivalence_underlyingToColours (qcohMonoidal hq Z)
    let U := underlyingToColours (qcohMonoidal hq Z)
    have := hQ Z
    refine (Limits.IsZero.of_full_of_faithful_of_isZero U.inv _ ?_).of_iso e.symm
    refine (isZero_of_forall_pullback_mul_zpow hη hL hg x fun d s c hc => ?_).of_iso
      (U.asEquivalence.unitIso.app (hoObj x)).symm
    have h := ((Iso.refl _).homCongr e.symm).subsingleton_congr.1
      (hW' ⟨colourAt (qcohMonoidal hq Z) c, d, s, hc⟩)
    exact ((Functor.FullyFaithful.ofFullyFaithful U).homEquiv).subsingleton_congr.2 h
  · -- an exterior product is a twist of a pullback from `D`
    obtain ⟨d, s, hi⟩ := i.2
    obtain ⟨A, hA⟩ := exists_colour_eq hq
      (pullbackClass (toPoint D) (sheafClass s) * toSkeleton (n j))
    let P := (pullbackColourMap hq (Prestack.prod.snd Z D)).obj A ⊗ o d
    have hP : toSkeleton (E.obj P) =
        toSkeleton ((colourPullback hq (fibreProduct.fst (toPoint Z) (toPoint D))).obj (m i) ⊗
          (colourPullback hq (fibreProduct.snd (toPoint Z) (toPoint D))).obj (n j)) := by
      rw [Skeleton.toSkeleton_tensorObj, toSkeleton_pullbackColourMap hq,
        toSkeleton_pullbackColourMap hq, toSkeleton_pullbackColourMap hq,
        Skeleton.toSkeleton_tensorObj, map_mul, toSkeleton_pullbackColourMap hq, ho, hA, hi,
        map_mul, map_mul, map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
        pullbackClass_pullbackClass, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
        ← hc₁, ← hc₂, Category.assoc, Category.assoc,
        toPoint_ext (Prestack.prod.fst Z D ≫ toPoint Z) (Prestack.prod.snd Z D ≫ toPoint D)]
      ac_rfl
    obtain ⟨e⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hP
    refine ((e.homCongr (Iso.refl (E.obj W))).subsingleton_congr).1 ?_
    refine ((Functor.FullyFaithful.ofFullyFaithful E).homEquiv).subsingleton_congr.1 ?_
    have hinv : ∀ a, toSkeleton (o a ⊗ o (-a)) = toSkeleton (𝟙_ (Colours
        (isOperatorCategory_homotopyIndex (qcohMonoidal hq (Prestack.prod Z D))))) := fun a => by
      rw [Skeleton.toSkeleton_tensorObj, ho, ho, ← map_mul, ← Units.val_mul, zpow_neg,
        mul_inv_cancel, Units.val_one, map_one]
      rfl
    have hinv' := hinv (-d)
    rw [neg_neg] at hinv'
    obtain ⟨t, -⟩ := CategoryTheory.Adjunction.exists_tensorRight_adjunction
      (CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (hinv d)).some
      (CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hinv').some
    refine (t.homEquiv _ W).subsingleton_congr.2 ((adjC.homEquiv A _).subsingleton_congr.2 ?_)
    exact ⟨fun a b => (hW (-d)).eq_of_tgt a b⟩

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
