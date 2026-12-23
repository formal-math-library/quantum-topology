import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.Affine
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.ProductDetect
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ClassTransform

/-!
# Transforms of exterior products

Let `W` be a perfect stack and `Φ` a transform from sheaves on `W` to sheaves on `D`.  By the
projection formula and base change the transform over a base `T` carries the exterior product of
a sheaf `E` on `T` and a sheaf `N` on `W` to that of `E` and `Φ N`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10 and Section 4.

## Main results

* `SatakeTheory.Tori.sheafClass_push_mul`: the projection formula for classes of sheaves.
* `SatakeTheory.Tori.IsTransform.sheafClass_app_mul`: transforms are linear over the target.
* `SatakeTheory.Tori.IsTransform.sheafClass_exteriorProduct`: exterior products.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory LanglandsTheory

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **The projection formula for classes of sheaves.** -/
theorem sheafClass_push_mul {X Y : Prestack k} {f : X ⟶ Y}
    {S : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq Y)}
    {adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq Y)
      (D := qcohMonoidal hq X) (isSymMonFunctor_pullback hq f)) S}
    (h : SatisfiesProjectionFormula (C := qcohMonoidal hq Y) (D := qcohMonoidal hq X)
      (isSymMonFunctor_pullback hq f) adj)
    {M M' : (QCoh X : SSet.{u + 1}) _⦋0⦌} {N : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (e : sheafClass M' = sheafClass M * pullbackClass f (sheafClass N)) :
    sheafClass (S.hom.app _ M' : (QCoh Y : SSet.{u + 1}) _⦋0⦌) =
      sheafClass (S.hom.app _ M : (QCoh Y : SSet.{u + 1}) _⦋0⦌) * sheafClass N := by
  obtain ⟨⟨P, Q, d, hd⟩, hinv⟩ := h M N
  obtain ⟨θ, θ', -⟩ := exists_class_of_isProjectionMap (C := qcohMonoidal hq Y)
    (D := qcohMonoidal hq X) (isSymMonFunctor_pullback hq f) adj hd
  have hP : sheafClass (P : (QCoh Y : SSet.{u + 1}) _⦋0⦌) =
      sheafClass (S.hom.app _ M : (QCoh Y : SSet.{u + 1}) _⦋0⦌) * sheafClass N :=
    (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨θ.symm⟩).trans (Skeleton.toSkeleton_tensorObj _ _)
  have hQ : sheafClass (Q : (QCoh X : SSet.{u + 1}) _⦋0⦌) =
      sheafClass M * pullbackClass f (sheafClass N) :=
    ((CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨θ'.symm⟩).trans
      (Skeleton.toSkeleton_tensorObj _ _)).trans
        (congrArg (sheafClass M * ·) (LanglandsSpectral.RK1.toSkeleton_pullbackColourMap hq f _))
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq Y)).property
  have h₁ : sheafClass (P : (QCoh Y : SSet.{u + 1}) _⦋0⦌) =
      sheafClass (S.hom.app _ Q : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :=
    sheafClass_eq_iff.2 ⟨@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk d.toTruncated)
      ((isInvertibleEdge_iff_isIso_class d).1 (hinv P Q d hd))⟩
  have h₂ : sheafClass (S.hom.app _ M' : (QCoh Y : SSet.{u + 1}) _⦋0⦌) =
      sheafClass (S.hom.app _ Q : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :=
    sheafClass_eq_iff.2 (ZeroOnPoint.map_iso S.hom (sheafClass_eq_iff.1 (e.trans hQ.symm)))
  exact h₂.trans (h₁.symm.trans hP)

/-- The class of a tensor product with a fixed sheaf. -/
theorem sheafClass_tensor_app {X : Prestack k}
    {T : (QCoh X : SSet.{u + 1}) ⊗ (QCoh X : SSet.{u + 1}) ⟶ (QCoh X : SSet.{u + 1})}
    (hT : (qcohMonoidal hq X).IsTensorProduct T) (K M : (QCoh X : SSet.{u + 1}) _⦋0⦌) :
    sheafClass ((lift (𝟙 _) (SSet.const K) ≫ T).app _ M) = sheafClass M * sheafClass K := by
  obtain ⟨i⟩ := nonempty_tensor_objColour_iso hT (𝟙 _) (SSet.const K) M
  rw [SSet.const_app_vertex] at i
  exact (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i.symm⟩).trans
    (Skeleton.toSkeleton_tensorObj _ _)

/-- Pushforward from a product with a perfect stack satisfies the projection formula. -/
theorem exists_projectionFormula_prodSnd {W : Prestack k} (hW : IsPerfectArtinStack W)
    (E : Prestack k) :
    ∃ S, ∃ adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq E)
        (D := qcohMonoidal hq (prod W E)) (isSymMonFunctor_pullback hq (prod.snd W E))) S,
      SatisfiesProjectionFormula (C := qcohMonoidal hq E) (D := qcohMonoidal hq (prod W E))
        (isSymMonFunctor_pullback hq (prod.snd W E)) adj := by
  obtain ⟨G, adj, hG⟩ := exists_pushforward_toPoint hq W hW.2.1 hW.2.2
  exact exists_pushforward_of_isSliceProduct hq (IsSliceProduct.of_isPullback_toPoint
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (isPullback_points_prodSnd W E).flip W.property)
    (isPullback_dgPointsMap_of_points (t := prod.fst W E) (b := toPoint W) (s := toPoint E)
      (isPullback_points_prodFst W E) (toPoint_ext _ _))) adj hG

namespace IsTransform

variable {W C E : Prestack k} (hW : IsPerfectArtinStack W) {q : prod W C ⟶ E}
  {c : SheafClasses (prod W C)} {Φ : (QCoh E : SSet.{u + 1}) ⟶ (QCoh C : SSet.{u + 1})}

include hW in
/-- **Transforms are linear over the target.** -/
theorem sheafClass_app_mul (h : IsTransform hq q c Φ) {M M' : (QCoh E : SSet.{u + 1}) _⦋0⦌}
    {N : (QCoh C : SSet.{u + 1}) _⦋0⦌} (e : pullbackClass q (sheafClass M') =
      pullbackClass q (sheafClass M) * pullbackClass (prod.snd W C) (sheafClass N)) :
    sheafClass (Φ.app _ M') = sheafClass (Φ.app _ M) * sheafClass N := by
  obtain ⟨S, adj, hS⟩ := exists_projectionFormula_prodSnd (hq := hq) hW C
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (qcohMonoidal hq (prod W C))
  obtain ⟨K, hK⟩ := exists_sheafClass_eq c
  have : Quasicategory (QCoh C : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq C)).property
  have hΦ := fun A => sheafClass_eq_iff.2
    (nonempty_hoObj_iso_of_areNaturallyEquivalent (h.areNaturallyEquivalent_kernel adj hT hK) A)
  have hv := fun A : (QCoh E : SSet.{u + 1}) _⦋0⦌ =>
    (sheafClass_tensor_app hT K ((underlyingPullback q).app (op ⦋0⦌) A)).trans
      (congrArg (· * sheafClass K) (pullbackClass_sheafClass q A).symm)
  refine (hΦ M').trans ((sheafClass_push_mul hS ((hv M').trans ?_)).trans
    (congrArg (· * _) (hΦ M).symm))
  rw [e, mul_right_comm, ← hv M]
  rfl

include hW in
/-- **Transforms of exterior products.** -/
theorem sheafClass_exteriorProduct {D T : Prestack k} {κ : SheafClasses (prod W D)}
    {Ψ : (QCoh W : SSet.{u + 1}) ⟶ (QCoh D : SSet.{u + 1})}
    (hΨ : IsTransform hq (prod.fst W D) κ Ψ)
    {Φ : (QCoh (prod T W) : SSet.{u + 1}) ⟶ (QCoh (prod T D) : SSet.{u + 1})}
    (hΦ : IsTransform hq (middleMap W T D) (pullbackClass (prod.map (𝟙 W) (prod.snd T D)) κ) Φ)
    {M : (QCoh (prod T W) : SSet.{u + 1}) _⦋0⦌} {E : (QCoh T : SSet.{u + 1}) _⦋0⦌}
    {N : (QCoh W : SSet.{u + 1}) _⦋0⦌} (hM : sheafClass M =
      pullbackClass (prod.fst T W) (sheafClass E) * pullbackClass (prod.snd T W) (sheafClass N)) :
    sheafClass (Φ.app _ M) = pullbackClass (prod.fst T D) (sheafClass E) *
      pullbackClass (prod.snd T D) (sheafClass (Ψ.app _ N)) := by
  have : Quasicategory (QCoh (prod T D) : SSet.{u + 1}) :=
    (underlyingQCat (qcohMonoidal hq (prod T D))).property
  have h₁ := hΨ.restrict hW (prod.snd T D)
  have h₂ := hΦ.comp_pullback (prod.snd T W)
  rw [prod.lift_snd] at h₂
  rw [prod.map_fst, Category.comp_id] at h₁
  have h₃ := sheafClass_eq_iff.2
    (nonempty_hoObj_iso_of_areNaturallyEquivalent (h₂.areNaturallyEquivalent h₁) N)
  refine (hΦ.sheafClass_app_mul hW (M := (underlyingPullback (prod.snd T W)).app (op ⦋0⦌) N)
    (N := (underlyingPullback (prod.fst T D)).app (op ⦋0⦌) E) ?_).trans ((mul_comm _ _).trans ?_)
  · rw [hM, ← pullbackClass_sheafClass, ← pullbackClass_sheafClass, map_mul,
      pullbackClass_pullbackClass, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
      prod.lift_fst, mul_comm]
  · rw [← pullbackClass_sheafClass]
    exact congrArg (_ * ·) (h₃.trans (pullbackClass_sheafClass (prod.snd T D) _).symm)

end IsTransform

end SatakeTheory.Tori

end
