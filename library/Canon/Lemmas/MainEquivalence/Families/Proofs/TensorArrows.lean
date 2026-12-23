import Canon.Lemmas.MainEquivalence.Families.Proofs.TupleClasses
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairKernels

/-!
# Universal arrows that become tensor products

A universal arrow from a tuple of sheaves to an inverse image is the tensor product of the tuple,
followed by a universal arrow of sheaves.  Where the second one becomes an isomorphism, the arrow
becomes the tensor product.

## Main results

* `SatakeTheory.MainEquivalence.isUniversalArrow_map_of_isIso`: for maps of categories of operators.
* `SatakeTheory.MainEquivalence.isUniversalArrow_restrict`: for tuples of sheaves on a part.
-/

universe u w

open CategoryTheory DerivedGeometry LanglandsSpectral InfinityCat InfinityCat.Operators
  SatakeTheory.CoarseFunctor SatakeTheory.Tori
open CategoryTheory.Functor.IsUniversalArrowTo (map_equivalence_iff precomp_iff postcomp_iff)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses pullbackClass)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Squares

variable {W V W' V' U : Type*} [Category* W] [Category* V] [Category* W'] [Category* V']
  [Category* U] {b : V ⥤ W} {b' : V' ⥤ W'} {E : W ⥤ W'} {F : V ⥤ V'} [E.IsEquivalence]
  [F.IsEquivalence]

/-- A functor inverts a universal arrow if it inverts those of an equivalent functor. -/
theorem isIso_map_of_equivalent_square (θ : b ⋙ E ≅ F ⋙ b') (J : W' ⥤ U) {X : W'} {Y : V'}
    {t : X ⟶ b'.obj Y} (ht : b'.IsUniversalArrowTo t)
    (h : ∀ {M N} {u : M ⟶ b.obj N}, (E.obj M ≅ X) → b.IsUniversalArrowTo u →
      IsIso (J.map (E.map u))) : IsIso (J.map t) := by
  let i := E.objObjPreimageIso X
  let j := F.objObjPreimageIso Y
  let t₁ : E.obj (E.objPreimage X) ⟶ b'.obj (F.obj (F.objPreimage Y)) := i.hom ≫ t ≫ b'.map j.inv
  have ht₁ : b'.IsUniversalArrowTo t₁ := (precomp_iff _ _).2 ((postcomp_iff _ _).2 ht)
  let u : E.objPreimage X ⟶ b.obj (F.objPreimage Y) := E.preimage (t₁ ≫ θ.inv.app _)
  have hu : E.map u ≫ θ.hom.app _ = t₁ := by simp [u]
  have h₁ := h i ((map_equivalence_iff θ u).1 (hu.symm ▸ ht₁))
  have h₂ : t = i.inv ≫ (E.map u ≫ θ.hom.app _) ≫ b'.map j.hom := by
    rw [hu]
    simp [t₁, ← b'.map_comp]
  rw [h₂]
  simp only [J.map_comp]
  infer_instance

end Squares

section Operators

variable {C D C' : Type*} [Category* C] [Category* D] [Category* C'] {P : C ⥤ FinPtd.{w}}
  {Q : D ⥤ FinPtd.{w}} {P' : C' ⥤ FinPtd.{w}} (hP : IsOperatorCategory P)
  (hQ : IsOperatorCategory Q) (hP' : IsOperatorCategory P') (R : OperatorMap Q P)
  (A : OperatorMap P P')

/-- **A universal arrow out of a tuple becomes its tensor product** where the arrow out of the
tensor product becomes an isomorphism. -/
theorem isUniversalArrow_map_of_isIso {c : FinPtd.{w}} {φ : c ⟶ FinPtd.of.{w} 1} {x : C} {y : D}
    {t : x ⟶ R.functor.obj y} (hφ : P.IsHomLift φ t)
    (ht : LanglandsSpectral.IsUniversalOver P Q R.functor φ (𝟙 _) t)
    (h : ∀ {X : Colours hP} {Y : Colours hQ} {m : x ⟶ X.1}, IsUniversalArrow P m → P.IsHomLift φ m →
      ∀ {s : X ⟶ (colourFunctor hQ hP R).obj Y}, (colourFunctor hQ hP R).IsUniversalArrowTo s →
        IsIso ((colourFunctor hP hP' A).map s)) :
    IsUniversalArrow P' (A.functor.map t) := by
  have hy : Q.obj y = FinPtd.of 1 := (R.obj_eq y).symm.trans (IsHomLift.codomain_eq P φ t)
  obtain ⟨X, m, s, hm, rfl, hs⟩ := exists_isUniversalArrowTo hP hQ R (Z := ⟨y, hy⟩) hφ ht
  obtain ⟨g, h₁, h₂⟩ := h hm (LanglandsTheory.isHomLift_of_comp_right s.2 hφ) hs
  have : IsIso (A.functor.map s.1) := ⟨g.1, congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩
  rw [A.functor.map_comp]
  exact (A.preservesUniversal m hm).comp (isUniversalArrow_of_isIso _)

end Operators

variable {k : Type u} [Field k] [CharZero k] {P Q U V S : ClassicalPrestack k}
  {Φ : P.toBasedCategory ⥤ᵇ U.toBasedCategory} {Ψ : Q.toBasedCategory ⥤ᵇ V.toBasedCategory}
  {b : P.toBasedCategory ⥤ᵇ Q.toBasedCategory} {b₀ : U.toBasedCategory ⥤ᵇ V.toBasedCategory}

/-- **A universal arrow out of a tuple of sheaves becomes its tensor product** on a part where the
arrow out of the tensor product becomes an isomorphism. -/
theorem isUniversalArrow_restrict (hΦ : IsPointEquivalence Φ) (hΨ : IsPointEquivalence Ψ)
    (α : Φ.comp b₀ ⟶ b.comp Ψ) (j : S.toBasedCategory ⥤ᵇ P.toBasedCategory)
    {c d : FinPtd.{u + 1}} {φ : c ⟶ d} (hd : d = FinPtd.of 1)
    {x : ((SSet.truncation 2).obj (valueTensor P.deRham).total).HomotopyCategory}
    {y : ((SSet.truncation 2).obj (valueTensor Q.deRham).total).HomotopyCategory}
    {t : x ⟶ (mapHo (pullValues (deRhamMap b))).obj y}
    (hφ : (valuePositions P.deRham).IsHomLift φ t)
    (ht : LanglandsSpectral.IsUniversalOver (valuePositions P.deRham) (valuePositions Q.deRham)
      (mapHo (pullValues (deRhamMap b))) φ (𝟙 _) t) {f : SheafClasses U.deRham}
    (hf : ∀ {M : sheafColours P.deRham} (m : x ⟶ ((valueColours P.deRham).obj M).1),
      IsUniversalArrow (valuePositions P.deRham) m → (valuePositions P.deRham).IsHomLift φ m →
        toSkeleton M = pullbackClass (deRhamMap Φ) f)
    (h : ∀ {M : sheafColours U.deRham} {N : sheafColours V.deRham}
      {ζ : M ⟶ (colourPullback (deRhamMap b₀)).obj N},
        (colourPullback (deRhamMap b₀)).IsUniversalArrowTo ζ → toSkeleton M = f →
          IsIso ((colourPullback (deRhamMap (j.comp Φ))).map ζ)) :
    IsUniversalArrow (valuePositions S.deRham) ((mapHo (pullValues (deRhamMap j))).map t) := by
  subst hd
  have hE := isEquivalence_colourPullback hΦ.isPointwiseEquivalence
  have hF := isEquivalence_colourPullback hΨ.isPointwiseEquivalence
  obtain ⟨i⟩ := nonempty_colourPullback_iso_of_hom α
  let E := colourPullback (deRhamMap Φ) ⋙ valueColours P.deRham
  let F := colourPullback (deRhamMap Ψ) ⋙ valueColours Q.deRham
  let θ : colourPullback (deRhamMap b₀) ⋙ E ≅
      F ⋙ colourMap (isSymmetricMonoidalFunctor_pullValues (deRhamMap b)) :=
    Functor.isoWhiskerRight i (valueColours P.deRham) ≪≫
      Functor.isoWhiskerLeft (colourPullback (deRhamMap Ψ))
        (eqToIso (colourPullback_comp_valueColours (deRhamMap b)))
  refine isUniversalArrow_map_of_isIso (isOperatorCategory_homotopyIndex (valueTensor P.deRham))
    (isOperatorCategory_homotopyIndex (valueTensor Q.deRham))
    (isOperatorCategory_homotopyIndex (valueTensor S.deRham))
    (ofSymMon (isSymmetricMonoidalFunctor_pullValues (deRhamMap b)))
    (ofSymMon (isSymmetricMonoidalFunctor_pullValues (deRhamMap j))) hφ ht
    fun {X Y m} hm hm' {s} hs => ?_
  refine isIso_map_of_equivalent_square θ
    (colourMap (isSymmetricMonoidalFunctor_pullValues (deRhamMap j))) hs fun {M N u} e hu => ?_
  let i' : ((valueColours P.deRham).obj ((colourPullback (deRhamMap Φ)).obj M)).1 ≅ X.1 :=
    Functor.Fiber.fiberInclusion.mapIso e
  have hi : (valuePositions P.deRham).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) i'.inv := e.inv.2
  have hM : toSkeleton M = f := by
    refine (bijective_pullbackClass hΦ.isPointwiseEquivalence).1 ?_
    rw [← Tori.toSkeleton_colourPullback]
    exact hf (m ≫ i'.inv) (hm.comp (isUniversalArrow_of_isIso i'.inv))
      (Category.comp_id φ ▸ inferInstance)
  have h₁ := h hu hM
  rw [colourPullback_deRhamMap_comp] at h₁
  have h₂ : IsIso ((colourPullback (deRhamMap j) ⋙ valueColours S.deRham).map
      ((colourPullback (deRhamMap Φ)).map u)) :=
    inferInstanceAs (IsIso ((valueColours S.deRham).map
      ((colourPullback (deRhamMap Φ) ⋙ colourPullback (deRhamMap j)).map u)))
  exact (NatIso.isIso_map_iff (eqToIso (colourPullback_comp_valueColours (deRhamMap j))) _).1 h₂

end SatakeTheory.MainEquivalence

end
