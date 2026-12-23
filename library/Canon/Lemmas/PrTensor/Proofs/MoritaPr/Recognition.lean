import Canon.Lemmas.PrTensor.BrTensLabels
import Canon.Lemmas.PrTensor.TensLabels
import Canon.Lemmas.TensorCat.TC.Witnesses.Recognition
import Canon.PrTensor.Presentation

/-!
# Maps that preserve the labels of braided tensor categories are equivalences

Let the cells of two functors on Segal's category `Γ` be labelled by all those of the symmetric
monoidal 4-category `BrTens` of braided tensor categories.  A map between them that carries the
labels of the one to those of the other is a weak homotopy equivalence at every level.  So two
symmetric monoidal 4-categories with such labels are equivalent as soon as a symmetric monoidal
functor between them preserves the labels.  The same holds for the 3-category `Tens` of tensor
categories.

## Main definitions and results

* `PrTensor.BrTensLabels.IsCarried.isWeakEquivalence`: maps that carry labels by `BrTens` to labels
  by `BrTens`.
* `PrTensor.TensLabels.PreservesLabels`, `PrTensor.TensLabels.PreservesLabels.isWeakEquivalence`:
  maps that carry labels by `Tens` to labels by `Tens`.
* `HigherCat.isWeakEquivalence_of_isDwyerKanEquivalence`: maps of symmetric monoidal complete fold
  Segal spaces.
-/

universe v u

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.NUpleSimplicialSpace TensorCat

namespace HigherCat

/-- A map of symmetric monoidal complete fold Segal spaces is a weak homotopy equivalence at every
level if it is a Dwyer–Kan equivalence of the underlying fold Segal spaces. -/
theorem isWeakEquivalence_of_isDwyerKanEquivalence {n : ℕ}
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} n} (hA : IsSymmetricMonoidalComplete A)
    (hA' : IsSymmetricMonoidalComplete A') {φ : A ⟶ A'}
    (h : IsDwyerKanEquivalence (φ.app (1 : ℕ))) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((φ.app m).app K) := by
  have h₁ := h.isWeakEquivalence_app_of_isCompleteNFoldSegal (hA.2 _) (hA'.2 _) K
  have := (hA.2 (1 : ℕ)).2.1 K.unop
  have := (hA'.2 (1 : ℕ)).2.1 K.unop
  refine IsWeakEquivalence.of_comp_right (hA'.1.2 m K) ?_
  have e : (φ.app m).app K ≫
      Pi.lift (fun β : Fin m => (A'.map (SegalGamma.segalMorphism m β)).app K) =
      Pi.lift (fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app K) ≫
        Limits.Pi.map fun _ : Fin m => (φ.app (1 : ℕ)).app K := by
    refine Pi.hom_ext _ _ fun β => ?_
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π, Pi.lift_π, Pi.lift_π_assoc,
      ← NatTrans.comp_app, ← φ.naturality, NatTrans.comp_app]
  exact e ▸ (hA.1.2 m K).comp (isWeakEquivalence_pi_map fun _ => h₁)

end HigherCat

namespace PrTensor

variable {k : Type u} [Field k]

/-! ### The 4-category of braided tensor categories -/

namespace BrTensLabels

variable {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensLabels (⊤ : SubBrTens k) A}
  {P' : BrTensLabels (⊤ : SubBrTens k) A'} {F : A' ⟶ A}

/-- A map that carries the labels by all cells of `BrTens` to such labels is a Dwyer–Kan equivalence
of the underlying 4-fold Segal spaces. -/
theorem IsCarried.isDwyerKanEquivalence (h : P'.IsCarried P F) :
    IsDwyerKanEquivalence (F.app (1 : ℕ)) := by
  have c {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 1)} (hX : IsCompleteNFoldSegal X) (x y) :
      IsCompleteNFoldSegal (X.homSpace x y) :=
    HigherFusion.PairEquivalence.isCompleteNFoldSegal_homSpace hX x y
  have h₁ := P'.complete_values (1 : ℕ)
  have h₁' := P.complete_values (1 : ℕ)
  refine isDwyerKanEquivalence_of_labels h₁ h₁' h.obj P'.obj_essSurj P.obj_essSurj fun X Y =>
    isDwyerKanEquivalence_of_labels (c h₁ _ _) (c h₁' _ _) h.one P'.one_essSurj P.one_essSurj
      fun C D => isDwyerKanEquivalence_of_labels (c (c h₁ _ _) _ _) (c (c h₁' _ _) _ _) h.two
        P'.two_essSurj P.two_essSurj fun M N =>
          isDwyerKanEquivalence_of_labels (c (c (c h₁ _ _) _ _) _ _) (c (c (c h₁' _ _) _ _) _ _)
            h.three P'.three_essSurj P.three_essSurj fun f g =>
              isWeakEquivalence_of_isHomotopyDiscrete (P'.four_discrete f g)
                (P.four_discrete (topThree f) (topThree g)) ⟨fun a b hab => ?_, fun b => ?_⟩
  · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    obtain ⟨η, hη⟩ := P'.four_surjective x
    obtain ⟨θ, hθ⟩ := P'.four_surjective y
    obtain rfl := P.four_injective (f := topThree f) (g := topThree g) η θ
      ((congrArg SSet.π₀.mk (h.four η)).symm.trans
        (((congrArg (SSet.mapπ₀ _) hη).trans (hab.trans (congrArg (SSet.mapπ₀ _) hθ).symm)).trans
          (congrArg SSet.π₀.mk (h.four θ))))
    exact hη.symm.trans hθ
  · obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    obtain ⟨η, hη⟩ := P.four_surjective (f := topThree f) (g := topThree g) y
    exact ⟨SSet.π₀.mk (P'.four (f := f) (g := g) η),
      (congrArg SSet.π₀.mk (h.four (f := f) (g := g) η)).trans hη⟩

/-- **A map that carries labels to labels is an equivalence.** A map between two functors on Segal's
category `Γ` whose cells are labelled by all those of `BrTens` is a weak homotopy equivalence at
every level if it sends every labelled cell to the one with the same label. -/
theorem IsCarried.isWeakEquivalence (h : P'.IsCarried P F) (m : SegalGamma)
    (K : (Fin 4 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((F.app m).app K) :=
  isWeakEquivalence_of_isDwyerKanEquivalence ⟨P'.symmetricMonoidal, P'.complete_values⟩
    ⟨P.symmetricMonoidal, P.complete_values⟩ h.isDwyerKanEquivalence m K

end BrTensLabels

/-! ### The 3-category of tensor categories -/

namespace TensLabels

variable {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}

/-- Let `P` and `P'` label the cells of `A` and `A'` by those of the 3-category `Tens` of tensor
categories. A map `φ` from `A` to `A'` *preserves the labels* if it carries the objects, the
1-morphisms and the 2-morphisms that `P` labels to those with the same labels in `P'`, and the
3-morphisms up to paths. -/
structure PreservesLabels (P : TensLabels k A) (P' : TensLabels k A') (φ : A ⟶ A') : Prop where
  obj (C) : objMap (φ.app (1 : ℕ)) (P.obj C) = P'.obj C
  one {C D : TensCat k} (M : BimodCatB C D) :
    objMap (homSpaceMapOfEq (φ.app (1 : ℕ)) (obj C) (obj D)) (P.one M) = P'.one M
  two {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N) :
    objMap (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (obj C) (obj D)) (one M) (one N))
      (P.two f) = P'.two f
  three {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N} (η : f ⟶ g) :
    IsEquivalentObj _
      (objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (obj C) (obj D))
        (one M) (one N)) (two f) (two g)) (P.three η)) (P'.three η)

/-- A map that preserves the labels is a Dwyer–Kan equivalence of the underlying 3-fold Segal
spaces. -/
theorem PreservesLabels.isDwyerKanEquivalence {P : TensLabels k A} {P' : TensLabels k A'}
    {φ : A ⟶ A'} (h : P.PreservesLabels P' φ) : IsDwyerKanEquivalence (φ.app (1 : ℕ)) := by
  have c {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 1)} (hX : IsCompleteNFoldSegal X) (x y) :
      IsCompleteNFoldSegal (X.homSpace x y) :=
    HigherFusion.PairEquivalence.isCompleteNFoldSegal_homSpace hX x y
  have h₁ := P.monoidal.2 (1 : ℕ)
  have h₁' := P'.monoidal.2 (1 : ℕ)
  refine isDwyerKanEquivalence_of_labels h₁ h₁' h.obj P.obj_essSurj P'.obj_essSurj fun C D =>
    isDwyerKanEquivalence_of_labels (c h₁ _ _) (c h₁' _ _) h.one P.one_essSurj P'.one_essSurj
      fun M N => isDwyerKanEquivalence_of_labels (c (c h₁ _ _) _ _) (c (c h₁' _ _) _ _) h.two
        P.two_essSurj P'.two_essSurj fun f g =>
          isWeakEquivalence_of_isHomotopyDiscrete (P.three_discrete f g) (P'.three_discrete f g)
            ⟨fun a b hab => ?_, fun b => ?_⟩
  · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    obtain ⟨η, hη⟩ := P.three_surjective x
    obtain ⟨θ, hθ⟩ := P.three_surjective y
    obtain rfl := P'.three_injective η θ ((h.three η).symm.trans
      (((congrArg (SSet.mapπ₀ _) hη).trans (hab.trans (congrArg (SSet.mapπ₀ _) hθ).symm)).trans
        (h.three θ)))
    exact hη.symm.trans hθ
  · obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    obtain ⟨η, hη⟩ := P'.three_surjective y
    exact ⟨SSet.π₀.mk (P.three η), (h.three η).trans hη⟩

/-- **A map that preserves the labels is an equivalence.** A map between two functors on Segal's
category `Γ` whose cells are labelled by those of the 3-category of tensor categories is a weak
homotopy equivalence at every level if it carries the labels of the one to those of the other. -/
theorem PreservesLabels.isWeakEquivalence {P : TensLabels k A} {P' : TensLabels k A'}
    {φ : A ⟶ A'} (h : P.PreservesLabels P' φ) (m : SegalGamma)
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((φ.app m).app K) :=
  isWeakEquivalence_of_isDwyerKanEquivalence P.monoidal P'.monoidal h.isDwyerKanEquivalence m K

end TensLabels

end PrTensor
