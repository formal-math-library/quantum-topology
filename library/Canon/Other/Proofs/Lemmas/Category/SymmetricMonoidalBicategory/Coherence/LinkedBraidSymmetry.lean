import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidTransport
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LinkedInvolution

/-!
# The picks of the exchanged letters in a braid move

A braid move is a composite of cancellations and the braid move with two letters exchanged. So if
a braid move links at the pick of its first letter, it links at those of the other two.
-/

namespace Canon.SymmetricMonoidalBicategoryData.SwapWord

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {O : Type o}

/-- Two opposite exchanges behind a letter cancel. -/
abbrev cancelLift (z x y : O) (L : List O) :
    SwapMove (.comp (.lift z (.swap x y L)) (.lift z (.swap y x L))) (.id (z :: x :: y :: L)) :=
  (SwapMove.liftComp z _ _).trans
    ((SwapMove.lift z (.involution x y L)).trans (.liftId z _))

/-- A braid move made from the one with the first two letters exchanged. -/
abbrev braidFromFst (x y z : O) (L : List O) :
    SwapMove (.comp (.swap x y (z :: L)) (.comp (.lift y (.swap x z L)) (.swap y z (x :: L))))
      (.comp (.lift x (.swap y z L)) (.comp (.swap x z (y :: L)) (.lift z (.swap x y L)))) :=
  (SwapMove.whiskerLeft _
    ((((SwapMove.rightUnit _).symm.trans (.whiskerLeft _ (cancelLift z y x L).symm)).trans
      (SwapMove.assoc _ _ _).symm).trans
    ((SwapMove.whiskerRight ((SwapMove.assoc _ _ _).trans (SwapMove.braid y x z L).symm) _).trans
      ((SwapMove.assoc _ _ _).trans (.whiskerLeft _ (.assoc _ _ _)))))).trans
  ((SwapMove.assoc _ _ _).symm.trans
    ((SwapMove.whiskerRight (.involution x y (z :: L)) _).trans (.leftUnit _)))

/-- A braid move made from the one with the last two letters exchanged. -/
abbrev braidFromSnd (x y z : O) (L : List O) :
    SwapMove (.comp (.swap x y (z :: L)) (.comp (.lift y (.swap x z L)) (.swap y z (x :: L))))
      (.comp (.lift x (.swap y z L)) (.comp (.swap x z (y :: L)) (.lift z (.swap x y L)))) :=
  (((SwapMove.leftUnit _).symm.trans (.whiskerRight (cancelLift x y z L).symm _)).trans
    (SwapMove.assoc _ _ _)).trans
  (SwapMove.whiskerLeft _
    (((SwapMove.whiskerLeft _ (SwapMove.assoc _ _ _).symm).trans
      (SwapMove.assoc _ _ _).symm).trans
    ((SwapMove.whiskerRight (SwapMove.braid x z y L).symm _).trans
      ((SwapMove.assoc _ _ _).trans (.whiskerLeft _
        ((SwapMove.assoc _ _ _).trans
          ((SwapMove.whiskerLeft _ (.involution z y (x :: L))).trans (.rightUnit _))))))))

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] (obj : O → M)

theorem cancelLift_eval (z x y : O) (L : List O) :
    (cancelLift z x y L).eval obj =
      cancelTensorLeft (obj z) (swapHeadInvolution (obj x) (obj y) (nest obj L)) := by
  simp only [SwapMove.eval]

/-- A braid move is the composite through the one with the first two letters exchanged. -/
theorem braidFromFst_eval (x y z : O) (L : List O) :
    (braidFromFst x y z L).eval obj = (SwapMove.braid x y z L).eval obj := by
  have hE := swapHeadBraid_swap_fst (obj x) (obj y) (obj z) (nest obj L)
  have hz := isZigzag_swapHeadInvolution (obj y) (obj x) (nest obj (z :: L))
  have i := swapHeadInvolution (obj x) (obj y) (nest obj (z :: L))
  ext
  refine whiskerLeft_injective_of_iso (f := swapHead (obj y) (obj x) (nest obj (z :: L))) i ?_
  rw [← cancelLift_eval obj z y x L] at hE
  simp only [SwapMove.eval]
  change _ = _ ◁ (swapHeadBraid (obj x) (obj y) (obj z) (nest obj L)).hom
  simp only [SwapMove.eval] at hE
  generalize compTensorLeft (obj z) _ _ ≪≫ _ = κ at hE ⊢
  generalize swapHeadBraid (obj x) (obj y) (obj z) (nest obj L) = B at hE ⊢
  generalize swapHeadBraid (obj y) (obj x) (obj z) (nest obj L) = B' at hE ⊢
  generalize swapHeadInvolution (obj x) (obj y) (nest obj (z :: L)) = ε at hz ⊢
  generalize swapHeadInvolution (obj y) (obj x) (nest obj (z :: L)) = ε' at hz hE ⊢
  simp only [IsZigzag] at hz
  dsimp [whiskerLeftIso, whiskerRightIso] at hE hz ⊢
  let S' := swapHead (obj y) (obj x) (nest obj (z :: L))
  let W := tensorHom (𝟙 (obj y)) (swapHead (obj x) (obj z) (nest obj L)) ≫
    swapHead (obj y) (obj z) (nest obj (x :: L))
  let X := tensorHom (𝟙 (obj z)) (swapHead (obj x) (obj y) (nest obj L))
  calc
    _ = 𝟙 _ ⊗≫ (S' ≫ swapHead (obj x) (obj y) (nest obj (z :: L))) ◁ (W ◁ κ.inv) ⊗≫
          (S' ≫ swapHead (obj x) (obj y) (nest obj (z :: L))) ◁ (B'.inv ▷ X) ⊗≫
          ((α_ _ _ _).hom ≫ S' ◁ ε.hom ≫ (ρ_ _).hom) ▷
            (tensorHom (𝟙 (obj x)) (swapHead (obj y) (obj z) (nest obj L)) ≫
              swapHead (obj x) (obj z) (nest obj (y :: L)) ≫ X) ⊗≫ 𝟙 _ := by
      simp only [S', W, X]; bicategory
    _ = 𝟙 _ ⊗≫ (S' ≫ swapHead (obj x) (obj y) (nest obj (z :: L))) ◁
            (W ◁ κ.inv ⊗≫ B'.inv ▷ X) ⊗≫
          (ε'.hom ▷ S' ≫ (λ_ S').hom) ▷
            (tensorHom (𝟙 (obj x)) (swapHead (obj y) (obj z) (nest obj L)) ≫
              swapHead (obj x) (obj z) (nest obj (y :: L)) ≫ X) ⊗≫ 𝟙 _ := by
      rw [← hz]; simp only [S', W, X]; bicategory
    _ = 𝟙 _ ⊗≫ ((S' ≫ swapHead (obj x) (obj y) (nest obj (z :: L))) ◁
            (W ◁ κ.inv ⊗≫ B'.inv ▷ X ⊗≫
              𝟙 (S' ≫ tensorHom (𝟙 (obj x)) (swapHead (obj y) (obj z) (nest obj L)) ≫
                swapHead (obj x) (obj z) (nest obj (y :: L)) ≫ X)) ≫
          ε'.hom ▷ _) ⊗≫ 𝟙 _ := by
      simp only [S', W, X]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (S' ≫ swapHead (obj x) (obj y) (nest obj (z :: L)) ≫ W) ⊗≫
            ε'.hom ▷ W ⊗≫ 𝟙 W) ⊗≫ W ◁ κ.inv ⊗≫ B'.inv ▷ X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; simp only [S', W, X]; bicategory
    _ = 𝟙 _ ⊗≫ S' ◁ B.hom ⊗≫ B'.hom ▷ X ⊗≫ W ◁ (κ.hom ≫ κ.inv) ⊗≫
          B'.inv ▷ X ⊗≫ 𝟙 _ := by
      simp only [S', W, X]; rw [← hE]; bicategory
    _ = 𝟙 _ ⊗≫ S' ◁ B.hom ⊗≫ (B'.hom ≫ B'.inv) ▷ X ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; simp only [S', W, X]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; simp only [S', X]; bicategory

/-- A braid move is the composite through the one with the last two letters exchanged. -/
theorem braidFromSnd_eval (x y z : O) (L : List O) :
    (braidFromSnd x y z L).eval obj = (SwapMove.braid x y z L).eval obj := by
  have hE := swapHeadBraid_swap_snd (obj x) (obj y) (obj z) (nest obj L)
  have hz := isZigzag_swapHeadInvolution (obj z) (obj y) (nest obj (x :: L))
  have i := swapHeadInvolution (obj z) (obj y) (nest obj (x :: L))
  ext
  refine whiskerRight_injective_of_iso (f := swapHead (obj z) (obj y) (nest obj (x :: L))) i ?_
  rw [← cancelLift_eval obj x y z L] at hE
  simp only [SwapMove.eval]
  change _ = (swapHeadBraid (obj x) (obj y) (obj z) (nest obj L)).hom ▷ _
  simp only [SwapMove.eval] at hE
  generalize compTensorLeft (obj x) _ _ ≪≫ _ = κ at hE ⊢
  generalize swapHeadBraid (obj x) (obj y) (obj z) (nest obj L) = B at hE ⊢
  generalize swapHeadBraid (obj x) (obj z) (obj y) (nest obj L) = B' at hE ⊢
  generalize swapHeadInvolution (obj z) (obj y) (nest obj (x :: L)) = ε at hz ⊢
  generalize swapHeadInvolution (obj y) (obj z) (nest obj (x :: L)) = ε' at hz hE ⊢
  simp only [IsZigzag] at hz
  dsimp [whiskerLeftIso, whiskerRightIso] at hE hz ⊢
  let S' := swapHead (obj z) (obj y) (nest obj (x :: L))
  let S := swapHead (obj y) (obj z) (nest obj (x :: L))
  let W := swapHead (obj x) (obj y) (nest obj (z :: L)) ≫
    tensorHom (𝟙 (obj y)) (swapHead (obj x) (obj z) (nest obj L))
  let D := tensorHom (𝟙 (obj x)) (swapHead (obj y) (obj z) (nest obj L))
  let Q := D ≫ swapHead (obj x) (obj z) (nest obj (y :: L)) ≫
    tensorHom (𝟙 (obj z)) (swapHead (obj x) (obj y) (nest obj L))
  calc
    _ = 𝟙 _ ⊗≫ κ.inv ▷ (W ≫ S ≫ S') ⊗≫ D ◁ B'.inv ▷ (S ≫ S') ⊗≫
          Q ◁ (ε.hom ▷ S' ≫ (λ_ S').hom) ⊗≫ 𝟙 _ := by
      simp only [S', S, W, D, Q]; bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 W ⊗≫ κ.inv ▷ W ⊗≫ D ◁ B'.inv ⊗≫ 𝟙 (Q ≫ S')) ▷ (S ≫ S') ≫
          (Q ≫ S') ◁ ε'.hom) ⊗≫ 𝟙 _ := by
      rw [hz]; simp only [S', S, W, D, Q]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 ((swapHead (obj x) (obj y) (nest obj (z :: L)) ≫
            tensorHom (𝟙 (obj y)) (swapHead (obj x) (obj z) (nest obj L)) ≫ S) ≫ S') ⊗≫
            W ◁ ε'.hom ⊗≫ 𝟙 W) ⊗≫ κ.inv ▷ W ⊗≫
          D ◁ B'.inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; simp only [S', S, W, D, Q]; bicategory
    _ = 𝟙 _ ⊗≫ B.hom ▷ S' ⊗≫ D ◁ B'.hom ⊗≫ (κ.hom ≫ κ.inv) ▷ W ⊗≫
          D ◁ B'.inv ⊗≫ 𝟙 _ := by
      simp only [S', S, W, D]; rw [← hE]; bicategory
    _ = 𝟙 _ ⊗≫ B.hom ▷ S' ⊗≫ D ◁ (B'.hom ≫ B'.inv) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; simp only [S', W, D]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; simp only [S', D]; bicategory

variable {obj}

/-- A braid move links at the pick of its middle letter, if braid moves link at the pick of their
first letter. -/
theorem braid_snd_linked
    (H : ∀ (x y z : O) (L : List O), Pulled.Linked obj ((SwapMove.braid x y z L).eval obj)
      (pull obj _ (.tail z (.tail y (.head L)))) (pull obj _ (.tail z (.tail y (.head L)))))
    (x y z : O) (L : List O) :
    Pulled.Linked obj ((SwapMove.braid x y z L).eval obj)
      (pull obj _ (.tail z (.head (x :: L)))) (pull obj _ (.tail z (.head (x :: L)))) := by
  rw [← braidFromFst_eval obj x y z L]
  have hc : IsLinked ((cancelLift z y x L).eval obj) :=
    IsLinked.trans (isLinked_liftComp z _ _) (IsLinked.trans
      (isLinked_lift z (.involution y x L) (isLinked_involution y x L)) (isLinked_liftId z _))
  refine Pulled.Linked.trans (linked_whiskerLeft _ ?_)
    (IsLinked.trans (IsLinked.symm (isLinked_assoc _ _ _))
      (IsLinked.trans (IsLinked.whiskerRight (isLinked_involution x y (z :: L)) _)
        (isLinked_leftUnit _)) _)
  refine Pulled.Linked.trans
    (IsLinked.trans (IsLinked.trans (IsLinked.symm (isLinked_rightUnit _))
        (IsLinked.whiskerLeft _ (IsLinked.symm hc)))
      (IsLinked.symm (isLinked_assoc _ _ _)) _)
    (Pulled.Linked.trans (linked_whiskerRight _ ?_)
      (IsLinked.trans (isLinked_assoc _ _ _) (IsLinked.whiskerLeft _ (isLinked_assoc _ _ _)) _))
  exact (isLinked_assoc _ _ _ _).trans (H y x z L).symm

/-- A braid move links at the pick of its last letter, if braid moves link at the pick of their
middle letter. -/
theorem braid_last_linked
    (H : ∀ (x y z : O) (L : List O), Pulled.Linked obj ((SwapMove.braid x y z L).eval obj)
      (pull obj _ (.tail z (.head (x :: L)))) (pull obj _ (.tail z (.head (x :: L)))))
    (x y z : O) (L : List O) :
    Pulled.Linked obj ((SwapMove.braid x y z L).eval obj)
      (pull obj _ (.head (y :: x :: L))) (pull obj _ (.head (y :: x :: L))) := by
  rw [← braidFromSnd_eval obj x y z L]
  have hc : IsLinked ((cancelLift x y z L).eval obj) :=
    IsLinked.trans (isLinked_liftComp x _ _) (IsLinked.trans
      (isLinked_lift x (.involution y z L) (isLinked_involution y z L)) (isLinked_liftId x _))
  refine Pulled.Linked.trans
    (IsLinked.trans (IsLinked.trans (IsLinked.symm (isLinked_leftUnit _))
        (IsLinked.whiskerRight (IsLinked.symm hc) _)) (isLinked_assoc _ _ _) _)
    (linked_whiskerLeft _ ?_)
  refine Pulled.Linked.trans
    (IsLinked.trans (IsLinked.whiskerLeft _ (IsLinked.symm (isLinked_assoc _ _ _)))
      (IsLinked.symm (isLinked_assoc _ _ _)) _)
    (Pulled.Linked.trans (linked_whiskerRight _ ?_)
      (IsLinked.trans (isLinked_assoc _ _ _) (IsLinked.whiskerLeft _
        (IsLinked.trans (isLinked_assoc _ _ _)
          (IsLinked.trans (IsLinked.whiskerLeft _ (isLinked_involution z y (x :: L)))
            (isLinked_rightUnit _)))) _))
  exact (H x z y L).symm

end Canon.SymmetricMonoidalBicategoryData.SwapWord
