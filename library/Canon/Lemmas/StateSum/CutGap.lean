/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.CutChange
import Canon.Lemmas.StateSum.RowTree

/-!
# A block cut from the top pushed past a gap

A slit whose cut goes from the top has its block in the induced object of the degree of the top
side.  Pushed past the two sides of the next gap it is the block with the cut from the bottom:
the two triangles of the gap, seen from the side at the top, are the tree of the gap.

## Main results

* `StateSum.segIota_gap`: the push.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat Pivotal
  TensorCat.Grading.GCentre

universe u u₁ v₁ w

noncomputable section

namespace StateSum

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  {J : Type*} (S S' : J → C) (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  {G : Type w} [Group G] {γ : Grading G C} {a b g : G} {n m : ℕ} {P : Fin n → C} {Q : Fin m → C}
  (hP : γ.IsRepresentativeSimples k a P) (hQ : γ.IsRepresentativeSimples k b Q) (V : C)
  [HasBiproduct (summand P (duals P) V)] [HasBiproduct (summand Q (duals Q) V)]

include hcyc hsep

/-- **A block cut from the top pushed past a gap** is the block cut from the bottom, behind the
tree of the gap. -/
theorem segIota_gap (top down up low across : J) (i i' : I₀)
    (hT : γ.component a (S' top)) (hD : γ.component b (S down))
    (hZ : γ.component g (S up ⊗ S low)) (he : a * g = b) :
    letI := (D top).symm.exactPairing
    letI := (D down).exactPairing
    letI := (D up).exactPairing
    letI := (D low).exactPairing
    (S top ◁ V ◁ (node (vec012 S S' D B B' across down low i')
        (vec021 S S' D B B' top up across i) (𝟙 (S low)) ≫
        (α_ (S' top) (S up) (S low)).hom)) ⊗≫
      segIota hP V (S' top) hT (S top) ▷ (S up ⊗ S low) ≫
        segHom hP hQ V (S up ⊗ S low) (S' low ⊗ S' up) hZ he =
    gapMap S S' D B B' top across down up low i i' ▷ (V ⊗ S down) ≫
      (α_ (S up ⊗ S low) (S' down) (V ⊗ S down)).hom ≫
        (S up ⊗ S low) ◁ segIota hQ V (S down) hD (S' down) := by
  let _ := (D top).symm.exactPairing
  let _ := (D down).exactPairing
  let _ := (D up).exactPairing
  let _ := (D low).exactPairing
  set O := labelledEdges S S' D (pairsFour low down across top up down) with hO
  set T := labelledState S S' D (pairsFour low down across top up down) B B'
    (statesFour i i i' i') with hT'
  have hE : O.IsEquivariant T := EdgeObjects.isEquivariant_toOrder _ hcyc hsep _
  have h₁ : rightMate (S down) (S' down) (S' top ⊗ (S up ⊗ S low))
        ((S' low ⊗ S' up) ⊗ S top)
        (vec012 S S' D B B' across down low i' ≫
          vec021 S S' D B B' top up across i ▷ S low ≫ (α_ _ _ _).hom) =
      (α_ (S' low) (S' up) (S top)).hom ≫
        S' low ◁ (T 2 3 1 (by decide) (by decide) (by decide)).2 ≫
          (T 2 1 0 (by decide) (by decide) (by decide)).2 :=
    hE.rightMate_two (x := 0) (y := 1) (z := 2) (w := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have h₂ : gapMap S S' D B B' top across down up low i i' =
      (λ_ (S top)).inv ≫ η_ (S up ⊗ S low) (S' low ⊗ S' up) ▷ S top ≫
        (α_ _ _ _).hom ≫ (S up ⊗ S low) ◁ ((α_ (S' low) (S' up) (S top)).hom ≫
          S' low ◁ (T 2 3 1 (by decide) (by decide) (by decide)).2 ≫
            (T 2 1 0 (by decide) (by decide) (by decide)).2) := by
    refine Eq.trans ?_ (hE.fst_two_eq (x := 0) (y := 1) (z := 2) (w := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    rw [gapMap, node, id_tensorHom, Category.assoc]
    rfl
  have hmem : γ.component b (S' top ⊗ (S up ⊗ S low)) := mem_mul he hT hZ
  rw [h₂, ← h₁, node, tensorHom_id, Category.assoc]
  refine Eq.trans ?_ (pushR_iotaOf (U' := S' down) (W' := S top) (Z' := S' low ⊗ S' up) (duals Q) V
    hQ.homOrthogonal (exists_eq_smul hQ)
    (hQ.nonempty_decomposition hmem).some (hQ.nonempty_decomposition hD).some _)
  rw [segIota_segHom, segComp]
  rfl

end StateSum
