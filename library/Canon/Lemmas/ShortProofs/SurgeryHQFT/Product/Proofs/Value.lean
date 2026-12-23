/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Filling
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Renaming
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Proofs.Trace

/-!
# The value of a filling coloured by products

With the products of representatives as representatives in the `G`-centre the surgery formula of a
filling coloured by products is the product of the formula of the crossed category and of that of
its neutral component with reversed braiding.

## Main definitions

* `ShortProofs.SurgeryHQFT.prodReps`: the products of representatives.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open CategoryTheory.PivotalCategoryB (scalarTrace scalarDim)
open TensorCat.Grading (Crossing Anchor)

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

section Reps

variable (S : BraidedGCrossed k G C) {N : G → ℕ} (R : ∀ g, Fin (N g) → C) {N₁ : ℕ}
  (I : Fin N₁ → C) (hI : ∀ i, S.grading.component 1 (I i))

/-- The products of the representatives of a degree and of those of degree `1`. -/
def prodReps (g : G) (i : Fin (N g * N₁)) : S.grading.GCentre :=
  prodObj S (R g (finProdFinEquiv.symm i).1) (I (finProdFinEquiv.symm i).2)
    (hI (finProdFinEquiv.symm i).2)

theorem prodReps_mem (hR : ∀ g i, S.grading.component g (R g i)) (g : G) (i : Fin (N g * N₁)) :
    S.grading.component g (prodReps S R I hI g i).1 :=
  prodObj_mem S (hR g _) (hI _)

end Reps

variable [RightRigidCategory C] [PivotalCategoryB C]

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] in
/-- A conjugate of a conjugate by equalities. -/
theorem eqToHom_conj {E : Type*} [Category E] {A B A' B' A'' B'' : E} (x : A ⟶ B) (p : A'' = A')
    (q : A' = A) (r : B = B') (s : B' = B'') :
    eqToHom (p.trans q) ≫ x ≫ eqToHom (r.trans s) =
      eqToHom p ≫ (eqToHom q ≫ x ≫ eqToHom r) ≫ eqToHom s := by
  subst p q r s
  simp

/-- Equal colours give the same invariant. -/
theorem couponBraidTrace_congr (S : BraidedGCrossed k G C) {ι : Type} {V V' : ι → C} (e : V' = V)
    {m : ℕ} (inputs outputs : Fin m → List (G × ι)) (shift : Fin m → G)
    (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))
    (f' : ∀ c, rowObj S V' (inputs c) ⟶ rowObj S V' (outputs c))
    (hf : ∀ c, f' c = eqToHom (by rw [e]) ≫ f c ≫ eqToHom (by rw [e]))
    (d : ι → G) (hV : ∀ i, S.grading.component (d i) (V i))
    (hV' : ∀ i, S.grading.component (d i) (V' i)) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (segs : List (Fin m ⊕ (G × ι)))
    (h : wordRow d w (layerBottom outputs shift segs) = layerTop inputs shift segs) :
    couponBraidTrace S V' inputs outputs shift f' d hV' w segs h =
      couponBraidTrace S V inputs outputs shift f d hV w segs h := by
  subst e
  obtain rfl : f' = f := funext fun c => by simpa using hf c
  rfl

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsIdempotentComplete C] {S : BraidedGCrossed k G C} (hγ : S.grading.IsGFusion k)
  (a : ∀ g, Anchor k S.grading g)
  (cr : ∀ (g : G) (A : S.grading.GCentre), Crossing S.grading g A)
  {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

include hγ in
/-- **The value of a filling coloured by products** is the product of the two values. -/
theorem value_toProd (Q : SurgeryPresentation P) (A : NeutralDecoration P) (D D' : k) (N : G → ℕ)
    (R : ∀ g, Fin (N g) → C) (hR : ∀ g i, S.grading.component g (R g i)) {N₁ : ℕ}
    (I : Fin N₁ → C) (hI : ∀ i, S.grading.component 1 (I i)) :
    letI := Grading.GCentre.rightRigid S.grading
    letI := Grading.GCentre.pivotal S.grading
    (SurgeryPresentation.toProd a cr P A Q).value (D * D') (fun g => N g * N₁)
        (prodReps S R I hI) (fun g i => prodReps_mem S R I hI hR g i) =
      Q.value D N R hR * revValue Q A D' I hI := by
  classical
  let _ := Grading.GCentre.rightRigid S.grading
  let _ := Grading.GCentre.pivotal S.grading
  unfold FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.value revValue
  rw [mul_mul_mul_comm, ← mul_zpow, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine congrArg₂ _ rfl ?_
  let e : (∀ c, Fin (N (Q.linkDegree c) * N₁)) ≃
      (∀ c, Fin (N (Q.linkDegree c))) × (Fin Q.components → Fin N₁) :=
    (Equiv.piCongrRight fun _ => finProdFinEquiv.symm).trans
      { toFun := fun p => (fun c => (p c).1, fun c => (p c).2)
        invFun := fun p c => (p.1 c, p.2 c)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun l => ?_
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => ?_) ?_
  · exact scalarDim_prodObj S hγ _ _ _
  have hV : (SurgeryPresentation.toProd a cr P A Q).drawnColour (fun g => N g * N₁)
      (prodReps S R I hI) l = prodColour S (Q.drawnColour N R (e l).1)
        (Sum.elim A.colour fun c => I ((e l).2 c))
        (fun i => match i with
          | .inl i => A.colour_mem i
          | .inr c => hI _) := funext fun i => by rcases i with i | i <;> rfl
  have hS : ∀ i, S.grading.component (Sum.elim P.colouring.degree Q.linkDegree i)
      (Q.drawnColour N R (e l).1 i) := fun i => match i with
    | .inl i => P.colouring.colour_mem i
    | .inr c => hR _ _
  refine (couponBraidTrace_congr (Crossing.structure' a cr) hV _ _ _ _ _ (fun c => ?_) _
    (fun i => prodObj_mem S (hS i) _) _ _ _ _).trans
    (couponBraidTrace_prod S hγ a cr _ _ _ _ hS _ _ _ (Q.drawnHom N R (e l).1)
      (drawnNeutralHom Q A fun c => I ((e l).2 c)) _ _ _)
  have hr := rowObj_map_prodHom S a cr (Q.drawnColour N R (e l).1)
    (Sum.elim A.colour fun c => I ((e l).2 c))
    (fun i => match i with
      | .inl i => A.colour_mem i
      | .inr c => hI _) Sum.inl P.colouring.inputs P.colouring.outputs P.colouring.hom A.hom c
  refine Eq.trans ?_ (congrArg (fun m => _ ≫ m ≫ _) hr)
  exact eqToHom_conj (prodHom S P.colouring.colour A.colour A.colour_mem a cr P.colouring.inputs
    P.colouring.outputs P.colouring.hom A.hom c) _ _ _ _

end ShortProofs.SurgeryHQFT

end
