/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.DrawnColours
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# Isomorphic representatives in the surgery formula

The surgery formula does not change when the representatives are replaced by isomorphic
objects.

## Main results

* `ShortProofs.SurgeryHQFT.value_eq_of_iso`
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.SurgeryHQFT HQFT
  FieldTheoryResults.SurgeryHQFT
open CategoryTheory.PivotalCategoryB (scalarDim scalarDim_eq_of_iso)

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

variable [MonoidalPreadditive C] {P : Filling S φ}

/-- **The value of a presentation** does not change for isomorphic representatives. -/
theorem value_eq_of_iso (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (Q : SurgeryPresentation P) (D : k) (N : G → ℕ) {R R' : ∀ a, Fin (N a) → C}
    (hR : ∀ a i, S.grading.component a (R a i)) (hR' : ∀ a i, S.grading.component a (R' a i))
    (e : ∀ a i, R a i ≅ R' a i) : Q.value D N R hR = Q.value D N R' hR' := by
  rw [Q.value_eq_sum_drawnTrace, Q.value_eq_sum_drawnTrace]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun l _ =>
    congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => scalarDim_eq_of_iso (k := k) (e _ _)) ?_)
  refine (Q.drawnTrace_eq_sum hunit P.colouring.colour_mem (fun c => hR _ (l c)) P.colouring.hom
    (M := fun _ => PUnit) (U := fun a _ => P.colouring.colour a)
    (fun a _ => P.colouring.colour_mem a) (fun a _ => 𝟙 _) (fun a _ => 𝟙 _) (fun a => by simp)
    (fun a _ => by simp) (fun a _ => by simp)
    (M' := fun _ => PUnit) (W := fun c _ => R' _ (l c)) (fun c _ => hR' _ (l c))
    (fun c _ => (e _ (l c)).hom) (fun c _ => (e _ (l c)).inv) (fun c => by simp)
    (fun c _ => (e _ (l c)).inv_hom_id)).trans ?_
  simp only [Fintype.sum_unique, rowMap_id, Category.id_comp]
  exact congrArg (Q.drawnTrace _ _) (funext fun c => Category.comp_id (P.colouring.hom c))

end ShortProofs.SurgeryHQFT

end
