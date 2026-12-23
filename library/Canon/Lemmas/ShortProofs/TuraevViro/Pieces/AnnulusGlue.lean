/-
Lines and nonzero vectors under unions and gluings of triangulated surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.RangeUnion
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.IteratedBands
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Unions and gluings of nonzero values

The images of the cylinders of a disjoint union have the product of the dimensions of those of
the parts, so unions of lines are lines.  An insertion along circles is injective on the images
of the cylinders at the colours of each family, so two glued nonzero values stay nonzero.

## Main results

* `ShortProofs.TuraevViro.IsDisjointUnion.finrank_range`: the dimension of a union.
* `ShortProofs.TuraevViro.IsDisjointUnion.rangeUnion_tmul_ne_zero`: a union of nonzero values.
* `TuraevViro.Excision.IsInsertion.ne_zero`: a gluing of a nonzero value.
-/

universe s w v u

noncomputable section

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex
open scoped TensorProduct

namespace ShortProofs.TuraevViro.IsDisjointUnion

open _root_.TuraevViro

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n n₁ n₂ : ℕ} {ι ι₁ ι₂ : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {S : DiscClosure K P v} {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂}
  {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}
  (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) (Y : ι → Center C)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

include h in
/-- **The dimension of a union is the product of the dimensions of the parts.** -/
theorem finrank_range :
    Module.finrank k (LinearMap.range (S.projector k Y r)) =
      Module.finrank k (LinearMap.range (S₁.projector k (Y ∘ j₁) r)) *
        Module.finrank k (LinearMap.range (S₂.projector k (Y ∘ j₂) r)) := by
  rw [← (h.rangeUnion k Y r).finrank_eq]
  exact Module.finrank_tensorProduct

/-- A union of nonzero values is nonzero. -/
theorem rangeUnion_tmul_ne_zero {a : LinearMap.range (S₁.projector k (Y ∘ j₁) r)}
    {b : LinearMap.range (S₂.projector k (Y ∘ j₂) r)} (ha : a ≠ 0) (hb : b ≠ 0) :
    h.rangeUnion k Y r (a ⊗ₜ b) ≠ 0 := by
  rw [LinearEquiv.map_ne_zero_iff]
  obtain ⟨f, hf⟩ := not_forall.1 ((Module.forall_dual_apply_eq_zero_iff k a).not.2 ha)
  obtain ⟨g, hg⟩ := not_forall.1 ((Module.forall_dual_apply_eq_zero_iff k b).not.2 hb)
  intro h0
  have := congrArg (TensorProduct.lid k k ∘ TensorProduct.map f g) h0
  simp [mul_ne_zero hf hg] at this

end ShortProofs.TuraevViro.IsDisjointUnion

namespace TuraevViro.Excision

open ShortProofs.TuraevViroExtended
open StringNet (extendedStateSpace)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n₀ n : ℕ} {ι₀ ι : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}}
  {Q : Type} {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v} {A B : Q → ι₀} {j : ι → ι₀}
  {ins : ∀ Y : ι₀ → Center C, (∀ q, Y (B q) ⊗ Y (A q) ⟶ 𝟙_ (Center C)) →
    (U.space k Y →ₗ[k] T.space k (Y ∘ j))}

/-- **A gluing of a nonzero value is nonzero**, at the colours of each family that glue the
circles bijectively. -/
theorem IsInsertion.ne_zero (h : IsInsertion.{s} k r U T A B j ins) {I : Type s} [Finite I]
    [Fintype (Q → I)] {z₁ z₂ : I → Center C} {π : ∀ i, z₂ i ⊗ z₁ i ⟶ 𝟙_ (Center C)}
    (hglue : ∀ A' B' : C, Function.Bijective (tubeGlue k z₁ z₂ (fun i => (π i).f) A' B'))
    {Y : (Q → I) → ι₀ → Center C} {Y' : ι → Center C}
    (ha : ∀ l q, Y l (A q) = z₁ (l q)) (hb : ∀ l q, Y l (B q) = z₂ (l q))
    (hY : ∀ l, Y l ∘ j = Y') (l : Q → I) {x : U.space k (Y l)}
    (hx : x ∈ LinearMap.range (U.projector k (Y l) r)) (hx0 : x ≠ 0) :
    ins (Y l) (fun q => castPairing (ha l q) (hb l q) (π (l q))) x ≠ 0 := by
  classical
  intro h0
  have hfam : Pi.single (M := fun l => U.space k (Y l)) l x ∈
      {x : ∀ l, U.space k (Y l) | ∀ l, x l ∈ LinearMap.range (U.projector k (Y l) r)} := by
    intro l'
    by_cases hl : l' = l
    · subst hl
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hl]
      exact Submodule.zero_mem _
  refine hx0 ?_
  have := (h.bijOn z₁ z₂ π hglue Y Y' ha hb hY).injOn hfam (fun l' => Submodule.zero_mem _) ?_
    (x₂ := 0)
  · simpa using congrFun this l
  · rw [Finset.sum_eq_single l (fun l' _ hl => by rw [Pi.single_eq_of_ne hl]; simp)
      (fun hl => absurd (Finset.mem_univ l) hl), Pi.single_eq_same, h0, map_zero]
    simp

end TuraevViro.Excision
