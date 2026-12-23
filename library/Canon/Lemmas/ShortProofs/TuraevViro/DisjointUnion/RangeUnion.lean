/-
The images of the operators of the cylinders of a disjoint union of surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Closure
import Mathlib.RingTheory.Flat.Basic

/-!
# The images of the projectors of a disjoint union

The image of the projector of a disjoint union of triangulated surfaces is the tensor product of
the images of the projectors of the parts.

## Main definitions

* `ShortProofs.TuraevViro.IsDisjointUnion.rangeUnion`: the isomorphism of the images.

## Main results

* `ShortProofs.TuraevViro.IsDisjointUnion.coe_rangeUnion_tmul`: its value on pure tensors.
* `ShortProofs.TuraevViro.IsDisjointUnion.exists_rangeUnion_comm`: maps that respect the unions
  and the images respect the isomorphisms.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViro

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open _root_.TuraevViro
open scoped TensorProduct

/-- Over a field, the tensor product of two submodules is the image of the tensor product of two
maps onto them. -/
theorem range_mapIncl_eq {k A B A' B' : Type*} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup A'] [Module k A'] [AddCommGroup B'] [Module k B']
    (f : A' →ₗ[k] A) (g : B' →ₗ[k] B) :
    LinearMap.range (TensorProduct.mapIncl (LinearMap.range f) (LinearMap.range g)) =
      LinearMap.range (TensorProduct.map f g) := by
  rw [TensorProduct.range_mapIncl, TensorProduct.range_map]

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n n₁ n₂ : ℕ} {ι ι₁ ι₂ : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {S : DiscClosure K P v} {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂}
  {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}

namespace IsDisjointUnion

variable (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) (Y : ι → Center C)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- The union of vectors in the images is injective with image that of the projector. -/
theorem injective_and_range_spaceUnion_mapIncl :
    Function.Injective (h.spaceUnion k Y ∘ₗ TensorProduct.mapIncl
        (LinearMap.range (S₁.projector k (Y ∘ j₁) r))
        (LinearMap.range (S₂.projector k (Y ∘ j₂) r))) ∧
      LinearMap.range (h.spaceUnion k Y ∘ₗ TensorProduct.mapIncl
        (LinearMap.range (S₁.projector k (Y ∘ j₁) r))
        (LinearMap.range (S₂.projector k (Y ∘ j₂) r))) =
        LinearMap.range (S.projector k Y r) := by
  refine ⟨(h.bijective_spaceUnion k Y).1.comp
    (TensorProduct.map_injective_of_flat_flat _ _ (Submodule.injective_subtype _)
      (Submodule.injective_subtype _)), ?_⟩
  rw [LinearMap.range_comp, range_mapIncl_eq, h.range_projector k Y r]

/-- **The image of the projector of a disjoint union is the tensor product of the images.** -/
def rangeUnion :
    LinearMap.range (S₁.projector k (Y ∘ j₁) r) ⊗[k]
        LinearMap.range (S₂.projector k (Y ∘ j₂) r) ≃ₗ[k]
      LinearMap.range (S.projector k Y r) :=
  (LinearEquiv.ofInjective _ (h.injective_and_range_spaceUnion_mapIncl k Y r).1).trans
    (LinearEquiv.ofEq _ _ (h.injective_and_range_spaceUnion_mapIncl k Y r).2)

/-- The union of two vectors in the images is their union in the state space. -/
@[simp]
theorem coe_rangeUnion_tmul (a : LinearMap.range (S₁.projector k (Y ∘ j₁) r))
    (b : LinearMap.range (S₂.projector k (Y ∘ j₂) r)) :
    (h.rangeUnion k Y r (a ⊗ₜ b) : S.space k Y) = h.spaceUnion k Y (a.1 ⊗ₜ b.1) :=
  rfl

variable {n' n₁' n₂' : ℕ}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
  {K₁' : PreAbstractSimplicialComplex (Fin n₁')} {P₁' : Set (Fin 3 → Fin n₁')}
  {v₁' : ι₁ → Fin n₁'}
  {K₂' : PreAbstractSimplicialComplex (Fin n₂')} {P₂' : Set (Fin 3 → Fin n₂')}
  {v₂' : ι₂ → Fin n₂'}
  {S' : DiscClosure K' P' v'} {S₁' : DiscClosure K₁' P₁' v₁'} {S₂' : DiscClosure K₂' P₂' v₂'}
  {i₁' : Fin n₁' → Fin n'} {i₂' : Fin n₂' → Fin n'}

/-- **Maps that respect the unions and the images respect the isomorphisms of the images.** -/
theorem exists_rangeUnion_comm (h' : IsDisjointUnion S' S₁' S₂' i₁' i₂' j₁ j₂) (Y' : ι → Center C)
    {F : S.space k Y →ₗ[k] S'.space k Y'}
    {F₁ : S₁.space k (Y ∘ j₁) →ₗ[k] S₁'.space k (Y' ∘ j₁)}
    {F₂ : S₂.space k (Y ∘ j₂) →ₗ[k] S₂'.space k (Y' ∘ j₂)}
    (hF : F ∘ₗ h.spaceUnion k Y = h'.spaceUnion k Y' ∘ₗ TensorProduct.map F₁ F₂)
    (h₁ : ∀ a ∈ LinearMap.range (S₁.projector k (Y ∘ j₁) r),
      F₁ a ∈ LinearMap.range (S₁'.projector k (Y' ∘ j₁) r))
    (h₂ : ∀ a ∈ LinearMap.range (S₂.projector k (Y ∘ j₂) r),
      F₂ a ∈ LinearMap.range (S₂'.projector k (Y' ∘ j₂) r)) :
    ∃ hmem : ∀ a ∈ LinearMap.range (S.projector k Y r),
        F a ∈ LinearMap.range (S'.projector k Y' r),
      F.restrict hmem ∘ₗ (h.rangeUnion k Y r).toLinearMap =
        (h'.rangeUnion k Y' r).toLinearMap ∘ₗ
          TensorProduct.map (F₁.restrict h₁) (F₂.restrict h₂) := by
  have key : ∀ x, F (h.rangeUnion k Y r x).1 =
      (h'.rangeUnion k Y' r (TensorProduct.map (F₁.restrict h₁) (F₂.restrict h₂) x)).1 :=
    fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => exact (LinearMap.congr_fun hF (a.1 ⊗ₜ b.1)).trans rfl
      | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  refine ⟨fun a ha => ?_, LinearMap.ext fun x => Subtype.ext (key x)⟩
  obtain ⟨x, hx⟩ := (h.rangeUnion k Y r).surjective ⟨a, ha⟩
  rw [show F a = F (h.rangeUnion k Y r x).1 by rw [hx], key]
  exact Subtype.mem _

end IsDisjointUnion

end ShortProofs.TuraevViro
