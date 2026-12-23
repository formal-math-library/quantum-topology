import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-! # The smash product of the simplicial circle with a pointed simplicial set

`S¹ ∧ X` is the quotient of `Δ[1] ⊗ X` by `∂Δ[1] ⊗ X ∪ Δ[1] ⊗ ∗`, formed as a pushout. A map out of
`Δ[1] ⊗ X` passes to the quotient exactly when it is constant on `Δ[1] ⊗ ∗` and on `∂Δ[1] ⊗ X`. -/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits

namespace SSet

/-- The subcomplex `∂Δ[1] ⊗ X ∪ Δ[1] ⊗ ∗` of `Δ[1] ⊗ X`, collapsed in `S¹ ∧ X`. -/
noncomputable abbrev smashCollapse (X : SSet.{u}) (b : 𝟙_ SSet.{u} ⟶ X) :
    (Δ[1] ⊗ X).Subcomplex :=
  (∂Δ[1]).unionProd (Subcomplex.range b)

/-- The smash `S¹ ∧ X = (Δ[1]/∂Δ[1]) ∧ X`: `Δ[1] ⊗ X` with `∂Δ[1] ⊗ X ∪ Δ[1] ⊗ ∗` collapsed to a
point, the pushout of the inclusion along the map to the point. -/
noncomputable abbrev circleSmash (X : SSet.{u}) (b : 𝟙_ SSet.{u} ⟶ X) : SSet.{u} :=
  pushout (smashCollapse X b).ι (toUnit _)

/-- A map `s : Δ[1] ⊗ X ⟶ Y` is constant at `b'` on `∂Δ[1] ⊗ X ∪ Δ[1] ⊗ ∗` iff it is constant at
`b'` on `Δ[1] ⊗ ∗` and on `∂Δ[1] ⊗ X`. -/
theorem smashCollapse_kill_iff (X Y : SSet.{u}) (b : 𝟙_ SSet.{u} ⟶ X)
    (b' : 𝟙_ SSet.{u} ⟶ Y) (s : Δ[1] ⊗ X ⟶ Y) :
    (smashCollapse X b).ι ≫ s = toUnit _ ≫ b' ↔
      (Δ[1] ◁ b) ≫ s = toUnit _ ≫ b' ∧ ((∂Δ[1]).ι ▷ X) ≫ s = toUnit _ ≫ b' := by
  have hb : Mono b := ⟨fun _ _ _ => toUnit_unique _ _⟩
  have h₁ : Δ[1] ◁ b = (Δ[1] ◁ Subcomplex.toRange b) ≫ Subcomplex.unionProd.ι₁ _ _ ≫
      (smashCollapse X b).ι := by
    rw [Subcomplex.unionProd.ι₁_ι, ← whiskerLeft_comp, Subcomplex.toRange_ι]
  have h₂ : (∂Δ[1]).ι ▷ X = Subcomplex.unionProd.ι₂ _ _ ≫ (smashCollapse X b).ι :=
    (Subcomplex.unionProd.ι₂_ι _ _).symm
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [h₁, Category.assoc, Category.assoc, h, comp_toUnit_assoc, comp_toUnit_assoc]
    · rw [h₂, Category.assoc, h, comp_toUnit_assoc]
  · rintro ⟨hb', hd⟩
    apply (Subcomplex.unionProd.isPushout (∂Δ[1]) (Subcomplex.range b)).hom_ext
    · rw [← cancel_epi (Δ[1] ◁ Subcomplex.toRange b), ← reassoc_of% h₁, hb',
        comp_toUnit_assoc, comp_toUnit_assoc]
    · rw [← reassoc_of% h₂, hd, comp_toUnit_assoc]

end SSet
