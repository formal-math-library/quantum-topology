import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.SatakeTheory.Unique.Cobar.MapsExtending

/-!
# Adjunctions of families with a common part

Let `R` and `T` be families over `N` with a common part `B`.  An adjunction between them over `N`
that is the identity on `B` acts on the maps to a family `A` over `N` that are given on `B`.

## Main definitions

* `SatakeTheory.FamilyAdjunction`, with `direct`, `inverse`, `unitMap` and `coaction`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace SatakeTheory

variable {B R T N A : SSet.{u}}

/-- **An adjunction of families over `N` that is the identity on a common part `B`**: maps in both
directions, a unit, and one of the triangle identities. -/
structure FamilyAdjunction (i : B ⟶ R) (t : B ⟶ T) (p : R ⟶ N) (p' : T ⟶ N) where
  /-- The left adjoint. -/
  left : R ⟶ T
  left_comp : left ≫ p' = p
  comp_left : i ≫ left = t
  /-- The right adjoint. -/
  right : T ⟶ R
  right_comp : right ≫ p = p'
  comp_right : t ≫ right = i
  /-- The unit. -/
  unit : R ⊗ Δ[1] ⟶ R
  unit_comp : unit ≫ p = fst _ _ ≫ p
  comp_unit : i ▷ Δ[1] ≫ unit = fst _ _ ≫ i
  ι₀_unit : ι₀ ≫ unit = 𝟙 R
  ι₁_unit : ι₁ ≫ unit = left ≫ right
  /-- The triangle identity at the left adjoint. -/
  triangle : R ⊗ Δ[2] ⟶ T
  triangle_comp : triangle ≫ p' = fst _ _ ≫ p
  comp_triangle : i ▷ Δ[2] ≫ triangle = fst _ _ ≫ t
  triangle_two : R ◁ SSet.stdSimplex.δ 2 ≫ triangle = unit ≫ left
  triangle_one : R ◁ SSet.stdSimplex.δ 1 ≫ triangle = fst _ _ ≫ left

namespace FamilyAdjunction

variable {i : B ⟶ R} {t : B ⟶ T} {p : R ⟶ N} {p' : T ⟶ N} (adj : FamilyAdjunction i t p p')
  (q : A ⟶ N) (j : B ⟶ A)

open MapsExtending

/-- Composition with the right adjoint. -/
def direct : MapsExtending i p q j ⟶ MapsExtending t p' q j :=
  precompMap q j adj.right adj.right_comp adj.comp_right

/-- Composition with the left adjoint. -/
def inverse : MapsExtending t p' q j ⟶ MapsExtending i p q j :=
  precompMap q j adj.left adj.left_comp adj.comp_left

/-- Composition with the unit. -/
def unitMap : MapsExtending i p q j ⊗ Δ[1] ⟶ MapsExtending i p q j :=
  precomp q j adj.unit adj.unit_comp adj.comp_unit

theorem ι₀_unitMap : ι₀ ≫ adj.unitMap q j = 𝟙 _ := by
  refine MapsExtending.hom_ext ?_
  ext d ⟨r, z⟩
  refine (family_precomp adj.unit adj.unit_comp adj.comp_unit r z (endSimplex d 0)).trans ?_
  exact congrArg (fun f : R ⟶ R => (family i p q j).app d (f.app d r, z)) adj.ι₀_unit

theorem ι₁_unitMap : ι₁ ≫ adj.unitMap q j = adj.direct q j ≫ adj.inverse q j := by
  refine MapsExtending.hom_ext ?_
  ext d ⟨r, z⟩
  refine (family_precomp adj.unit adj.unit_comp adj.comp_unit r z (endSimplex d 1)).trans ?_
  refine (congrArg (fun f : R ⟶ R => (family i p q j).app d (f.app d r, z)) adj.ι₁_unit).trans ?_
  refine (family_precompMap adj.right adj.right_comp adj.comp_right (adj.left.app d r) z).symm.trans
    ?_
  exact (family_precompMap adj.left adj.left_comp adj.comp_left r _).symm

variable {q j}

/-- Composites with the left adjoint have a retraction of the unit. -/
theorem exists_retraction (y : MapsExtending t p' q j _⦋0⦌) :
    ∃ τ : Δ[2] ⟶ MapsExtending i p q j,
      SSet.stdSimplex.δ 2 ≫ τ =
        CartesianMonoidalCategory.lift (SSet.const ((adj.inverse q j).app _ y)) (𝟙 Δ[1]) ≫
          adj.unitMap q j ∧
      SSet.stdSimplex.δ 1 ≫ τ = SSet.const ((adj.inverse q j).app _ y) := by
  obtain ⟨Ξ, hΞ, hΞj, rfl⟩ := exists_eq_vertex y
  refine ⟨MapsExtending.lift (adj.triangle ≫ Ξ)
    (by rw [Category.assoc, hΞ, adj.triangle_comp])
    (by rw [reassoc_of% adj.comp_triangle, hΞj]), ?_, ?_⟩
  all_goals
    rw [inverse, precompMap_vertex]
    refine MapsExtending.hom_ext ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_lift]
  · rw [unitMap, const_precomp, whiskerLeft_lift, reassoc_of% adj.triangle_two]
  · rw [whiskerLeft_const, reassoc_of% adj.triangle_one]

variable {Φ : R ⟶ A} (hΦ : Φ ≫ q = p) (hΦj : i ≫ Φ = j)

/-- **The coaction**: the composite with the right adjoint maps to that with the monad. -/
def coaction : MapsExtending t p' q j _⦋1⦌ :=
  edge (adj.right ▷ Δ[1] ≫ adj.unit ≫ Φ)
    (by rw [Category.assoc, Category.assoc, hΦ, adj.unit_comp, whiskerRight_fst_assoc,
      adj.right_comp])
    (by rw [← comp_whiskerRight_assoc, adj.comp_right, reassoc_of% adj.comp_unit, hΦj])

/-- The coaction comes from the unit. -/
theorem direct_unitMap : (adj.direct q j).app _ ((adj.unitMap q j).app _
    ((MapsExtending i p q j).σ 0 (vertex Φ hΦ hΦj), SSet.yonedaEquiv (𝟙 Δ[1]))) =
      adj.coaction hΦ hΦj := by
  have e : SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const (vertex Φ hΦ hΦj))
      (𝟙 Δ[1])) = ((MapsExtending i p q j).σ 0 (vertex Φ hΦ hΦj), SSet.yonedaEquiv (𝟙 Δ[1])) :=
    Prod.ext (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (MapsExtending i p q j).map φ.op _)
      (Subsingleton.elim _ _)) rfl
  rw [← e, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, coaction, edge, unitMap,
    const_precomp, direct, lift_precompMap]

end FamilyAdjunction

end SatakeTheory

end
