/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Union.Exists
import Canon.Lemmas.Supplements.GraphHQFT.Union.Unique

/-!
# Disjoint unions of two coloured cobordisms are unique

## Main results

* `Supplements.GraphHQFT.sameMorphism_of_disjointUnions`: two disjoint unions of the same coloured
  cobordisms represent the same morphism.
-/

open Set Function HQFT CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT

/-- Maps of two types that are together bijective, as a family. -/
theorem bijective_bool {A : Bool → Type*} {B : Type*} {f : ∀ b, A b → B}
    (h : Bijective (Sum.elim (f true) (f false))) : Bijective fun y : Σ b, A b => f y.1 y.2 := by
  let e : (Σ b, A b) → A true ⊕ A false := fun y => match y with
    | ⟨true, a⟩ => .inl a
    | ⟨false, a⟩ => .inr a
  have he : Bijective e := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_ | _, a⟩ ⟨_ | _, a'⟩ h <;> cases h <;> rfl
    · rintro (a | a)
      exacts [⟨⟨true, a⟩, rfl⟩, ⟨⟨false, a⟩, rfl⟩]
  have hf : (fun y : Σ b, A b => f y.1 y.2) = Sum.elim (f true) (f false) ∘ e := by
    ext ⟨_ | _, a⟩ <;> rfl
  exact hf ▸ h.comp he

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M L' M' L'' M'' : ColouredSurface S φ} {D₀ : L.DisjointUnion L' L''}
  {D₁ : M.DisjointUnion M' M''} {P : ColouredCobordism L M} {P' : ColouredCobordism L' M'}
  {Q Q' : ColouredCobordism L'' M''}

/-- The points of a disjoint union are those of both cobordisms. -/
theorem bijective_disjointUnion (K : ColouredCobordism.DisjointUnion D₀ D₁ P P' Q) :
    Bijective (Sum.elim K.i K.j) :=
  ⟨K.injective_i.sumElim K.injective_j fun _ _ h =>
    K.isCompl_range.disjoint.ne_of_mem (mem_range_self _) (mem_range_self _) h,
    range_eq_univ.1 ((Sum.elim_range _ _).trans K.isCompl_range.sup_eq_top)⟩

/-- Two coloured cobordisms as a family. -/
def pair (P : ColouredCobordism L M) (P' : ColouredCobordism L' M') :
    ∀ b, ColouredCobordism (cond b L L') (cond b M M')
  | true => P
  | false => P'

/-- The inclusions of a disjoint union as a family. -/
def pairMap (K : ColouredCobordism.DisjointUnion D₀ D₁ P P' Q) :
    ∀ b, (pair P P' b).space.W → Q.space.W
  | true => K.i
  | false => K.j

/-- The parts of a disjoint union as a family. -/
def pairPart (K : ColouredCobordism.DisjointUnion D₀ D₁ P P' Q) :
    ∀ b, (pair P P' b).toColouredXGraph.Part Q.toColouredXGraph K.unionMap (pairMap K b)
  | true => K.part₀
  | false => K.part₁

theorem isUnion_pairPart (K : ColouredCobordism.DisjointUnion D₀ D₁ P P' Q) :
    IsUnion (pairPart K) where
  isInclusion b := by
    cases b
    exacts [isInclusion_i K.toManifoldUnion.symm, isInclusion_i K.toManifoldUnion]
  bijective := bijective_bool (bijective_disjointUnion K)
  bijective_arc := bijective_bool (f := fun b => (pairPart K b).arc) K.bijective_arc
  bijective_coupon := bijective_bool (f := fun b => (pairPart K b).coupon) K.bijective_coupon
  points_eq := K.points_eq.trans
    (iSup_bool_eq (f := fun b => pairMap K b '' (pair P P' b).points)).symm

/-- **Disjoint unions are unique**: two disjoint unions of the same coloured cobordisms represent
the same morphism. -/
theorem sameMorphism_of_disjointUnions (K : ColouredCobordism.DisjointUnion D₀ D₁ P P' Q)
    (K' : ColouredCobordism.DisjointUnion D₀ D₁ P P' Q') : Q.SameMorphism Q' :=
  sameMorphism_of_isUnion (isUnion_pairPart K) (isUnion_pairPart K')
    (U := fun b => cond b D₀.U D₀.V) (V := fun b => cond b D₁.U D₁.V)
    (e := fun b => match b with | true => D₀.i | false => D₀.j)
    (d := fun b => match b with | true => D₁.i | false => D₁.j)
    (iSup_bool_eq.trans D₀.isCompl.sup_eq_top) (iSup_bool_eq.trans D₁.isCompl.sup_eq_top)
    (fun b => by cases b; exacts [K.source_j, K.source_i])
    (fun b => by cases b; exacts [K'.source_j, K'.source_i])
    (fun b => by cases b; exacts [K.target_j, K.target_i])
    (fun b => by cases b; exacts [K'.target_j, K'.target_i])

end Supplements.GraphHQFT
