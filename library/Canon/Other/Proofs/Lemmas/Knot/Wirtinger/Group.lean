import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.GroupTheory.PresentedGroup

/-!
# The Wirtinger group of a link diagram

There is a generator for every edge-end and one for every free circle. The two ends of an edge and
the two upper ends of a crossing give the same generator, so that generators really belong to
arcs, and at a crossing the lower arc that leaves is the conjugate of the one that arrives by the
upper arc or its inverse, according to the sign.
-/

noncomputable section

namespace Canon.LinkDiagram

variable (D : LinkDiagram) {G : Type*} [Group G]

/-- The generators: edge-ends and free circles. -/
abbrev WirtingerIndex : Type := (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles

/-- A labelling of the edge-ends by group elements that obeys the Wirtinger relations. -/
structure IsWirtingerLabelling (g : Fin D.numCrossings × Fin 4 → G) : Prop where
  edge : ∀ x, g (D.edge x) = g x
  upper : ∀ c, g (c, 1) = g (c, 3)
  lower : ∀ c, g (c, 2) = if D.isPositive c then g (c, 1) * g (c, 0) * (g (c, 1))⁻¹
    else (g (c, 1))⁻¹ * g (c, 0) * g (c, 1)

/-- The generator of an edge-end in the free group. -/
private def slot (x : Fin D.numCrossings × Fin 4) : FreeGroup D.WirtingerIndex :=
  FreeGroup.of (.inl x)

/-- The Wirtinger relators. -/
def wirtingerRels : Set (FreeGroup D.WirtingerIndex) :=
  Set.range (fun x => D.slot (D.edge x) * (D.slot x)⁻¹) ∪
    Set.range (fun c => D.slot (c, 1) * (D.slot (c, 3))⁻¹) ∪
    Set.range (fun c => D.slot (c, 2) * (if D.isPositive c
      then D.slot (c, 1) * D.slot (c, 0) * (D.slot (c, 1))⁻¹
      else (D.slot (c, 1))⁻¹ * D.slot (c, 0) * D.slot (c, 1))⁻¹)

/-- The Wirtinger group of a diagram. -/
def WirtingerGroup : Type := PresentedGroup D.wirtingerRels

instance : Group D.WirtingerGroup := inferInstanceAs (Group (PresentedGroup D.wirtingerRels))

/-- The generator of an edge-end. -/
def arcGen (x : Fin D.numCrossings × Fin 4) : D.WirtingerGroup := PresentedGroup.of (.inl x)

/-- The generator of a free circle. -/
def circleGen (k : Fin D.numFreeCircles) : D.WirtingerGroup := PresentedGroup.of (.inr k)

lemma isWirtingerLabelling_arcGen : D.IsWirtingerLabelling D.arcGen := by
  have key : ∀ {u v : FreeGroup D.WirtingerIndex}, u * v⁻¹ ∈ D.wirtingerRels →
      PresentedGroup.mk D.wirtingerRels u = PresentedGroup.mk D.wirtingerRels v := fun {u v} h => by
    have := PresentedGroup.one_of_mem h
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  refine ⟨fun x => key (.inl (.inl ⟨x, rfl⟩)), fun c => key (.inl (.inr ⟨c, rfl⟩)), fun c => ?_⟩
  have h := key (u := D.slot (c, 2)) (v := if D.isPositive c
    then D.slot (c, 1) * D.slot (c, 0) * (D.slot (c, 1))⁻¹
    else (D.slot (c, 1))⁻¹ * D.slot (c, 0) * D.slot (c, 1)) (.inr ⟨c, rfl⟩)
  split_ifs with hc
  · rw [if_pos hc, map_mul, map_mul, map_inv] at h; exact h
  · rw [if_neg hc, map_mul, map_mul, map_inv] at h; exact h

variable {D}

/-- The homomorphism given by a labelling and a value at each free circle. -/
def IsWirtingerLabelling.hom {g : Fin D.numCrossings × Fin 4 → G}
    (hg : D.IsWirtingerLabelling g) (t : Fin D.numFreeCircles → G) : D.WirtingerGroup →* G :=
  PresentedGroup.toGroup (f := Sum.elim g t) <| by
    rintro _ ((⟨x, rfl⟩ | ⟨c, rfl⟩) | ⟨c, rfl⟩)
    · simp [slot, hg.edge]
    · simp [slot, hg.upper]
    · cases h : D.isPositive c <;> simp [slot, hg.lower, h]

@[simp] lemma IsWirtingerLabelling.hom_arcGen {g : Fin D.numCrossings × Fin 4 → G}
    (hg : D.IsWirtingerLabelling g) (t : Fin D.numFreeCircles → G) (x) :
    hg.hom t (D.arcGen x) = g x :=
  PresentedGroup.toGroup.of _

@[simp] lemma IsWirtingerLabelling.hom_circleGen {g : Fin D.numCrossings × Fin 4 → G}
    (hg : D.IsWirtingerLabelling g) (t : Fin D.numFreeCircles → G) (k) :
    hg.hom t (D.circleGen k) = t k :=
  PresentedGroup.toGroup.of _

/-- A homomorphism from the Wirtinger group is determined by the generators. -/
lemma WirtingerGroup.hom_ext {φ ψ : D.WirtingerGroup →* G}
    (h : ∀ x, φ (D.arcGen x) = ψ (D.arcGen x)) (h' : ∀ k, φ (D.circleGen k) = ψ (D.circleGen k)) :
    φ = ψ :=
  PresentedGroup.ext fun i => Sum.casesOn i h h'

/-- A homomorphism from the Wirtinger group gives a labelling. -/
lemma isWirtingerLabelling_comp (φ : D.WirtingerGroup →* G) :
    D.IsWirtingerLabelling fun x => φ (D.arcGen x) where
  edge x := congrArg φ (D.isWirtingerLabelling_arcGen.edge x)
  upper c := congrArg φ (D.isWirtingerLabelling_arcGen.upper c)
  lower c := by
    have h := congrArg φ (D.isWirtingerLabelling_arcGen.lower c)
    cases hc : D.isPositive c <;> simpa [hc] using h

/-- Homomorphisms from the Wirtinger group are labellings with a value at each free circle. -/
def wirtingerHomEquiv : (D.WirtingerGroup →* G) ≃
    {g : Fin D.numCrossings × Fin 4 → G // D.IsWirtingerLabelling g} ×
      (Fin D.numFreeCircles → G) where
  toFun φ := (⟨_, isWirtingerLabelling_comp φ⟩, fun k => φ (D.circleGen k))
  invFun p := p.1.2.hom p.2
  left_inv φ := WirtingerGroup.hom_ext (fun x => by simp) fun k => by simp
  right_inv p := Prod.ext (Subtype.ext <| funext fun x => by simp) (funext fun k => by simp)

end Canon.LinkDiagram
