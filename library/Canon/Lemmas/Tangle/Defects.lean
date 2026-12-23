/-
Defects of the projection of a family of tangles: the cusps, tangencies and triple points of the
projection of a member, and what it means for them to be nondegenerate.
-/
import Canon.Lemmas.Tangle.HybridIsotopy
import Canon.Lemmas.Reidemeister.Smooth.MultiJet

/-!
# Defects of the projection of a family of tangles

The projection of a tangle to the `(x, z)`-plane fails to be generic when it has a *defect*: a
cusp, a tangency of two branches, or a point through which three branches pass.  This file names
the defects of the members of a family `G : ℝ → TangleB a c` and states what it means for all
defects at a time `u` to be nondegenerate (`TangleB.HasNondegenerateDefects`): this is what a
generic perturbation of a family achieves, and what is needed to see that the defects occur at
finitely many times, each of which is an event time in the sense of `TangleB.IsEventTime`.

## Main definitions and results

* `TangleB.planeEquiv`, `TangleB.spaceEquiv`: the plane `ℝ × ℝ` and the space `ℝ × ℝ × ℝ` as
  Euclidean spaces.
* `TangleB.IsCuspOver`, `TangleB.IsTangencyOver`, `TangleB.IsTripleOver`, `TangleB.IsDefectOver`: the
  defects of the projection of `G u` over a point of the plane.
* `TangleB.IsSingularPoint`: a parameter point of `G u` at which the projection has a cusp or
  through whose image another branch passes.
* `TangleB.HasNondegenerateDefects`: all defects of the projection of `G u` are nondegenerate and
  lie over one point of the plane.
* `TangleB.exists_isDefectOver_of_not_hasGenericProjection`: a projection that is not generic has
  a defect.
* `TangleB.genericOff_of_forall_isDefectOver`: a projection all of whose defects lie over `x` is
  generic away from `x`.
* `TangleB.HasGenericProjection.hasNondegenerateDefects`: a generic projection has no defects.
-/

open Set Reidemeister.Smooth

namespace TangleB

variable {a c : ℕ}

/-! ### Coordinates -/

/-- The plane `ℝ × ℝ` as the Euclidean coordinate plane. -/
noncomputable def planeEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).symm

/-- The first coordinate of the image of a vector of the plane. -/
@[simp]
theorem planeEquiv_apply_zero (v : ℝ × ℝ) : planeEquiv v 0 = v.1 := by
  simp [planeEquiv]

/-- The second coordinate of the image of a vector of the plane. -/
@[simp]
theorem planeEquiv_apply_one (v : ℝ × ℝ) : planeEquiv v 1 = v.2 := by
  simp [planeEquiv]

/-- The determinant of the Euclidean plane on the images of two vectors is their determinant. -/
theorem planeDet_planeEquiv (v w : ℝ × ℝ) :
    Diagram.planeDet (planeEquiv v) (planeEquiv w) = det2 v w := by
  simp [Diagram.planeDet, det2]

/-- The space `ℝ × ℝ × ℝ` as the Euclidean coordinate space. -/
noncomputable def spaceEquiv : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1, p.2.1, p.2.2]
      invFun := fun v => (v 0, v 1, v 2)
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun r p => by
        ext i
        fin_cases i <;> simp
      left_inv := fun p => by simp
      right_inv := fun v => by
        ext i
        fin_cases i <;> simp }

/-- The first coordinate of the image of a point of space. -/
@[simp]
theorem spaceEquiv_apply_zero (p : ℝ × ℝ × ℝ) : spaceEquiv p 0 = p.1 := by
  simp [spaceEquiv]

/-- The second coordinate of the image of a point of space. -/
@[simp]
theorem spaceEquiv_apply_one (p : ℝ × ℝ × ℝ) : spaceEquiv p 1 = p.2.1 := by
  simp [spaceEquiv]

/-- The third coordinate of the image of a point of space. -/
@[simp]
theorem spaceEquiv_apply_two (p : ℝ × ℝ × ℝ) : spaceEquiv p 2 = p.2.2 := by
  simp [spaceEquiv]

/-! ### Defects -/

/-- At the time `u` the projection of the family `G` has a cusp over the point `x` of the plane:
the projected velocity vanishes at a parameter point over `x`. -/
def IsCuspOver (G : ℝ → TangleB a c) (u : ℝ) (x : ℝ × ℝ) : Prop :=
  ∃ k t, t ∈ familyDomain k ∧ projCurve G k u t = x ∧ deriv (projCurve G k u) t = 0

/-- At the time `u` the projection of the family `G` has a tangency over the point `x` of the
plane: two distinct points of the tangle lie over `x` and the projected velocities there are
parallel. -/
def IsTangencyOver (G : ℝ → TangleB a c) (u : ℝ) (x : ℝ × ℝ) : Prop :=
  ∃ k₁ t₁ k₂ t₂, t₁ ∈ familyDomain k₁ ∧ t₂ ∈ familyDomain k₂ ∧
    familyCurve G k₁ u t₁ ≠ familyCurve G k₂ u t₂ ∧ projCurve G k₁ u t₁ = x ∧
    projCurve G k₂ u t₂ = x ∧
    det2 (deriv (projCurve G k₁ u) t₁) (deriv (projCurve G k₂ u) t₂) = 0

/-- At the time `u` the projection of the family `G` has a triple point over the point `x` of the
plane: three distinct points of the tangle lie over `x`. -/
def IsTripleOver (G : ℝ → TangleB a c) (u : ℝ) (x : ℝ × ℝ) : Prop :=
  ∃ (k : Fin 3 → Fin a ⊕ Fin c) (t : Fin 3 → ℝ), (∀ l, t l ∈ familyDomain (k l)) ∧
    (∀ l l', l ≠ l' → familyCurve G (k l) u (t l) ≠ familyCurve G (k l') u (t l')) ∧
    ∀ l, projCurve G (k l) u (t l) = x

/-- At the time `u` the projection of the family `G` has a defect over the point `x` of the
plane: a cusp, a tangency or a triple point. -/
def IsDefectOver (G : ℝ → TangleB a c) (u : ℝ) (x : ℝ × ℝ) : Prop :=
  IsCuspOver G u x ∨ IsTangencyOver G u x ∨ IsTripleOver G u x

/-- The parameter point `(k, t)` is a singular point of the projection of `G u`: the projected
velocity vanishes there, or another point of the tangle lies over the same point of the plane. -/
def IsSingularPoint (G : ℝ → TangleB a c) (u : ℝ) (k : Fin a ⊕ Fin c) (t : ℝ) : Prop :=
  deriv (projCurve G k u) t = 0 ∨ ∃ k' t', t' ∈ familyDomain k' ∧
    familyCurve G k' u t' ≠ familyCurve G k u t ∧ projCurve G k' u t' = projCurve G k u t

/-- At the time `u` all defects of the projection of the family `G` are nondegenerate, and they
lie over one point of the plane: every cusp is a nondegenerate zero of the projected velocity,
as a function of time and parameter, with linearly independent second and third derivatives, and
no other point of the tangle lies over it; every tangency is a nondegenerate zero of
`Reidemeister.Smooth.tangencyMap`; every triple point is a nondegenerate zero of
`Reidemeister.Smooth.tripleMap` and its branches are transversal; no four points of the tangle
lie over one point of the plane; and two defects lie over the same point of the plane. -/
structure HasNondegenerateDefects (G : ℝ → TangleB a c) (u : ℝ) : Prop where
  /-- Cusps are nondegenerate and ordinary. -/
  cusp : ∀ k t, t ∈ familyDomain k → deriv (projCurve G k u) t = 0 →
    Function.Injective (fderiv ℝ (cuspMap (projCurve G k)) (u, t)) ∧
      det2 (iteratedDeriv 2 (projCurve G k u) t) (iteratedDeriv 3 (projCurve G k u) t) ≠ 0
  /-- No other point of the tangle lies over a cusp. -/
  cusp_alone : ∀ k t k' t', t ∈ familyDomain k → t' ∈ familyDomain k' →
    deriv (projCurve G k u) t = 0 → projCurve G k' u t' = projCurve G k u t →
    familyCurve G k' u t' = familyCurve G k u t
  /-- Tangencies are nondegenerate. -/
  tangency : ∀ k₁ t₁ k₂ t₂, t₁ ∈ familyDomain k₁ → t₂ ∈ familyDomain k₂ →
    familyCurve G k₁ u t₁ ≠ familyCurve G k₂ u t₂ →
    projCurve G k₁ u t₁ = projCurve G k₂ u t₂ →
    det2 (deriv (projCurve G k₁ u) t₁) (deriv (projCurve G k₂ u) t₂) = 0 →
    Function.Injective
      (fderiv ℝ (tangencyMap det2L (projCurve G k₁) (projCurve G k₂)) (u, t₁, t₂))
  /-- Triple points are nondegenerate, and their first two branches are transversal. -/
  triple : ∀ (k : Fin 3 → Fin a ⊕ Fin c) (t : Fin 3 → ℝ), (∀ l, t l ∈ familyDomain (k l)) →
    (∀ l l', l ≠ l' → familyCurve G (k l) u (t l) ≠ familyCurve G (k l') u (t l')) →
    (∀ l, projCurve G (k l) u (t l) = projCurve G (k 0) u (t 0)) →
    Function.Injective
      (fderiv ℝ (tripleMap (projCurve G (k 0)) (projCurve G (k 1)) (projCurve G (k 2)))
        (u, t 0, t 1, t 2)) ∧
      det2 (deriv (projCurve G (k 0) u) (t 0)) (deriv (projCurve G (k 1) u) (t 1)) ≠ 0
  /-- No four points of the tangle lie over one point of the plane. -/
  quad : ∀ (k : Fin 4 → Fin a ⊕ Fin c) (t : Fin 4 → ℝ), (∀ l, t l ∈ familyDomain (k l)) →
    (∀ l l', l ≠ l' → familyCurve G (k l) u (t l) ≠ familyCurve G (k l') u (t l')) →
    ¬ ∀ l, projCurve G (k l) u (t l) = projCurve G (k 0) u (t 0)
  /-- All defects lie over one point of the plane. -/
  unique : ∀ x y, IsDefectOver G u x → IsDefectOver G u y → x = y

/-- A projection that is not generic has a defect. -/
theorem exists_isDefectOver_of_not_hasGenericProjection (G : ℝ → TangleB a c) {u : ℝ}
    (h : ¬ (G u).HasGenericProjection) : ∃ x, IsDefectOver G u x := by
  by_contra hcon
  push Not at hcon
  apply h
  refine ⟨fun j hj h0 => ?_, fun j hj j' hj' hne hp hdet => ?_,
    fun p hp q hq r hr hpq hqr => ?_⟩
  · obtain ⟨k, τ, hτ, rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj
    exact hcon _ (Or.inl ⟨k, τ, hτ, rfl, by rw [deriv_projCurve]; exact h0⟩)
  · obtain ⟨k, τ, hτ, rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj
    obtain ⟨k', τ', hτ', rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj'
    exact hcon _ (Or.inr (Or.inl ⟨k, τ, k', τ', hτ, hτ', hne, rfl, hp.symm,
      by rw [deriv_projCurve, deriv_projCurve]; exact hdet⟩))
  · by_contra hne
    push Not at hne
    obtain ⟨k₁, τ₁, hτ₁, rfl⟩ := (mem_carrier_iff_familyCurve G u).1 hp
    obtain ⟨k₂, τ₂, hτ₂, rfl⟩ := (mem_carrier_iff_familyCurve G u).1 hq
    obtain ⟨k₃, τ₃, hτ₃, rfl⟩ := (mem_carrier_iff_familyCurve G u).1 hr
    refine hcon (projCurve G k₁ u τ₁) (Or.inr (Or.inr ⟨![k₁, k₂, k₃], ![τ₁, τ₂, τ₃], ?_, ?_, ?_⟩))
    · intro l
      fin_cases l
      · exact hτ₁
      · exact hτ₂
      · exact hτ₃
    · intro l l' hll
      fin_cases l <;> fin_cases l'
      · exact absurd rfl hll
      · exact hne.1
      · exact hne.2.2
      · exact hne.1.symm
      · exact absurd rfl hll
      · exact hne.2.1
      · exact hne.2.2.symm
      · exact hne.2.1.symm
      · exact absurd rfl hll
    · intro l
      fin_cases l
      · rfl
      · exact hpq.symm
      · exact (hpq.trans hqr).symm

/-- A projection all of whose defects lie over the point `x` of the plane is generic away from
`x`. -/
theorem genericOff_of_forall_isDefectOver (G : ℝ → TangleB a c) {u : ℝ} {x : ℝ × ℝ}
    (h : ∀ y, IsDefectOver G u y → y = x) : (G u).GenericOff x := by
  refine ⟨fun j hj hx h0 => ?_, fun j hj j' hj' hne hp hx hdet => ?_,
    fun p hp q hq r hr hpq hqr hx => ?_⟩
  · obtain ⟨k, τ, hτ, rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj
    exact hx (h _ (Or.inl ⟨k, τ, hτ, rfl, by rw [deriv_projCurve]; exact h0⟩))
  · obtain ⟨k, τ, hτ, rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj
    obtain ⟨k', τ', hτ', rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj'
    exact hx (h _ (Or.inr (Or.inl ⟨k, τ, k', τ', hτ, hτ', hne, rfl, hp.symm,
      by rw [deriv_projCurve, deriv_projCurve]; exact hdet⟩)))
  · by_contra hne
    push Not at hne
    obtain ⟨k₁, τ₁, hτ₁, rfl⟩ := (mem_carrier_iff_familyCurve G u).1 hp
    obtain ⟨k₂, τ₂, hτ₂, rfl⟩ := (mem_carrier_iff_familyCurve G u).1 hq
    obtain ⟨k₃, τ₃, hτ₃, rfl⟩ := (mem_carrier_iff_familyCurve G u).1 hr
    refine hx (h (projCurve G k₁ u τ₁) (Or.inr (Or.inr ⟨![k₁, k₂, k₃], ![τ₁, τ₂, τ₃], ?_, ?_, ?_⟩)))
    · intro l
      fin_cases l
      · exact hτ₁
      · exact hτ₂
      · exact hτ₃
    · intro l l' hll
      fin_cases l <;> fin_cases l'
      · exact absurd rfl hll
      · exact hne.1
      · exact hne.2.2
      · exact hne.1.symm
      · exact absurd rfl hll
      · exact hne.2.1
      · exact hne.2.2.symm
      · exact hne.2.1.symm
      · exact absurd rfl hll
    · intro l
      fin_cases l
      · rfl
      · exact hpq.symm
      · exact (hpq.trans hqr).symm

/-- A generic projection has no defects. -/
theorem HasGenericProjection.not_isDefectOver {G : ℝ → TangleB a c} {u : ℝ}
    (h : (G u).HasGenericProjection) (x : ℝ × ℝ) : ¬ IsDefectOver G u x := by
  rintro (⟨k, t, ht, -, h0⟩ | ⟨k₁, t₁, k₂, t₂, h₁, h₂, hne, hx₁, hx₂, hdet⟩ | ⟨k, t, hmem, hne, hx⟩)
  · refine h.1 _ ((mem_jets_iff_familyCurve G u).2 ⟨k, t, ht, rfl⟩) ?_
    rw [← deriv_projCurve]
    exact h0
  · refine h.2.1 _ ((mem_jets_iff_familyCurve G u).2 ⟨k₁, t₁, h₁, rfl⟩) _
      ((mem_jets_iff_familyCurve G u).2 ⟨k₂, t₂, h₂, rfl⟩) hne (hx₁.trans hx₂.symm) ?_
    rw [← deriv_projCurve, ← deriv_projCurve]
    exact hdet
  · have h3 := h.2.2 _ ((mem_carrier_iff_familyCurve G u).2 ⟨k 0, t 0, hmem 0, rfl⟩) _
      ((mem_carrier_iff_familyCurve G u).2 ⟨k 1, t 1, hmem 1, rfl⟩) _
      ((mem_carrier_iff_familyCurve G u).2 ⟨k 2, t 2, hmem 2, rfl⟩)
      ((hx 0).trans (hx 1).symm) ((hx 1).trans (hx 2).symm)
    rcases h3 with h3 | h3 | h3
    · exact hne 0 1 (by decide) h3
    · exact hne 1 2 (by decide) h3
    · exact hne 0 2 (by decide) h3

/-- A generic projection has only nondegenerate defects: it has none. -/
theorem HasGenericProjection.hasNondegenerateDefects {G : ℝ → TangleB a c} {u : ℝ}
    (h : (G u).HasGenericProjection) : HasNondegenerateDefects G u where
  cusp k t ht h0 := absurd (Or.inl ⟨k, t, ht, rfl, h0⟩) (h.not_isDefectOver _)
  cusp_alone k t k' t' ht _ h0 _ := absurd (Or.inl ⟨k, t, ht, rfl, h0⟩) (h.not_isDefectOver _)
  tangency k₁ t₁ k₂ t₂ h₁ h₂ hne hp hdet :=
    absurd (Or.inr (Or.inl ⟨k₁, t₁, k₂, t₂, h₁, h₂, hne, rfl, hp.symm, hdet⟩))
      (h.not_isDefectOver _)
  triple k t hmem hne hp := absurd (Or.inr (Or.inr ⟨k, t, hmem, hne, hp⟩)) (h.not_isDefectOver _)
  quad k t hmem hne hp := by
    refine h.not_isDefectOver (projCurve G (k 0) u (t 0))
      (Or.inr (Or.inr ⟨fun l => k l.castSucc, fun l => t l.castSucc, fun l => hmem _,
        fun l l' hll => hne _ _ fun e => hll (Fin.castSucc_injective _ e), fun l => hp _⟩))
  unique x y hx _ := absurd hx (h.not_isDefectOver x)

end TangleB
