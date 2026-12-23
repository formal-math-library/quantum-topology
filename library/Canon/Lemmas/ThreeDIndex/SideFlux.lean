/-
Corners and fluxes across glued sides.
-/
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.ThreeDIndex.NormalMulticurve

/-!
# Corners across glued sides

A corner of a truncation triangle and its image under the gluing of a side at it give one vertex
of the cusp triangulation, and a function of corners with equal values on all such pairs is a
function of these vertices.  The flux of vertex weights at a side, in the order of any permutation,
is the difference at its ends times the sign of the permutation.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A corner and its image across a side at it give one vertex. -/
theorem vertexAt_gluingPerm (t : T.Tet) (b a c : Fin 4) (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c) :
    T.vertexAt ⟨(t, a, c), hac⟩ = T.vertexAt ⟨((T.neighbourSide t b).1, T.gluingPerm t b a,
      T.gluingPerm t b c), (T.gluingPerm t b).injective.ne hac⟩ := by
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
  cases i
  · exact Quot.sound ⟨f, rfl, hab, hcb, by rw [neighbourSide_side_false, gluingPerm_side_false]⟩
  · refine (Quot.sound ⟨f, ?_, ?_, ?_, ?_⟩).symm
    · show (T.neighbourSide _ _).1 = _
      rw [neighbourSide_side_true]
    · show T.gluingPerm _ _ a ≠ _
      rw [gluingPerm_side_true, Ne, Equiv.symm_apply_eq, T.perm_apex]
      exact hab
    · show T.gluingPerm _ _ c ≠ _
      rw [gluingPerm_side_true, Ne, Equiv.symm_apply_eq, T.perm_apex]
      exact hcb
    · simp [gluingPerm_side_true]

/-- A function of corners that takes equal values across every side is a function of vertices. -/
theorem exists_lift_cuspVertex {α : Type*} (f : T.Corner → α)
    (hf : ∀ t b a c, ∀ hac : a ≠ c, a ≠ b → c ≠ b → f ⟨(t, a, c), hac⟩ =
      f ⟨((T.neighbourSide t b).1, T.gluingPerm t b a, T.gluingPerm t b c),
        (T.gluingPerm t b).injective.ne hac⟩) :
    ∃ g : T.CuspVertex → α, ∀ x, g (T.vertexAt x) = f x := by
  refine ⟨Quot.lift f ?_, fun _ => rfl⟩
  rintro ⟨⟨t, a, c⟩, hac⟩ ⟨y, hy⟩ ⟨g, ht, ha, hc, h⟩
  simp only at ht ha hc h
  subst ht
  refine (hf _ (T.side (g, false)).2 a c hac ha hc).trans (congrArg f (Subtype.ext ?_))
  simp only [neighbourSide_side_false, gluingPerm_side_false, h]

/-- The flux at a side in the order of any permutation. -/
theorem sideFlux_eq_sign (w : T.Tet → Fin 4 → Fin 4 → ℤ) (t : T.Tet) (σ : Perm (Fin 4)) :
    T.sideFlux w t (σ 0) (σ 1) = (Perm.sign σ : ℤ) * (w t (σ 0) (σ 2) - w t (σ 0) (σ 3)) := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h
  · rw [sideFlux_eq w t σ h, h]; simp
  · have h' : Perm.sign (σ * swap 2 3) = 1 := by
      rw [Perm.sign_mul, h, Perm.sign_swap (by decide)]; rfl
    have e := sideFlux_eq w t (σ * swap 2 3) h'
    simp only [Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
      show swap (2 : Fin 4) 3 1 = 1 by decide, show swap (2 : Fin 4) 3 2 = 3 by decide,
      show swap (2 : Fin 4) 3 3 = 2 by decide] at e
    rw [e, h]
    simp

/-- The weight of a vertex at a corner. -/
theorem vertexWeight_of_ne (u : T.CuspVertex → ℤ) (t : T.Tet) {a c : Fin 4} (h : a ≠ c) :
    T.vertexWeight u t a c = u (T.vertexAt ⟨(t, a, c), h⟩) :=
  dif_pos h

end TuraevViro.GluedTetrahedra

end
