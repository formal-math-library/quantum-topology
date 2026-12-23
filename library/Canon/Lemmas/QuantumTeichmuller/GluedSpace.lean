/-
Gluing shaped triangulations along their boundary, in terms of their spaces.
-/
import Canon.Lemmas.QuantumTeichmuller.Admissible.Stars
import Canon.QuantumTeichmuller.LeveledMoves

/-!
# The space of a glued triangulation

When sides in the boundary of a triangulation are glued in pairs, the space of the result is the
quotient of the space of the triangulation in which these sides are identified.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.Shape.isGluing_iff_isQuotientMap`
-/

open Topology

namespace QuantumTeichmuller.OrderedTriangulation

variable {X Y : OrderedTriangulation}

/-- The barycentre of a side of a tetrahedron. -/
noncomputable def sideCentre (i : Fin 4) : stdSimplex ℝ (Fin 4) :=
  ⟨fun j => if j = i then 0 else 1 / 3, fun j => by positivity, by
    simp [Finset.sum_ite, Finset.filter_ne']⟩

theorem sideCentre_eq_zero_iff {i j : Fin 4} : (sideCentre i).1 j = 0 ↔ j = i := by
  simp [sideCentre]

theorem isGlued_sideCentre (i i' : Fin 4) : IsGlued i i' (sideCentre i).1 (sideCentre i').1 :=
  ⟨by simp [sideCentre], by simp [sideCentre], fun k => by simp [sideCentre]⟩

/-- **Gluing is a quotient map.**  A shaped triangulation is obtained from another by gluing along a
set of triangles in the boundary exactly if the signs and the angles agree and its space is a
quotient of the space of the other, by a map that is the identity on every tetrahedron. -/
theorem Shape.isGluing_iff_isQuotientMap {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet} :
    α.IsGluing β e ↔ (∀ t, Y.sign (e t) = X.sign t ∧ β.angle (e t) = α.angle t) ∧
      ∃ F : X.space → Y.space, IsQuotientMap F ∧ ∀ t x, F (toSpace ⟨t, x⟩) = toSpace ⟨e t, x⟩ := by
  refine and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · let F : X.space → Y.space := Quot.lift (fun p => toSpace ⟨e p.1, p.2⟩) fun p q hpq => by
      obtain ⟨i, i', hi, hg⟩ := pointStep_iff.1 hpq
      by_cases hs : X.partner (p.1, i) = (p.1, i)
      · obtain ⟨t, x⟩ := p
        obtain ⟨u, y⟩ := q
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hi.symm.trans hs)
        obtain rfl : y = x := Subtype.ext <| funext fun j => by
          rcases Fin.eq_self_or_eq_succAbove i' j with rfl | ⟨k, rfl⟩
          · exact hg.right_eq_zero.trans hg.left_eq_zero.symm
          · exact hg.eq k
        rfl
      · exact toSpace_eq_of_isGlued ((h (p.1, i) hs).trans (by rw [hi])) hg
    refine ⟨F, ?_, fun _ _ => rfl⟩
    have hσ : IsQuotientMap (Sigma.map e fun _ => id : X.Point → Y.Point) :=
      (isOpenMap_sigma_map (f₁ := e).2 fun _ => IsOpenMap.id).isQuotientMap
        (Continuous.sigma_map fun _ => continuous_id)
        (e.surjective.sigma_map fun _ => Function.surjective_id)
    exact .of_comp isQuotientMap_toSpace.continuous
      (continuous_quot_lift _ (isQuotientMap_toSpace.continuous.comp hσ.continuous))
      (isQuotientMap_toSpace.comp hσ)
  · rintro ⟨F, -, hF⟩ ⟨t, i⟩ hs
    have h : toSpace ⟨e (X.partner (t, i)).1, sideCentre (X.partner (t, i)).2⟩ =
        toSpace ⟨e t, sideCentre i⟩ := by
      rw [← hF, ← hF]
      exact congrArg F (toSpace_eq_of_isGlued (p := ⟨t, sideCentre i⟩) (q := ⟨_, sideCentre _⟩) rfl
        (isGlued_sideCentre i _)).symm
    rcases eq_or_isGlued_of_toSpace_eq (i := i) (sideCentre_eq_zero_iff.2 rfl)
      (fun k => by simp [sideCentre]) h with h | ⟨i', h, hg⟩
    · obtain ⟨h1, h2⟩ := Sigma.mk.inj h
      refine (hs (Prod.ext (e.injective h1) ?_)).elim
      exact sideCentre_eq_zero_iff.1 (eq_of_heq h2 ▸ sideCentre_eq_zero_iff.2 rfl)
    · rw [h, sideCentre_eq_zero_iff.1 hg.right_eq_zero]

end QuantumTeichmuller.OrderedTriangulation
