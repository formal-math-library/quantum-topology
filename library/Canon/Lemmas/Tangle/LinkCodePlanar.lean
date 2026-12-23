/-
Planarity of a tangle diagram code without end points, stated on the arcs between its crossings.
-/
import Canon.Lemmas.Tangle.FlowPlanar
import Canon.Lemmas.Tangle.PlanarResolve
import Canon.Lemmas.CombinatorialMap.PlanarityCriterion

/-!
# Planar tangle diagram codes without end points

A tangle diagram code `D : TangleB.RawPD 0 0` has no end points, so its arcs join the ends at the
crossings: the end `d` is joined to `Equiv.sumEmpty _ _ (D.edge (Sum.inl d))`.  This file states
the planarity of `D` on these data alone, the number of crossings and the map of the ends, in
the form in which planarity of a link diagram code is obtained and used
(`Canon.Lemmas.Diagram.PlanarityCriterion`): every integer flow has a rational face potential.
Planarity as Euler's formula for the numbers of orbits is `TangleB.RawPD.isPlanar_iff_euler` in
`Canon.Lemmas.Tangle.Pieces`.

* `TangleB.RawPD.IsPlanar.exists_linkFlow_potential`: on a planar code without end points every
  integer flow on the ends at the crossings has a rational face potential.
* `TangleB.RawPD.isPlanar_of_linkFlows_coboundaries`: the converse.
* `TangleB.RawPD.isPlanar_iff_linkFlows_coboundaries`: the two statements together.

None of these statements mentions a link diagram code; they apply to whatever structure records
the number of crossings and the map of the ends.
-/

open Equiv CombinatorialMapB

namespace TangleB

namespace RawPD

/-! ### Codes without end points -/

/-- In a code without end points the arc from an end at a crossing leads to an end at a
crossing. -/
theorem inl_sumEmpty_edge (D : RawPD 0 0) (d : D.Crossing × ZMod 4) :
    (Sum.inl (Equiv.sumEmpty _ _ (D.edge (Sum.inl d))) : D.Dart) = D.edge (Sum.inl d) :=
  (Equiv.sumEmpty _ _).symm_apply_apply (D.edge (Sum.inl d))

/-- **Flows on a planar code without end points.**  Let `z` be an integer function on the ends at
the crossings that changes sign along every arc and whose four values at each crossing add up to
zero.  If the code is planar, there is a rational function `g` on the ends that takes the same
value at an end `d` and at the end that follows the other end of the arc from `d`
counterclockwise, with `z d = g d - g d'` along every arc from `d` to `d'`. -/
theorem IsPlanar.exists_linkFlow_potential {D : RawPD 0 0} (hD : D.IsPlanar)
    (z : D.Crossing × ZMod 4 → ℤ)
    (hz : ∀ d, z (Equiv.sumEmpty _ _ (D.edge (Sum.inl d))) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ g : D.Crossing × ZMod 4 → ℚ,
      (∀ d, g ((Equiv.sumEmpty _ _ (D.edge (Sum.inl d))).1,
        (Equiv.sumEmpty _ _ (D.edge (Sum.inl d))).2 + 1) = g d) ∧
      ∀ d, (z d : ℚ) = g d - g (Equiv.sumEmpty _ _ (D.edge (Sum.inl d))) := by
  obtain ⟨G, hG1, hG2⟩ := exists_face_potential D.rotPerm D.edgePerm D.edge_edge D.edge_ne
    hD.euler (fun w => (z (Equiv.sumEmpty _ _ w) : ℚ))
    (fun w => by
      rcases w with d | p
      · change ((z (Equiv.sumEmpty _ _ (D.edge (Sum.inl d))) : ℤ) : ℚ) = -((z d : ℤ) : ℚ)
        rw [hz d, Int.cast_neg]
      · exact isEmptyElim p)
    (fun u hu => by
      have hu' : ∀ (c : D.Crossing) (i : ZMod 4),
          u (Sum.inl (c, i)) = u (Sum.inl (c, 0)) := fun c i =>
        ((D.sameCycle_rotPerm_inl c i).apply_eq_of_invariant hu).symm
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      have h1 : ∀ c : D.Crossing,
          ∑ i : ZMod 4, u (Sum.inl (c, i)) * ((z (c, i) : ℤ) : ℚ) = 0 := by
        intro c
        have h2 : ∑ i : ZMod 4, u (Sum.inl (c, i)) * ((z (c, i) : ℤ) : ℚ) =
            u (Sum.inl (c, 0)) * ∑ i : ZMod 4, ((z (c, i) : ℤ) : ℚ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hu' c i]
        rw [h2, ← Int.cast_sum, hc c, Int.cast_zero, mul_zero]
      have h3 : ∑ p : Fin 0 ⊕ Fin 0,
          u (Sum.inr p) * ((z (Equiv.sumEmpty _ _ (Sum.inr p : D.Dart)) : ℤ) : ℚ) = 0 :=
        Finset.sum_eq_zero fun p _ => isEmptyElim p
      rw [h3, add_zero]
      exact Finset.sum_eq_zero fun c _ => h1 c)
  refine ⟨fun x => G (Sum.inl x), fun d => ?_, fun d => ?_⟩
  · have h := hG1 (Sum.inl d)
    change G (D.rotPerm (D.edge (Sum.inl d))) = G (Sum.inl d) at h
    rw [← D.inl_sumEmpty_edge d, rotPerm_apply_inl] at h
    exact h
  · have h := hG2 (Sum.inl d)
    change ((z d : ℤ) : ℚ) = G (Sum.inl d) - G (D.edge (Sum.inl d)) at h
    rw [← D.inl_sumEmpty_edge d] at h
    exact h

/-- **Planarity from flows.**  A code without end points is planar as soon as every integer flow
on the ends at its crossings has a rational face potential. -/
theorem isPlanar_of_linkFlows_coboundaries (D : RawPD 0 0)
    (h : ∀ z : D.Crossing × ZMod 4 → ℤ,
      (∀ d, z (Equiv.sumEmpty _ _ (D.edge (Sum.inl d))) = -z d) →
      (∀ c, ∑ i : ZMod 4, z (c, i) = 0) →
      ∃ g : D.Crossing × ZMod 4 → ℚ,
        (∀ d, g ((Equiv.sumEmpty _ _ (D.edge (Sum.inl d))).1,
          (Equiv.sumEmpty _ _ (D.edge (Sum.inl d))).2 + 1) = g d) ∧
        ∀ d, (z d : ℚ) = g d - g (Equiv.sumEmpty _ _ (D.edge (Sum.inl d)))) :
    D.IsPlanar := by
  refine D.isPlanar_iff_euler.2 (euler_of_integer_cycles_coboundaries D.rotPerm D.edgePerm
    D.edge_edge D.edge_ne fun z hz hcyc => ?_)
  have hz' : ∀ d : D.Crossing × ZMod 4,
      z (Sum.inl (Equiv.sumEmpty _ _ (D.edge (Sum.inl d)))) = -z (Sum.inl d) := fun d => by
    rw [D.inl_sumEmpty_edge d]
    exact hz (Sum.inl d)
  have hc : ∀ c : D.Crossing, ∑ i : ZMod 4, z (Sum.inl (c, i)) = 0 := by
    intro c
    have h3 := hcyc (Sum.elim (fun x => if x.1 = c then 1 else 0) fun _ => 0) (by
      rintro (x | p)
      · rw [rotPerm_apply_inl]
        rfl
      · exact isEmptyElim p)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h3
    simpa using h3
  obtain ⟨g, hg1, hg2⟩ := h (fun x => z (Sum.inl x)) hz' hc
  refine ⟨fun w => g (Equiv.sumEmpty _ _ w), fun w => ?_, fun w => ?_⟩
  · rcases w with d | p
    · change g (Equiv.sumEmpty _ _ (D.rotPerm (D.edge (Sum.inl d)))) = g d
      rw [← D.inl_sumEmpty_edge d, rotPerm_apply_inl]
      exact hg1 d
    · exact isEmptyElim p
  · rcases w with d | p
    · exact hg2 d
    · exact isEmptyElim p

/-- A code without end points is planar exactly when every integer flow on the ends at its
crossings has a rational face potential. -/
theorem isPlanar_iff_linkFlows_coboundaries (D : RawPD 0 0) :
    D.IsPlanar ↔ ∀ z : D.Crossing × ZMod 4 → ℤ,
      (∀ d, z (Equiv.sumEmpty _ _ (D.edge (Sum.inl d))) = -z d) →
      (∀ c, ∑ i : ZMod 4, z (c, i) = 0) →
      ∃ g : D.Crossing × ZMod 4 → ℚ,
        (∀ d, g ((Equiv.sumEmpty _ _ (D.edge (Sum.inl d))).1,
          (Equiv.sumEmpty _ _ (D.edge (Sum.inl d))).2 + 1) = g d) ∧
        ∀ d, (z d : ℚ) = g d - g (Equiv.sumEmpty _ _ (D.edge (Sum.inl d))) :=
  ⟨fun hD z hz hc => hD.exists_linkFlow_potential z hz hc, D.isPlanar_of_linkFlows_coboundaries⟩

end RawPD

end TangleB
