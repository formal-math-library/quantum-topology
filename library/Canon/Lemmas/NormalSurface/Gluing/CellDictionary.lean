/-
The facts on the cells of coordinates that the weight bound uses, for gluings of `n` tetrahedra.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellHomology
import Canon.Lemmas.NormalSurface.Gluing.Isotopy
import Canon.Lemmas.NormalSurface.Gluing.Parts
import Canon.Lemmas.NormalSurface.Gluing.PieceSurfaces
import Canon.Lemmas.NormalSurface.Gluing.Realisation
import Canon.Lemmas.NormalSurface.Gluing.SphereCriterion
import Canon.Lemmas.NormalSurface.Gluing.SphereSummand
import Canon.Lemmas.NormalSurface.Gluing.WeightBound

/-!
# The cell dictionary

The facts on surfaces and cells that `TetrahedralGluing.IsCellDictionary` collects, proved in the
language of solutions of the matching equations.
-/

namespace TetrahedralGluing

open NormalSurface

variable {n : ℕ} (g : TetrahedralGluing (Fin n)) {x : Fin n × Fin 10 → ℕ}

/-- Disconnected coordinates split into two solutions. -/
theorem exists_solution_add_of_not_connected (hx : SolvesAll g.matchingEquations x)
    (hc : IsCompatible x) (h0 : x ≠ 0) (hn : ¬ g.IsConnectedCoordinates x) :
    ∃ y z, y ≠ 0 ∧ z ≠ 0 ∧ SolvesAll g.matchingEquations y ∧
      SolvesAll g.matchingEquations z ∧ y + z = x := by
  obtain ⟨y, z, e, hy0, hz0, hy, hz⟩ :=
    g.exists_add_of_not_connected hc ((g.solvesAll_matchingEquations_iff x).1 hx) h0 hn
  exact ⟨y, z, hy0, hz0, (g.solvesAll_matchingEquations_iff y).2 hy,
    (g.solvesAll_matchingEquations_iff z).2 hz, e.symm⟩

/-- Connected coordinates above a nonzero vertex link equal it. -/
theorem linkCoordinates_eq_of_le {v : g.space} (hcon : g.IsConnectedCoordinates x)
    (h0 : g.linkCoordinates v ≠ 0) (hle : g.linkCoordinates v ≤ x) :
    g.linkCoordinates v = x := by
  refine (g.eq_linkCoordinates_of_connected ?_ hcon hle).symm
  obtain ⟨p, hp⟩ := Function.ne_iff.1 h0
  simp only [linkCoordinates, Pi.zero_apply] at hp
  split_ifs at hp with h h'
  · exact ⟨p.1, _, h'⟩
  all_goals simp at hp

/-- With at most one octagon in all there is at most one in each tetrahedron. -/
theorem octagons_le_one (ho : octagonCount x ≤ 1) (t : Fin n) :
    ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1 := by
  refine le_trans ?_ ho
  rw [Fin.sum_univ_three]
  exact Finset.single_le_sum (f := fun s => x (s, 7) + x (s, 8) + x (s, 9))
    (fun s _ => Nat.zero_le _) (Finset.mem_univ t)

/-- **The cell dictionary of a gluing that glues no edge to its reverse.** -/
theorem isCellDictionary (hrev : g.HasNoReversedEdge) : g.IsCellDictionary where
  exists_surface _ hx hc ho := g.exists_hasPieceCoordinates hx hc ho
  isotopic _ _ _ _ h h' := h.isNormallyIsotopic h'
  isNormal _ _ ho h := h.isNormalSurface ho
  isOctagonal _ _ ho h := h.isOctagonalAlmostNormalSurface ho
  sphere_iff _ _ ho _ h := h.nonempty_homeomorph_sphere_iff hrev (octagons_le_one ho)
  split _ hx hc _ h0 hn := g.exists_solution_add_of_not_connected hx hc h0 hn
  euler_le_two c _ hx hc ho hcon h := by
    refine HasEulerCharacteristic.le_two g ((g.solvesAll_matchingEquations_iff c).1 hx) hc
      (fun t k hk => ?_) hrev hcon h
    obtain ⟨o, rfl⟩ : ∃ o : Fin 3, o.natAdd 7 = k :=
      ⟨⟨k.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
    exact (Finset.single_le_sum (f := fun o : Fin 3 => c (t, o.natAdd 7))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (octagons_le_one ho t)
  eq_of_link_le _ _ _ hcon h0 hle := g.linkCoordinates_eq_of_le hcon h0 hle
  euler_ne_one hlink x c hx hxc hcs hcc hco hle :=
    g.not_hasEulerCharacteristic_one hrev hlink x c hx hxc hcs hcc hco hle

end TetrahedralGluing
