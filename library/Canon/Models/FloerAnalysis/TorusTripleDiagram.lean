/-
The triple diagram of three straight circles on the torus, with its periodic domain.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCircles
import Canon.Lemmas.FloerAnalysis.Triangle.TorusTripleComplement
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.FloerAnalysis.Triangle.TorusTripleCurves
import Canon.Models.FloerAnalysis.TorusTriple

/-!
# A Heegaard triple-diagram on the torus

The three circles of `FloerAnalysis.TorusTriple` and a basepoint in the hexagon are a triple
diagram of genus one.  Its domain with the values `1`, `0`, `-1` is triply periodic, and its
multiples are all the periodic domains, so the triple is admissible.

## Main definitions

* `FloerAnalysis.TorusTriple.diagramAt`: the three circles with any basepoint off them.
* `FloerAnalysis.TorusTriple.diagram`: the one with the basepoint in the hexagon.
-/

noncomputable section

namespace FloerAnalysis.TorusTriple

open Set HeegaardFloer TorusCircles
open scoped Manifold ContDiff Real Topology

/-- The three circles with any basepoint `p` off them. -/
@[reducible] def diagramAt (p : AngleTorus) (hp : p ∉ ⋃ j, range (curve j)) : MultiDiagram 3 where
  two_le := by norm_num
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := { toIsManifold := inferInstance, toT2Space := inferInstance }
  nonemptySurface := ⟨p⟩
  isOfType := Surface.isOfType_torus
  curve i _ := curve i
  w _ := p
  curve_isSmoothEmbedding i _ := isSmoothEmbedding_curve i
  curve_disjoint _ := fun a b h => absurd (Subsingleton.elim a b) h
  transverse i j h _ _ s t _ := by
    rw [velocity_curve, velocity_curve]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | simp
  no_triple_point i j l hij hjl hil _ _ _ := eq_empty_iff_forall_notMem.2 fun q hq => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    fin_cases i <;> fin_cases j <;> fin_cases l <;> first
      | exact absurd rfl hij
      | exact absurd rfl hjl
      | exact absurd rfl hil
      | exact notMem_range_curve_two h1 h2 h3
      | exact notMem_range_curve_two h1 h3 h2
      | exact notMem_range_curve_two h2 h1 h3
      | exact notMem_range_curve_two h2 h3 h1
      | exact notMem_range_curve_two h3 h1 h2
      | exact notMem_range_curve_two h3 h2 h1
  w_injective := fun a b _ => Subsingleton.elim a b
  w_notMem _ i h := hp (mem_iUnion.2 ⟨i, by simpa using h⟩)
  component i q hq := by
    rw [iUnion_const] at hq ⊢
    exact ⟨0, (isPreconnected_compl_range_curve i).subset_connectedComponentIn hq subset_rfl
      fun h => hp (mem_iUnion.2 ⟨i, h⟩),
      fun m _ => Subsingleton.elim m 0⟩

/-- The triple diagram: the three circles with the basepoint in the hexagon. -/
@[reducible] def diagram : MultiDiagram 3 :=
  diagramAt basepoint (regionSet_subset 1 basepoint_mem)

/-- A family of one circle against the others. -/
theorem union_others (i : Fin 3) :
    (⋃ _ : Fin 1, range (curve i)) = range (curve i) ∧
      (⋃ j ∈ {j : Fin 3 | j ≠ i}, ⋃ _ : Fin 1, range (curve j)) = others i :=
  ⟨iUnion_const _, by simp only [others, iUnion_const]⟩

/-- The domain is a multi-periodic domain of the triple at its basepoint. -/
theorem isMultiPeriodicDomain_domain : diagram.IsMultiPeriodicDomain domain := by
  intro i
  show Manifold3.IsPeriodicDomain univ (⋃ _ : Fin 1, range (curve i))
    (⋃ j ∈ {j : Fin 3 | j ≠ i}, ⋃ _ : Fin 1, range (curve j)) (range fun _ : Fin 1 => basepoint) _
  rw [(union_others i).1, (union_others i).2]
  simpa only [add_zero] using isPeriodicDomain_domain i 0 (b := range fun _ : Fin 1 => basepoint)
    (by rintro _ ⟨_, rfl⟩; simp [domain_of_mem_regionSet basepoint_mem])

end FloerAnalysis.TorusTriple
