/-
The free triangles at an edge of an oriented complex.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.VertexLink

/-!
# Free triangles at an edge

In an oriented 3-complex the positive tetrahedra at an ordered edge `(x, y)` lead from the third
vertex to the fourth by a partial injection. A triangle at the edge has one tetrahedron exactly when
its third vertex is on one side only of that injection, so as many free triangles lead out as in.

## Main results

* `ShortProofs.TuraevViroExtended.existsUnique_of_not_leads_out`
* `ShortProofs.TuraevViroExtended.false_of_two_leading_out`
-/

open PreAbstractSimplicialComplex

namespace ShortProofs.TuraevViroExtended

variable {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  {x y z w u c c' : Fin m}

/-- The first three vertices of a positive tetrahedron may be turned round. -/
theorem mem_orientation_cycle (hQ : L.IsOrientation Q) (h : ![x, y, z, w] ∈ Q) :
    ![y, z, x, w] ∈ Q := by
  have key := (hQ.comp_perm_mem_iff (hQ.1 _ h).1 (hQ.1 _ h).2
    (Equiv.swap 0 1 * Equiv.swap 1 2)).2 (iff_of_true h (by decide))
  convert key using 1
  funext i
  fin_cases i <;> rfl

/-- Of two orderings of a tetrahedron that differ by the exchange of the first two vertices one is
positive. -/
theorem mem_orientation_of_not_mem (hQ : L.IsOrientation Q)
    (hi : Function.Injective ![x, y, z, w]) (hf : Finset.univ.image ![x, y, z, w] ∈ L.faces)
    (h : ![x, y, z, w] ∉ Q) : ![y, x, z, w] ∈ Q := by
  convert (hQ.comp_swap_mem_iff hi hf (show (0 : Fin 4) ≠ 1 by decide)).2 h using 1
  funext i
  fin_cases i <;> rfl

/-- A triangle in one tetrahedron does not lead both out of and into its third vertex. -/
theorem not_leads_in (hQ : L.IsOrientation Q) (h : ![x, y, z, w] ∈ Q)
    (huniq : ∃! b, b ∈ L.faces ∧ ({x, y, z} : Finset (Fin m)) ⊆ b ∧ b.card = 4) :
    ¬∃ u, ![x, y, u, z] ∈ Q := by
  rintro ⟨u, h'⟩
  obtain ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩ := ne_of_mem_orientation hQ h
  obtain ⟨-, hxu, -, hyu, -, huz⟩ := ne_of_mem_orientation hQ h'
  obtain ⟨b, -, hb⟩ := huniq
  have e1 := hb {x, y, z, w} ⟨mem_faces_of_mem_orientation hQ h,
    by intro a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
    by simp [hxy, hxz, hxw, hyz, hyw, hzw]⟩
  have e2 := hb {x, y, u, z} ⟨mem_faces_of_mem_orientation hQ h',
    by intro a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
    by simp [hxy, hxu, hxz, hyu, hyz, huz]⟩
  have hu : u ∈ ({x, y, z, w} : Finset (Fin m)) := by
    rw [e1, ← e2]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  exacts [hxu rfl, hyu rfl, huz rfl,
    not_mem_orientation_swap hQ (mem_orientation_cycle hQ (mem_orientation_cycle hQ h))
      (mem_orientation_cycle hQ (mem_orientation_rotate hQ (mem_orientation_rotate hQ h')))]

/-- A triangle at an edge that leads in but not out lies in one tetrahedron. -/
theorem existsUnique_of_not_leads_out (hQ : L.IsOrientation Q) (h : ![x, y, u, z] ∈ Q)
    (hout : ∀ w, ![x, y, z, w] ∉ Q) :
    ({x, y, z} : Finset (Fin m)) ∈ L.faces ∧
      ∃! b, b ∈ L.faces ∧ ({x, y, z} : Finset (Fin m)) ⊆ b ∧ b.card = 4 := by
  have h' : ![x, z, y, u] ∈ Q := mem_orientation_rotate hQ (mem_orientation_rotate hQ h)
  obtain ⟨hxz, hxy, hxu, hzy, hzu, hyu⟩ := ne_of_mem_orientation hQ h'
  refine (boundary_triangle_iff (by simp [hxy, hxz, hzy.symm])).1 ?_
  rw [show ({x, y, z} : Finset (Fin m)) = {x, z, y} by rw [Finset.pair_comm]]
  exact (free_side_iff hQ h').1 hout

/-- **As many free triangles at an edge lead out as in.** -/
theorem false_of_two_leading_out (hQ : L.IsOrientation Q) (h : ![x, y, c, w] ∈ Q)
    {w' : Fin m} (h' : ![x, y, c', w'] ∈ Q) (hne : c ≠ c')
    (hc : ¬∃ u, ![x, y, u, c] ∈ Q) (hc' : ¬∃ u, ![x, y, u, c'] ∈ Q)
    (hone : ∀ z z', (∃ u, ![x, y, u, z] ∈ Q) → (∀ v, ![x, y, z, v] ∉ Q) →
      (∃ u, ![x, y, u, z'] ∈ Q) → (∀ v, ![x, y, z', v] ∉ Q) → z = z') : False := by
  classical
  set D := Finset.univ.filter fun z => ∃ v, ![x, y, z, v] ∈ Q
  set R := Finset.univ.filter fun z => ∃ u, ![x, y, u, z] ∈ Q
  have hD : ∀ z, z ∈ D ↔ ∃ v, ![x, y, z, v] ∈ Q := fun z => by simp [D]
  have hR : ∀ z, z ∈ R ↔ ∃ u, ![x, y, u, z] ∈ Q := fun z => by simp [R]
  have hcard : D.card = R.card := by
    choose F hF using fun z (hz : z ∈ D) => (hD z).1 hz
    refine Finset.card_bij F (fun z hz => (hR _).2 ⟨z, hF z hz⟩) (fun a ha b hb he => ?_)
      fun v hv => ?_
    · refine eq_of_mem_orientation hQ (mem_orientation_rotate hQ (mem_orientation_rotate hQ
        (hF a ha))) ?_
      rw [he]
      exact mem_orientation_rotate hQ (mem_orientation_rotate hQ (hF b hb))
    · obtain ⟨u, hu⟩ := (hR v).1 hv
      exact ⟨u, (hD u).2 ⟨v, hu⟩, eq_of_mem_orientation hQ (hF u _) hu⟩
  have hkey := Finset.card_sdiff_comm hcard
  have h2 : ({c, c'} : Finset (Fin m)) ⊆ D \ R := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_sdiff]
    exact ⟨⟨(hD c).2 ⟨w, h⟩, fun hh => hc ((hR c).1 hh)⟩,
      (hD c').2 ⟨w', h'⟩, fun hh => hc' ((hR c').1 hh)⟩
  have h1 : (R \ D).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    rw [Finset.mem_sdiff, hR, hD] at ha hb
    exact hone a b ha.1 (not_exists.1 ha.2) hb.1 (not_exists.1 hb.2)
  have := Finset.card_le_card h2
  rw [Finset.card_pair hne] at this
  omega

end ShortProofs.TuraevViroExtended
