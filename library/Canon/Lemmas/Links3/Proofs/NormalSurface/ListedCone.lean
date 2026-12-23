import Canon.Bridge.Proofs.NormalSurface.DiscTypes
import Canon.Other.Proofs.Lemmas.Complexity.NormalDisc.Check

/-!
# Listed disc types and the normal cone

The test `Canon.Complexity.NormalDisc.check` writes a tetrahedron as its four vertices in increasing
order and a normal disc type as a tetrahedron with the list of the vertices that the disc cuts off.
The official normal coordinates have an entry for each tetrahedron of a complex and each of the
seven numbers of disc types. The two index sets are in bijection, and the official cone
`NormalSurface.hakenCone` is given by the lists and the test of the proofs.

## Main definitions and results

* `discType`: the listed disc type of an official index; `discType_injective` and
  `mem_range_discType` show that these are all of them.
* `mem_hakenCone_iff`: the official cone.
-/

namespace Published3.Links.ListedCone

open Canon.Complexity.NormalDisc NormalSurface

variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}

/-- A tetrahedron of the complex, as its four vertices in increasing order. -/
def tet (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) : Tet (Fin n) :=
  (s.1.orderEmbOfFin s.2.2 0, s.1.orderEmbOfFin s.2.2 1, s.1.orderEmbOfFin s.2.2 2,
    s.1.orderEmbOfFin s.2.2 3)

/-- The disc type with a given number, as a tetrahedron with the list of the vertices that the disc
cuts off. -/
def discType (i : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7) : DiscType (Fin n) :=
  (tet i.1, (parts (tet i.1)).get i.2)

/-- The vertices of a disc type are those on the marked side of the official disc type. -/
theorem toFinset_discType (i : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7) :
    (discType i).2.toFinset = discCut i.1 i.2 := by
  obtain ⟨s, k⟩ := i
  have h : (Finset.univ.filter fun r : Fin 4 => (r : ℕ) ∈ cutRanks k) =
      (![{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}] : Fin 7 → Finset (Fin 4)) k := by
    revert k
    decide
  rw [discCut_eq_map s.2.2 k, h]
  fin_cases k <;> simp [discType, parts, tet]

/-- The tetrahedron is determined by its vertices. -/
theorem toFinset_vertices_tet (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) :
    (vertices (tet s)).toFinset = s.1 := by
  rw [← Finset.image_orderEmbOfFin_univ s.1 s.2.2]
  simp [vertices, tet, Fin.univ_succ]

/-- The official disc types are different listed ones. -/
theorem discType_injective : Function.Injective (discType (K := K)) := by
  intro i j h
  have hs : i.1 = j.1 := Subtype.ext (by
    rw [← toFinset_vertices_tet i.1, ← toFinset_vertices_tet j.1]
    exact congrArg (fun t => (vertices t.1).toFinset) h)
  refine Prod.ext hs (discCut_injective i.1.2.2 ?_)
  conv_rhs => rw [hs]
  rw [← toFinset_discType i, ← toFinset_discType j, h]

/-- The official disc types are all the disc types that are listed for the tetrahedra. -/
theorem mem_range_discType {t : DiscType (Fin n)} :
    t ∈ Set.range (discType (K := K)) ↔
      ∃ s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}, t.1 = tet s ∧ t.2 ∈ parts (tet s) := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.1, rfl, List.get_mem _ _⟩
  · rintro ⟨s, h, h'⟩
    obtain ⟨k, hk⟩ := List.get_of_mem h'
    exact ⟨(s, k), Prod.ext h.symm hk⟩

/-- The test for an arc is the official condition. -/
theorem leavesArc_iff {U F : List (Fin n)} {a : Fin n} (ha : a ∈ F) :
    leavesArc U F a = true ↔
      U.toFinset ∩ F.toFinset = {a} ∨ F.toFinset \ U.toFinset = {a} := by
  have hU : ∀ x, isIn U x = decide (x ∈ U) := fun x => by
    rw [Bool.eq_iff_iff]
    simp [isIn]
  simp only [leavesArc, hU, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    Finset.ext_iff, Finset.mem_inter, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_singleton]
  refine or_congr (forall_congr' fun x => ?_) (forall_congr' fun x => ?_) <;>
    by_cases hx : x ∈ F <;> by_cases hU : x ∈ U <;> by_cases hxa : x = a <;> simp_all

/-- The official number of arcs. -/
theorem arcCount_eq (E : DiscType (Fin n) → ℝ) (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4})
    {F : List (Fin n)} {a : Fin n} (ha : a ∈ F) :
    arcCount K (fun i => E (discType i)) s F.toFinset a =
      ((parts (tet s)).map fun U => if leavesArc U F a then E (tet s, U) else 0).sum := by
  have h : parts (tet s) = List.ofFn fun k : Fin 7 => (discType (s, k)).2 := (List.ofFn_get _).symm
  rw [arcCount, h, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply, leavesArc_iff ha, toFinset_discType]
  rfl

/-- The listed faces of a tetrahedron are its triangles. -/
theorem exists_mem_faces_iff {s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}} {F : Finset (Fin n)} :
    (∃ L ∈ faces (tet s), L.toFinset = F) ↔ F.card = 3 ∧ F ⊆ s.1 := by
  have hf : ∀ q : Finset (Fin 4), q ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} :
      Finset (Finset (Fin 4))) ↔ q.card = 3 := by decide
  have hmap : (∃ L ∈ faces (tet s), L.toFinset = F) ↔
      ∃ q ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))),
        q.map (s.1.orderEmbOfFin s.2.2).toEmbedding = F := by
    simp [faces, tet]
  rw [hmap]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(Finset.card_map _).trans ((hf q).1 hq), fun x hx => ?_⟩
    obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 hx
    exact Finset.orderEmbOfFin_mem _ _ r
  · rintro ⟨hF, hs⟩
    obtain ⟨q, -, rfl⟩ := Finset.subset_map_iff.1
      (hs.trans_eq (Finset.map_orderEmbOfFin_univ s.1 s.2.2).symm)
    exact ⟨q, (hf q).2 ((Finset.card_map _).symm.trans hF), rfl⟩

/-- **The normal cone.** Numbers at the listed disc types `(q, U)`, where `U` is one of the seven
`parts` of a tetrahedron `q` of the complex, are a point of the official cone exactly when they are
not negative and any two tetrahedra with a common face have equally many arcs round each corner of
it, where `leavesArc` tells the disc types with such an arc. -/
theorem mem_hakenCone_iff (E : DiscType (Fin n) → ℝ) :
    (fun i => E (discType i)) ∈ hakenCone K ↔
      (∀ s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}, ∀ U ∈ parts (tet s), 0 ≤ E (tet s, U)) ∧
      ∀ s s' : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}, ∀ F ∈ faces (tet s),
        F ⊆ vertices (tet s') → ∀ a ∈ F,
          ((parts (tet s)).map fun U => if leavesArc U F a then E (tet s, U) else 0).sum =
            ((parts (tet s')).map fun U => if leavesArc U F a then E (tet s', U) else 0).sum := by
  refine and_congr ⟨fun h s U hU => ?_, fun h i => h i.1 _ (List.get_mem _ _)⟩
    ⟨fun h s s' F hF hF' a ha => ?_, fun h s s' F hF hs hs' a ha => ?_⟩
  · obtain ⟨k, rfl⟩ := List.get_of_mem hU
    exact h (s, k)
  · obtain ⟨h3, hs⟩ := exists_mem_faces_iff.1 ⟨F, hF, rfl⟩
    rw [← arcCount_eq E s ha, ← arcCount_eq E s' ha]
    refine h s s' _ h3 hs ?_ a (List.mem_toFinset.2 ha)
    rw [← toFinset_vertices_tet s']
    exact fun x hx => List.mem_toFinset.2 (hF' (List.mem_toFinset.1 hx))
  · obtain ⟨F, hFs, rfl⟩ := exists_mem_faces_iff.2 ⟨hF, hs⟩
    rw [List.mem_toFinset] at ha
    rw [arcCount_eq E s ha, arcCount_eq E s' ha]
    refine h s s' F hFs (fun x hx => ?_) a ha
    rw [← List.mem_toFinset, toFinset_vertices_tet]
    exact hs' (List.mem_toFinset.2 hx)

end Published3.Links.ListedCone
