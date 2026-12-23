/-
The boundary circles of the complex of a closure by discs.
-/
import Canon.Lemmas.TuraevViro.Proofs.DiscClosure.Surface
import Canon.Published2.Pseudomanifold.Boundary

/-!
# The boundary circles of the complex of a closure by discs

The edges of the boundary of `K` are those with a disc of the closure
`S : TuraevViro.DiscClosure K P v` on one side, and they lead from the marked vertex of each disc
exactly to the vertices on its circle.

## Main results

* `TuraevViro.DiscClosure.singleton_mem_boundary`: the marked vertices lie on the boundary.
* `TuraevViro.DiscClosure.existsUnique_reflTransGen`: every boundary circle has one marked vertex.
-/

noncomputable section

namespace TuraevViro.DiscClosure

open PreAbstractSimplicialComplex Finset ShortProofs.TuraevViro
open Published2.Pseudomanifold (boundary)

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K P v)

include S in
/-- An edge with a disc on its left lies on the boundary. -/
theorem mem_boundary_of_face {d : K.Dart} {j : ι} (h : S.face d = .inr j) :
    {d.1.1, d.1.2} ∈ boundary K 2 := by
  obtain ⟨t, ht⟩ := S.disc_opposite d j h
  have hs : {d.1.1, d.1.2} ⊆ t.verts := by
    rw [pair_comm]
    exact S.subset_verts_of_face ht
  refine ⟨insert_nonempty _ _, _, d.2.2, subset_rfl, card_pair d.2.1, t.verts,
    ⟨t.verts_mem, hs, t.card_verts⟩, ?_⟩
  rintro u ⟨hu, hsu, hu3⟩
  obtain ⟨t', rfl⟩ := OrdTriangle.exists_verts_eq hu hu3
  obtain h' | h' := S.face_eq_or_face_swap_eq hsu
  · exact absurd (h.symm.trans h') Sum.inr_ne_inl
  · rw [Sum.inl_injective (h'.symm.trans ht)]

/-- An edge of the boundary has a disc on one of its sides. -/
theorem exists_face_of_mem_boundary {d : K.Dart} (h : {d.1.1, d.1.2} ∈ boundary K 2) :
    (∃ j, S.face d = .inr j) ∨ ∃ j, S.face d.swap = .inr j := by
  obtain ⟨-, t, -, ht, ht2, u, -, hu⟩ := h
  obtain rfl := eq_of_subset_of_card_le ht (by rw [ht2, card_pair d.2.1])
  rcases h₁ : S.face d with t₁ | j
  · rcases h₂ : S.face d.swap with t₂ | j
    · have e₁ := hu t₁.verts ⟨t₁.verts_mem, S.subset_verts_of_face h₁, t₁.card_verts⟩
      have e₂ := hu t₂.verts ⟨t₂.verts_mem, by
        rw [pair_comm]
        exact S.subset_verts_of_face h₂, t₂.card_verts⟩
      rw [OrdTriangle.verts_injective (e₁.trans e₂.symm)] at h₁
      exact absurd h₂ (S.face_swap_ne h₁)
    · exact .inr ⟨j, rfl⟩
  · exact .inl ⟨j, rfl⟩

/-- The next side of a 2-cell starts where a side ends. -/
theorem next_fst (d : K.Dart) : ((S.rot⁻¹ * Dart.flip K) d).1.1 = d.1.2 :=
  ((S.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_symm_apply_left.2 (.refl _ _)) :
    ((S.rot⁻¹ * Dart.flip K) d).1.1 = d.swap.1.1)

/-- The next side of a 2-cell is a side of it. -/
theorem face_next (d : K.Dart) : S.face ((S.rot⁻¹ * Dart.flip K) d) = S.face d :=
  (S.face_eq_iff _ _).2 (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _))

/-- At the ends of an edge of the boundary sides of the same disc start. -/
theorem exists_face_of_pair_mem_boundary {x y : Fin n} (hxy : x ≠ y)
    (h : {x, y} ∈ boundary K 2) : ∃ (d e : K.Dart) (j : ι),
      d.1.1 = x ∧ e.1.1 = y ∧ S.face d = .inr j ∧ S.face e = .inr j := by
  obtain ⟨t, ht, hs, -⟩ := h.2
  let d : K.Dart := ⟨(x, y), hxy, (K.isRelLowerSet_faces ht).2 hs h.1⟩
  obtain ⟨j, hj⟩ | ⟨j, hj⟩ := S.exists_face_of_mem_boundary (d := d) h
  · exact ⟨d, _, j, rfl, S.next_fst d, hj, (S.face_next d).trans hj⟩
  · exact ⟨_, d.swap, j, S.next_fst d.swap, rfl, (S.face_next d.swap).trans hj, hj⟩

/-- A side of the disc `j` starts at a vertex if and only if the edges of the boundary lead to it
from the marked vertex of the disc. -/
theorem exists_face_iff_reflTransGen {x : Fin n} {j : ι} :
    (∃ d : K.Dart, d.1.1 = x ∧ S.face d = .inr j) ↔
      Relation.ReflTransGen (fun y z => {y, z} ∈ boundary K 2) (v j) x := by
  constructor
  · rintro ⟨d, rfl, hd⟩
    obtain ⟨k, rfl⟩ := ((S.face_eq_iff _ _).1 ((S.face_discBase j).trans hd.symm)).exists_nat_pow_eq
    clear hd
    induction k with
    | zero => rw [pow_zero, Equiv.Perm.one_apply, S.vert_discBase]
    | succ k ih =>
      refine ih.tail ?_
      rw [pow_succ', Equiv.Perm.mul_apply, S.next_fst]
      exact S.mem_boundary_of_face (((S.face_eq_iff _ _).2
        (Equiv.Perm.sameCycle_pow_left.2 (.refl _ _))).trans (S.face_discBase j))
  · intro h
    induction h with
    | refl => exact ⟨S.discBase j, S.vert_discBase j, S.face_discBase j⟩
    | @tail y z _ hyz ih =>
      obtain ⟨d, rfl, hd⟩ := ih
      by_cases h : d.1.1 = z
      · exact ⟨d, h, hd⟩
      obtain ⟨d', e, j', hd', he, hj', hej⟩ := S.exists_face_of_pair_mem_boundary h hyz
      obtain rfl := S.disc_vertex_inj d' d j' j hj' hd hd'
      exact ⟨e, he, hej.trans (hj'.symm.trans hd)⟩

include S in
/-- The marked vertices lie on the boundary. -/
theorem singleton_mem_boundary (j : ι) : {v j} ∈ boundary K 2 := by
  have h := S.mem_boundary_of_face (S.face_discBase j)
  rw [S.vert_discBase] at h
  exact ((boundary K 2).isRelLowerSet_faces h).2
    (singleton_subset_iff.2 (mem_insert_self _ _)) (singleton_nonempty _)

include S in
/-- **The boundary circles are the circles of the discs**: the edges of the boundary lead to every
vertex of it from exactly one of the marked vertices. -/
theorem existsUnique_reflTransGen {x : Fin n} (hx : {x} ∈ boundary K 2) :
    ∃! j, Relation.ReflTransGen (fun y z => {y, z} ∈ boundary K 2) (v j) x := by
  obtain ⟨-, t, ht, hxt, ht2, hu⟩ := hx
  obtain ⟨y, z, hyz, rfl⟩ := card_eq_two.1 ht2
  have h : {y, z} ∈ boundary K 2 := ⟨insert_nonempty _ _, _, ht, subset_rfl, ht2, hu⟩
  obtain ⟨d, e, j, hd, he, hj, hj'⟩ := S.exists_face_of_pair_mem_boundary hyz h
  obtain ⟨d, hd, hj⟩ : ∃ d : K.Dart, d.1.1 = x ∧ S.face d = .inr j := by
    obtain rfl | rfl := mem_insert.1 (singleton_subset_iff.1 hxt) |>.imp_right mem_singleton.1
    exacts [⟨d, hd, hj⟩, ⟨e, he, hj'⟩]
  refine ⟨j, S.exists_face_iff_reflTransGen.1 ⟨d, hd, hj⟩, fun j' h' => ?_⟩
  obtain ⟨d', hd', hj'⟩ := S.exists_face_iff_reflTransGen.2 h'
  obtain rfl := S.disc_vertex_inj d' d j' j hj' hj (hd'.trans hd.symm)
  exact Sum.inr_injective (hj'.symm.trans hj)

end TuraevViro.DiscClosure

end
