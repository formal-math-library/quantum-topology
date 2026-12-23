import Canon.Other.Proofs.Lemmas.Manifold.OrderedComplex

/-!
# Connected links in ordered complexes

Where the link of a face is connected, what agrees for two cofaces inside one larger simplex agrees
for all cofaces.

## Main results

* `Canon.OrderedSimplicialComplex.exists_face_eq_of_connected`: the face is a face of some simplex.
* `Canon.OrderedSimplicialComplex.eq_of_linkGraph_connected`: the agreement all round the face.
-/

noncomputable section

namespace Canon.OrderedSimplicialComplex

open SimplicialComplex (linkVertices linkGraph)

universe u w

variable {V : Type u} [DecidableEq V] {K : OrderedSimplicialComplex V} {n : ℕ} {F : K.Simplex n}
  {α : Type w}

/-- A vertex of the link of a face gives a coface. -/
theorem exists_face_eq_of_mem_linkVertices {v : V}
    (hv : v ∈ linkVertices K.toAbstractSimplicialComplex F.vertices) :
    ∃ p : K.Simplex (n + 1) × Fin (n + 2), p.1.face p.2 = F ∧ p.1.1 p.2 = v ∧
      p.1.vertices = insert v F.vertices := by
  obtain ⟨s, hs⟩ := exists_simplex (K := K) (n := n + 1) hv.2
    (by rw [Finset.card_insert_of_notMem hv.1, Simplex.card_vertices])
  obtain ⟨m, -, hm⟩ := Finset.mem_image.1
    (show v ∈ s.vertices from hs ▸ Finset.mem_insert_self v _)
  refine ⟨(s, m), Simplex.eq_of_vertices_eq ?_, hm, hs⟩
  rw [Simplex.vertices_face, hm, hs, Finset.erase_insert hv.1]

/-- A face with connected link is a face of a simplex of the next dimension. -/
theorem exists_face_eq_of_connected
    (hc : (linkGraph K.toAbstractSimplicialComplex F.vertices).Connected) :
    ∃ p : K.Simplex (n + 1) × Fin (n + 2), p.1.face p.2 = F := by
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨p, hp, -⟩ := exists_face_eq_of_mem_linkVertices v.2
  exact ⟨p, hp⟩

/-- What is the same for two cofaces of a face inside one simplex is the same all round a face
with connected link. -/
theorem eq_of_linkGraph_connected
    (hc : (linkGraph K.toAbstractSimplicialComplex F.vertices).Connected)
    {val : K.Simplex (n + 1) × Fin (n + 2) → α}
    (hval : ∀ (ξ : K.Simplex (n + 2)) i j m l, (ξ.face i).face m = (ξ.face j).face l →
      val (ξ.face i, m) = val (ξ.face j, l))
    {p q : K.Simplex (n + 1) × Fin (n + 2)} (hp : p.1.face p.2 = F) (hq : q.1.face q.2 = F) :
    val p = val q := by
  choose r hr₁ hr₂ hr₃ using fun v : linkVertices K.toAbstractSimplicialComplex F.vertices =>
    exists_face_eq_of_mem_linkVertices v.2
  have hr : ∀ x : K.Simplex (n + 1) × Fin (n + 2), x.1.face x.2 = F → ∃ v, r v = x := fun x hx => by
    have hE : F.vertices = x.1.vertices.erase (x.1.1 x.2) := by
      rw [← Simplex.vertices_face, hx]
    have hi : insert (x.1.1 x.2) F.vertices = x.1.vertices := by
      rw [hE, Finset.insert_erase]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ x.2)
    have hm : x.1.1 x.2 ∈ linkVertices K.toAbstractSimplicialComplex F.vertices :=
      ⟨by rw [hE]; simp, hi.symm ▸ x.1.2.2⟩
    refine ⟨⟨_, hm⟩, ?_⟩
    have hs : (r ⟨_, hm⟩).1 = x.1 := Simplex.eq_of_vertices_eq ((hr₃ ⟨_, hm⟩).trans hi)
    refine Prod.ext hs (x.1.injective ?_)
    have h := hr₂ ⟨_, hm⟩
    rwa [hs] at h
  have hadj : ∀ v w, (linkGraph K.toAbstractSimplicialComplex F.vertices).Adj v w →
      val (r v) = val (r w) := by
    intro v w hvw
    obtain ⟨hne, hf⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hvw
    have hf : insert v.1 (insert w.1 F.vertices) ∈ K.faces := by
      rcases hf with hf | hf
      · exact hf
      · rwa [Finset.insert_comm]
    have hne : v.1 ≠ w.1 := fun e => hne (Subtype.ext e)
    obtain ⟨ξ, hξ⟩ := exists_simplex (K := K) (n := n + 2) hf
      (by rw [Finset.card_insert_of_notMem (by simp [hne, v.2.1]),
        Finset.card_insert_of_notMem w.2.1, Simplex.card_vertices])
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1
      (show w.1 ∈ ξ.vertices from hξ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1
      (show v.1 ∈ ξ.vertices from hξ ▸ Finset.mem_insert_self _ _)
    have hfi : ξ.face i = (r v).1 := Simplex.eq_of_vertices_eq (by
      rw [Simplex.vertices_face, hi, hξ, hr₃, Finset.insert_comm,
        Finset.erase_insert (by simp [Ne.symm hne, w.2.1])])
    have hfj : ξ.face j = (r w).1 := Simplex.eq_of_vertices_eq (by
      rw [Simplex.vertices_face, hj, hξ, hr₃,
        Finset.erase_insert (by simp [hne, v.2.1])])
    have := hval ξ i j (r v).2 (r w).2 (by rw [hfi, hfj]; exact (hr₁ v).trans (hr₁ w).symm)
    rwa [hfi, hfj] at this
  obtain ⟨v, rfl⟩ := hr p hp
  obtain ⟨w, rfl⟩ := hr q hq
  obtain ⟨walk⟩ := hc.preconnected v w
  clear hp hq
  induction walk with
  | nil => rfl
  | cons hvw _ ih => exact (hadj _ _ hvw).trans ih

end Canon.OrderedSimplicialComplex

end
