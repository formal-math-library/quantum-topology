/-
The orientations of the complex of a triangulated closed 3-manifold are those of the manifold.
-/
import Canon.Lemmas.Triangulation.ClosedManifoldOrientation
import Canon.Lemmas.Triangulation.PositiveOrderings

/-!
# Orientations of the complex of a triangulated 3-manifold

An orientation of a complex of dimension three in the sense of Barrett and Westbury is a set of
positive orderings of the vertices of its tetrahedra, such that two tetrahedra on a triangle induce
opposite orientations on it.  For the complex of a triangulated closed 3-manifold these sets are the
orientations of the manifold.

## Main results

* `TriangulationB.existsUnique_positiveOrderings_eq`: the orientations of the complex are the sets
  of positive orderings of the orientations of the triangulation.
* `TriangulationB.exists_isOrientation_equiv_rOrientation`: they are the orientations of the
  manifold.
-/

open AlgebraicTopology TopManifold

namespace TriangulationB

variable {X : Type} [TopologicalSpace X] {T : TriangulationB X}
  {P : Set (Fin 4 → Fin T.numVertices)}

/-- The ordering of the vertices of a tetrahedron in which the vertex `i` comes first and the others
follow in increasing order. -/
theorem Simplex.vertex_comp_cycleRange_symm {d : ℕ} (s : T.Simplex (d + 1)) (i : Fin (d + 2)) :
    s.vertex ∘ (Fin.cycleRange i).symm = Fin.cons (s.vertex i) (s.face i).vertex := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp
  · simp [Simplex.face_vertex]

/-- A vertex that spans a simplex with the simplex `t` is a vertex of this simplex, and `t` is the
opposite face. -/
theorem Simplex.exists_vertex_eq_face_eq {d : ℕ} (t : T.Simplex d) {x : Fin T.numVertices}
    (hx : x ∉ t.1) (h : insert x t.1 ∈ T.complex.faces) :
    ∃ (s : T.Simplex (d + 1)) (i : Fin (d + 2)), s.1 = insert x t.1 ∧ s.vertex i = x ∧
      s.face i = t := by
  let s : T.Simplex (d + 1) := ⟨insert x t.1, h, by rw [Finset.card_insert_of_notMem hx, t.2.2]⟩
  obtain ⟨i, hi⟩ := Simplex.exists_face_eq (s := s) (t := t) (Finset.subset_insert x t.1)
  refine ⟨s, i, rfl, ?_, hi⟩
  by_contra hne
  have h' : x ∈ s.1.erase (s.vertex i) := Finset.mem_erase.2 ⟨fun e => hne e.symm, by simp [s]⟩
  exact hx ((congrArg (x ∈ ·.1) hi).mp h')

/-- Every orientation of the complex of a triangulated closed 3-manifold consists of the positive
orderings of exactly one orientation of the triangulation. -/
theorem existsUnique_positiveOrderings_eq (hX : IsClosedManifold 3 X)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (hP : T.complex.toPreAbstractSimplicialComplex.IsOrientation P) :
    ∃! o : T.Orientation 3, o.positiveOrderings = P := by
  classical
  let ε : T.Simplex 3 → ℤˣ := fun s => if ⇑s.vertex ∈ P then 1 else -1
  have hε : ∀ s, ε s = 1 ↔ ⇑s.vertex ∈ P := fun s => by
    by_cases h : ⇑s.vertex ∈ P <;> simp [ε, h]
  have mem_iff (s : T.Simplex 3) (π : Equiv.Perm (Fin 4)) :
      s.vertex ∘ π ∈ P ↔ Equiv.Perm.sign π = ε s := by
    have hs : Finset.univ.image s.vertex = s.1 := s.image_vertex_comp 1
    rw [hP.2.1 s.vertex s.vertex.injective (hs ▸ s.2.1) π, ← hε]
    rcases Int.units_eq_one_or (ε s) with h | h <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h' | h' <;> simp [h, h']
  obtain ⟨o, ho⟩ := (exists_orientation_sign_eq_iff hX T ε).2 fun t => by
    obtain ⟨a, b, hab, h⟩ := hK.exists_two_tetrahedra t.2.1 t.2.2
    obtain ⟨ha, ha'⟩ := (h a).2 (Or.inl rfl)
    obtain ⟨hb, hb'⟩ := (h b).2 (Or.inr rfl)
    obtain ⟨s, i, hs, rfl, hi⟩ := t.exists_vertex_eq_face_eq ha ha'
    obtain ⟨s', i', hs', rfl, hi'⟩ := t.exists_vertex_eq_face_eq hb hb'
    have hne : s ≠ s' := by
      rintro rfl
      have h₁ := hs' ▸ hs ▸ Finset.mem_insert_self (s.vertex i) t.1
      exact (Finset.mem_insert.1 h₁).elim hab ha
    have hr (r : T.Simplex 3) : t.1 ⊆ r.1 ↔ r = s ∨ r = s' := by
      refine ⟨fun hr => ?_, ?_⟩
      · obtain ⟨j, rfl⟩ := Simplex.exists_face_eq hr
        have hj : insert (r.vertex j) (r.face j).1 = r.1 :=
          Finset.insert_erase (Finset.orderEmbOfFin_mem r.1 r.2.2 j)
        rcases (h (r.vertex j)).1 ⟨Finset.notMem_erase _ _, hj ▸ r.2.1⟩ with e | e
        · exact Or.inl (Subtype.ext (hj.symm.trans ((congrArg (insert · _) e).trans hs.symm)))
        · exact Or.inr (Subtype.ext (hj.symm.trans ((congrArg (insert · _) e).trans hs'.symm)))
      · rintro (rfl | rfl)
        · exact hs ▸ Finset.subset_insert _ _
        · exact hs' ▸ Finset.subset_insert _ _
    have hv := s.vertex_comp_cycleRange_symm i
    have hw := s'.vertex_comp_cycleRange_symm i'
    rw [hi] at hv
    rw [hi'] at hw
    have key : Equiv.Perm.sign (Fin.cycleRange i).symm = ε s ↔
        ¬ Equiv.Perm.sign (Fin.cycleRange i').symm = ε s' := by
      rw [← mem_iff, ← mem_iff]
      refine hP.2.2.1 _ _ (s.vertex.injective.comp (Equiv.injective _))
        (s.image_vertex_comp (Fin.cycleRange i).symm ▸ s.2.1)
        (s'.vertex.injective.comp (Equiv.injective _))
        (s'.image_vertex_comp (Fin.cycleRange i').symm ▸ s'.2.1) ?_ fun j hj => ?_
      · rw [hv, hw]
        exact hab
      · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
        rw [hv, hw, Fin.cons_succ, Fin.cons_succ]
    rw [Equiv.Perm.sign_symm, Equiv.Perm.sign_symm, Fin.sign_cycleRange, Fin.sign_cycleRange] at key
    have eq_one {u v : ℤˣ} (h : u = v) : u * v = 1 := h ▸ Int.units_mul_self u
    have eq_neg {u v : ℤˣ} (h : ¬ u = v) : u * v = -1 := by
      rw [Int.units_ne_iff_eq_neg.1 h, neg_mul, Int.units_mul_self]
    by_cases h1 : (-1) ^ (i : ℕ) = ε s
    · exact ⟨s, s', i, i', hne, hr, hi, eq_one h1, hi', eq_neg (key.1 h1)⟩
    · exact ⟨s', s, i', i, hne.symm, fun r => (hr r).trans or_comm, hi',
        eq_one (not_not.1 (mt key.2 h1)), hi, eq_neg h1⟩
  have hP' (Q : Set (Fin 4 → Fin T.numVertices))
      (hQ : T.complex.toPreAbstractSimplicialComplex.IsOrientation Q)
      (h : ∀ (s : T.Simplex 3) (π : Equiv.Perm (Fin 4)), s.vertex ∘ π ∈ Q ↔ s.vertex ∘ π ∈ P) :
      Q = P := by
    refine Set.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩
    · obtain ⟨s, π, rfl⟩ := Simplex.exists_vertex_comp_eq (hQ.1 v hv).1 (hQ.1 v hv).2
      exact (h s π).1 hv
    · obtain ⟨s, π, rfl⟩ := Simplex.exists_vertex_comp_eq (hP.1 v hv).1 (hP.1 v hv).2
      exact (h s π).2 hv
  refine ⟨o, hP' _ (o.isOrientation_positiveOrderings hK) fun s π => ?_, fun o' ho' => ?_⟩
  · rw [o.vertex_comp_mem_positiveOrderings_iff, mem_iff, ho]
  · have h : o'.sign = o.sign := funext fun s => by
      obtain ⟨π, hπ⟩ := Equiv.Perm.sign_surjective (Fin 4) (o'.sign s)
      rw [ho, ← (mem_iff s π).1 (ho' ▸ (o'.vertex_comp_mem_positiveOrderings_iff s π).2 hπ), hπ]
    cases o'
    cases o
    exact (Orientation.mk.injEq ..).mpr h

/-- **Orientations of the complex of a triangulated closed 3-manifold.**  Let the complex of the
triangulation `T` of the closed 3-manifold `X` be a singular manifold in the sense of Barrett and
Westbury.  Then its orientations correspond one to one to the orientations of `X`, which choose a
generator of `H₃(X, X ∖ x; ℤ)` at every point `x`: inside a tetrahedron the generator is the class
of this tetrahedron with its vertices in increasing order, if this order is positive, and minus this
class if it is not. -/
theorem exists_isOrientation_equiv_rOrientation (hX : IsClosedManifold 3 X) (T : TriangulationB X)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) :
    ∃ e : {P // T.complex.toPreAbstractSimplicialComplex.IsOrientation P} ≃ ROrientation ℤ 3 X,
      ∀ P (s : T.Simplex 3) (b : stdSimplex ℝ (Fin 4)), (∀ i, b i ≠ 0) →
        ∃ ε : ℤˣ, (ε = 1 ↔ ⇑s.vertex ∈ P.1) ∧ ((e P).toFun (s.toSingular b)).val =
          relChainClass {s.toSingular b}ᶜ 3 (Finsupp.single s.toSSet (ε : ℤ)) := by
  obtain ⟨e, he⟩ := Orientation.exists_equiv_rOrientation hX T
  let f : T.Orientation 3 ≃ {P // T.complex.toPreAbstractSimplicialComplex.IsOrientation P} :=
    .ofBijective (fun o => ⟨o.positiveOrderings, o.isOrientation_positiveOrderings hK⟩)
      (Function.bijective_iff_existsUnique _ |>.2 fun P => by
        simpa [Subtype.ext_iff] using existsUnique_positiveOrderings_eq hX hK P.2)
  refine ⟨f.symm.trans e, fun P s b hb => ?_⟩
  obtain ⟨o, rfl⟩ := f.surjective P
  refine ⟨o.sign s, ?_, ?_⟩
  · have h := o.vertex_comp_mem_positiveOrderings_iff s 1
    rw [map_one] at h
    exact eq_comm.trans h.symm
  · rw [Equiv.trans_apply, f.symm_apply_apply]
    exact he o s b hb

end TriangulationB
