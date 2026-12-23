/-
The positive orderings of an oriented triangulation form an orientation of its complex.
-/
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Lemmas.Triangulation.SignedChain
import Canon.StateSum.ManifoldInvariant
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin

/-!
# The positive orderings of an oriented triangulation

An orientation of a triangulation of dimension three gives signs to the tetrahedra so that the
signed sum of the tetrahedra is a cycle.  The orderings of the vertices of a tetrahedron that
arise from the increasing one by a permutation whose sign is the sign of the tetrahedron are the
positive orderings.  When every triangle lies in exactly two tetrahedra, as in a singular
3-manifold, they form an orientation of the complex in the sense of Barrett and Westbury.

* `TriangulationB.Orientation.vertex_comp_mem_positiveOrderings_iff`: membership.
* `TriangulationB.isOrientation_signedOrderings`: signs that cancel along the inner triangles of
  a complex, possibly with boundary, orient it.
* `TriangulationB.Orientation.isOrientation_positiveOrderings`: the positive orderings form an
  orientation of the complex of the triangulation, if that complex is a singular 3-manifold.
-/

/-- A relation between six signs: if `a p = b p'` and `a e + b e' = 0`, then `p = e` exactly
when `p' ≠ e'`. -/
theorem Int.units_eq_iff_ne_of_mul_add_mul_eq_zero :
    ∀ a b p p' e e' : ℤˣ, a * p = b * p' → (a : ℤ) * e + (b : ℤ) * e' = 0 →
      (p = e ↔ ¬ p' = e') := by
  decide

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

namespace Simplex

variable {d : ℕ}

/-- The vertices of a simplex, listed in any order, are the elements of the simplex. -/
theorem image_vertex_comp (s : T.Simplex d) (π : Equiv.Perm (Fin (d + 1))) :
    Finset.univ.image (s.vertex ∘ π) = s.1 := by
  rw [← Finset.image_image, Finset.image_univ_equiv]
  exact Finset.image_orderEmbOfFin_univ s.1 s.2.2

/-- An injective list of `d + 1` vertices that span a simplex arises from the increasing list of
the vertices of that simplex by a permutation. -/
theorem exists_vertex_comp_eq {v : Fin (d + 1) → Fin T.numVertices} (hv : Function.Injective v)
    (hf : Finset.univ.image v ∈ T.complex.faces) :
    ∃ (s : T.Simplex d) (π : Equiv.Perm (Fin (d + 1))), v = s.vertex ∘ π := by
  have hcard : (Finset.univ.image v).card = d + 1 := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ i, v i ∈ Finset.univ.image v := fun i =>
    Finset.mem_image_of_mem v (Finset.mem_univ i)
  have key : ∀ i, (Finset.univ.image v).orderEmbOfFin hcard
      (((Finset.univ.image v).orderIsoOfFin hcard).symm ⟨v i, hmem i⟩) = v i := fun i =>
    congrArg Subtype.val
      (((Finset.univ.image v).orderIsoOfFin hcard).apply_symm_apply ⟨v i, hmem i⟩)
  have hinj : Function.Injective fun i =>
      ((Finset.univ.image v).orderIsoOfFin hcard).symm ⟨v i, hmem i⟩ := fun i j h =>
    hv (by rw [← key i, ← key j]; exact congrArg _ h)
  exact ⟨⟨Finset.univ.image v, hf, hcard⟩,
    Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), funext fun i => (key i).symm⟩

/-- The vertices of a simplex other than the `k`-th entry of a list of its vertices are the
other entries of the list. -/
theorem mem_erase_vertex_comp_iff (s : T.Simplex d) (π : Equiv.Perm (Fin (d + 1)))
    (k : Fin (d + 1)) (x : Fin T.numVertices) :
    x ∈ s.1.erase (s.vertex (π k)) ↔ ∃ j, j ≠ k ∧ s.vertex (π j) = x := by
  rw [Finset.mem_erase]
  constructor
  · rintro ⟨hx, hmem⟩
    rw [← s.image_vertex_comp π] at hmem
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hmem
    exact ⟨j, fun e => hx (by rw [e]; rfl), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨fun e => hj (π.injective (s.vertex.injective e)),
      Finset.orderEmbOfFin_mem s.1 s.2.2 _⟩

/-- If two simplices have the same face opposite to a vertex of each, then the remaining
vertices of the two simplices agree, in increasing order. -/
theorem vertex_succAbove_eq_of_erase_eq {s s' : T.Simplex (d + 1)} {i i' : Fin (d + 2)}
    (h : s.1.erase (s.vertex i) = s'.1.erase (s'.vertex i')) (k : Fin (d + 1)) :
    s.vertex (i.succAbove k) = s'.vertex (i'.succAbove k) := by
  have hface : s.face i = s'.face i' := Subtype.ext h
  rw [← s.face_vertex, ← s'.face_vertex, hface]

end Simplex

/-- The ordering of the vertices of a tetrahedron that arises from the increasing one by the
permutation `π` is positive for the signs `ε` exactly when the sign of `π` is that of the
tetrahedron. -/
theorem vertex_comp_mem_signedOrderings_iff (ε : T.Simplex 3 → ℤˣ) (s : T.Simplex 3)
    (π : Equiv.Perm (Fin 4)) :
    (s.vertex ∘ π) ∈ T.signedOrderings ε ↔ Equiv.Perm.sign π = ε s := by
  refine ⟨?_, fun h => ⟨s, π, rfl, h⟩⟩
  rintro ⟨s', π', h, hsign⟩
  have hs : s = s' :=
    Subtype.ext (by rw [← s.image_vertex_comp π, h, s'.image_vertex_comp π'])
  subst hs
  have hπ : π = π' := Equiv.ext fun i => s.vertex.injective (congrFun h i)
  rw [hπ, hsign]

/-- The ordering of the vertices of a tetrahedron that arises from the increasing one by the
permutation `π` is positive exactly when the sign of `π` is the sign of the tetrahedron. -/
theorem Orientation.vertex_comp_mem_positiveOrderings_iff (o : T.Orientation 3)
    (s : T.Simplex 3) (π : Equiv.Perm (Fin 4)) :
    (s.vertex ∘ π) ∈ o.positiveOrderings ↔ Equiv.Perm.sign π = o.sign s :=
  vertex_comp_mem_signedOrderings_iff o.sign s π

/-- Signs on the tetrahedra of a complex of dimension three that cancel along every triangle
common to two tetrahedra make an orientation, also if some triangles are on one tetrahedron. -/
theorem isOrientation_signedOrderings (ε : T.Simplex 3 → ℤˣ)
    (hcard : ∀ s ∈ T.complex.faces, s.card ≤ 4)
    (hε : ∀ (s s' : T.Simplex 3) (i i' : Fin 4), s ≠ s' →
      s.1.erase (s.vertex i) = s'.1.erase (s'.vertex i') →
        (-1) ^ (i : ℕ) * (ε s : ℤ) + (-1) ^ (i' : ℕ) * (ε s' : ℤ) = 0) :
    T.complex.toPreAbstractSimplicialComplex.IsOrientation (T.signedOrderings ε) := by
  refine ⟨?_, ?_, ?_, Set.toFinite _, hcard⟩
  · rintro _ ⟨s, π, rfl, -⟩
    exact ⟨s.vertex.injective.comp π.injective, by rw [s.image_vertex_comp]; exact s.2.1⟩
  · intro v hv hf π
    obtain ⟨s, π₀, rfl⟩ := Simplex.exists_vertex_comp_eq hv hf
    have h : (s.vertex ∘ π₀) ∘ π = s.vertex ∘ ⇑(π₀ * π) := rfl
    rw [h, vertex_comp_mem_signedOrderings_iff, vertex_comp_mem_signedOrderings_iff, map_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π₀) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h2 | h2 <;>
      rcases Int.units_eq_one_or (ε s) with h3 | h3 <;> simp [h1, h2, h3]
  · intro v w hv hvf hw hwf h0 hoff
    obtain ⟨s, π, rfl⟩ := Simplex.exists_vertex_comp_eq hv hvf
    obtain ⟨s', π', rfl⟩ := Simplex.exists_vertex_comp_eq hw hwf
    have hoff' : ∀ j : Fin 4, j ≠ 0 → s.vertex (π j) = s'.vertex (π' j) := hoff
    have h0' : s.vertex (π 0) ≠ s'.vertex (π' 0) := h0
    rw [vertex_comp_mem_signedOrderings_iff, vertex_comp_mem_signedOrderings_iff]
    have herase : s.1.erase (s.vertex (π 0)) = s'.1.erase (s'.vertex (π' 0)) := by
      ext x
      rw [s.mem_erase_vertex_comp_iff, s'.mem_erase_vertex_comp_iff]
      exact exists_congr fun j => and_congr_right fun hj => by rw [hoff' j hj]
    have hne : s ≠ s' := by
      rintro rfl
      refine h0' (congrArg s.vertex ?_)
      obtain ⟨j, hj⟩ := π.surjective (π' 0)
      by_cases hj0 : j = 0
      · rw [← hj, hj0]
      · have e : π j = π' j := s.vertex.injective (hoff' j hj0)
        exact absurd (π'.injective (hj.symm.trans e)).symm hj0
    have hrel := hε s s' (π 0) (π' 0) hne herase
    have hperm : Fin.cycleRange (π 0) * π = Fin.cycleRange (π' 0) * π' := by
      ext1 j
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      by_cases hj0 : j = 0
      · rw [hj0, Fin.cycleRange_self, Fin.cycleRange_self]
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq
          (fun e => hj0 (π.injective e) : π j ≠ π 0)
        obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq
          (fun e => hj0 (π'.injective e) : π' j ≠ π' 0)
        have hkk : k' = k := by
          refine Fin.succAbove_right_injective (p := π' 0) (s'.vertex.injective ?_)
          rw [hk', ← hoff' j hj0, ← hk, Simplex.vertex_succAbove_eq_of_erase_eq herase]
        rw [← hk, ← hk', hkk, Fin.cycleRange_succAbove, Fin.cycleRange_succAbove]
    have hsign := congrArg Equiv.Perm.sign hperm
    rw [map_mul, map_mul, Fin.sign_cycleRange, Fin.sign_cycleRange] at hsign
    exact Int.units_eq_iff_ne_of_mul_add_mul_eq_zero _ _ _ _ _ _ hsign (by simpa using hrel)

/-- Two tetrahedra of an oriented triangulation that share a triangle induce opposite
orientations on it, if every triangle lies in exactly two tetrahedra: the signs of the two
tetrahedra, each multiplied by the sign of the position of the vertex opposite to the triangle,
add up to zero. -/
theorem Orientation.neg_one_pow_mul_sign_add_eq_zero (o : T.Orientation 3)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) {s s' : T.Simplex 3}
    (hne : s ≠ s') {i i' : Fin 4} (h : s.1.erase (s.vertex i) = s'.1.erase (s'.vertex i')) :
    (-1) ^ (i : ℕ) * (o.sign s : ℤ) + (-1) ^ (i' : ℕ) * (o.sign s' : ℤ) = 0 := by
  have hmem : ∀ (u : T.Simplex 3) (j : Fin 4), u.vertex j ∈ u.1 := fun u j =>
    Finset.orderEmbOfFin_mem u.1 u.2.2 j
  obtain ⟨t, hs, hs'⟩ : ∃ t, s.1.erase (s.vertex i) = t ∧ s'.1.erase (s'.vertex i') = t :=
    ⟨_, rfl, h.symm⟩
  have htf : t ∈ T.complex.faces := hs ▸ (s.face i).2.1
  have ht3 : t.card = 3 := hs ▸ (s.face i).2.2
  obtain ⟨a, b, -, hab⟩ := hK.exists_two_tetrahedra htf ht3
  have hcond : ∀ (u : T.Simplex 3) (j : Fin 4), u.1.erase (u.vertex j) = t →
      u.vertex j ∉ t ∧ insert (u.vertex j) t ∈ T.complex.faces := by
    rintro u j rfl
    exact ⟨Finset.notMem_erase _ _, by rw [Finset.insert_erase (hmem u j)]; exact u.2.1⟩
  have heq : ∀ (u u' : T.Simplex 3) (j j' : Fin 4), u.1.erase (u.vertex j) = t →
      u'.1.erase (u'.vertex j') = t → u.vertex j = u'.vertex j' → u = u' ∧ j = j' := by
    intro u u' j j' hu hu' e
    have huu : u = u' := Subtype.ext (by
      rw [← Finset.insert_erase (hmem u j), ← Finset.insert_erase (hmem u' j'), hu, hu', e])
    subst huu
    exact ⟨rfl, u.vertex.injective e⟩
  have hxy : s.vertex i ≠ s'.vertex i' := fun e => hne (heq s s' i i' hs hs' e).1
  have key : ∀ (u : T.Simplex 3) (j : Fin 4), u.1.erase (u.vertex j) = t →
      (u = s ∧ j = i) ∨ (u = s' ∧ j = i') := by
    intro u j hu
    have hcase : u.vertex j = s.vertex i ∨ u.vertex j = s'.vertex i' := by
      rcases (hab _).1 (hcond s i hs) with e1 | e1 <;>
        rcases (hab _).1 (hcond s' i' hs') with e2 | e2 <;>
        rcases (hab _).1 (hcond u j hu) with e3 | e3
      all_goals
        first
        | exact Or.inl (e3.trans e1.symm)
        | exact Or.inr (e3.trans e2.symm)
        | exact absurd (e1.trans e2.symm) hxy
    rcases hcase with e | e
    · exact Or.inl (heq u s j i hu hs e)
    · exact Or.inr (heq u s' j i' hu hs' e)
  have h1 : ∑ j : Fin 4, (if s.1.erase (s.vertex j) = t
      then (-1) ^ (j : ℕ) * (o.sign s : ℤ) else 0) = (-1) ^ (i : ℕ) * (o.sign s : ℤ) := by
    rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun e => ?_)
      (fun hi => absurd (Finset.mem_univ i) hi), if_pos hs]
    rcases key s j e with ⟨-, e'⟩ | ⟨e', -⟩
    · exact hj e'
    · exact hne e'
  have h2 : ∑ j : Fin 4, (if s'.1.erase (s'.vertex j) = t
      then (-1) ^ (j : ℕ) * (o.sign s' : ℤ) else 0) =
        (-1) ^ (i' : ℕ) * (o.sign s' : ℤ) := by
    rw [Finset.sum_eq_single i' (fun j _ hj => if_neg fun e => ?_)
      (fun hi => absurd (Finset.mem_univ i') hi), if_pos hs']
    rcases key s' j e with ⟨e', -⟩ | ⟨-, e'⟩
    · exact hne e'.symm
    · exact hj e'
  have h0 : ∀ u ∈ (Finset.univ : Finset (T.Simplex 3)), u ≠ s ∧ u ≠ s' →
      ∑ j : Fin 4, (if u.1.erase (u.vertex j) = t
        then (-1) ^ (j : ℕ) * (o.sign u : ℤ) else 0) = 0 := fun u _ hu =>
    Finset.sum_eq_zero fun j _ => if_neg fun e => by
      rcases key u j e with ⟨e', -⟩ | ⟨e', -⟩
      · exact hu.1 e'
      · exact hu.2 e'
  have hb := o.boundary_eq_zero t htf
  rwa [finsum_eq_sum_of_fintype, Finset.sum_eq_add s s' hne h0
    (fun hs => absurd (Finset.mem_univ s) hs) (fun hs => absurd (Finset.mem_univ s') hs),
    h1, h2] at hb

/-- The positive orderings of an oriented triangulation whose complex is a singular 3-manifold
form an orientation of that complex: the orderings of one tetrahedron that are positive form
one class under even permutations, and two tetrahedra that share a triangle induce opposite
orientations on it. -/
theorem Orientation.isOrientation_positiveOrderings (o : T.Orientation 3)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) :
    T.complex.toPreAbstractSimplicialComplex.IsOrientation o.positiveOrderings :=
  isOrientation_signedOrderings o.sign hK.2.1 fun _ _ _ _ hne h =>
    o.neg_one_pow_mul_sign_add_eq_zero hK hne h

end TriangulationB
