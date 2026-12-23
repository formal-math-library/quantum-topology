/-
Complexes spanned by a finite set of triangles on basis vectors.
-/
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Mathlib.Logic.Function.Basic

/-!
# The complex of a finite set of triangles

For a finite set `T` of three-element subsets of an index type `ι` the complex `triangleComplex T`
has the vertices `point i`, the basis vectors of `ι →₀ ℝ`, and the triangles of `T` with their
edges and corners as faces.  Its listed triangles, the triangles through two vertices and the
pairs of triangles that share an edge are read off from `T`, so that questions about small
polyhedra become finite computations.
-/

noncomputable section

namespace Geometry.SimplicialComplex.TriangleList

variable {ι : Type*} [DecidableEq ι]

/-- The abstract complex of the nonempty subsets of the members of `T`. -/
def abstract (T : Finset (Finset ι)) : PreAbstractSimplicialComplex ι where
  faces := {s | s.Nonempty ∧ ∃ t ∈ T, s ⊆ t}
  isRelLowerSet_faces := fun {_} hs =>
    ⟨hs.1, fun _ hu hne => ⟨hne, hs.2.imp fun _ h => ⟨h.1, hu.trans h.2⟩⟩⟩

/-- The complex of `T` on the basis vectors. -/
def triangleComplex (T : Finset (Finset ι)) : SimplicialComplex ℝ (ι →₀ ℝ) :=
  onFinsupp (𝕜 := ℝ) (abstract T)

/-- The vertex of index `i`. -/
def point (i : ι) : ι →₀ ℝ := Finsupp.single i 1

omit [DecidableEq ι] in
theorem point_injective : Function.Injective (point : ι → ι →₀ ℝ) :=
  single_one_injective

/-- The index of a vertex. -/
def index [Nonempty ι] : (ι →₀ ℝ) → ι := Function.invFun point

omit [DecidableEq ι] in
@[simp]
theorem index_point [Nonempty ι] (i : ι) : index (point i) = i :=
  Function.leftInverse_invFun point_injective i

omit [DecidableEq ι] in
@[simp]
theorem point_eq_iff {i j : ι} : point i = point j ↔ i = j :=
  point_injective.eq_iff

theorem image_point_mem_faces_iff {T : Finset (Finset ι)} (s : Finset ι) :
    s.image point ∈ (triangleComplex T).faces ↔ s.Nonempty ∧ ∃ t ∈ T, s ⊆ t :=
  image_single_mem_faces_onFinsupp (abstract T) s

theorem exists_of_mem_faces {T : Finset (Finset ι)} {u : Finset (ι →₀ ℝ)}
    (hu : u ∈ (triangleComplex T).faces) :
    ∃ s : Finset ι, s.Nonempty ∧ (∃ t ∈ T, s ⊆ t) ∧ s.image point = u := by
  obtain ⟨s, hs, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hu
  exact ⟨s, hs.1, hs.2, rfl⟩

variable {T : Finset (Finset ι)}

/-- Every listing of a simplex lists vertices of `T`. -/
theorem exists_comp_eq_of_isOrderedFace {n : ℕ} {v : Fin (n + 1) → ι →₀ ℝ}
    (hv : (triangleComplex T).IsOrderedFace v) : ∃ u : Fin (n + 1) → ι, point ∘ u = v := by
  obtain ⟨s, -, -, hs⟩ := exists_of_mem_faces hv.2
  have : ∀ a, ∃ i, point i = v a := fun a => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ a))
    exact ⟨i, hi⟩
  choose u hu using this
  exact ⟨u, funext hu⟩

theorem isOrderedFace_comp_iff {n : ℕ} (u : Fin (n + 1) → ι) :
    (triangleComplex T).IsOrderedFace (point ∘ u) ↔
      Function.Injective u ∧ ∃ t ∈ T, ∀ a, u a ∈ t := by
  rw [IsOrderedFace, point_injective.of_comp_iff u, ← Finset.image_image,
    image_point_mem_faces_iff]
  simp [Finset.subset_iff]

theorem mem_triangles_iff (hT : ∀ t ∈ T, t.card = 3) {u : Finset (ι →₀ ℝ)} :
    u ∈ (triangleComplex T).faces ∧ u.card = 3 ↔ ∃ t ∈ T, t.image point = u := by
  constructor
  · rintro ⟨hu, hc⟩
    obtain ⟨s, -, ⟨t, ht, hst⟩, rfl⟩ := exists_of_mem_faces hu
    rw [Finset.card_image_of_injective _ point_injective] at hc
    exact ⟨t, ht, by rw [Finset.eq_of_subset_of_card_le hst (by rw [hc, hT t ht])]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(image_point_mem_faces_iff t).2 ⟨Finset.card_pos.1 (by rw [hT t ht]; norm_num), t, ht,
      subset_rfl⟩, by rw [Finset.card_image_of_injective _ point_injective, hT t ht]⟩

/-- The triangles through two given vertices. -/
theorem encard_triangles_through (hT : ∀ t ∈ T, t.card = 3) (a b : ι) :
    {t | t ∈ (triangleComplex T).faces ∧ t.card = 3 ∧ point a ∈ t ∧ point b ∈ t}.encard =
      (T.filter fun t => a ∈ t ∧ b ∈ t).card := by
  classical
  have hset : {t | t ∈ (triangleComplex T).faces ∧ t.card = 3 ∧ point a ∈ t ∧ point b ∈ t} =
      ↑((T.filter fun t => a ∈ t ∧ b ∈ t).image fun t => t.image point) := by
    ext u
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter]
    constructor
    · rintro ⟨hu, hc, ha, hb⟩
      obtain ⟨t, ht, rfl⟩ := (mem_triangles_iff hT).1 ⟨hu, hc⟩
      simp only [Finset.mem_image, point_eq_iff, exists_eq_right] at ha hb
      exact ⟨t, ⟨ht, ha, hb⟩, rfl⟩
    · rintro ⟨t, ⟨ht, ha, hb⟩, rfl⟩
      obtain ⟨h, h'⟩ := (mem_triangles_iff hT).2 ⟨t, ht, rfl⟩
      exact ⟨h, h', Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩
  rw [hset, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_image_of_injective _ (Finset.image_injective point_injective)]

/-- A segment with three or more triangles joins two indexed vertices. -/
theorem exists_point_of_three_le_encard {w x : ι →₀ ℝ}
    (h : 3 ≤ {t | t ∈ (triangleComplex T).faces ∧ t.card = 3 ∧ w ∈ t ∧ x ∈ t}.encard) :
    ∃ a b, point a = w ∧ point b = x := by
  obtain ⟨u, hu, -, hw, hx⟩ := Set.encard_ne_zero.1 (fun h0 : Set.encard {t |
    t ∈ (triangleComplex T).faces ∧ t.card = 3 ∧ w ∈ t ∧ x ∈ t} = 0 => by
      rw [h0] at h; exact absurd h (by simp))
  obtain ⟨s, -, -, rfl⟩ := exists_of_mem_faces hu
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hw
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hx
  exact ⟨a, b, ha, hb⟩

/-- A triangle at the vertex `w` that meets another one in the edge `{w, z}` is indexed, and so
are `w` and `z`. -/
theorem exists_of_inter_eq (hT : ∀ t ∈ T, t.card = 3) {s t : Finset (ι →₀ ℝ)} {w z : ι →₀ ℝ}
    (hs : s ∈ (triangleComplex T).faces) (ht : t ∈ (triangleComplex T).faces) (hs3 : s.card = 3)
    (ht3 : t.card = 3) (h : s ∩ t = {w, z}) :
    ∃ u ∈ T, ∃ v ∈ T, ∃ a c : ι, point a = w ∧ point c = z ∧ u.image point = s ∧
      v.image point = t ∧ u ∩ v = {a, c} := by
  obtain ⟨u, hu, rfl⟩ := (mem_triangles_iff hT).1 ⟨hs, hs3⟩
  obtain ⟨v, hv, rfl⟩ := (mem_triangles_iff hT).1 ⟨ht, ht3⟩
  rw [← Finset.image_inter _ _ point_injective] at h
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (h ▸ Finset.mem_insert_self w {z})
  obtain ⟨c, -, hc⟩ := Finset.mem_image.1
    (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
  refine ⟨u, hu, v, hv, a, c, ha, hc, rfl, rfl, Finset.image_injective point_injective ?_⟩
  rw [h, Finset.image_insert, Finset.image_singleton, ha, hc]

/-- Two triangles `{a, c, z}`, `{a, c', z}` across the edge `{a, z}`. -/
theorem inter_eq_of_triangles {a c c' z : ι} (h : c ≠ c') (hca : c ≠ a) (hcz : c ≠ z) :
    ({point a, point c, point z} : Finset (ι →₀ ℝ)) ∩ {point a, point c', point z} =
      {point a, point z} := by
  ext p
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hp'⟩
    rcases hp with rfl | rfl | rfl
    · exact Or.inl rfl
    · simp [point_eq_iff, h, hca, hcz] at hp'
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> simp

/-! ### The polyhedra of the tests -/

/-- Three pages on a path `0 - 1 - 2` of two binding edges, with the spines `3`, `4`, `5`. -/
def book : Finset (Finset (Fin 6)) :=
  {{0, 1, 3}, {1, 2, 3}, {0, 1, 4}, {1, 2, 4}, {0, 1, 5}, {1, 2, 5}}

/-- The cone with apex `4` over the six edges of a tetrahedron: the neighbourhood of a true
vertex. -/
def cone : Finset (Finset (Fin 5)) :=
  {{4, 0, 1}, {4, 0, 2}, {4, 0, 3}, {4, 1, 2}, {4, 1, 3}, {4, 2, 3}}

/-- The Möbius band of five triangles `{i, i + 1, i + 2}`. -/
def mobius : Finset (Finset (Fin 5)) :=
  {{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {3, 4, 0}, {4, 0, 1}}

/-- Four pages on one edge, which is no simple polyhedron. -/
def fourPages : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}}

/-- A sign on the listings `u` of triangles as a function on triples of points. -/
def pushSigns (f : (Fin 3 → ι) → ℤ) : (Fin 3 → ι →₀ ℝ) → ℤ :=
  Function.extend (fun u => point ∘ u) f 0

omit [DecidableEq ι] in
theorem pushSigns_comp (f : (Fin 3 → ι) → ℤ) (u : Fin 3 → ι) : pushSigns f (point ∘ u) = f u :=
  Function.Injective.extend_apply point_injective.comp_left f 0 u

omit [DecidableEq ι] in
theorem pushSigns_comp_perm (f : (Fin 3 → ι) → ℤ)
    (hf : ∀ u (π : Equiv.Perm (Fin 3)), f (u ∘ π) = (Equiv.Perm.sign π : ℤ) * f u)
    (v : Fin 3 → ι →₀ ℝ) (π : Equiv.Perm (Fin 3)) :
    pushSigns f (v ∘ π) = (Equiv.Perm.sign π : ℤ) * pushSigns f v := by
  by_cases h : ∃ u, point ∘ u = v
  · obtain ⟨u, rfl⟩ := h
    rw [Function.comp_assoc, pushSigns_comp, pushSigns_comp, hf]
  · have h' : ¬∃ u, point ∘ u = v ∘ π := fun ⟨u, hu⟩ =>
      h ⟨u ∘ π.symm, by rw [← Function.comp_assoc, hu, Function.comp_assoc]; simp⟩
    rw [pushSigns, Function.extend_apply' _ _ _ h', Function.extend_apply' _ _ _ h]
    simp

end Geometry.SimplicialComplex.TriangleList

end
