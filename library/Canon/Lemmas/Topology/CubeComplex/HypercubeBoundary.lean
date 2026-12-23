import Canon.Lemmas.Topology.CubeComplex.StandardCube
import Canon.Lemmas.Topology.CubeComplex.Subcomplex

/-!
# The boundary of the 4-cube

The points of `[0,1]⁴` with some coordinate at an end form a cube complex, whose cubes are the
proper faces. Its vertex links are the boundaries of tetrahedra.
-/

noncomputable section

namespace CubeComplex.StandardCube

/-- The points of the 4-cube with some coordinate at an end. -/
def hypercubeBoundary : Set (Cube 4) :=
  {z | ∃ j, ∃ b, z j = endPoint b}

/-- A proper face of the 4-cube lies in the boundary. -/
theorem mem_hypercubeBoundary {n : ℕ} (e : Face 4 n) (x : Cube n) (hn : n < 4) :
    e.point x ∈ hypercubeBoundary := by
  obtain ⟨j, hj⟩ : ∃ j, ∀ i, e.free i ≠ j := by
    by_contra h
    push Not at h
    have := Fintype.card_le_of_surjective _ h
    simp at this
    omega
  exact ⟨j, e.value j, e.point_fixed x hj⟩

/-- A face with an interior point in the boundary lies in the boundary. -/
theorem point_mem_hypercubeBoundary {n : ℕ} (e : Face 4 n) (x : Cube n) (hx : IsInterior x)
    (h : e.point x ∈ hypercubeBoundary) (y : Cube n) : e.point y ∈ hypercubeBoundary := by
  obtain ⟨j, b, hb⟩ := h
  by_cases h : ∃ i, e.free i = j
  · obtain ⟨i, rfl⟩ := h
    exact absurd ((e.point_free x i).symm.trans hb) (ne_endPoint hx i b)
  · exact ⟨j, e.value j, e.point_fixed y fun i hi => h ⟨i, hi⟩⟩

instance : Finite (Σ n, (complex 4).cell n) := by
  refine Finite.of_injective (β := Σ n : Fin 5, (Fin n.1 → Fin 4) × (Fin 4 → Bool))
    (fun p => ⟨⟨p.1, ?_⟩, fun i => p.2.free i, p.2.value⟩) ?_
  · have := Fintype.card_le_of_injective _ p.2.free.injective
    simp at this
    omega
  · rintro ⟨n, e⟩ ⟨m, f⟩ h
    obtain ⟨hn, h⟩ := Sigma.mk.inj h
    obtain rfl : n = m := congrArg Fin.val hn
    obtain ⟨hf, hv⟩ := Prod.mk.inj (eq_of_heq h)
    exact congrArg _ (Face.ext (RelEmbedding.ext (congrFun hf)) hv)

/-- The boundary of the 4-cube as a cube complex: its cubes are the proper faces. -/
def hypercubeBoundaryComplex : CubeComplex hypercubeBoundary :=
  (complex 4).restrict hypercubeBoundary fun _ e x hx h y =>
    point_mem_hypercubeBoundary e x hx h y

/-- A proper face as a cube of the boundary. -/
def boundaryCell {n : ℕ} (e : Face 4 n) (hn : n < 4) : hypercubeBoundaryComplex.cell n :=
  ⟨e, fun y => mem_hypercubeBoundary e y hn⟩

/-- The boundary of the 4-cube has no cubes of dimension four or more. -/
theorem isEmpty_cell_hypercubeBoundary (n : ℕ) (hn : 4 ≤ n) :
    IsEmpty (hypercubeBoundaryComplex.cell n) := ⟨fun ⟨e, he⟩ => by
  have hcard := Fintype.card_le_of_injective _ e.free.injective
  simp at hcard
  obtain rfl : n = 4 := by omega
  have hx : IsInterior fun _ : Fin 4 => (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) :=
    fun i => by constructor <;> norm_num
  obtain ⟨j, b, hb⟩ := he _
  obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.1 e.free.injective) j
  exact ne_endPoint hx i b ((e.point_free _ i).symm.trans hb)⟩

/-- An end of the boundary as an end of the cube. -/
def boundaryEnd (a : hypercubeBoundaryComplex.End) : (complex 4).End :=
  (a.1.1, a.2)

/-- An end of the cube as an end of the boundary. -/
def endInBoundary (a : (complex 4).End) : hypercubeBoundaryComplex.End :=
  (boundaryCell a.1 (by omega), a.2)

/-- The ends of the boundary are those of the cube. -/
theorem boundaryEnd_injective : Function.Injective boundaryEnd := fun _ _ h =>
  Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)

/-- The sides of a cube of the boundary are its sides in the cube. -/
theorem isEdgeAt_boundary_iff {n : ℕ} (e : hypercubeBoundaryComplex.cell n) (c : Fin n → Bool)
    (i : Fin n) (a : hypercubeBoundaryComplex.End) :
    hypercubeBoundaryComplex.IsEdgeAt e c i a ↔
      (complex 4).IsEdgeAt e.1 c i (boundaryEnd a) :=
  ⟨fun h t => congrArg Subtype.val (h t), fun h t => Subtype.ext (h t)⟩

/-- The ends at a corner in the boundary are those at the corner in the cube. -/
theorem image_boundaryEnd_endsAt {n : ℕ} (e : hypercubeBoundaryComplex.cell n)
    (c : Fin n → Bool) :
    boundaryEnd '' hypercubeBoundaryComplex.endsAt e c = (complex 4).endsAt e.1 c := by
  ext a
  constructor
  · rintro ⟨b, ⟨i, hi⟩, rfl⟩
    exact ⟨i, (isEdgeAt_boundary_iff e c i b).1 hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨endInBoundary a, ⟨i, (isEdgeAt_boundary_iff e c i _).2 hi⟩, rfl⟩

end CubeComplex.StandardCube

end
