/-
The sphere with four punctures as the surface of a tetrahedron.
-/
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# The surface of a tetrahedron

The points of the standard simplex with four vertices that have a vanishing coordinate form a
sphere.  Less the four corners it is triangulated by the four faces, with six edges and no two
sides of one face on one edge.

## Main definitions

* `Surface.TetrahedralSphere.Space`, `Surface.TetrahedralSphere.corners`: the space and corners.
* `Surface.TetrahedralSphere.vertex`: the corners of the faces, read coherently.
* `Surface.TetrahedralSphere.triangulation`: the ideal triangulation.
-/

open Set Topology

noncomputable section

namespace Surface.TetrahedralSphere

/-- The surface of the tetrahedron. -/
abbrev Space : Type :=
  {p : Fin 4 → ℝ // p ∈ stdSimplex ℝ (Fin 4) ∧ p 0 * p 1 * p 2 * p 3 = 0}

/-- The corner `i`. -/
def corner (i : Fin 4) : Space :=
  ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, by fin_cases i <;> simp⟩

theorem corner_injective : Function.Injective corner := fun i j h => by
  have := congrFun (congrArg Subtype.val h) i
  by_contra hne
  simp [corner, hne] at this

/-- The four corners. -/
def corners : Finset Space :=
  Finset.univ.map ⟨corner, corner_injective⟩

/-- The corners of the four faces, in orders which agree with one orientation. -/
def vertex : Fin 4 → Fin 3 → Fin 4 :=
  ![![0, 1, 2], ![0, 3, 1], ![0, 2, 3], ![1, 3, 2]]

/-- The six edges, `01, 02, 03, 12, 13, 23`, on the sides of the faces. -/
def side : Fin 4 → Fin 3 → Fin 6 :=
  ![![0, 3, 1], ![2, 4, 0], ![1, 5, 2], ![4, 5, 3]]

/-- The coordinates of a point of the face `f`. -/
def coords (f : Fin 4) (x : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![![x 0, x 1, x 2, 0], ![x 0, x 2, 0, x 1], ![x 0, 0, x 1, x 2], ![0, x 0, x 2, x 1]] f

theorem coords_single (f : Fin 4) (i : Fin 3) :
    coords f (Pi.single i 1) = Pi.single (vertex f i) 1 := by
  funext j
  fin_cases f <;> fin_cases i <;> fin_cases j <;> simp [coords, vertex]

/-- The map of the face `f`. -/
def map (f : Fin 4) (x : stdSimplex ℝ (Fin 3)) : Space :=
  ⟨coords f x.1, by
    obtain ⟨⟨h, hs⟩, -⟩ := And.intro x.2 trivial
    rw [Fin.sum_univ_three] at hs
    refine ⟨⟨fun j => ?_, ?_⟩, ?_⟩
    · fin_cases f <;> fin_cases j <;> simp [coords, h 0, h 1, h 2]
    · fin_cases f <;> simp [coords, Fin.sum_univ_four] <;> linarith
    · fin_cases f <;> simp [coords]⟩

theorem continuous_map (f : Fin 4) : Continuous (map f) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  fin_cases f <;> fin_cases j <;> simp [coords] <;>
    first
      | exact continuous_const
      | exact (continuous_apply _).comp continuous_subtype_val

theorem map_single (f : Fin 4) (i : Fin 3) :
    map f ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩ = corner (vertex f i) :=
  Subtype.ext (coords_single f i)

theorem map_mem_corners_iff (f : Fin 4) (x : stdSimplex ℝ (Fin 3)) :
    map f x ∈ (corners : Set Space) ↔ ∃ i, (x : Fin 3 → ℝ) i = 1 := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 (Finset.mem_coe.1 h)
    have h1 : (Pi.single i 1 : Fin 4 → ℝ) i = coords f x.1 i :=
      congrArg (fun p : Space => p.1 i) hi
    rw [Pi.single_eq_same] at h1
    fin_cases f <;> fin_cases i <;> simp [coords] at h1 <;> exact ⟨_, h1.symm⟩
  · rintro ⟨i, hi⟩
    have hx : x = ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩ := Subtype.ext (by
      change x.1 i = 1 at hi
      funext j
      rcases eq_or_ne j i with rfl | hj
      · show x.1 j = (Pi.single j 1 : Fin 3 → ℝ) j
        simpa using hi
      · show x.1 j = (Pi.single i 1 : Fin 3 → ℝ) j
        rw [Pi.single_eq_of_ne hj]
        refine le_antisymm ?_ (x.2.1 j)
        have hs := Finset.add_sum_erase Finset.univ x.1 (Finset.mem_univ i)
        rw [x.2.2, hi] at hs
        have : x.1 j ≤ ∑ k ∈ Finset.univ.erase i, x.1 k :=
          Finset.single_le_sum (fun k _ => x.2.1 k)
            (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
        linarith)
    rw [hx, map_single]
    exact Finset.mem_coe.2 (Finset.mem_map.2 ⟨_, Finset.mem_univ _, rfl⟩)

theorem cover (y : Space) : ∃ f x, map f x = y := by
  obtain ⟨p, ⟨h, hs⟩, h0⟩ := y
  rw [Fin.sum_univ_four] at hs
  simp only [mul_eq_zero] at h0
  rcases h0 with ((h' | h') | h') | h'
  · refine ⟨3, ⟨![p 1, p 3, p 2], fun i => ?_, ?_⟩, Subtype.ext (funext fun j => ?_)⟩
    · fin_cases i <;> simp [h 1, h 2, h 3]
    · simp [Fin.sum_univ_three]; linarith
    · fin_cases j <;> simp [map, coords, h']
  · refine ⟨2, ⟨![p 0, p 2, p 3], fun i => ?_, ?_⟩, Subtype.ext (funext fun j => ?_)⟩
    · fin_cases i <;> simp [h 0, h 2, h 3]
    · simp [Fin.sum_univ_three]; linarith
    · fin_cases j <;> simp [map, coords, h']
  · refine ⟨1, ⟨![p 0, p 3, p 1], fun i => ?_, ?_⟩, Subtype.ext (funext fun j => ?_)⟩
    · fin_cases i <;> simp [h 0, h 1, h 3]
    · simp [Fin.sum_univ_three]; linarith
    · fin_cases j <;> simp [map, coords, h']
  · refine ⟨0, ⟨![p 0, p 1, p 2], fun i => ?_, ?_⟩, Subtype.ext (funext fun j => ?_)⟩
    · fin_cases i <;> simp [h 0, h 1, h 2]
    · simp [Fin.sum_univ_three]; linarith
    · fin_cases j <;> simp [map, coords, h']

theorem side_surjective (e : Fin 6) : ∃ f k, side f k = e := by
  revert e
  decide

theorem side_le_two : SideLeTwo side := by
  unfold SideLeTwo
  decide

/-- The side of `f` shared with `g`. -/
def shared : Fin 4 → Fin 4 → Fin 3 :=
  ![![0, 0, 2, 1], ![2, 0, 0, 1], ![0, 2, 0, 1], ![2, 0, 1, 0]]

theorem glued_of_coords_eq {f g : Fin 4} (hne : f ≠ g) {x y : Fin 3 → ℝ}
    (h : coords f x = coords g y) :
    side f (shared f g) = side g (shared g f) ∧ x (shared f g + 2) = 0 ∧
      y (shared g f + 2) = 0 ∧ y (shared g f) = x (shared f g + 1) ∧
      y (shared g f + 1) = x (shared f g) := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  fin_cases f <;> fin_cases g <;>
    first
      | exact absurd rfl hne
      | (simp [coords] at h0 h1 h2 h3
         simp [side, shared]
         and_intros <;> linarith)

theorem coords_eq_of_glued {f g : Fin 4} {x y : Fin 3 → ℝ} {k l : Fin 3}
    (hne : (f, k) ≠ (g, l)) (hs : side f k = side g l) (hk : x (k + 2) = 0)
    (hl : y (l + 2) = 0) (h1 : y l = x (k + 1)) (h2 : y (l + 1) = x k) :
    coords f x = coords g y := by
  fin_cases f <;> fin_cases g <;> fin_cases k <;> fin_cases l <;>
    simp [side] at hs hne <;>
    simp at hk hl h1 h2 <;>
    (funext j; fin_cases j <;> simp [coords] <;> linarith)

theorem coords_injective (f : Fin 4) : Function.Injective (coords f) := fun x y h => by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  funext i
  fin_cases f <;> simp [coords] at h0 h1 h2 h3 <;> fin_cases i <;> simp <;> linarith

theorem map_eq_iff (p q : (_ : Fin 4) × idealTriangle) :
    map p.1 (toSimplex p.2) = map q.1 (toSimplex q.2) ↔ p = q ∨ SideGlued side p q := by
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  constructor
  · intro h
    have hc : coords f (x : Fin 3 → ℝ) = coords g (y : Fin 3 → ℝ) := congrArg Subtype.val h
    rcases eq_or_ne f g with rfl | hne
    · exact Or.inl (by rw [Subtype.ext (coords_injective f hc)])
    · obtain ⟨hs, h1, h2, h3, h4⟩ := glued_of_coords_eq hne hc
      exact Or.inr ⟨_, _, fun e => hne (congrArg Prod.fst e), hs, h1, h2, h3, h4⟩
  · rintro (h | ⟨k, l, hne, hs, hk, hl, h1, h2⟩)
    · rw [Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [eq_of_heq h]
    · exact Subtype.ext (coords_eq_of_glued hne hs hk hl h1 h2)

/-- The ideal triangulation of the sphere with four punctures by the four faces. -/
def triangulation : IdealTriangulation ↥((corners : Set Space)ᶜ) (Fin 4) (Fin 6) :=
  IdealTriangulation.ofClosed (corners : Set Space) side side_surjective side_le_two map
    continuous_map (fun y _ => cover y) map_mem_corners_iff map_eq_iff

theorem triangulation_side : triangulation.side = side :=
  rfl

end Surface.TetrahedralSphere
