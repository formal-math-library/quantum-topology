/-
A vertex with straight legs in the unit square.
-/
import Canon.BordismPresentation.StringNet.Graph
import Canon.Lemmas.BordismPresentation.StringNet.Value.Pieces
import Canon.Published3.StringNet.BoundaryValue

/-!
# A vertex with straight legs

The graph in the unit square with one vertex, from which legs with given colours run straight to
evenly spaced points of the bottom side.  These points with the colours of the legs are its boundary
value.
-/

open CategoryTheory MonoidalCategory Set BordismPresentation BordismPresentation.StringNet

universe v u

noncomputable section

namespace Published3.Spider

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}

/-- The place of the vertex. -/
def body : ℂ :=
  ⟨1 / 2, 1 / 4⟩

/-- The end of the leg number `i`. -/
def foot (n i : ℕ) : ℂ :=
  ⟨(i + 1 : ℝ) / (n + 1), 0⟩

/-- The point on the leg number `i` at the time `t`. -/
def leg (n i : ℕ) (t : ℝ) : ℂ :=
  AffineMap.lineMap body (foot n i) t

/-- The coordinates of a point on a leg. -/
theorem leg_eq (n i : ℕ) (t : ℝ) :
    leg n i t = ⟨1 / 2 + t * ((i + 1 : ℝ) / (n + 1) - 1 / 2), (1 - t) / 4⟩ := by
  apply Complex.ext <;> simp [leg, body, foot, AffineMap.lineMap_apply] <;> ring

/-- The half-edges at the vertex. -/
def halfEdges (n : ℕ) : List (Fin n × Bool) :=
  (List.finRange n).map fun i => (i, true)

theorem mem_halfEdges {i : Fin n} {b : Bool} : (i, b) ∈ halfEdges n ↔ b = true := by
  simp [halfEdges, eq_comm]

/-- The data of the graph, with the colours `X i` of the legs and the colour `c` of the vertex. -/
def data (X : Fin n → C)
    (c : 𝟙_ C ⟶ lineObj ((halfEdges n).map fun a => (X a.1, a.2))) : GraphData C ℂ where
  numVertices := 1
  numEdges := n
  vertex _ := body
  edge i := leg n i
  source _ := 0
  target _ := 0
  colour := X
  halfEdges _ := halfEdges n
  vertexColour _ := c

theorem foot_injective {i j : Fin n} (h : foot n i = foot n j) : i = j := by
  have h1 := congrArg Complex.re h
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [foot, div_left_inj' h2, add_left_inj, Nat.cast_inj] at h1
  exact Fin.ext h1

theorem leg_injective (n i : ℕ) : Function.Injective (leg n i) := fun t s h => by
  rw [leg_eq, leg_eq] at h
  have := congrArg Complex.im h
  simp only at this
  linarith

/-- Legs meet at the vertex only. -/
theorem leg_ne {i j : Fin n} (h : i ≠ j) {t s : ℝ} (ht : t ≠ 0) : leg n i t ≠ leg n j s := by
  intro hts
  rw [leg_eq, leg_eq] at hts
  have h1 := congrArg Complex.im hts
  have h2 := congrArg Complex.re hts
  simp only at h1 h2
  obtain rfl : t = s := by linarith
  refine h (foot_injective (Complex.ext ?_ rfl))
  have := mul_left_cancel₀ ht (add_left_cancel h2)
  simpa [foot] using this

theorem re_foot_mem (i : Fin n) : ((i : ℝ) + 1) / (n + 1) ∈ Ioo (0 : ℝ) 1 := by
  have h1 : (0 : ℝ) < n + 1 := by positivity
  refine ⟨by positivity, (div_lt_one h1).2 ?_⟩
  have : ((i : ℕ) : ℝ) < n := by exact_mod_cast i.2
  linarith

/-- The feet lie on the bottom side. -/
theorem foot_mem_frontier (i : Fin n) : foot n i ∈ frontier unitSquare := by
  rw [unitSquare, Complex.frontier_reProdIm, closure_Icc, frontier_Icc zero_le_one]
  have h := re_foot_mem i
  exact Or.inl ⟨⟨h.1.le, h.2.le⟩, Or.inl rfl⟩

theorem body_mem_interior : body ∈ interior unitSquare := by
  rw [StringNets.interior_unitSquare]
  exact ⟨⟨by norm_num [body], by norm_num [body]⟩, by norm_num [body], by norm_num [body]⟩

/-- Without its end a leg lies inside the square. -/
theorem leg_mem (i : Fin n) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : leg n i t ∈ openUnitSquare := by
  have h := re_foot_mem i
  rw [leg_eq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only
  · nlinarith [ht.1, ht.2, h.1, h.2]
  · nlinarith [ht.1, ht.2, h.1, h.2]
  · linarith [ht.2]
  · linarith [ht.1]

/-- The square shrunk towards the vertex. -/
def shrink (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * z + body / 2

theorem shrink_eq (z : ℂ) : shrink z = ⟨z.re / 2 + 1 / 4, z.im / 2 + 1 / 8⟩ := by
  apply Complex.ext <;> simp [shrink, body] <;> ring

theorem shrink_mem {z : ℂ} (hz : z ∈ unitSquare) : shrink z ∈ openUnitSquare := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  rw [shrink_eq]
  exact ⟨⟨show 0 < z.re / 2 + 1 / 4 by linarith, show z.re / 2 + 1 / 4 < 1 by linarith⟩,
    show 0 < z.im / 2 + 1 / 8 by linarith, show z.im / 2 + 1 / 8 < 1 by linarith⟩

/-- In the smaller square the graph is the vertex with straight legs. -/
theorem isStar_shrink (X : Fin n → C)
    (c : 𝟙_ C ⟶ lineObj ((halfEdges n).map fun a => (X a.1, a.2))) :
    (data X c).IsStar shrink unitSquare (0 : Fin 1) ⟨1 / 2, 1 / 4⟩
      ((List.range (halfEdges n).length).map fun i : ℕ =>
        ⟨(i + 1) / ((halfEdges n).length + 1), 0⟩) := by
  have hlen : (halfEdges n).length = n := by simp [halfEdges]
  rw [hlen]
  refine ⟨body_mem_interior, ?_, by simp [data, hlen], ?_, ?_,
    fun w _ => Subsingleton.elim (α := Fin 1) _ _, ?_⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    exact foot_mem_frontier ⟨i, List.mem_range.1 hi⟩
  · change body = shrink _
    rw [shrink_eq]
    apply Complex.ext <;> norm_num [body]
  · intro i a z ha hz
    have hi : i < n := by
      have := (List.getElem?_eq_some_iff.1 ha).1
      simpa [data, hlen] using this
    obtain rfl : (⟨i, hi⟩, true) = a := Option.some.inj <|
      (show some (⟨i, hi⟩, true) = (halfEdges n)[i]? by simp [halfEdges, hi]).trans ha
    obtain rfl : foot n i = z := by simpa [hi, foot] using hz
    refine ⟨fun t => t / 2, by norm_num, fun x _ y _ h => by simpa using by linarith, by fun_prop,
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t _ => ?_⟩
    change leg n i (t / 2) = _
    rw [leg_eq, shrink_eq]
    apply Complex.ext <;> simp [foot] <;> ring
  · rintro (i : Fin n) t ht ⟨z, hz, hzt⟩
    change shrink z = leg n i t at hzt
    have h1 : t ≤ 1 / 2 := by
      rw [shrink_eq, leg_eq] at hzt
      have h2 := congrArg Complex.im hzt
      simp only at h2
      linarith [hz.2.1]
    refine ⟨foot n i, List.mem_map.2 ⟨i, List.mem_range.2 i.2, rfl⟩, AffineMap.lineMap body
      (foot n i) (2 * t), ?_, ?_⟩
    · rw [segment_eq_image_lineMap]
      exact ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
    · change shrink (leg n i (2 * t)) = leg n i t
      rw [shrink_eq, leg_eq, leg_eq]
      apply Complex.ext <;> simp <;> ring

/-- A leg does not end at the vertex. -/
theorem leg_one_ne (i : Fin n) : leg n i 1 ≠ body := fun h => by
  have := leg_injective n i (h.trans (show body = leg n i 0 by simp [leg]))
  norm_num at this

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The feet with the colours `X i`. -/
def value (X : Fin n → C) : BoundaryValue ℂ C where
  points := Finset.univ.map ⟨fun i : Fin n => foot n i, fun _ _ => foot_injective⟩
  colour b := X (Finset.mem_map.1 b.2).choose

theorem mem_value {X : Fin n → C} {b : ℂ} : b ∈ (value X).points ↔ ∃ i : Fin n, foot n i = b := by
  simp only [value, Finset.mem_map, Finset.mem_univ, true_and]
  rfl

theorem colour_value (X : Fin n → C) (i : Fin n) (h : foot n i ∈ (value X).points) :
    (value X).colour ⟨foot n i, h⟩ = X i :=
  congrArg X (foot_injective (Finset.mem_map.1 h).choose_spec.2)

theorem notMem_openUnitSquare {X : Fin n → C} {b : ℂ} (h : b ∈ (value X).points) :
    b ∉ openUnitSquare := by
  obtain ⟨i, rfl⟩ := mem_value.1 h
  exact fun h => lt_irrefl _ h.2.1

end Published3.Spider
