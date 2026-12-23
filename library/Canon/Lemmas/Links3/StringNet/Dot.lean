/-
An isolated vertex of a coloured graph.
-/
import Canon.BordismPresentation.StringNet.Graph
import Canon.Lemmas.BordismPresentation.StringNet.Value.Pieces

/-!
# An isolated vertex

The graph with one vertex, at any point of a surface, and no edges.
-/

open CategoryTheory MonoidalCategory Set BordismPresentation BordismPresentation.StringNet

universe s v u

noncomputable section

namespace Published3.Dot

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The data of the graph, with the vertex `p` and its colour `c`. -/
def data (p : S) (c : 𝟙_ C ⟶ 𝟙_ C) : GraphData C S where
  numVertices := 1
  numEdges := 0
  vertex _ := p
  edge := Fin.elim0
  source := Fin.elim0
  target := Fin.elim0
  colour := Fin.elim0
  halfEdges _ := []
  vertexColour _ := c

/-- In a disc round the vertex the graph is that vertex. -/
theorem isStar_data {h : ℂ → S} {p : S} (c : 𝟙_ C ⟶ 𝟙_ C) (hp : p = h ⟨1 / 2, 1 / 4⟩) :
    (data p c).IsStar h unitSquare (0 : Fin 1) ⟨1 / 2, 1 / 4⟩
      ((List.range 0).map fun i : ℕ => ⟨(i + 1) / ((0 : ℕ) + 1), 0⟩) := by
  refine ⟨?_, by simp, rfl, hp, fun i a z hi => ?_, fun w _ => Subsingleton.elim (α := Fin 1) _ _,
    fun e => e.elim0⟩
  · rw [StringNets.interior_unitSquare]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd (List.getElem?_eq_some_iff.1 hi).1 (Nat.not_lt_zero _)

/-- Round a point of an open part of the plane there is a small square. -/
theorem exists_mapsTo {U : Set ℂ} (hU : IsOpen U) {p : ℂ} (hp : p ∈ U) : ∃ r : ℂ, r ≠ 0 ∧
    MapsTo (fun z => r * z + (p - r * ⟨1 / 2, 1 / 4⟩)) unitSquare U := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU p hp
  refine ⟨((ε / 3 : ℝ) : ℂ), by exact_mod_cast (div_pos hε three_pos).ne', fun z hz => hb ?_⟩
  have h1 : ‖z - ⟨1 / 2, 1 / 4⟩‖ ≤ 2 := (Complex.norm_le_abs_re_add_abs_im _).trans <| by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    have h5 : |(z - ⟨1 / 2, 1 / 4⟩ : ℂ).re| ≤ 1 := abs_le.2 ⟨by
      rw [Complex.sub_re]; linarith, by rw [Complex.sub_re]; linarith⟩
    have h6 : |(z - ⟨1 / 2, 1 / 4⟩ : ℂ).im| ≤ 1 := abs_le.2 ⟨by
      rw [Complex.sub_im]; linarith, by rw [Complex.sub_im]; linarith⟩
    linarith
  rw [Metric.mem_ball, dist_eq_norm, show ((ε / 3 : ℝ) : ℂ) * z + (p - ((ε / 3 : ℝ) : ℂ) *
    ⟨1 / 2, 1 / 4⟩) - p = ((ε / 3 : ℝ) : ℂ) * (z - ⟨1 / 2, 1 / 4⟩) by ring, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (div_pos hε three_pos).le]
  nlinarith

end Published3.Dot
