import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.PrismCocycle.Simplices
import Canon.Published2.SingularHomology.Prism
import Canon.Published3.Topology.KuhnTriangulation

/-!
# The staircase in a triangular prism and the six simplices of a cube

The simplices of `Canon.LinkHomology.TriangularPrism.staircaseSimplex` are those of the staircase
triangulation of the prism over a triangle, and the lists
`Canon.LinkHomology.TriangularPrism.cubeVertices` are the vertices of the six simplices of the Kuhn
triangulation of the cube.
-/

open Canon.LinkHomology

namespace Published3.Links.PrismTriangulation

/-- The prism over the standard triangle in space: the vertex number `0` of the triangle is put at
the origin, the other two at the unit points of the first two axes. -/
noncomputable def pointsHomeo : unitInterval × stdSimplex ℝ (Fin 3) ≃ₜ TriangularPrism.points where
  toFun p := ⟨![p.2 1, p.2 2, p.1], p.2.2.1 1, p.2.2.1 2, by
    have h := p.2.2.2
    rw [Fin.sum_univ_three] at h
    have h0 := p.2.2.1 0
    show p.2.1 1 + p.2.1 2 ≤ 1
    linarith, p.1.2⟩
  invFun w := (⟨w.1 2, w.2.2.2.2⟩, ⟨![1 - w.1 0 - w.1 1, w.1 0, w.1 1], by
    intro i
    have h := w.2.2.2.1
    fin_cases i
    · show 0 ≤ 1 - w.1 0 - w.1 1
      linarith
    · exact w.2.1
    · exact w.2.2.1, by
    rw [Fin.sum_univ_three]
    show 1 - w.1 0 - w.1 1 + w.1 0 + w.1 1 = 1
    ring⟩)
  left_inv p := by
    refine Prod.ext rfl (Subtype.ext (funext fun i => ?_))
    have h := p.2.2.2
    rw [Fin.sum_univ_three] at h
    fin_cases i
    · show 1 - p.2.1 1 - p.2.1 2 = p.2.1 0
      linarith
    · rfl
    · rfl
  right_inv w := Subtype.ext (funext fun i => by fin_cases i <;> rfl)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h (i) : Continuous fun p : unitInterval × stdSimplex ℝ (Fin 3) => p.2.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    fin_cases i
    exacts [h 1, h 2, continuous_subtype_val.comp continuous_fst]
  continuous_invFun := by
    have h (i) : Continuous fun w : TriangularPrism.points => w.1 i :=
      (continuous_apply i).comp continuous_subtype_val
    refine ((h 2).subtype_mk _).prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
    fin_cases i
    exacts [(continuous_const.sub (h 0)).sub (h 1), h 0, h 1]

/-- **The staircase triangulation of the prism over a triangle.** -/
theorem staircaseSimplex_eq (j : Fin 3) : TriangularPrism.staircaseSimplex j =
    (pointsHomeo : C(_, TriangularPrism.points)).comp (Published2.SingularHomology.prismSimplex
      (Published2.Prism.vertices (fun k => (0, k)) (fun k => (1, k)) j)) := by
  refine ContinuousMap.ext fun t => Subtype.ext (funext fun i => ?_)
  have hl : (TriangularPrism.staircaseSimplex j t).1 i =
      ∑ k, t k * TriangularPrism.staircase j k i := by
    show (∑ k, t k • TriangularPrism.staircase j k) i = _
    simp
  have hr {m : ℕ} (f : Fin 4 → Fin m) (v : Fin m) :
      stdSimplex.map f t v = ∑ k, if f k = v then t k else 0 := by
    rw [← Finset.sum_filter]
    exact FunOnFinite.linearMap_apply_apply _ _ _ _ _
  rw [hl]
  fin_cases i
  · refine Eq.trans ?_ (hr _ 1).symm
    fin_cases j <;> simp +decide [Fin.sum_univ_four, TriangularPrism.staircase]
  · refine Eq.trans ?_ (hr _ 2).symm
    fin_cases j <;> simp +decide [Fin.sum_univ_four, TriangularPrism.staircase]
  · refine Eq.trans ?_ (hr _ 1).symm
    fin_cases j <;> simp +decide [Fin.sum_univ_four, TriangularPrism.staircase]

/-- The order in which the coordinates go up along a simplex of the cube. -/
def order : Bool × Fin 3 → Equiv.Perm (Fin 3)
  | (false, 0) => Equiv.swap 0 2
  | (false, 1) => finRotate 3
  | (false, 2) => Equiv.swap 0 1
  | (true, 0) => (finRotate 3)⁻¹
  | (true, 1) => Equiv.swap 1 2
  | (true, 2) => 1

/-- Every order of the coordinates belongs to one simplex. -/
theorem bijective_order : Function.Bijective order := by
  decide

/-- **The simplices of the Kuhn triangulation of the cube.** -/
theorem cubeVertices_eq (b : Bool) (j : Fin 3) (l : Fin 4) (i : Fin 3) :
    TriangularPrism.cubeVertices b j l i = kuhnVertex (order (b, j)) l i := by
  fin_cases b <;> fin_cases j <;> fin_cases l <;> fin_cases i <;>
    simp +decide [TriangularPrism.cubeVertices, kuhnVertex]

end Published3.Links.PrismTriangulation
