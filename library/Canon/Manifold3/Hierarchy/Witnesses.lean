/-
A triangulated solid torus with a normal meridian disc, for the tests of hierarchies.
-/
import Canon.Lemmas.Manifold3.CompactOrientableModels
import Canon.Lemmas.NormalSurface.FacetComplex
import Canon.Lemmas.Topology.BallGluing
import Canon.Lemmas.Topology.SimplexBallHomeomorph
import Canon.Manifold3.SphereRecognition
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The staircase triangulation of triangle × triangle boundary

The product of a triangle and the boundary of a triangle is a solid torus.  The label `3 b + a`
stands for the pair of the vertices `a` and `b`, and each of the three prisms is cut into three
tetrahedra.  The two marginals of the barycentric coordinates give the homeomorphism with the
product; its inverse is the monotone coupling of two distributions.

* `Manifold3.TorusCode.code`, `complex`: the list of nine tetrahedra and its complex.
* `Manifold3.CompactOrientableModels.torusCode`: its space is a compact orientable 3-manifold.
* `Manifold3.TorusCode.toSolidTorus`: a homeomorphism with `D² × S¹` that carries the level
  `x₀ + x₁ + x₂ = 1/2` of the first prism onto the meridian disc over `1`.
-/

open AbstractSimplicialComplex Metric Set

namespace Manifold3.TorusCode

/-- The nine tetrahedra, three in each prism, as sets of vertices. -/
def facets : Finset (Finset (Fin 9)) :=
  {{0, 3, 4, 5}, {0, 1, 4, 5}, {0, 1, 2, 5}, {3, 6, 7, 8}, {3, 4, 7, 8}, {3, 4, 5, 8},
    {0, 6, 7, 8}, {0, 1, 7, 8}, {0, 1, 2, 8}}

/-- The nine tetrahedra as a list. -/
abbrev code : ℕ × List (List ℕ) :=
  (8, [[0, 3, 4, 5], [0, 1, 4, 5], [0, 1, 2, 5], [3, 6, 7, 8], [3, 4, 7, 8], [3, 4, 5, 8],
    [0, 6, 7, 8], [0, 1, 7, 8], [0, 1, 2, 8]])

/-- The complex of the nine tetrahedra. -/
abbrev complex : AbstractSimplicialComplex (Fin 9) := NormalSurface.facetComplex facets

/-- Membership in the space: the support lies in one tetrahedron. -/
theorem mem_space {x : Fin 9 → ℝ} :
    x ∈ tetrahedraSpace code ↔ ((∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1) ∧
      ∃ l ∈ code.2, ∀ i : Fin 9, (i : ℕ) ∉ l → x i = 0 := by
  simp only [tetrahedraSpace, mem_iUnion, exists_prop, closedFace, mem_ofPred_eq,
    Finset.mem_filter, Finset.mem_univ, true_and, stdSimplex]
  exact ⟨fun ⟨l, hl, h1, h2⟩ => ⟨h1, l, hl, h2⟩, fun ⟨h1, l, hl, h2⟩ => ⟨l, hl, h1, h2⟩⟩

/-- The product of the triangle and its boundary. -/
abbrev product : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  stdSimplex ℝ (Fin 3) ×ˢ {v | v ∈ stdSimplex ℝ (Fin 3) ∧ ∃ b, v b = 0}

/-- The two marginals. -/
def marginals (x : Fin 9 → ℝ) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (![x 0 + x 3 + x 6, x 1 + x 4 + x 7, x 2 + x 5 + x 8],
    ![x 0 + x 1 + x 2, x 3 + x 4 + x 5, x 6 + x 7 + x 8])

/-- The monotone coupling of two distributions on three points. -/
def coupling (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Fin 9 → ℝ :=
  ![min (p.1 0) (p.2 0),
    min (p.1 0 + p.1 1) (p.2 0) - min (p.1 0) (p.2 0),
    p.2 0 - min (p.1 0 + p.1 1) (p.2 0),
    min (p.1 0) (p.2 0 + p.2 1) - min (p.1 0) (p.2 0),
    min (p.1 0 + p.1 1) (p.2 0 + p.2 1) - min (p.1 0 + p.1 1) (p.2 0) -
      min (p.1 0) (p.2 0 + p.2 1) + min (p.1 0) (p.2 0),
    p.2 1 - min (p.1 0 + p.1 1) (p.2 0 + p.2 1) + min (p.1 0 + p.1 1) (p.2 0),
    p.1 0 - min (p.1 0) (p.2 0 + p.2 1),
    p.1 1 - min (p.1 0 + p.1 1) (p.2 0 + p.2 1) + min (p.1 0) (p.2 0 + p.2 1),
    p.1 2 - p.2 0 - p.2 1 + min (p.1 0 + p.1 1) (p.2 0 + p.2 1)]

/-- The nine-fold sum. -/
theorem sum_nine (x : Fin 9 → ℝ) :
    ∑ i, x i = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 := by
  simp [Fin.sum_univ_succ]
  ring

/-- The marginals of a point of the space form a point of the product. -/
theorem marginals_mem {x : Fin 9 → ℝ} (hx : x ∈ tetrahedraSpace code) :
    marginals x ∈ product := by
  obtain ⟨⟨hn, hs⟩, l, hl, hz⟩ := mem_space.1 hx
  rw [sum_nine] at hs
  refine ⟨⟨fun a => ?_, ?_⟩, ⟨fun a => ?_, ?_⟩, ?_⟩
  · fin_cases a <;> simp [marginals] <;>
      linarith [hn 0, hn 1, hn 2, hn 3, hn 4, hn 5, hn 6, hn 7, hn 8]
  · simp [marginals, Fin.sum_univ_three]; linarith
  · fin_cases a <;> simp [marginals] <;>
      linarith [hn 0, hn 1, hn 2, hn 3, hn 4, hn 5, hn 6, hn 7, hn 8]
  · simp [marginals, Fin.sum_univ_three]; linarith
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by simp [marginals, hz 6 (by decide), hz 7 (by decide), hz 8 (by decide)]⟩
    · exact ⟨2, by simp [marginals, hz 6 (by decide), hz 7 (by decide), hz 8 (by decide)]⟩
    · exact ⟨2, by simp [marginals, hz 6 (by decide), hz 7 (by decide), hz 8 (by decide)]⟩
    · exact ⟨0, by simp [marginals, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide)]⟩
    · exact ⟨0, by simp [marginals, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide)]⟩
    · exact ⟨0, by simp [marginals, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide)]⟩
    · exact ⟨1, by simp [marginals, hz 3 (by decide), hz 4 (by decide), hz 5 (by decide)]⟩
    · exact ⟨1, by simp [marginals, hz 3 (by decide), hz 4 (by decide), hz 5 (by decide)]⟩
    · exact ⟨1, by simp [marginals, hz 3 (by decide), hz 4 (by decide), hz 5 (by decide)]⟩

/-- A point of the space is the monotone coupling of its marginals. -/
theorem coupling_marginals {x : Fin 9 → ℝ} (hx : x ∈ tetrahedraSpace code) :
    coupling (marginals x) = x := by
  obtain ⟨⟨hn, hs⟩, l, hl, hz⟩ := mem_space.1 hx
  have := hn 0; have := hn 1; have := hn 2; have := hn 3; have := hn 4
  have := hn 5; have := hn 6; have := hn 7; have := hn 8
  have e00 : min (x 0 + x 3 + x 6) (x 0 + x 1 + x 2) = x 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp (disch := decide) only [hz]; first
        | (rw [min_eq_left (by linarith)]; linarith)
        | (rw [min_eq_right (by linarith)]; linarith))
  have e10 : min (x 0 + x 3 + x 6 + (x 1 + x 4 + x 7)) (x 0 + x 1 + x 2) = x 0 + x 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp (disch := decide) only [hz]; first
        | (rw [min_eq_left (by linarith)]; linarith)
        | (rw [min_eq_right (by linarith)]; linarith))
  have e01 : min (x 0 + x 3 + x 6) (x 0 + x 1 + x 2 + (x 3 + x 4 + x 5)) = x 0 + x 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp (disch := decide) only [hz]; first
        | (rw [min_eq_left (by linarith)]; linarith)
        | (rw [min_eq_right (by linarith)]; linarith))
  have e11 : min (x 0 + x 3 + x 6 + (x 1 + x 4 + x 7)) (x 0 + x 1 + x 2 + (x 3 + x 4 + x 5)) =
      x 0 + x 1 + x 3 + x 4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp (disch := decide) only [hz]; first
        | (rw [min_eq_left (by linarith)]; linarith)
        | (rw [min_eq_right (by linarith)]; linarith))
  funext i
  fin_cases i <;> simp [coupling, marginals, e00, e10, e01, e11] <;> ring

/-- The marginals of a coupling are the two distributions, and it lies in the space when the
second has a zero. -/
theorem coupling_mem {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hp : p ∈ product) :
    coupling p ∈ tetrahedraSpace code ∧ marginals (coupling p) = p := by
  obtain ⟨u, v⟩ := p
  obtain ⟨⟨hu, hu1⟩, ⟨hv, hv1⟩, b, hb⟩ := hp
  simp only [Fin.sum_univ_three] at hu1 hv1
  change ∀ a, 0 ≤ u a at hu
  change ∀ a, 0 ≤ v a at hv
  have := hu 0; have := hu 1; have := hu 2; have := hv 0; have := hv 1; have := hv 2
  have hm : marginals (coupling (u, v)) = (u, v) := by
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_) <;> fin_cases a <;>
      simp [marginals, coupling] <;> linarith
  refine ⟨mem_space.2 ⟨⟨fun i => ?_, ?_⟩, ?_⟩, hm⟩
  · have h00 : 0 ≤ min (u 0) (v 0) := le_min (hu 0) (hv 0)
    have := min_le_left (u 0) (v 0)
    have := min_le_right (u 0) (v 0)
    have := min_le_left (u 0 + u 1) (v 0)
    have := min_le_right (u 0 + u 1) (v 0)
    have := min_le_left (u 0) (v 0 + v 1)
    have := min_le_right (u 0) (v 0 + v 1)
    have := min_le_left (u 0 + u 1) (v 0 + v 1)
    have := min_le_right (u 0 + u 1) (v 0 + v 1)
    fin_cases i <;> simp [coupling, -le_inf_iff, -inf_le_iff] <;>
      rcases min_choice (u 0) (v 0) with h1 | h1 <;>
      rcases min_choice (u 0 + u 1) (v 0) with h2 | h2 <;>
      rcases min_choice (u 0) (v 0 + v 1) with h3 | h3 <;>
      rcases min_choice (u 0 + u 1) (v 0 + v 1) with h4 | h4 <;>
      linarith
  · rw [sum_nine]
    simp [coupling]
    linarith
  · have hz : ∀ l : List ℕ, l ∈ code.2 → (∀ i : Fin 9, (i : ℕ) ∉ l → coupling (u, v) i = 0) →
        ∃ l ∈ code.2, ∀ i : Fin 9, (i : ℕ) ∉ l → coupling (u, v) i = 0 :=
      fun l hl h => ⟨l, hl, h⟩
    change v b = 0 at hb
    fin_cases b <;> simp at hb
    · -- the prism over the second edge
      rcases le_total (v 1) (u 0) with h | h
      · refine hz [3, 6, 7, 8] (by decide) fun i hi => ?_
        fin_cases i <;> first | (exact absurd (by decide) hi) |
          (simp [coupling, hb, hu 0, add_nonneg (hu 0) (hu 1), min_eq_right h,
            min_eq_right (h.trans (le_add_of_nonneg_right (hu 1)))])
      rcases le_total (v 1) (u 0 + u 1) with h' | h'
      · refine hz [3, 4, 7, 8] (by decide) fun i hi => ?_
        fin_cases i <;> first | (exact absurd (by decide) hi) |
          (simp [coupling, hb, hu 0, add_nonneg (hu 0) (hu 1), min_eq_left h, min_eq_right h'])
      · refine hz [3, 4, 5, 8] (by decide) fun i hi => ?_
        fin_cases i <;> first | (exact absurd (by decide) hi) |
          (simp [coupling, hb, hu 0, add_nonneg (hu 0) (hu 1), min_eq_left h, min_eq_left h'])
    · -- the prism over the third edge
      rcases le_total (v 0) (u 0) with h | h
      · refine hz [0, 6, 7, 8] (by decide) fun i hi => ?_
        fin_cases i <;> first | (exact absurd (by decide) hi) |
          (simp [coupling, hb, min_eq_right h,
            min_eq_right (h.trans (le_add_of_nonneg_right (hu 1)))])
      rcases le_total (v 0) (u 0 + u 1) with h' | h'
      · refine hz [0, 1, 7, 8] (by decide) fun i hi => ?_
        fin_cases i <;> first | (exact absurd (by decide) hi) |
          (simp [coupling, hb, min_eq_left h, min_eq_right h'])
      · refine hz [0, 1, 2, 8] (by decide) fun i hi => ?_
        fin_cases i <;> first | (exact absurd (by decide) hi) |
          (simp [coupling, hb, min_eq_left h, min_eq_left h'])
    · -- the prism over the first edge
      have h3 : u 0 ≤ v 0 + v 1 := by linarith
      have h4 : u 0 + u 1 ≤ v 0 + v 1 := by linarith
      rcases le_total (v 0) (u 0) with h | h
      · refine hz [0, 3, 4, 5] (by decide) fun i hi => ?_
        fin_cases i <;> first | (exact absurd (by decide) hi) |
          (simp [coupling, min_eq_left h3, min_eq_left h4, min_eq_right h,
            min_eq_right (h.trans (le_add_of_nonneg_right (hu 1)))] <;> linarith)
      rcases le_total (v 0) (u 0 + u 1) with h' | h'
      · refine hz [0, 1, 4, 5] (by decide) fun i hi => ?_
        fin_cases i <;> first | (exact absurd (by decide) hi) |
          (simp [coupling, min_eq_left h3, min_eq_left h4, min_eq_left h, min_eq_right h'] <;>
            linarith)
      · refine hz [0, 1, 2, 5] (by decide) fun i hi => ?_
        fin_cases i <;> first | (exact absurd (by decide) hi) |
          (simp [coupling, min_eq_left h3, min_eq_left h4, min_eq_left h, min_eq_left h'] <;>
            linarith)

/-- The marginals depend continuously on the point. -/
theorem continuous_marginals : Continuous marginals :=
  Continuous.prodMk (continuous_pi fun a => by fin_cases a <;> simp <;> fun_prop)
    (continuous_pi fun a => by fin_cases a <;> simp <;> fun_prop)

/-- The space of the nine tetrahedra is the product of the triangle and its boundary. -/
noncomputable def toProduct : tetrahedraSpace code ≃ₜ product where
  toFun x := ⟨marginals x.1, marginals_mem x.2⟩
  invFun p := ⟨coupling p.1, (coupling_mem p.2).1⟩
  left_inv x := Subtype.ext (coupling_marginals x.2)
  right_inv p := Subtype.ext (coupling_mem p.2).2
  continuous_toFun := Continuous.subtype_mk
    (continuous_marginals.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [coupling] <;> fun_prop) _

/-- The plane with the Euclidean norm is `ℂ`. -/
noncomputable def planeDisc : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.subtype fun x => by
    simp only [LinearIsometryEquiv.coe_toHomeomorph, mem_closedBall_zero_iff,
      LinearIsometryEquiv.norm_map]

/-- The circle of the Euclidean plane is that of `ℂ`. -/
noncomputable def planeCircle : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Circle :=
  Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.subtype fun x => by
    simp only [LinearIsometryEquiv.coe_toHomeomorph, mem_sphere_zero_iff_norm,
      Submonoid.unitSphere]
    exact (mem_sphere_zero_iff_norm.trans (by rw [LinearIsometryEquiv.norm_map])).symm

/-- A homeomorphism of the solid torus over the nine tetrahedra with `D² × S¹`. -/
theorem exists_toSolidTorus :
    ∃ e : tetrahedraSpace code ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      ∀ x, (e x).2 = 1 ↔ x.1 6 + x.1 7 + x.1 8 = 0 ∧ x.1 0 + x.1 1 + x.1 2 = 1 / 2 := by
  obtain ⟨e1⟩ := SimplexBall.nonempty_homeomorph_closedBall 2
  obtain ⟨e2⟩ := SimplexBall.nonempty_homeomorph_sphere 1
  have hmid : (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) ∈
      {v : Fin 3 → ℝ | v ∈ stdSimplex ℝ (Fin 3) ∧ ∃ b, v b = 0} :=
    ⟨⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩, 2, rfl⟩
  let z : Circle := planeCircle (e2 ⟨_, hmid⟩)
  refine ⟨(toProduct.trans (Homeomorph.Set.prod _ _)).trans ((e1.trans planeDisc).prodCongr
    ((e2.trans planeCircle).trans (Homeomorph.mulLeft z⁻¹))), fun x => ?_⟩
  obtain ⟨⟨hn, hs⟩, -⟩ := mem_space.1 x.2
  rw [sum_nine] at hs
  change z⁻¹ * planeCircle (e2 ⟨(marginals x.1).2, _⟩) = 1 ↔ _
  rw [inv_mul_eq_one, eq_comm, planeCircle.injective.eq_iff, e2.injective.eq_iff, Subtype.ext_iff]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp [marginals] at h0 h2
    exact ⟨h2, by norm_num at h0 ⊢; linarith⟩
  · rintro ⟨h2, h0⟩
    funext a
    fin_cases a <;> simp [marginals] <;> norm_num at * <;> linarith

/-- The chosen homeomorphism with `D² × S¹`. -/
noncomputable def toSolidTorus : tetrahedraSpace code ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
  exists_toSolidTorus.choose

/-- The points over `1` are those of the middle level of the first prism. -/
theorem toSolidTorus_snd_eq_one_iff (x : tetrahedraSpace code) :
    (toSolidTorus x).2 = 1 ↔ x.1 6 + x.1 7 + x.1 8 = 0 ∧ x.1 0 + x.1 1 + x.1 2 = 1 / 2 :=
  exists_toSolidTorus.choose_spec x

set_option maxRecDepth 8000 in
/-- The space is the realisation of the complex. -/
theorem space_eq : complex.stdRealization = tetrahedraSpace code := by
  have hcover : ∀ t ∈ facets, ∃ l ∈ code.2, ∀ i : Fin 9, i ∈ t → (i : ℕ) ∈ l := by decide
  have hback : ∀ l ∈ code.2,
      Finset.univ.filter (fun i : Fin 9 => (i : ℕ) ∈ l) ∈ facets := by decide
  have hvertex : ∀ i : Fin 9, ∃ l ∈ code.2, (i : ℕ) ∈ l := by decide
  ext x
  simp only [tetrahedraSpace, stdRealization, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, ⟨-, ⟨t, ht, hst⟩ | ⟨i, rfl⟩⟩, hx⟩
    · obtain ⟨l, hl, hil⟩ := hcover t ht
      exact ⟨l, hl, hx.1, fun i hi => hx.2 i fun his =>
        hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hil i (hst his)⟩)⟩
    · obtain ⟨l, hl, hil⟩ := hvertex i
      exact ⟨l, hl, hx.1, fun j hj => hx.2 j fun hji =>
        hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_singleton.1 hji) ▸ hil⟩)⟩
  · rintro ⟨l, hl, hx⟩
    have h4 : ∀ t ∈ facets, t.Nonempty := by decide
    exact ⟨_, ⟨h4 _ (hback l hl), Or.inl ⟨_, hback l hl, subset_rfl⟩⟩, hx⟩

end Manifold3.TorusCode

namespace Manifold3.CompactOrientableModels

/-- The space of the nine tetrahedra is a compact orientable 3-manifold. -/
theorem torusCode :
    CompactSpace (tetrahedraSpace TorusCode.code) ∧
      TopManifold.IsTopologicalManifold 3 (tetrahedraSpace TorusCode.code) ∧
      Nonempty (TopManifold.Orientation 3 (tetrahedraSpace TorusCode.code)) := by
  obtain ⟨hc, hX, ⟨o⟩⟩ := solidTorus
  have hY := hX.of_homeomorph TorusCode.toSolidTorus.symm
  exact ⟨TorusCode.toSolidTorus.symm.compactSpace, hY,
    FiniteTypeFoundations.nonempty_orientation_of_injective hY hX o
      TorusCode.toSolidTorus.continuous TorusCode.toSolidTorus.injective⟩

end Manifold3.CompactOrientableModels
