/-
Tests for foams between webs.
-/
import Canon.LinkPoly.FoamEvaluation.Slab
import Canon.LinkPoly.FoamEvaluation.Membrane
import Canon.LinkPoly.FoamEvaluation.MembraneData.Sanity
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmptyFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamMapPoints
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneEmbedded
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneLaws
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneLink
import Canon.Lemmas.LinkPoly.FoamEvaluation.ThickCircle
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoam
import Canon.LinkPoly.FoamEvaluation.Stack
import Canon.LinkPoly.FoamEvaluation.FoamMap
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackDegreeDecorated
import Canon.Lemmas.LinkPoly.FoamEvaluation.MovedFoamClass

/-!
# Tests for foams between webs

* The empty foam runs between empty webs, and a cup from the empty web to a square circle: twenty
  triangles of thickness one, its boundary the circle in the upper plane.
* A foam from the square circle of thickness one to that of thickness two has a binding circle
  in the middle plane, away from both boundary planes.
* A foam from the square circle to the web of two squares with a common side of thickness two
  has bindings that end in the upper plane at the two vertices of that web.
* The boundary in the upper plane runs along the top web and that in the lower plane against the
  bottom web, with the thicknesses of their segments.
* A boundary side lies in one of the planes, and a foam between empty webs has none; a foam to or
  from a web with a segment has triangles, and none has a vertex outside the slab; no foam
  between empty webs has all its vertices on one line, and none lies above the slab.
* Near either plane the triangles of a foam fill exactly the product of the web with an interval,
  so no foam between empty webs touches a plane.
* Moving the vertices of a representative injectively does not change its evaluation.
* The product of a web with the interval is a foam from the web to itself, and foams with a web
  in common compose by stacking: the degrees add and the kernels of the pairings are respected.
-/

namespace GlFoam.SlabTest

open Triangulation Witness MembraneDataTest

/-- Two triangles of the cup with the same vertices are one. -/
theorem cup_triangle_injective : Function.Injective fun t =>
    Finset.univ.image (membraneVertex PlaneWeb.empty squareCircle squareCorner t) := by
  have h := isSquareStep_cup
  intro t t' e
  obtain ⟨i, j, rfl⟩ := membraneFan_surjective t
  obtain ⟨i', j', rfl⟩ := membraneFan_surjective t'
  simp only [membraneVertex_membraneFan] at e
  have hm : ∀ x, x ∈ Finset.univ.image ![fanCorner _ _ squareCorner i j,
      fanCorner _ _ squareCorner i (j + 1), fanCentre _ _ squareCorner i] →
      x ∈ Finset.univ.image ![fanCorner _ _ squareCorner i' j',
        fanCorner _ _ squareCorner i' (j' + 1), fanCentre _ _ squareCorner i'] := fun x hx => e ▸ hx
  have hc := hm (fanCentre _ _ squareCorner i) (Finset.mem_image.2 ⟨2, by simp, rfl⟩)
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false] at hc
  rcases hc with hc | hc | hc
  · exact absurd hc.symm (fanCentre_ne_corner h i i' j')
  · exact absurd hc.symm (fanCentre_ne_corner h i i' (j' + 1))
  obtain rfl := fanCentre_injective hc
  have h0 := hm (fanCorner _ _ squareCorner i' j) (Finset.mem_image.2 ⟨0, by simp, rfl⟩)
  have h1 := hm (fanCorner _ _ squareCorner i' (j + 1)) (Finset.mem_image.2 ⟨1, by simp, rfl⟩)
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false] at h0 h1
  have inj := fanCorner_injective h i'
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
    first
      | exact absurd h0 (fanCentre_ne_corner h i' i' j)
      | exact absurd h1 (fanCentre_ne_corner h i' i' (j + 1))
      | exact congrArg (membraneFan _ _ i') ((by decide : ∀ p q : Fin 4,
          (q = p ∨ q + 1 = p) → (q = p + 1 ∨ q + 1 = p + 1) → p = q) j j' (by
            first | exact Or.inl (inj h0) | exact Or.inr (inj h0)) (by
            first | exact Or.inl (inj h1) | exact Or.inr (inj h1)))

/-- The cup: the membrane foam from the empty web to the square circle. -/
noncomputable def cup : FoamBetween PlaneWeb.empty squareCircle :=
  let h := isSquareStep_cup
  { numTriangles := membraneSize PlaneWeb.empty squareCircle
    vertex := membraneVertex PlaneWeb.empty squareCircle squareCorner
    prev := rightHandNext (membraneVertex PlaneWeb.empty squareCircle squareCorner)
    vertex_injective := membraneVertex_injective h
    triangle_injective := cup_triangle_injective
    sides_le := membrane_sides_le h
    regular_opposite := membrane_regular_opposite h
    prev_of_not_binding := membrane_next_of_not_binding
    prev_of_binding := membrane_next_of_binding h
    exists_thick := membrane_exists_thick h
    thickness := Quot.lift (membraneLabel PlaneWeb.empty squareCircle)
      (membraneLabel_eq_of_regularAdj h)
    thickness_pos := by rintro ⟨t⟩; exact membraneLabel_pos t
    flow := membrane_flow h
    link := membrane_link h
    compatible := membrane_compatible h
    decoration := fun _ => 1
    embedded := ⟨membrane_injOn, h.membrane_affineIndependent, h.membrane_inter,
      membrane_rightHandOrder h⟩
    mem_slab := membrane_mem_slab
    lower_collar := membrane_lower_collar
    upper_collar := membrane_upper_collar
    boundary_mem_planes := membrane_boundary_mem_planes h }

variable {Γ₀ Γ₁ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁)

/-- The upper boundary runs along the top web with its thicknesses. -/
theorem exists_upper_side (e : Fin Γ₁.numEdges) :
    ∃ s, tail F.vertex s = (Γ₁.tail e, 1) ∧ head F.vertex s = (Γ₁.head e, 1) ∧
      F.thickness (F.toFoam.facet s.1) = Γ₁.thickness e := by
  obtain ⟨ε, -, fan, hf, -⟩ := F.upper_collar
  obtain ⟨ht, r, hr⟩ := hf e 0
  refine ⟨(fan (e, 0), r), ?_, ?_, ht⟩
  · simpa [tail, collarFan] using hr 0
  · have := hr 1
    rw [add_comm] at this
    simpa [head, collarFan] using this

/-- The lower boundary runs against the bottom web with its thicknesses. -/
theorem exists_lower_side (e : Fin Γ₀.numEdges) :
    ∃ s, tail F.vertex s = (Γ₀.head e, 0) ∧ head F.vertex s = (Γ₀.tail e, 0) ∧
      F.thickness (F.toFoam.facet s.1) = Γ₀.thickness e := by
  obtain ⟨ε, -, fan, hf, -⟩ := F.lower_collar
  obtain ⟨ht, r, hr⟩ := hf e 0
  refine ⟨(fan (e, 0), r), ?_, ?_, ht⟩
  · simpa [tail, collarFan] using hr 0
  · have := hr 1
    rw [add_comm] at this
    simpa [head, collarFan] using this

/-- A foam to a web with a segment is not empty, and none leaves the slab. -/
theorem numTriangles_ne_zero (e : Fin Γ₁.numEdges) :
    F.numTriangles ≠ 0 ∧ ∀ t k, 0 ≤ (F.vertex t k).2 ∧ (F.vertex t k).2 ≤ 1 := by
  refine ⟨fun h => ?_, fun t k => F.mem_slab _ (Finset.mem_image.2 ⟨(t, k), by simp, rfl⟩)⟩
  obtain ⟨s, -⟩ := exists_upper_side F e
  exact absurd s.1.isLt (by omega)

/-- Boundary sides lie in the planes, so that a foam between empty webs is closed. -/
theorem isClosed_between_empty (G : FoamBetween PlaneWeb.empty PlaneWeb.empty) :
    G.toFoam.IsClosed := by
  intro s hs
  rcases G.boundary_mem_planes s hs with ⟨h, -⟩ | ⟨h, -⟩
  · obtain ⟨ε, -, fan, -, hfan⟩ := G.lower_collar
    obtain ⟨⟨e, -⟩, -⟩ := hfan s.1 s.2 h
    exact e.elim0
  · obtain ⟨ε, -, fan, -, hfan⟩ := G.upper_collar
    obtain ⟨⟨e, -⟩, -⟩ := hfan s.1 s.2 h
    exact e.elim0

/-- No foam between empty webs has all its vertices on one line. -/
theorem not_exists_collinear : ¬ ∃ G : FoamBetween PlaneWeb.empty PlaneWeb.empty,
    0 < G.numTriangles ∧ ∀ t k, (G.vertex t k).1.2 = 0 ∧ (G.vertex t k).2 = 1 / 2 := by
  rintro ⟨G, hn, h⟩
  let t : Fin G.numTriangles := ⟨0, hn⟩
  let x := fun k => (G.vertex t k).1.1
  have hv : ∀ k, G.vertex t k = ((x k, 0), 1 / 2) := fun k => by
    refine Prod.ext (Prod.ext rfl (h t k).1) (h t k).2
  have hw : ∑ k : Fin 3, ![x 1 - x 2, x 2 - x 0, x 0 - x 1] k = 0 := by
    simp [Fin.sum_univ_three]
  have ha := (affineIndependent_iff_of_fintype ℝ _).1 (G.embedded.2.1 t)
    ![x 1 - x 2, x 2 - x 0, x 0 - x 1] hw (by
      rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three]
      simp [Function.comp_apply, hv, Prod.ext_iff]
      constructor <;> ring) 2
  have he : x 0 = x 1 := by simpa [sub_eq_zero] using ha
  exact absurd (G.vertex_injective t (a₁ := 0) (a₂ := 1) (by rw [hv, hv, he])) (by decide)

/-- No foam between empty webs lies above the slab. -/
theorem not_exists_above : ¬ ∃ G : FoamBetween PlaneWeb.empty PlaneWeb.empty,
    0 < G.numTriangles ∧ ∀ t k, 2 ≤ (G.vertex t k).2 := by
  rintro ⟨G, hn, h⟩
  have h0 := h ⟨0, hn⟩ 0
  have h1 := (G.mem_slab _ (Finset.mem_image.2 ⟨(⟨0, hn⟩, 0), by simp, rfl⟩)).2
  linarith

/-- A fan fills the upright rectangle over its segment. -/
theorem iUnion_collarFan (a b : ℝ × ℝ) (z z' : ℝ) :
    ⋃ j, convexHull ℝ (Set.range (collarFan a b z z' j)) = segment ℝ a b ×ˢ segment ℝ z z' := by
  refine subset_antisymm (Set.iUnion_subset fun j => convexHull_min ?_
    ((convex_segment a b).prod (convex_segment z z'))) ?_
  · have hm : (1 / 2 : ℝ) • (a + b) ∈ segment ℝ a b :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have hm' : (z + z') / 2 ∈ segment ℝ z z' :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp; ring⟩
    rintro _ ⟨k, rfl⟩
    fin_cases j <;> fin_cases k <;>
      first
        | exact ⟨hm, hm'⟩
        | exact ⟨left_mem_segment ℝ a b, left_mem_segment ℝ z z'⟩
        | exact ⟨left_mem_segment ℝ a b, right_mem_segment ℝ z z'⟩
        | exact ⟨right_mem_segment ℝ a b, left_mem_segment ℝ z z'⟩
        | exact ⟨right_mem_segment ℝ a b, right_mem_segment ℝ z z'⟩
  · rintro ⟨p, h⟩ ⟨⟨u', u, hu', hu, huu, rfl⟩, ⟨w', w, hw', hw, hww, rfl⟩⟩
    obtain rfl : u' = 1 - u := by linarith
    obtain rfl : w' = 1 - w := by linarith
    have key : ∀ (j : Fin 4) (c : Fin 3 → ℝ), (∀ k, 0 ≤ c k) → ∑ k, c k = 1 →
        ∑ k, c k • collarFan a b z z' j k =
          ((1 - u) • a + u • b, (1 - w) • z + w • z') →
        ((1 - u) • a + u • b, (1 - w) • z + w • z') ∈
          ⋃ j, convexHull ℝ (Set.range (collarFan a b z z' j)) := fun j c h0 h1 he =>
      Set.mem_iUnion.2 ⟨j, he ▸ (convex_convexHull ℝ _).sum_mem (fun k _ => h0 k) h1
        fun k _ => subset_convexHull ℝ _ (Set.mem_range_self k)⟩
    rcases le_total w u with h₁ | h₁ <;> rcases le_total w (1 - u) with h₂ | h₂
    · refine key 0 ![1 - u - w, u - w, 2 * w] ?_ ?_ ?_
      · intro k; fin_cases k <;> simp <;> linarith
      · simp [Fin.sum_univ_three]; ring
      · simp [Fin.sum_univ_three, collarFan, Prod.ext_iff]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ring
    · refine key 1 ![u - w, u + w - 1, 2 * (1 - u)] ?_ ?_ ?_
      · intro k; fin_cases k <;> simp <;> linarith
      · simp [Fin.sum_univ_three]; ring
      · simp [Fin.sum_univ_three, collarFan, Prod.ext_iff]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ring
    · refine key 3 ![w - u, 1 - u - w, 2 * u] ?_ ?_ ?_
      · intro k; fin_cases k <;> simp <;> linarith
      · simp [Fin.sum_univ_three]; ring
      · simp [Fin.sum_univ_three, collarFan, Prod.ext_iff]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ring
    · refine key 2 ![u + w - 1, w - u, 2 * (1 - w)] ?_ ?_ ?_
      · intro k; fin_cases k <;> simp <;> linarith
      · simp [Fin.sum_univ_three]; ring
      · simp [Fin.sum_univ_three, collarFan, Prod.ext_iff]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ring

/-- Fans over the segments of a web, and no other triangle at their plane, make the foam a product
near that plane. -/
theorem exists_product_near {G : Foam ((ℝ × ℝ) × ℝ)} {n : ℕ} {a b : Fin n → ℝ × ℝ} {z c ε : ℝ}
    (hc : c * c = 1) (hε : 0 < ε) (fan : Fin n × Fin 4 → Fin G.numTriangles)
    (hfan : ∀ e j, ∃ r, ∀ k, G.vertex (fan (e, j)) (k + r) =
      collarFan (a e) (b e) z (z + c * ε) j k)
    (hside : ∀ t k, 0 ≤ c * ((G.vertex t k).2 - z))
    (hcover : ∀ t k, (G.vertex t k).2 = z → t ∈ Set.range fan) :
    ∃ δ > 0, ∀ x : (ℝ × ℝ) × ℝ, c * (x.2 - z) < δ →
      ((∃ t, x ∈ convexHull ℝ (Set.range (G.vertex t))) ↔
        0 ≤ c * (x.2 - z) ∧ ∃ e, x.1 ∈ segment ℝ (a e) (b e)) := by
  classical
  let g : Fin G.numTriangles × Fin 3 → ℝ := fun q => c * ((G.vertex q.1 q.2).2 - z)
  let S := insert ε ((Finset.univ.filter fun q => q.1 ∉ Set.range fan).image g)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hS, (Finset.lt_min'_iff _ _).2 fun y hy => ?_, fun x hx => ?_⟩
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hε
    · obtain ⟨⟨t, k⟩, hq, rfl⟩ := Finset.mem_image.1 hy
      refine lt_of_le_of_ne (hside t k) fun h => (Finset.mem_filter.1 hq).2 ?_
      have hz : (G.vertex t k).2 - z = 0 := (mul_eq_zero.1 h.symm).resolve_left fun h0 => by
        rw [h0, zero_mul] at hc
        exact zero_ne_one hc
      exact hcover t k (by linarith)
  · have hxε : c * (x.2 - z) < ε :=
      hx.trans_le (S.min'_le ε (Finset.mem_insert_self _ _))
    have hz : ∀ y : ℝ, y ∈ segment ℝ z (z + c * ε) ↔ 0 ≤ c * (y - z) ∧ c * (y - z) ≤ ε := fun y => by
      constructor
      · rintro ⟨s', s, hs', hs, hss, rfl⟩
        obtain rfl : s' = 1 - s := by linarith
        have : c * ((1 - s) • z + s • (z + c * ε) - z) = s * ε := by
          simp only [smul_eq_mul]
          linear_combination (s * ε) * hc
        exact this ▸ ⟨mul_nonneg hs hε.le, by nlinarith⟩
      · rintro ⟨h0, h1⟩
        refine ⟨1 - c * (y - z) / ε, c * (y - z) / ε, ?_, div_nonneg h0 hε.le, by ring, ?_⟩
        · rw [sub_nonneg, div_le_one hε]; exact h1
        · simp only [smul_eq_mul]
          field_simp
          linear_combination (y - z) * ε * hc
    have hrange : ∀ e j, Set.range (G.vertex (fan (e, j))) =
        Set.range (collarFan (a e) (b e) z (z + c * ε) j) := fun e j => by
      obtain ⟨r, hr⟩ := hfan e j
      rw [← (Equiv.addRight r).surjective.range_comp]
      exact congrArg Set.range (funext hr)
    constructor
    · rintro ⟨t, ht⟩
      by_cases hf : t ∈ Set.range fan
      · obtain ⟨⟨e, j⟩, rfl⟩ := hf
        have := iUnion_collarFan (a e) (b e) z (z + c * ε) ▸
          Set.mem_iUnion.2 ⟨j, hrange e j ▸ ht⟩
        exact ⟨((hz _).1 this.2).1, e, this.1⟩
      · refine absurd hx (not_lt.2 (convexHull_min
            (t := {v : (ℝ × ℝ) × ℝ | S.min' hS ≤ c * (v.2 - z)}) ?_ ?_ ht))
        · rintro _ ⟨k, rfl⟩
          exact S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.2
            ⟨(t, k), by simpa using hf, rfl⟩))
        · intro v hv v' hv' s s' hs hs' hss
          show S.min' hS ≤ c * ((s • v + s' • v').2 - z)
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          have h₁ : s * S.min' hS ≤ s * (c * (v.2 - z)) := mul_le_mul_of_nonneg_left hv hs
          have h₂ : s' * S.min' hS ≤ s' * (c * (v'.2 - z)) := mul_le_mul_of_nonneg_left hv' hs'
          obtain rfl : s = 1 - s' := by linarith
          linarith
    · rintro ⟨h0, e, he⟩
      have : x ∈ segment ℝ (a e) (b e) ×ˢ segment ℝ z (z + c * ε) :=
        ⟨he, (hz _).2 ⟨h0, hxε.le⟩⟩
      rw [← iUnion_collarFan, Set.mem_iUnion] at this
      obtain ⟨j, hj⟩ := this
      exact ⟨fan (e, j), by rwa [hrange]⟩

/-- Near the lower plane the triangles fill the product of the bottom web with an interval. -/
theorem exists_product_near_bottom : ∃ δ > 0, ∀ x : (ℝ × ℝ) × ℝ, x.2 < δ →
    ((∃ t, x ∈ convexHull ℝ (Set.range (F.vertex t))) ↔
      0 ≤ x.2 ∧ ∃ e, x.1 ∈ segment ℝ (Γ₀.tail e) (Γ₀.head e)) := by
  obtain ⟨ε, hε, fan, hf, hcover⟩ := F.lower_collar
  have := exists_product_near (G := F.toFoam) (z := 0) (one_mul 1) hε.1 fan
    (fun e j => by simpa using (hf e j).2)
    (fun t k => by simpa using (F.mem_slab _ (Finset.mem_image.2 ⟨(t, k), by simp, rfl⟩)).1) hcover
  simpa [segment_symm ℝ (Γ₀.head _)] using this

/-- Near the upper plane the triangles fill the product of the top web with an interval. -/
theorem exists_product_near_top : ∃ δ > 0, ∀ x : (ℝ × ℝ) × ℝ, 1 - δ < x.2 →
    ((∃ t, x ∈ convexHull ℝ (Set.range (F.vertex t))) ↔
      x.2 ≤ 1 ∧ ∃ e, x.1 ∈ segment ℝ (Γ₁.tail e) (Γ₁.head e)) := by
  obtain ⟨ε, hε, fan, hf, hcover⟩ := F.upper_collar
  obtain ⟨δ, hδ, h⟩ := exists_product_near (G := F.toFoam) (z := 1) (c := -1) (by norm_num) hε.1 fan
    (fun e j => by simpa [sub_eq_add_neg] using (hf e j).2)
    (fun t k => by
      have := (F.mem_slab _ (Finset.mem_image.2 ⟨(t, k), by simp, rfl⟩)).2
      show 0 ≤ -1 * ((F.vertex t k).2 - 1)
      linarith) hcover
  refine ⟨δ, hδ, fun x hx => (h x (by linarith)).trans (and_congr_left' ?_)⟩
  constructor <;> intro <;> linarith

/-- No foam between empty webs touches a boundary plane. -/
theorem not_exists_touching : ¬ ∃ G : FoamBetween PlaneWeb.empty PlaneWeb.empty,
    ∃ t k, (G.vertex t k).2 = 0 := by
  rintro ⟨G, t, k, h⟩
  obtain ⟨δ, hδ, h'⟩ := exists_product_near_bottom G
  obtain ⟨-, e, -⟩ := (h' _ (h ▸ hδ)).1 ⟨t, subset_convexHull ℝ _ (Set.mem_range_self k)⟩
  exact e.elim0

/-- The product of a web with the interval is a foam from the web to itself, all of whose vertices
lie over the web. -/
theorem exists_identity (Γ : PlaneWeb) :
    ∃ W : FoamBetween Γ Γ, ∀ t k, ∃ e, (W.vertex t k).1 ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
  refine ⟨(IsSubdivision.refl Γ).downFoam, fun t k => ?_⟩
  obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ).surjective t
  show ∃ e, (subdivisionVertex Γ Γ id false (subdivisionCell Γ Γ i) k).1 ∈ _
  rw [subdivisionVertex_cell]
  have hm : ∀ e, (2⁻¹ : ℝ) • Γ.tail e + (2⁻¹ : ℝ) • Γ.head e ∈
      segment ℝ (Γ.tail e) (Γ.head e) := fun e =>
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  rcases i with ⟨e, j⟩ | ⟨e, j⟩ | ⟨e, j⟩ | e <;> refine ⟨e, ?_⟩ <;> fin_cases k <;>
    try (fin_cases j)
  all_goals
    simp [cellFan, rimTail, rimHead, fanApex, fanStart, fanFinish, PlaneWeb.segmentMiddle,
      left_mem_segment, right_mem_segment, hm]

/-- Foams with a web in common compose. -/
theorem nonempty_composite {Γ Γ' Γ'' : PlaneWeb} (W : FoamBetween Γ Γ') (W' : FoamBetween Γ' Γ'') :
    Nonempty (FoamBetween Γ Γ'') :=
  ⟨W.stack W'⟩

/-- The composite is the stack: the lower foam squeezed into the lower half, the upper one into
the upper half; the degrees add. -/
theorem stack_between {Γ Γ' Γ'' : PlaneWeb} (W : FoamBetween Γ Γ') (W' : FoamBetween Γ' Γ'')
    (N : ℕ) :
    (∀ t k, (W.stack W').vertex (Fin.castAdd W'.numTriangles t) k =
        ((W.vertex t k).1, (W.vertex t k).2 / 2)) ∧
      (∀ t k, (W.stack W').vertex (Fin.natAdd W.numTriangles t) k =
        ((W'.vertex t k).1, ((W'.vertex t k).2 + 1) / 2)) ∧
      ((∀ f, (W.decoration f).1 ≠ 0) → (∀ f, (W'.decoration f).1 ≠ 0) →
        (W.stack W').toDecoratedFoam.degree N =
          W.toDecoratedFoam.degree N + W'.toDecoratedFoam.degree N) :=
  ⟨fun t k => congrFun (W.stackVertex_castAdd W' t) k,
    fun t k => congrFun (W.stackVertex_natAdd W' t) k,
    fun h h' => FoamBetween.stack_decoratedDegree W W' N h h'⟩

/-- Foams that are equal in the state space of the middle web stay equal after composition: the
kernel of the pairing goes to the kernel. -/
theorem kernel_composite {Γ Γ' : PlaneWeb} (W : FoamBetween Γ Γ') (N : ℕ) (k : Type) [CommRing k] :
    LinearMap.ker (foamPairing N k Γ) ≤ (LinearMap.ker (foamPairing N k Γ')).comap
      (Finsupp.lmapDomain (SymPoly N k) (SymPoly N k) fun F => F.stack W) :=
  ker_foamPairing_le N k W

/-- Two representatives moved into each other, the top web fixed and nothing moved into its plane,
have the same class in the state space of the web. -/
theorem moved_same_class {Γ : PlaneWeb} {H H' : FoamBetween PlaneWeb.empty Γ}
    (e : H.toFoam.Relabelling H'.toFoam)
    (hfix : ∀ v ∈ points H.vertex, v.2 = 1 → e.point v = v)
    (hlow : ∀ v ∈ points H.vertex, v.2 < 1 → (e.point v).2 < 1) (N : ℕ)
    (hnum : ∀ c, H'.numerator (e.colouringEquiv N c) = H.numerator c) (k : Type) [CommRing k] :
    StateSpace.foamClass N k H' = StateSpace.foamClass N k H :=
  StateSpace.foamClass_moved N k e hfix hlow hnum

/-- The evaluation of a representative is unchanged when its vertices are moved injectively, the
triangles and decorations kept. -/
theorem exists_moved_evaluation (φ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) (hφ : Function.Injective φ)
    (N : ℕ) :
    ∃ (H : DecoratedFoam ((ℝ × ℝ) × ℝ)) (e : H.numTriangles = F.numTriangles),
      (∀ t k, H.vertex t k = φ (F.vertex (t.cast e) k)) ∧
        H.evaluation N = F.evaluation N := by
  refine ⟨{ toFoam := F.toFoam.mapPoints hφ
            decoration := fun f => F.decoration (compFacet hφ f) }, rfl, fun t k => rfl, ?_⟩
  refine Foam.Relabelling.evaluation_eq (F := F.toDecoratedFoam)
    (F.toFoam.mapPointsRelabelling hφ) N fun f => ?_
  induction f using Quot.inductionOn with
  | h t => exact (MvPolynomial.rename_id_apply _).symm

/-- There is a foam without triangles between empty webs. -/
theorem exists_empty :
    ∃ G : FoamBetween PlaneWeb.empty PlaneWeb.empty, G.numTriangles = 0 :=
  ⟨emptyBetween, rfl⟩

/-- The cup: twenty triangles of thickness one, whose boundary runs anticlockwise round the square
in the upper plane and is not in the lower one. -/
theorem exists_cup : ∃ C : FoamBetween PlaneWeb.empty squareCircle, C.numTriangles = 20 ∧
    (∀ t, C.thickness (C.toFoam.facet t) = 1) ∧
    (∃ s, tail C.vertex s = (((0, 0) : ℝ × ℝ), 1) ∧ head C.vertex s = (((1, 0) : ℝ × ℝ), 1)) ∧
    (∀ t, ∃ k, (C.vertex t k).1 ∈
      ({(1 / 2, 0), (1, 1 / 2), (1 / 2, 1), (0, 1 / 2), (1 / 2, 1 / 2)} : Set (ℝ × ℝ))) ∧
    ∀ t k, (C.vertex t k).2 ≠ 0 := by
  refine ⟨cup, cup_label.1, cup_label.2, ?_, fun t => ?_, fun t k h => ?_⟩
  · obtain ⟨s, h1, h2, -⟩ := exists_upper_side cup (0 : Fin 4)
    exact ⟨s, h1, h2⟩
  · obtain ⟨e | e | u, j, rfl⟩ := membraneFan_surjective t
    · exact e.elim0
    · refine ⟨2, ?_⟩
      show (membraneVertex _ _ squareCorner (membraneFan _ _ (Sum.inr (Sum.inl e)) j) 2).1 ∈ _
      rw [membraneVertex_membraneFan]
      change Fin 4 at e
      show (1 / 2 : ℝ) • (squareCorner e + squareCorner (e + 1)) ∈ _
      have key : squareCorner 0 = (0, 0) ∧ squareCorner 1 = (1, 0) ∧ squareCorner 2 = (1, 1) ∧
        squareCorner 3 = (0, 1) := ⟨rfl, rfl, rfl, rfl⟩
      obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
      all_goals
        simp only [show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
          show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl, key]
        norm_num [Prod.ext_iff]
    · refine ⟨2, ?_⟩
      show (membraneVertex _ _ squareCorner (membraneFan _ _ (Sum.inr (Sum.inr u)) j) 2).1 ∈ _
      rw [membraneVertex_membraneFan]
      show (fanCentre PlaneWeb.empty squareCircle squareCorner (Sum.inr (Sum.inr u))).1 ∈ _
      norm_num [fanCentre, quadCentre, squareCorner, Prod.ext_iff, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  · obtain ⟨ε, -, fan, -, hfan⟩ := cup.lower_collar
    obtain ⟨⟨e, -⟩, -⟩ := hfan t k h
    exact e.elim0

/-- The thickened circle is one step after the circle. -/
theorem isSquareStep_thicken : IsSquareStep squareCircle thickCircle Witness.squareCorner where
  convex := isSquareStep_cup.convex
  step p q := by
    have h2 : thickCircle.netFlow p q = 2 * squareCircle.netFlow p q := by
      simp only [PlaneWeb.netFlow, mul_sub, Finset.mul_sum]
      simp [thickCircle, squareCircle]
      rfl
    rw [h2, squareCircle_netFlow]
    ring
  meet x y := by
    have key : ∀ e e' : Fin squareCircle.numEdges,
        (squareCircle.tail e = squareCircle.tail e' ∧ squareCircle.head e = squareCircle.head e') ∨
          segment ℝ (squareCircle.tail e) (squareCircle.head e) ∩
              segment ℝ (squareCircle.tail e') (squareCircle.head e') ⊆
            ({squareCircle.tail e, squareCircle.head e} : Set (ℝ × ℝ)) ∩
              {squareCircle.tail e', squareCircle.head e'} := fun e e' => by
      by_cases h : e = e'
      · exact .inl ⟨by rw [h], by rw [h]⟩
      · exact .inr (squareCircle.meet e e' h)
    rcases x with x | x <;> rcases y with y | y <;> exact key x y
  not_against x y := by
    rcases x with x | x <;> rcases y with y | y <;>
      exact isSquareStep_cup.not_against (.inr x) (.inr y)
  quad x := by
    rcases x with x | x <;> exact .inl ⟨x, rfl⟩
  valence p := by
    refine le_of_eq_of_le (congrArg Set.ncard (Set.ext fun q => ?_)) (isSquareStep_cup.valence p)
    constructor
    · rintro ⟨x | x, h⟩
      · exact ⟨.inr x, h⟩
      · exact ⟨.inr x, h⟩
    · rintro ⟨x | x, h⟩
      · exact x.elim0
      · exact ⟨.inl x, h⟩

/-- A foam from the circle of thickness one to that of thickness two, with a binding in the middle
of the slab: the bindings of a foam between webs need not lie in the boundary planes. -/
theorem exists_interior_binding :
    ∃ (W : FoamBetween squareCircle thickCircle) (s : Fin W.numTriangles × Fin 3),
      IsBinding W.vertex s ∧ (tail W.vertex s).2 = 1 / 2 ∧ (head W.vertex s).2 = 1 / 2 ∧
        W.thickness (W.toFoam.facet s.1) = 1 := by
  classical
  have h := isSquareStep_thicken
  let P := Witness.squareCorner
  let V := membraneVertex squareCircle thickCircle P
  let m : MembraneFanIndex squareCircle thickCircle := Sum.inr (Sum.inr ())
  let a : Fin squareCircle.numEdges := (0 : Fin 4)
  let b : Fin thickCircle.numEdges := (0 : Fin 4)
  refine ⟨FoamBetween.membrane h, rimSide squareCircle thickCircle m 0, ?_, ?_, ?_, ?_⟩
  · have hs : sidesAlong V (rimSide squareCircle thickCircle m 0) =
        {rimSide squareCircle thickCircle (.inl a) 2,
          rimSide squareCircle thickCircle (.inr (.inl b)) 2,
          rimSide squareCircle thickCircle m 0} := by
      ext x
      rw [mem_sidesAlong_middle h (p := P 0) (q := P 1) ⟨.inl a, rfl, rfl⟩ rfl]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have inj := squareCorner_injective
      constructor
      · rintro (⟨e, he, -, rfl⟩ | ⟨e, he, -, rfl⟩ | ⟨k, hk, rfl⟩)
        · exact .inl (by rw [show e = a from inj he])
        · exact .inr (.inl (by rw [show e = b from inj he]))
        · refine .inr (.inr ?_)
          rw [Sym2.eq_iff] at hk
          rcases hk with ⟨hk, -⟩ | ⟨hk, hk'⟩
          · rw [show k = 0 from inj hk]
          · exact absurd (inj hk') (by rw [show k = 1 from inj hk]; decide)
      · rintro (rfl | rfl | rfl)
        · exact .inl ⟨a, rfl, rfl, rfl⟩
        · exact .inr (.inl ⟨b, rfl, rfl, rfl⟩)
        · exact .inr (.inr ⟨0, rfl, rfl⟩)
    show (sidesAlong V (rimSide squareCircle thickCircle m 0)).card = 3
    rw [hs]
    refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
      exact fun e => by simpa [m] using (rimSide_injective e).1
  · show (tail V (rimSide squareCircle thickCircle m 0)).2 = 1 / 2
    rw [(ends_rimSide P m 0).1]
    rfl
  · show (head V (rimSide squareCircle thickCircle m 0)).2 = 1 / 2
    rw [(ends_rimSide P m 0).2.1]
    rfl
  · show membraneLabel squareCircle thickCircle (membraneFan squareCircle thickCircle m 0) = 1
    exact (membraneLabel_membraneFan _ _).trans rfl

/-- Two unit squares with a common side of thickness two, the other sides having thickness one: a
web with the two vertices `(1, 0)` and `(1, 1)`. -/
noncomputable def twoSquares : PlaneWeb where
  numEdges := 7
  tail := ![(0, 0), (1, 0), (1, 1), (0, 1), (1, 1), (2, 1), (2, 0)]
  head := ![(1, 0), (1, 1), (0, 1), (0, 0), (2, 1), (2, 0), (1, 0)]
  thickness := ![1, 2, 1, 1, 1, 1, 1]
  thickness_pos e := by fin_cases e <;> simp
  tail_ne_head e := by fin_cases e <;> simp [Prod.ext_iff]
  meet e e' h := by
    rintro ⟨x, y⟩ ⟨⟨a, b, ha, hb, hab, hx⟩, ⟨a', b', ha', hb', hab', hy⟩⟩
    fin_cases e <;> fin_cases e' <;>
      first
        | exact absurd rfl h
        | (simp [Prod.ext_iff] at hx hy ⊢
           constructor <;>
             first
               | (left; constructor <;> linarith)
               | (right; constructor <;> linarith))
        | (simp [Prod.ext_iff] at hx hy ⊢; exfalso; linarith)
  degree p hp := by
    simp only [Finset.card_filter, Fin.sum_univ_seven]
    rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> fin_cases e <;> simp [Prod.ext_iff]
  flow p := by
    simp only [Finset.sum_filter, Fin.sum_univ_seven]
    by_cases h0 : p = (0, 0)
    · subst h0; simp [Prod.ext_iff]
    by_cases h1 : p = (1, 0)
    · subst h1; simp [Prod.ext_iff]
    by_cases h2 : p = (1, 1)
    · subst h2; simp [Prod.ext_iff]
    by_cases h3 : p = (0, 1)
    · subst h3; simp [Prod.ext_iff]
    by_cases h4 : p = (2, 1)
    · subst h4; simp [Prod.ext_iff]
    by_cases h5 : p = (2, 0)
    · subst h5; simp [Prod.ext_iff]
    simp [Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5]

/-- The right square, taken clockwise. -/
def rightSquare : Fin 4 → ℝ × ℝ := ![(1, 0), (1, 1), (2, 1), (2, 0)]

/-- The web of two squares is one step after the left square, round the right one. -/
theorem isSquareStep_twoSquares : IsSquareStep squareCircle twoSquares rightSquare := by
  have hf : ∀ x, ∃ e, unionTail squareCircle twoSquares x = twoSquares.tail e ∧
      unionHead squareCircle twoSquares x = twoSquares.head e := by
    rintro (x | x)
    · change Fin 4 at x
      fin_cases x
      exacts [⟨(0 : Fin 7), rfl, rfl⟩, ⟨(1 : Fin 7), rfl, rfl⟩, ⟨(2 : Fin 7), rfl, rfl⟩,
        ⟨(3 : Fin 7), rfl, rfl⟩]
    · exact ⟨x, rfl, rfl⟩
  refine ⟨.inr fun j => ?_, fun p q => ?_, fun x y => ?_, fun x y => ?_, fun x => ?_, fun p => ?_⟩
  · fin_cases j <;> simp [det2, rightSquare]
  · have s7 : ∀ f : Fin twoSquares.numEdges → ℤ, ∑ e, f e =
        f (0 : Fin 7) + f (1 : Fin 7) + f (2 : Fin 7) + f (3 : Fin 7) + f (4 : Fin 7) +
          f (5 : Fin 7) + f (6 : Fin 7) := Fin.sum_univ_seven
    have s4 : ∀ f : Fin squareCircle.numEdges → ℤ, ∑ e, f e =
        f (0 : Fin 4) + f (1 : Fin 4) + f (2 : Fin 4) + f (3 : Fin 4) := Fin.sum_univ_four
    have hc : ∀ z : ℝ × ℝ, z = (0, 0) ∨ z = (1, 0) ∨ z = (1, 1) ∨ z = (0, 1) ∨ z = (2, 1) ∨
        z = (2, 0) ∨ (((0, 0) : ℝ × ℝ) ≠ z ∧ ((1, 0) : ℝ × ℝ) ≠ z ∧ ((1, 1) : ℝ × ℝ) ≠ z ∧
          ((0, 1) : ℝ × ℝ) ≠ z ∧ ((2, 1) : ℝ × ℝ) ≠ z ∧ ((2, 0) : ℝ × ℝ) ≠ z) := fun z => by
      simp only [ne_comm (b := z)]
      tauto
    simp only [PlaneWeb.netFlow, Finset.sum_filter, Finset.card_filter]
    rw [s7, s7, s4, s4]
    simp [squareCircle, twoSquares, Witness.squareCorner, rightSquare, Fin.sum_univ_four]
    rcases hc p with rfl | rfl | rfl | rfl | rfl | rfl | ⟨a1, a2, a3, a4, a5, a6⟩ <;>
      rcases hc q with rfl | rfl | rfl | rfl | rfl | rfl | ⟨b1, b2, b3, b4, b5, b6⟩ <;>
      simp [*, Prod.ext_iff]
  · obtain ⟨e, h1, h2⟩ := hf x
    obtain ⟨e', h1', h2'⟩ := hf y
    rw [h1, h2, h1', h2']
    by_cases h : e = e'
    · exact .inl ⟨by rw [h], by rw [h]⟩
    · exact .inr (twoSquares.meet e e' h)
  · obtain ⟨e, h1, h2⟩ := hf x
    obtain ⟨e', h1', h2'⟩ := hf y
    rw [h1, h2, h1', h2']
    fin_cases e <;> fin_cases e' <;> simp [twoSquares, Prod.ext_iff]
  · obtain ⟨e, h1, h2⟩ := hf x
    rw [h1, h2]
    have hull : convexHull ℝ (Set.range rightSquare) ⊆ {z | 1 ≤ z.1} :=
      convexHull_min (by rintro _ ⟨j, rfl⟩; fin_cases j <;> simp [rightSquare])
        (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear 1)
    fin_cases e
    · refine .inr ?_
      rintro ⟨x, y⟩ ⟨hz, a, b, ha, hb, hab, hx⟩
      have hx1 : 1 ≤ x := hull hz
      simp [twoSquares, Prod.ext_iff] at hx ⊢
      exact ⟨⟨0, by simp [rightSquare]; constructor <;> linarith⟩, .inr ⟨by linarith, by linarith⟩⟩
    · exact .inl ⟨0, rfl⟩
    · refine .inr ?_
      rintro ⟨x, y⟩ ⟨hz, a, b, ha, hb, hab, hx⟩
      have hx1 : 1 ≤ x := hull hz
      simp [twoSquares, Prod.ext_iff] at hx ⊢
      exact ⟨⟨1, by simp [rightSquare]; constructor <;> linarith⟩, .inl ⟨by linarith, by linarith⟩⟩
    · refine .inr ?_
      rintro ⟨x, y⟩ ⟨hz, a, b, ha, hb, hab, hx⟩
      have hx1 : 1 ≤ x := hull hz
      simp [twoSquares, Prod.ext_iff] at hx ⊢
      exfalso; linarith
    · exact .inl ⟨1, rfl⟩
    · exact .inl ⟨2, rfl⟩
    · exact .inl ⟨3, rfl⟩
  · classical
    by_cases hp : p ∈ Set.range twoSquares.tail ∪ Set.range twoSquares.head
    · let A := Finset.univ.filter fun e => twoSquares.tail e = p ∨ twoSquares.head e = p
      let other := fun e => if twoSquares.tail e = p then twoSquares.head e else twoSquares.tail e
      refine le_trans (Set.ncard_le_ncard (t := ↑(A.image other)) ?_ (Finset.finite_toSet _)) ?_
      · rintro q ⟨x, hx⟩
        obtain ⟨e, h1, h2⟩ := hf x
        rw [h1, h2] at hx
        refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨e, ?_, ?_⟩)
        · rcases hx with ⟨h, -⟩ | ⟨-, h⟩ <;> simp [A, h]
        · rcases hx with ⟨h, h'⟩ | ⟨h, h'⟩
          · exact (if_pos h).trans h'
          · exact (if_neg fun ht => twoSquares.tail_ne_head e (ht.trans h'.symm)).trans h
      · rw [Set.ncard_coe_finset]
        refine Finset.card_image_le.trans ?_
        have h := twoSquares.degree p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        show A.card ≤ 3
        rcases h with h | h <;> simp only [A] <;> omega
    · refine le_of_eq_of_le ((congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 ?_)).trans
        (Set.ncard_empty _)) (Nat.zero_le _)
      rintro q ⟨x, hx⟩
      obtain ⟨e, h1, h2⟩ := hf x
      rw [h1, h2] at hx
      rcases hx with ⟨h, -⟩ | ⟨-, h⟩
      · exact hp (.inl ⟨e, h⟩)
      · exact hp (.inr ⟨e, h⟩)

/-- A foam to a web with vertices has a binding over each of them: here the one over `(1, 0)`
runs up into the upper plane. -/
theorem exists_binding_to_plane :
    ∃ (W : FoamBetween squareCircle twoSquares) (s : Fin W.numTriangles × Fin 3),
      IsBinding W.vertex s ∧ tail W.vertex s = (((1, 0) : ℝ × ℝ), 1 / 2) ∧
        head W.vertex s = (((1, 0) : ℝ × ℝ), 1) := by
  classical
  have h := isSquareStep_twoSquares
  let p : ℝ × ℝ := (1, 0)
  let e : Fin twoSquares.numEdges := (1 : Fin 7)
  have ht : twoSquares.tail e = p := rfl
  have hA : (twoSquares.segmentsThrough p).card = 3 := by
    have s7 : ∀ f : Fin twoSquares.numEdges → ℕ, ∑ e, f e =
        f (0 : Fin 7) + f (1 : Fin 7) + f (2 : Fin 7) + f (3 : Fin 7) + f (4 : Fin 7) +
          f (5 : Fin 7) + f (6 : Fin 7) := Fin.sum_univ_seven
    simp only [PlaneWeb.segmentsThrough, Finset.card_filter]
    rw [s7]
    simp [twoSquares, p, Prod.ext_iff]
  refine ⟨FoamBetween.membrane h, upperVertical squareCircle twoSquares p e, ?_, ?_, ?_⟩
  · show (sidesAlong (membraneVertex squareCircle twoSquares rightSquare)
      (upperVertical squareCircle twoSquares p e)).card = 3
    have hinj : Function.Injective (upperVertical squareCircle twoSquares p) := fun a b hab =>
      Sum.inl_injective (Sum.inr_injective (rimSide_injective hab).1)
    rw [sidesAlong_upperVertical h (PlaneWeb.mem_segmentsThrough.2 (.inl ht)),
      Finset.card_image_of_injective _ hinj, hA]
  · show tail (membraneVertex squareCircle twoSquares rightSquare)
      (upperVertical squareCircle twoSquares p e) = (p, 1 / 2)
    rw [upperVertical, if_pos ht, (ends_rimSide rightSquare _ _).1]
    rfl
  · show head (membraneVertex squareCircle twoSquares rightSquare)
      (upperVertical squareCircle twoSquares p e) = (p, 1)
    rw [upperVertical, if_pos ht, (ends_rimSide rightSquare _ _).2.1]
    rfl

end GlFoam.SlabTest
