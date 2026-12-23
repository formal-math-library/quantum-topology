import Canon.Models.BipyramidSpines
import Canon.Models.TetrahedralCone
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic.Widening.CheckContinuity
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Vertices of the spines on either side of a 2–3 move

The butterfly of a tetrahedron is, near the centre, the cone over the edges of a tetrahedron, so
the centres of the tetrahedra of a bipyramid are vertices of the dual pieces.  A 2–3 move starts
from a polyhedron with two such vertices and ends in one with three.
-/

noncomputable section

open Set Topology Geometry.SimplicialComplex SpineModel SpinePointKinds

namespace SpineMoveVertices

section Tetrahedron

variable (B : AffineBasis (Fin 4) ℝ (Fin 3 → ℝ))

/-- The centre of a tetrahedron. -/
def centre : Fin 3 → ℝ :=
  (1 / 4 : ℝ) • (B 0 + B 1 + B 2 + B 3)

/-- The affine map sending the centre of each face to the opposite corner of the model. -/
def toModel (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (-3 : ℝ) • ∑ l, B.coord l v • tetrahedronCorner l

/-- The affine map inverse to `toModel`. -/
def fromModel (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  centre B - (1 / 12 : ℝ) • ∑ l, (∑ m, tetrahedronCorner l m * x m) • B l

theorem fromModel_toModel (v : Fin 3 → ℝ) : fromModel B (toModel B v) = v := by
  conv_rhs => rw [← B.linear_combination_coord_eq_self v]
  have h : ∑ l, B.coord l v = 1 := B.sum_coord_apply_eq_one v
  simp only [fromModel, toModel, centre, Fin.sum_univ_four, Fin.sum_univ_three] at h ⊢
  rw [show B.coord 3 v = 1 - B.coord 0 v - B.coord 1 v - B.coord 2 v by linarith]
  ext n
  simp [tetrahedronCorner]
  ring

theorem coord_corner (i l : Fin 4) : B.coord l (B i) = if l = i then 1 else 0 :=
  B.coord_apply l i

theorem coord_combination (v : Fin 3 → ℝ) (w : Fin 4 → ℝ) (hw : w 0 + w 1 + w 2 + w 3 = 1)
    (hv : v = w 0 • B 0 + w 1 • B 1 + w 2 • B 2 + w 3 • B 3) (l : Fin 4) : B.coord l v = w l := by
  have := B.coord_apply_combination_of_mem (s := Finset.univ) (Finset.mem_univ l) (w := w)
    (by simpa [Fin.sum_univ_four] using hw)
  rwa [Finset.univ.affineCombination_eq_linear_combination _ _ (by simpa [Fin.sum_univ_four] using hw),
    Fin.sum_univ_four, ← hv] at this

theorem toModel_combination (v : Fin 3 → ℝ) (w : Fin 4 → ℝ) (hw : w 0 + w 1 + w 2 + w 3 = 1)
    (hv : v = w 0 • B 0 + w 1 • B 1 + w 2 • B 2 + w 3 • B 3) :
    toModel B v = (-3 : ℝ) • ∑ l, w l • tetrahedronCorner l := by
  simp [toModel, coord_combination B v w hw hv]

theorem continuous_toModel : Continuous (toModel B) := by
  have : ∀ l, Continuous (B.coord l) := fun l => (B.coord l).continuous_of_finiteDimensional
  unfold toModel
  fun_prop

theorem continuous_fromModel : Continuous (fromModel B) := by
  unfold fromModel
  fun_prop

theorem fromModel_zero : fromModel B 0 = centre B := by
  simp [fromModel]

theorem toModel_combo {c d : ℝ} (hcd : c + d = 1) (u u' : Fin 3 → ℝ) :
    toModel B (c • u + d • u') = c • toModel B u + d • toModel B u' := by
  simp only [toModel, Convex.combo_affine_apply hcd, smul_eq_mul, Fin.sum_univ_four]
  module

theorem toModel_corner (l : Fin 4) : toModel B (B l) = (-3 : ℝ) • tetrahedronCorner l := by
  simp [toModel, coord_corner, ite_smul]

theorem toModel_centre : toModel B (centre B) = 0 := by
  rw [toModel_combination B (centre B) (fun _ => 1 / 4) (by norm_num)
    (by simp [centre, smul_add])]
  simp only [Fin.sum_univ_four]
  ext n
  fin_cases n <;> norm_num [tetrahedronCorner, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons, Matrix.vecHead, Matrix.vecTail]

theorem dot_corner (l p : Fin 4) :
    ∑ m, tetrahedronCorner l m * tetrahedronCorner p m = if l = p then 3 else -1 := by
  fin_cases l <;> fin_cases p <;> norm_num [Fin.sum_univ_three, tetrahedronCorner,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
    Matrix.vecHead, Matrix.vecTail]

theorem fromModel_sheet (p q : Fin 4) (a b : ℝ) :
    fromModel B (a • tetrahedronCorner p + b • tetrahedronCorner q) =
      centre B + (a / 3) • (centre B - B p) + (b / 3) • (centre B - B q) := by
  have h : ∀ l, ∑ m, tetrahedronCorner l m *
      (a • tetrahedronCorner p + b • tetrahedronCorner q) m =
      a * (if l = p then 3 else -1) + b * (if l = q then 3 else -1) := fun l => by
    rw [← dot_corner l p, ← dot_corner l q, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by simp [mul_add]; ring
  have e : ∀ p : Fin 4, ∑ l, (if l = p then (3 : ℝ) else -1) • B l =
      (4 : ℝ) • B p - ∑ l, B l := fun p => by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    fin_cases p <;> simp <;> module
  simp only [fromModel, h, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, e,
    centre, Fin.sum_univ_four]
  module

theorem sum_distinct {i j k l : Fin 4} (h : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) :
    B i + B j + B k + B l = B 0 + B 1 + B 2 + B 3 := by
  have hu : (Finset.univ : Finset (Fin 4)) = {i, j, k, l} := by
    revert h i j k l; decide
  rw [← Fin.sum_univ_four (f := fun m => B m), hu]
  simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, add_assoc]

theorem mem_butterfly_of_triangle {e : Fin 4 → Fin 3 → ℝ} {i j k : Fin 4} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) {s r m : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hsum : s + r + m = 1) :
    s • ((1 / 4 : ℝ) • (e 0 + e 1 + e 2 + e 3)) + r • ((1 / 3 : ℝ) • (e i + e j + e k)) +
      m • ((1 / 2 : ℝ) • (e i + e j)) ∈ butterfly e := by
  simp only [butterfly, mem_iUnion]
  refine ⟨i, j, k, ⟨hij, hik, hjk⟩, ?_⟩
  have := (convex_convexHull ℝ ({(1 / 4 : ℝ) • (e 0 + e 1 + e 2 + e 3),
    (1 / 3 : ℝ) • (e i + e j + e k), (1 / 2 : ℝ) • (e i + e j)} : Set (Fin 3 → ℝ))).sum_mem
      (t := Finset.univ (α := Fin 3)) (w := ![s, r, m])
      (z := ![(1 / 4 : ℝ) • (e 0 + e 1 + e 2 + e 3), (1 / 3 : ℝ) • (e i + e j + e k),
        (1 / 2 : ℝ) • (e i + e j)])
      (fun l _ => by fin_cases l <;> simpa)
      (by simpa [Fin.sum_univ_three] using hsum)
      (fun l _ => subset_convexHull ℝ _ (by fin_cases l <;> simp))
  simpa [Fin.sum_univ_three] using this

theorem fromModel_mem_butterfly {x : Fin 3 → ℝ} (hx : x ∈ vertexCone) :
    fromModel B x ∈ butterfly B := by
  rw [TetrahedralCone.vertexCone_eq] at hx
  obtain ⟨⟨p, q, hpq, a, b, ha, hb, rfl⟩, hn⟩ := hx
  rw [mem_closedBall_zero_iff, TetrahedralCone.norm_combination hpq ha hb] at hn
  obtain ⟨i, j, hip, hiq, hjp, hjq, hij⟩ :
      ∃ i j, i ≠ p ∧ i ≠ q ∧ j ≠ p ∧ j ≠ q ∧ i ≠ j := by
    clear hn ha hb; revert hpq p q; decide
  have hs := sum_distinct B ⟨hij, hip, hiq, hjp, hjq, hpq⟩
  rw [fromModel_sheet]
  rcases le_total b a with hab | hab
  · have := mem_butterfly_of_triangle (e := B) hij hiq hjq (s := 1 - (a - b) - 2 * b / 3)
      (r := a - b) (m := 2 * b / 3) (by linarith) (by linarith) (by linarith) (by ring)
    convert this using 1
    simp only [centre, ← hs]
    module
  · have := mem_butterfly_of_triangle (e := B) hij hip hjp (s := 1 - (b - a) - 2 * a / 3)
      (r := b - a) (m := 2 * a / 3) (by linarith) (by linarith) (by linarith) (by ring)
    convert this using 1
    simp only [centre, ← hs]
    module

theorem toModel_mem_space {v : Fin 3 → ℝ} (hv : v ∈ butterfly B) :
    toModel B v ∈ TetrahedralCone.space := by
  simp only [butterfly, mem_iUnion] at hv
  obtain ⟨i, j, k, ⟨hij, hik, hjk⟩, hv⟩ := hv
  obtain ⟨l, hli, hlj, hlk⟩ : ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
    clear hv v; revert hij hik hjk i j k; decide
  have hs := sum_distinct B ⟨hij, hik, hli.symm, hjk, hlj.symm, hlk.symm⟩
  refine convexHull_min (t := {v | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    toModel B v = a • tetrahedronCorner l + b • tetrahedronCorner k}) ?_ ?_ hv |>.elim
    fun a ⟨b, ha, hb, h⟩ => ⟨l, k, hlk, a, b, ha, hb, h⟩
  · simp only [insert_subset_iff, singleton_subset_iff]
    refine ⟨⟨0, 0, le_rfl, le_rfl, ?_⟩, ⟨1, 0, zero_le_one, le_rfl, ?_⟩,
      ⟨3 / 2, 3 / 2, by norm_num, by norm_num, ?_⟩⟩
    · simpa [centre] using toModel_centre B
    · rw [show (1 / 3 : ℝ) • (B i + B j + B k) = (4 / 3 : ℝ) • centre B + (-1 / 3 : ℝ) • B l from
        by simp only [centre, ← hs]; module,
        toModel_combo B (by norm_num), toModel_centre, toModel_corner]
      module
    · rw [show (1 / 2 : ℝ) • (B i + B j) = (2 : ℝ) • centre B + (-1 : ℝ) •
          ((1 / 2 : ℝ) • B k + (1 / 2 : ℝ) • B l) from by simp only [centre, ← hs]; module,
        toModel_combo B (by norm_num), toModel_combo B (by norm_num), toModel_centre,
        toModel_corner, toModel_corner]
      module
  · rintro u ⟨a, b, ha, hb, hu⟩ u' ⟨a', b', ha', hb', hu'⟩ c d hc hd hcd
    refine ⟨c * a + d * a', c * b + d * b', by positivity, by positivity, ?_⟩
    rw [toModel_combo B hcd, hu, hu']
    module

theorem toModel_fromModel {x : Fin 3 → ℝ} (hx : x ∈ TetrahedralCone.space) :
    toModel B (fromModel B x) = x := by
  obtain ⟨p, q, -, a, b, -, -, rfl⟩ := hx
  rw [fromModel_sheet, show centre B + (a / 3) • (centre B - B p) + (b / 3) • (centre B - B q) =
      (1 / 2 : ℝ) • ((1 + 2 * a / 3) • centre B + (-(2 * a / 3)) • B p) +
        (1 / 2 : ℝ) • ((1 + 2 * b / 3) • centre B + (-(2 * b / 3)) • B q) from by module,
    toModel_combo B (by norm_num), toModel_combo B (by ring), toModel_combo B (by ring),
    toModel_centre, toModel_corner, toModel_corner]
  module

/-- In a set made of the butterfly and a closed set off the centre, the centre is a vertex. -/
theorem centre_mem_spineVertices {S C : Set (Fin 3 → ℝ)} (hC : IsClosed C) (hcC : centre B ∉ C)
    (hS : butterfly B ⊆ S) (hSC : S ⊆ butterfly B ∪ C) :
    ∃ h : centre B ∈ S, (⟨centre B, h⟩ : S) ∈ spineVertices S := by
  have hm := TetrahedralCone.isConeModel_vertexCone
  have hc : centre B ∈ S :=
    fromModel_zero B ▸ hS (fromModel_mem_butterfly B hm.zero_mem)
  refine ⟨hc, kind_of_map hm (fun x => ⟨fromModel B x, hS (fromModel_mem_butterfly B x.2)⟩)
    (((continuous_fromModel B).comp continuous_subtype_val).subtype_mk _) ?_
    (Subtype.ext (fromModel_zero B)) ?_⟩
  · intro x y h
    have := congrArg (toModel B) (congrArg Subtype.val h)
    rwa [toModel_fromModel B (TetrahedralCone.vertexCone_eq.subset x.2).1,
      toModel_fromModel B (TetrahedralCone.vertexCone_eq.subset y.2).1, SetCoe.ext_iff] at this
  · refine Filter.mem_of_superset ((((Metric.isOpen_ball (x := (0 : Fin 3 → ℝ))
      (ε := 1)).preimage (continuous_toModel B)).inter hC.isOpen_compl).preimage
        continuous_subtype_val |>.mem_nhds
      (show (⟨centre B, hc⟩ : S) ∈ _ from ⟨by simp [toModel_centre B], hcC⟩)) ?_
    rintro ⟨v, hv⟩ ⟨hball, hvC⟩
    have hx := toModel_mem_space B ((hSC hv).resolve_right hvC)
    exact ⟨⟨toModel B v, TetrahedralCone.vertexCone_eq.symm.subset
      ⟨hx, Metric.ball_subset_closedBall hball⟩⟩, Subtype.ext (fromModel_toModel B v)⟩

theorem butterfly_subset_hull : butterfly B ⊆ convexHull ℝ (range B) := by
  intro v hv
  simp only [butterfly, mem_iUnion] at hv
  obtain ⟨i, j, k, -, hv⟩ := hv
  refine convexHull_min ?_ (convex_convexHull ℝ _) hv
  have h : ∀ w : Fin 4 → ℝ, (∀ l, 0 ≤ w l) → w 0 + w 1 + w 2 + w 3 = 1 →
      w 0 • B 0 + w 1 • B 1 + w 2 • B 2 + w 3 • B 3 ∈ convexHull ℝ (range B) := fun w h0 h1 => by
    have := (convex_convexHull ℝ (range B)).sum_mem (t := Finset.univ) (w := w) (z := B)
      (fun l _ => h0 l) (by simpa [Fin.sum_univ_four] using h1)
      (fun l _ => subset_convexHull ℝ _ (mem_range_self l))
    simpa [Fin.sum_univ_four] using this
  simp only [insert_subset_iff, singleton_subset_iff]
  refine ⟨?_, ?_, ?_⟩
  · simpa [smul_add] using h (fun _ => 1 / 4) (fun _ => by norm_num) (by norm_num)
  · have := (convex_convexHull ℝ (range B)).sum_mem (t := Finset.univ (α := Fin 3))
      (w := fun _ => (1 / 3 : ℝ)) (z := ![B i, B j, B k]) (fun l _ => by norm_num) (by norm_num)
      (fun l _ => by fin_cases l <;> exact subset_convexHull ℝ _ (mem_range_self _))
    simpa [Fin.sum_univ_three, smul_add] using this
  · have := (convex_convexHull ℝ (range B)).sum_mem (t := Finset.univ (α := Fin 2))
      (w := fun _ => (1 / 2 : ℝ)) (z := ![B i, B j]) (fun l _ => by norm_num) (by norm_num)
      (fun l _ => by fin_cases l <;> exact subset_convexHull ℝ _ (mem_range_self _))
    simpa [Fin.sum_univ_two, smul_add] using this

theorem centre_mem_interior : centre B ∈ interior (convexHull ℝ (range B)) := by
  rw [B.interior_convexHull]
  intro l
  rw [coord_combination B (centre B) (fun _ => 1 / 4) (by norm_num) (by simp [centre, smul_add])]
  norm_num

end Tetrahedron

section Bipyramid

variable (b : Bipyramid)

theorem weights_eq_zero {w : Fin 4 → ℝ} (h0 : w 0 + w 1 + w 2 + w 3 = 0)
    (h : w 0 • b.p + w 1 • b.a + w 2 • b.c + w 3 • b.d = 0) : ∀ i, w i = 0 := fun i =>
  affineIndependent_iff.1 b.affineIndependent Finset.univ w
    (by simpa [Fin.sum_univ_four] using h0) (by simpa [Fin.sum_univ_four] using h) i
    (Finset.mem_univ i)

/-- The corners of a tetrahedron, as a basis. -/
def basisOf (e : Fin 4 → Fin 3 → ℝ) (h : AffineIndependent ℝ e) :
    AffineBasis (Fin 4) ℝ (Fin 3 → ℝ) :=
  ⟨e, h, h.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩

theorem affineIndependent_lower : AffineIndependent ℝ ![b.q, b.a, b.c, b.d] := by
  obtain ⟨t, α, β, γ, ht, ht', -, -, -, hsum, heq⟩ := b.crosses
  refine affineIndependent_iff.2 fun s w hw0 hw i hi => ?_
  classical
  let u : Fin 4 → ℝ := fun i => if i ∈ s then w i else 0
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have : ∑ i, u i = 0 := by simpa [u, Finset.sum_ite_mem] using hw0
    simpa [Fin.sum_univ_four] using this
  have hv : u 0 • b.q + u 1 • b.a + u 2 • b.c + u 3 • b.d = 0 := by
    have : ∑ i, u i • (![b.q, b.a, b.c, b.d] i) = 0 := by
      simpa [u, ite_smul, Finset.sum_ite_mem] using hw
    simpa [Fin.sum_univ_four] using this
  have hz := weights_eq_zero b
    (w := ![-(1 - t) * u 0, t * u 1 + α * u 0, t * u 2 + β * u 0, t * u 3 + γ * u 0])
    (by simp; linear_combination t * hs + u 0 * hsum)
    (by simp; linear_combination (norm := module) t • hv - u 0 • heq)
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  simp at h0 h1 h2 h3
  have : u 0 = 0 := h0.resolve_left (by linarith)
  have : u i = 0 := by
    simp [this, ht.ne'] at h1 h2 h3
    fin_cases i <;> simp [*]
  simpa [u, hi] using this

theorem affineIndependent_side : AffineIndependent ℝ ![b.p, b.q, b.a, b.c] := by
  obtain ⟨t, α, β, γ, ht, -, -, -, hγ, hsum, heq⟩ := b.crosses
  refine affineIndependent_iff.2 fun s w hw0 hw i hi => ?_
  classical
  let u : Fin 4 → ℝ := fun i => if i ∈ s then w i else 0
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have : ∑ i, u i = 0 := by simpa [u, Finset.sum_ite_mem] using hw0
    simpa [Fin.sum_univ_four] using this
  have hv : u 0 • b.p + u 1 • b.q + u 2 • b.a + u 3 • b.c = 0 := by
    have : ∑ i, u i • (![b.p, b.q, b.a, b.c] i) = 0 := by
      simpa [u, ite_smul, Finset.sum_ite_mem] using hw
    simpa [Fin.sum_univ_four] using this
  have hz := weights_eq_zero b
    (w := ![t * u 0 - (1 - t) * u 1, t * u 2 + α * u 1, t * u 3 + β * u 1, γ * u 1])
    (by simp; linear_combination t * hs + u 1 * hsum)
    (by simp; linear_combination (norm := module) t • hv - u 1 • heq)
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  simp [hγ.ne'] at h0 h1 h2 h3
  have : u i = 0 := by
    simp [h3, ht.ne'] at h0 h1 h2
    fin_cases i <;> simp [*]
  simpa [u, hi] using this

/-- The bipyramid with the middle corners moved round once. -/
def rotate : Bipyramid where
  a := b.c
  c := b.d
  d := b.a
  p := b.p
  q := b.q
  affineIndependent := by
    refine affineIndependent_iff.2 fun s w hw0 hw i hi => ?_
    classical
    let u : Fin 4 → ℝ := fun i => if i ∈ s then w i else 0
    have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
      have : ∑ i, u i = 0 := by simpa [u, Finset.sum_ite_mem] using hw0
      simpa [Fin.sum_univ_four] using this
    have hv : u 0 • b.p + u 1 • b.c + u 2 • b.d + u 3 • b.a = 0 := by
      have : ∑ i, u i • (![b.p, b.c, b.d, b.a] i) = 0 := by
        simpa [u, ite_smul, Finset.sum_ite_mem] using hw
      simpa [Fin.sum_univ_four] using this
    have hz := weights_eq_zero b (w := ![u 0, u 3, u 1, u 2]) (by simp; linarith)
      (by simp; linear_combination (norm := module) hv)
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    have h3 := hz 3
    simp at h0 h1 h2 h3
    have : u i = 0 := by fin_cases i <;> simp [*]
    simpa [u, hi] using this
  crosses := by
    obtain ⟨t, α, β, γ, ht, ht', hα, hβ, hγ, hsum, heq⟩ := b.crosses
    exact ⟨t, β, γ, α, ht, ht', hβ, hγ, hα, by linarith, heq.trans (by abel)⟩

theorem solid_rotate : (rotate b).solid = b.solid := by
  change convexHull ℝ {b.c, b.d, b.a, b.p, b.q} = convexHull ℝ {b.a, b.c, b.d, b.p, b.q}
  refine congrArg _ ?_
  ext v
  simp
  tauto

theorem dualThree_rotate : (rotate b).dualThree = b.dualThree := by
  simp only [Bipyramid.dualThree, rotate]
  rw [union_right_comm, union_comm]
  ext v
  simp
  tauto

theorem isClosed_butterfly (e : Fin 4 → Fin 3 → ℝ) : IsClosed (butterfly e) :=
  isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
    isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
      ((toFinite _).isCompact_convexHull (𝕜 := ℝ)).isClosed

/-- An affine function bounded above at the corners is so on the butterfly. -/
theorem le_of_mem_butterfly (φ : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) {e : Fin 4 → Fin 3 → ℝ}
    (h : AffineIndependent ℝ e) {r : ℝ} (he : ∀ i, φ (e i) ≤ r) :
    ∀ v ∈ butterfly e, φ v ≤ r := fun _ hv =>
  convexHull_min (t := φ ⁻¹' Iic r) (range_subset_iff.2 he) ((convex_Iic r).affine_preimage φ)
    (butterfly_subset_hull (basisOf e h) hv)

theorem exists_vertices_dualTwo : ∃ x y : b.dualTwo, x ≠ y ∧
    x ∈ spineVertices b.dualTwo ∧ y ∈ spineVertices b.dualTwo ∧
      (x : Fin 3 → ℝ) ∈ interior b.solid ∧ (y : Fin 3 → ℝ) ∈ interior b.solid := by
  let B := basisOf _ b.affineIndependent
  let B' := basisOf _ (affineIndependent_lower b)
  let φ := B.coord 0
  have hb : ∀ i, B i = ![b.p, b.a, b.c, b.d] i := fun i => rfl
  have hb' : ∀ i, B' i = ![b.q, b.a, b.c, b.d] i := fun i => rfl
  have hp : φ b.p = 1 := B.coord_apply_eq 0
  have ha : φ b.a = 0 := B.coord_apply_ne (i := 0) (j := 1) (by decide)
  have hc : φ b.c = 0 := B.coord_apply_ne (i := 0) (j := 2) (by decide)
  have hd : φ b.d = 0 := B.coord_apply_ne (i := 0) (j := 3) (by decide)
  have lin : ∀ v, φ v = φ.linear v + φ 0 := fun v => by simpa using φ.map_vadd 0 v
  have hq : φ b.q < 0 := by
    obtain ⟨t, α, β, γ, ht, ht', -, -, -, hsum, heq⟩ := b.crosses
    have := congrArg φ.linear heq
    simp only [map_add, map_smul, smul_eq_mul] at this
    rw [lin] at hp ha hc hd ⊢
    have h : t * (φ.linear b.q + φ 0) = t - 1 := by
      linear_combination this - (1 - t) * hp + α * ha + β * hc + γ * hd - φ 0 * hsum
    nlinarith
  have hB : φ (centre B) = 1 / 4 := coord_combination B _ (fun _ => 1 / 4) (by norm_num)
    (by simp [centre, smul_add]) 0
  have hB' : φ (centre B') < 0 := by
    rw [centre, hb', hb', hb', hb', lin]
    simp only [map_smul, map_add, smul_eq_mul, Matrix.cons_val]
    rw [lin] at ha hc hd hq
    linarith
  have hn : centre B ∉ butterfly B' := fun h => by
    have := le_of_mem_butterfly φ (affineIndependent_lower b) (r := 0)
      (fun i => by fin_cases i <;> simp [ha, hc, hd, hq.le]) _ h
    linarith
  have hn' : centre B' ∉ butterfly B := fun h => by
    have := le_of_mem_butterfly (-φ) b.affineIndependent (r := 0)
      (fun i => by fin_cases i <;> simp [hp, ha, hc, hd]) _ h
    simp only [AffineMap.coe_neg, Pi.neg_apply] at this
    linarith
  obtain ⟨hx, hx'⟩ := centre_mem_spineVertices B (S := b.dualTwo) (isClosed_butterfly B') hn
    subset_union_left Subset.rfl
  obtain ⟨hy, hy'⟩ := centre_mem_spineVertices B' (S := b.dualTwo) (isClosed_butterfly B) hn'
    subset_union_right (union_comm _ _).subset
  refine ⟨⟨_, hx⟩, ⟨_, hy⟩, fun h => ?_, hx', hy',
    interior_mono (convexHull_mono (range_subset_iff.2 ?_)) (centre_mem_interior B),
    interior_mono (convexHull_mono (range_subset_iff.2 ?_)) (centre_mem_interior B')⟩
  · have := congrArg φ (congrArg Subtype.val h)
    linarith
  all_goals intro i; fin_cases i <;> simp [hb, hb']

theorem exists_centre_dualThree : ∃ x : b.dualThree, x ∈ spineVertices b.dualThree ∧
    (x : Fin 3 → ℝ) ∈ interior b.solid ∧
      (x : Fin 3 → ℝ) = (1 / 4 : ℝ) • (b.p + b.q + b.a + b.c) ∧
        (x : Fin 3 → ℝ) ∉ butterfly ![b.p, b.q, b.c, b.d] ∧
          (x : Fin 3 → ℝ) ∉ butterfly ![b.p, b.q, b.d, b.a] := by
  let B := basisOf _ (affineIndependent_side b)
  have hb : ∀ i, B i = ![b.p, b.q, b.a, b.c] i := fun i => rfl
  have hB : ∀ l, B.coord l (centre B) = 1 / 4 := coord_combination B _ (fun _ => 1 / 4)
    (by norm_num) (by simp [centre, smul_add])
  have hd : B.coord 2 b.d < 0 ∧ B.coord 3 b.d < 0 := by
    obtain ⟨t, α, β, γ, -, -, hα, hβ, hγ, hsum, heq⟩ := b.crosses
    have key : b.d = ((1 - t) / γ) • B 0 + (t / γ) • B 1 + (-α / γ) • B 2 + (-β / γ) • B 3 := by
      simp only [hb, Matrix.cons_val]
      linear_combination (norm := skip) (-(1 : ℝ) / γ) • heq
      match_scalars <;> field_simp <;> ring
    have h := coord_combination B b.d ![(1 - t) / γ, t / γ, -α / γ, -β / γ]
      (by simp; field_simp; linarith) (by simpa using key)
    rw [h, h]
    simp only [Matrix.cons_val]
    exact ⟨div_neg_of_neg_of_pos (by linarith) hγ, div_neg_of_neg_of_pos (by linarith) hγ⟩
  have zero : ∀ l m : Fin 4, m ≠ l → B.coord l (![b.p, b.q, b.a, b.c] m) = 0 := fun l m h =>
    B.coord_apply_ne (i := l) (j := m) h.symm
  have hp : B.coord 2 b.p = 0 ∧ B.coord 3 b.p = 0 :=
    ⟨zero 2 0 (by decide), zero 3 0 (by decide)⟩
  have hq : B.coord 2 b.q = 0 ∧ B.coord 3 b.q = 0 :=
    ⟨zero 2 1 (by decide), zero 3 1 (by decide)⟩
  have hc : B.coord 2 b.c = 0 := zero 2 3 (by decide)
  have ha : B.coord 3 b.a = 0 := zero 3 2 (by decide)
  have i1 : AffineIndependent ℝ ![b.p, b.q, b.c, b.d] := affineIndependent_side (rotate b)
  have i2 : AffineIndependent ℝ ![b.p, b.q, b.d, b.a] :=
    affineIndependent_side (rotate (rotate b))
  have n1 : centre B ∉ butterfly ![b.p, b.q, b.c, b.d] := fun h => by
    have := le_of_mem_butterfly (B.coord 2) i1 (r := 0)
      (fun i => by fin_cases i <;> simp [hp.1, hq.1, hc, hd.1.le]) _ h
    linarith [hB 2]
  have n2 : centre B ∉ butterfly ![b.p, b.q, b.d, b.a] := fun h => by
    have := le_of_mem_butterfly (B.coord 3) i2 (r := 0)
      (fun i => by fin_cases i <;> simp [hp.2, hq.2, ha, hd.2.le]) _ h
    linarith [hB 3]
  obtain ⟨hx, hx'⟩ := centre_mem_spineVertices B (S := b.dualThree)
    ((isClosed_butterfly ![b.p, b.q, b.c, b.d]).union (isClosed_butterfly ![b.p, b.q, b.d, b.a]))
    (fun h => h.elim n1 n2) (subset_union_left.trans subset_union_left)
    (union_assoc _ _ _).subset
  refine ⟨⟨_, hx⟩, hx', interior_mono (convexHull_mono (range_subset_iff.2 fun i => ?_))
    (centre_mem_interior B), by simp [centre, hb], n1, n2⟩
  fin_cases i <;> simp [hb]

theorem exists_vertices_dualThree : ∃ x : Fin 3 → b.dualThree, Function.Injective x ∧
    ∀ i, x i ∈ spineVertices b.dualThree ∧ (x i : Fin 3 → ℝ) ∈ interior b.solid := by
  obtain ⟨x, hx, hxi, hxe, hxn, hxn'⟩ := exists_centre_dualThree b
  obtain ⟨y, hy, hyi, hye, hyn, hyn'⟩ := exists_centre_dualThree (rotate b)
  obtain ⟨z, hz, hzi, hze, hzn, hzn'⟩ := exists_centre_dualThree (rotate (rotate b))
  have mem : ∀ (b : Bipyramid),
      (1 / 4 : ℝ) • (b.p + b.q + b.a + b.c) ∈ butterfly ![b.p, b.q, b.a, b.c] := fun b =>
    mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨2, mem_iUnion.2
      ⟨⟨by decide, by decide, by decide⟩, subset_convexHull ℝ _ (by simp)⟩⟩⟩⟩
  have move : ∀ {S T : Set (Fin 3 → ℝ)}, S = T → ∀ v : S, v ∈ spineVertices S →
      ∃ u : T, (u : Fin 3 → ℝ) = v ∧ u ∈ spineVertices T := by
    rintro S T rfl v hv
    exact ⟨v, rfl, hv⟩
  obtain ⟨y', hy', hyv⟩ := move (dualThree_rotate b) y hy
  obtain ⟨z', hz', hzv⟩ := move ((dualThree_rotate (rotate b)).trans (dualThree_rotate b)) z hz
  have xy : x ≠ y' := fun h => hxn (by rw [h, hy', hye]; exact mem (rotate b))
  have xz : x ≠ z' := fun h => hxn' (by rw [h, hz', hze]; exact mem (rotate (rotate b)))
  have yz : y' ≠ z' := fun h =>
    hyn (by rw [← hy', h, hz', hze]; exact mem (rotate (rotate b)))
  refine ⟨![x, y', z'], fun i j h => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact absurd h xy
      | exact absurd h.symm xy
      | exact absurd h xz
      | exact absurd h.symm xz
      | exact absurd h yz
      | exact absurd h.symm yz
  · fin_cases i
    · exact ⟨hx, hxi⟩
    · refine ⟨hyv, ?_⟩
      show (y' : Fin 3 → ℝ) ∈ interior b.solid
      rw [hy', ← solid_rotate b]
      exact hyi
    · refine ⟨hzv, ?_⟩
      show (z' : Fin 3 → ℝ) ∈ interior b.solid
      rw [hz', ← solid_rotate b, ← solid_rotate (rotate b)]
      exact hzi

end Bipyramid

section Move

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem continuousOn_of_isPLEmbeddingOn {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {X : Set G} {f : G → H}
    (hf : IsPLEmbeddingOn X f) : IsCompact X ∧ ContinuousOn f X := by
  obtain ⟨-, T, rfl, hPL⟩ := hf
  exact ⟨isCompact_space_of_finite_faces hPL.1,
    continuousOn_iff_continuous_domRestrict.2 hPL.continuous⟩

/-- An embedded piece open off the boundary carries its inner vertices to vertices. -/
theorem image_mem_spineVertices {B Q : Set (Fin 3 → ℝ)} {S : Set E} {f : (Fin 3 → ℝ) → E}
    (hf : IsPLEmbeddingOn Q f) (hfS : f '' Q ⊆ S)
    (ho : IsOpen ((↑) ⁻¹' (f '' (Q \ frontier B)) : Set S)) {x : Q} (hx : x ∈ spineVertices Q)
    (hxB : (x : Fin 3 → ℝ) ∈ interior B) :
    (⟨f x, hfS ⟨x, x.2, rfl⟩⟩ : S) ∈ spineVertices S := by
  have hm := TetrahedralCone.isConeModel_vertexCone
  obtain ⟨hc, hcont⟩ := continuousOn_of_isPLEmbeddingOn hf
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hc
  let ι : ↥(Q \ frontier B) → Q := fun v => ⟨v, v.2.1⟩
  have hι : IsOpenEmbedding ι := by
    refine ⟨Topology.IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      Topology.IsEmbedding.subtypeVal, ?_⟩
    convert (isClosed_frontier (s := B)).isOpen_compl.preimage
      (continuous_subtype_val (p := (· ∈ Q))) using 1
    ext v
    exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2.2, fun h => ⟨⟨v, v.2, h⟩, rfl⟩⟩
  let e : ↥(Q \ frontier B) → S := fun v => ⟨f v, hfS ⟨v, v.2.1, rfl⟩⟩
  have he : IsOpenEmbedding e := by
    refine ⟨?_, ?_⟩
    · have h : IsClosedEmbedding fun v : Q => (⟨f v, hfS ⟨v, v.2, rfl⟩⟩ : S) :=
        (hcont.domRestrict.subtype_mk _).isClosedEmbedding fun v w h =>
          Subtype.ext (hf.1 v.2 w.2 (congrArg Subtype.val h))
      exact h.isEmbedding.comp hι.isEmbedding
    · convert ho using 1
      ext v
      exact ⟨fun ⟨w, hw⟩ => hw ▸ ⟨w, w.2, rfl⟩, fun ⟨w, hw, h⟩ => ⟨⟨w, hw⟩, Subtype.ext h⟩⟩
  let v : ↥(Q \ frontier B) := ⟨x, x.2, disjoint_interior_frontier.notMem_of_mem_left hxB⟩
  exact (kind_openEmbedding_iff he hm v).2 ((kind_openEmbedding_iff hι hm v).1 hx)

/-- After the exchange the piece glued in is open off the boundary. -/
theorem isOpen_glued {B Q Q' : Set (Fin 3 → ℝ)} {P : Geometry.SimplicialComplex ℝ E}
    {P' : Geometry.SimplicialComplex ℝ F} {f : (Fin 3 → ℝ) → E} {g : (Fin 3 → ℝ) → F}
    {h : E → F} (hg : IsPLEmbeddingOn Q' g)
    (hh : IsPLEmbeddingOn (P.space \ f '' (Q \ frontier B)) h)
    (hu : g '' Q' ∪ h '' (P.space \ f '' (Q \ frontier B)) = P'.space)
    (hi : g '' Q' ∩ h '' (P.space \ f '' (Q \ frontier B)) = g '' (Q' ∩ frontier B)) :
    IsOpen ((↑) ⁻¹' (g '' (Q' \ frontier B)) : Set P'.space) := by
  obtain ⟨hc, hcont⟩ := continuousOn_of_isPLEmbeddingOn hh
  convert (hc.image_of_continuousOn hcont).isClosed.isOpen_compl.preimage
    (continuous_subtype_val (p := (· ∈ P'.space))) using 1
  ext ⟨v, hv⟩
  constructor
  · rintro ⟨w, ⟨hw, hwB⟩, rfl⟩ h'
    obtain ⟨w', ⟨hw', hwB'⟩, he⟩ := hi.subset ⟨⟨w, hw, rfl⟩, h'⟩
    exact hwB (hg.1 hw' hw he ▸ hwB')
  · intro h'
    obtain ⟨w, hw, rfl⟩ := (hu.symm.subset hv).resolve_right h'
    exact ⟨w, ⟨hw, fun hwB => h' (hi.symm.subset ⟨w, ⟨hw, hwB⟩, rfl⟩).2⟩, rfl⟩

/-- Both sides of an exchange carry the inner vertices of their pieces. -/
theorem exists_vertices_of_exchange {n m : ℕ} {B Q Q' : Set (Fin 3 → ℝ)}
    {P : Geometry.SimplicialComplex ℝ E} {P' : Geometry.SimplicialComplex ℝ F}
    (hex : IsSpineExchange B Q Q' P P') {x : Fin n → Q} (hxi : Function.Injective x)
    (hx : ∀ i, x i ∈ spineVertices Q ∧ (x i : Fin 3 → ℝ) ∈ interior B) {y : Fin m → Q'}
    (hyi : Function.Injective y)
    (hy : ∀ i, y i ∈ spineVertices Q' ∧ (y i : Fin 3 → ℝ) ∈ interior B) :
    (∃ u : Fin n → P.space, Function.Injective u ∧ ∀ i, u i ∈ spineVertices P.space) ∧
      ∃ v : Fin m → P'.space, Function.Injective v ∧ ∀ i, v i ∈ spineVertices P'.space := by
  obtain ⟨f, g, h, hf, hfP, ho, hg, hh, hu, hi, -⟩ := hex
  have hgP : g '' Q' ⊆ P'.space := hu ▸ subset_union_left
  exact ⟨⟨fun i => ⟨f (x i), hfP ⟨x i, (x i).2, rfl⟩⟩,
      fun i j e => hxi (Subtype.ext (hf.1 (x i).2 (x j).2 (congrArg Subtype.val e))),
      fun i => image_mem_spineVertices hf hfP ho (hx i).1 (hx i).2⟩,
    ⟨fun i => ⟨g (y i), hgP ⟨y i, (y i).2, rfl⟩⟩,
      fun i j e => hyi (Subtype.ext (hg.1 (y i).2 (y j).2 (congrArg Subtype.val e))),
      fun i => image_mem_spineVertices hg hgP (isOpen_glued hg hh hu hi) (hy i).1 (hy i).2⟩⟩

theorem exists_vertices_dualTwo' (b : Bipyramid) : ∃ x : Fin 2 → b.dualTwo,
    Function.Injective x ∧
      ∀ i, x i ∈ spineVertices b.dualTwo ∧ (x i : Fin 3 → ℝ) ∈ interior b.solid := by
  obtain ⟨x, y, hne, hx, hy, hxi, hyi⟩ := exists_vertices_dualTwo b
  refine ⟨![x, y], fun i j h => ?_, fun i => by fin_cases i <;> simp [*]⟩
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- A 2–3 move starts from two vertices and ends with three. -/
theorem exists_vertices_of_isSpineMoveTwoThree {P : Geometry.SimplicialComplex ℝ E}
    {P' : Geometry.SimplicialComplex ℝ F} (h : IsSpineMoveTwoThree P P') :
    (∃ u : Fin 2 → P.space, Function.Injective u ∧ ∀ i, u i ∈ spineVertices P.space) ∧
      ∃ v : Fin 3 → P'.space, Function.Injective v ∧ ∀ i, v i ∈ spineVertices P'.space := by
  obtain ⟨b, hex⟩ := h
  obtain ⟨x, hxi, hx⟩ := exists_vertices_dualTwo' b
  obtain ⟨y, hyi, hy⟩ := exists_vertices_dualThree b
  exact exists_vertices_of_exchange hex hxi hx hyi hy

/-- A 3–2 move starts from three vertices and ends with two. -/
theorem exists_vertices_of_isSpineMoveThreeTwo {P : Geometry.SimplicialComplex ℝ E}
    {P' : Geometry.SimplicialComplex ℝ F} (h : IsSpineMoveThreeTwo P P') :
    (∃ u : Fin 3 → P.space, Function.Injective u ∧ ∀ i, u i ∈ spineVertices P.space) ∧
      ∃ v : Fin 2 → P'.space, Function.Injective v ∧ ∀ i, v i ∈ spineVertices P'.space := by
  obtain ⟨b, hex⟩ := h
  obtain ⟨x, hxi, hx⟩ := exists_vertices_dualThree b
  obtain ⟨y, hyi, hy⟩ := exists_vertices_dualTwo' b
  exact exists_vertices_of_exchange hex hxi hx hyi hy

end Move

end SpineMoveVertices
