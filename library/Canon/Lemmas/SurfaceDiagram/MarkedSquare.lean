/-
The half-plane with three marked boundary points: a square, its diagonal and two corner arcs.
-/
import Canon.Lemmas.SurfaceDiagram.Image
import Canon.Lemmas.SurfaceDiagram.Parabolas
import Canon.Lemmas.SurfaceDiagram.Pictures

/-!
# The marked square in the half-plane

The closed half-plane is a closed disc with one boundary point removed.  With the three marked
points `(0, -3)`, `(0, 0)` and `(0, 3)` on its boundary line and the removed point as a fourth
vertex, it is a square; the four pieces of the boundary line between consecutive vertices are
its sides, and the open ray `x₁ = 0`, `0 < x₀`, which runs from the vertex `(0, 0)` to the
removed point, is a diagonal.  The five edges form an ideal triangulation of the square with two
triangles.

This file follows the parabola arcs `x₀ = 1 - (x₁ - c)²` through the isotopies of the marked
half-plane.  An isotopy fixes the marked points, so it keeps every boundary point on its side of
each marked boundary point; an arc whose two ends lie on the two sides of a marked point
therefore keeps meeting the ray that leaves this marked point.

## Main results

* `Skein.SurfaceDiagram.IsotopicB.exists_map_halfSpace`: the time-one map of an isotopy of the
  marked half-plane.
* `Skein.SurfaceDiagram.MarkedSquare.exists_mem_ray_of_isotopic`: a diagram isotopic to a
  parabola arc around a marked point meets the ray leaving that point.
* `Skein.SurfaceDiagram.MarkedSquare.cornerArc`, `Skein.SurfaceDiagram.MarkedSquare.upperArc`:
  the arcs cutting off the vertices `(0, 0)` and `(0, 3)` of the square.
-/

open scoped Manifold ContDiff Topology

open Set

namespace Skein.SurfaceDiagram

open Parabolas

/-! ### Isotopies of the marked half-plane -/

/-- An isotopy of the half-plane keeps every boundary point on the boundary line, and on its
side of each boundary point that the isotopy fixes at all times. -/
theorem isotopy_boundary_side
    (Φ : (ℝ × EuclideanHalfSpace 2) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯
      (ℝ × EuclideanHalfSpace 2))
    (h1 : ∀ x, (Φ x).1 = x.1) (h0 : ∀ p, Φ (0, p) = (0, p)) {p : EuclideanHalfSpace 2}
    (hp : p.1 0 = 0) (t : ℝ) :
    (Φ (t, p)).2.1 0 = 0 ∧ ∀ β : ℝ, (∀ s, Φ (s, pt 0 β le_rfl) = (s, pt 0 β le_rfl)) →
      (p.1 1 < β → (Φ (t, p)).2.1 1 < β) ∧ (β < p.1 1 → β < (Φ (t, p)).2.1 1) := by
  have hpb : (𝓡∂ 2).IsBoundaryPoint p := (isBoundaryPoint_halfSpace_iff p).2 hp
  have hbd : ∀ s, (Φ (s, p)).2.1 0 = 0 := fun s =>
    (isBoundaryPoint_halfSpace_iff _).1
      ((isBoundaryPoint_homeomorph_iff (timeMap Φ.toHomeomorph h1 s) p).2 hpb)
  refine ⟨hbd t, fun β hβ => ?_⟩
  have hne : p.1 1 ≠ β → ∀ s, (Φ (s, p)).2.1 1 ≠ β := fun hpβ s h5 => by
    have h2 : (Φ (s, p)).2 = pt 0 β le_rfl := eq_pt _ le_rfl (hbd s) h5
    have h3 : Φ (s, p) = Φ (s, pt 0 β le_rfl) := by
      rw [hβ s]
      exact Prod.ext (h1 _) h2
    have h4 : p = pt 0 β le_rfl := congrArg Prod.snd (Φ.injective h3)
    exact hpβ (by rw [h4]; rfl)
  have hf : Continuous fun s : ℝ => (Φ (s, p)).2.1 1 := by
    have h : Continuous fun s : ℝ => (Φ (s, p)).2 :=
      continuous_snd.comp (Φ.continuous.comp (Continuous.prodMk_left p))
    exact (continuous_plane_apply 1).comp (continuous_subtype_val.comp h)
  have hf0 : (Φ (0, p)).2.1 1 = p.1 1 := by rw [h0]
  have hivt := intermediate_value_uIcc (a := (0 : ℝ)) (b := t) hf.continuousOn
  constructor
  · intro hlt
    by_contra hge
    obtain ⟨s, -, hs⟩ := hivt (show β ∈ uIcc ((Φ (0, p)).2.1 1) ((Φ (t, p)).2.1 1) from
      mem_uIcc_of_le (by rw [hf0]; exact hlt.le) (not_lt.1 hge))
    exact hne hlt.ne s hs
  · intro hlt
    by_contra hge
    obtain ⟨s, -, hs⟩ := hivt (show β ∈ uIcc ((Φ (0, p)).2.1 1) ((Φ (t, p)).2.1 1) from
      mem_uIcc_of_ge (not_lt.1 hge) (by rw [hf0]; exact hlt.le))
    exact hne hlt.ne' s hs

/-- **The time-one map of an isotopy of the marked half-plane.**  Two isotopic diagrams on the
half-plane with marked points `B` differ by a continuous injective map of the half-plane, which
carries the curves of the first onto those of the second and keeps every boundary point on the
boundary line, on its side of each marked boundary point. -/
theorem IsotopicB.exists_map_halfSpace {B : Set (EuclideanHalfSpace 2)} {C C' : SurfaceDiagram B}
    (h : C.IsotopicB C') :
    ∃ φ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2, Continuous φ ∧ Function.Injective φ ∧
      φ '' C.carrier = C'.carrier ∧ ∀ p : EuclideanHalfSpace 2, p.1 0 = 0 → (φ p).1 0 = 0 ∧
        ∀ β : ℝ, pt 0 β le_rfl ∈ B →
          (p.1 1 < β → (φ p).1 1 < β) ∧ (β < p.1 1 → β < (φ p).1 1) := by
  obtain ⟨Φ, h1, h0, hB, him, -⟩ := h
  refine ⟨fun p => (Φ (1, p)).2, (timeMap Φ.toHomeomorph h1 1).continuous,
    (timeMap Φ.toHomeomorph h1 1).injective, him, fun p hp => ?_⟩
  obtain ⟨hbd, hside⟩ := isotopy_boundary_side Φ h1 h0 hp 1
  exact ⟨hbd, fun β hβ => hside β fun s => hB s _ hβ⟩

namespace MarkedSquare

/-! ### The parabola arcs -/

/-- The parabola arc `x₀ = 1 - (x₁ - c)²` run from its end `(0, c - 1)` to its end `(0, c + 1)`:
the path `s ↦ (1 - s², c + s)`, `-1 ≤ s ≤ 1`, continued by `(0, c + s)` outside this range. -/
noncomputable def arcPath (c s : ℝ) : EuclideanHalfSpace 2 :=
  pt (max (1 - s ^ 2) 0) (c + s) (le_max_right _ _)

/-- The path along the parabola arc is continuous. -/
theorem continuous_arcPath (c : ℝ) : Continuous (arcPath c) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · show Continuous fun s : ℝ => max (1 - s ^ 2) 0
    fun_prop
  · show Continuous fun s : ℝ => c + s
    fun_prop

/-- The path along the parabola arc stays on the arc. -/
theorem arcPath_mem {c s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : arcPath c s ∈ arc c := by
  have h : (0 : ℝ) ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  show max (1 - s ^ 2) 0 = 1 - (c + s - c) ^ 2
  rw [max_eq_left h]
  ring

/-- A parabola arc has infinitely many points. -/
theorem infinite_arc (c : ℝ) : (arc c).Infinite := by
  refine ((Icc_infinite (show (-1 : ℝ) < 1 by norm_num)).image fun s _ s' _ h => ?_).mono
    (image_subset_iff.2 fun s hs => arcPath_mem (c := c) hs)
  have h1 : (arcPath c s).1 1 = (arcPath c s').1 1 := by rw [h]
  exact add_left_cancel h1

/-- The parabola arc `x₀ = 1 - (x₁ - c)²` as a link diagram on the half-plane with marked points
`B`, none of them on the arc and one of them, `b`, on the boundary line. -/
noncomputable def arcDiagram (B : Set (EuclideanHalfSpace 2)) (c : ℝ) (hB : Disjoint B (arc c))
    (b : EuclideanHalfSpace 2) (hb : b ∈ B) (hb0 : b.1 0 = 0) : SurfaceDiagram B where
  carrier := arc c
  mark p := ((fun _ => False : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop)
  isCompact_carrier := isCompact_arc c
  local_model _ hp := (isArcAt_or_isEndAt_arc hp).elim Or.inl fun h => Or.inr (Or.inr h)
  mark_eq _ _ := rfl
  end_mem _ hp hpb := ⟨fun h => disjoint_left.1 hB h hp, b, hb,
    mem_connectedComponentIn_boundary_halfSpace hpb ((isBoundaryPoint_halfSpace_iff b).2 hb0)⟩

/-- **An arc around a marked point.**  Let the marked point `(0, β)` lie between the two ends
`(0, c - 1)` and `(0, c + 1)` of the parabola arc `x₀ = 1 - (x₁ - c)²`.  Every diagram isotopic
to one that contains the arc meets the open ray `x₁ = β`, `0 < x₀` that leaves the marked point:
the two ends stay on the two sides of the marked point, and no diagram passes through it. -/
theorem exists_mem_ray_of_isotopic {B : Set (EuclideanHalfSpace 2)} {c β : ℝ}
    (hβ : pt 0 β le_rfl ∈ B) (h1 : c - 1 < β) (h2 : β < c + 1) {C C' : SurfaceDiagram B}
    (hC : arc c ⊆ C.carrier) (h : C.IsotopicB C') :
    ∃ q ∈ C'.carrier, 0 < q.1 0 ∧ q.1 1 = β := by
  obtain ⟨φ, hφ, -, him, hside⟩ := h.exists_map_halfSpace
  have hg : Continuous fun s : ℝ => (φ (arcPath c s)).1 1 :=
    (continuous_plane_apply 1).comp (continuous_subtype_val.comp (hφ.comp (continuous_arcPath c)))
  have hlo : (φ (arcPath c (-1))).1 1 < β := by
    refine ((hside (arcPath c (-1)) ?_).2 β hβ).1 ?_
    · show max (1 - (-1 : ℝ) ^ 2) 0 = 0
      norm_num
    · show c + -1 < β
      linarith
  have hhi : β < (φ (arcPath c 1)).1 1 := by
    refine ((hside (arcPath c 1) ?_).2 β hβ).2 ?_
    · show max (1 - (1 : ℝ) ^ 2) 0 = 0
      norm_num
    · show β < c + 1
      exact h2
  obtain ⟨s, hs, hsβ⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num) hg.continuousOn
    (show β ∈ Icc ((φ (arcPath c (-1))).1 1) ((φ (arcPath c 1)).1 1) from ⟨hlo.le, hhi.le⟩)
  have hq : φ (arcPath c s) ∈ C'.carrier :=
    him ▸ mem_image_of_mem φ (hC (arcPath_mem hs))
  refine ⟨φ (arcPath c s), hq, ?_, hsβ⟩
  rcases (φ (arcPath c s)).2.lt_or_eq with h0 | h0
  · exact h0
  · exfalso
    have hb : (𝓡∂ 2).IsBoundaryPoint (φ (arcPath c s)) :=
      (isBoundaryPoint_halfSpace_iff _).2 h0.symm
    have heq : φ (arcPath c s) = pt 0 β le_rfl := eq_pt _ le_rfl h0.symm hsβ
    exact (C'.end_mem _ hq hb).1 (heq ▸ hβ)

/-- The piece of the boundary line `x₀ = 0` on which the second coordinate lies in `s`. -/
def side (s : Set ℝ) : Set (EuclideanHalfSpace 2) := {x | x.1 0 = 0 ∧ x.1 1 ∈ s}

/-- The map `φ` of `Skein.SurfaceDiagram.IsotopicB.exists_map_halfSpace` keeps a boundary point
between two marked boundary points between them. -/
theorem mem_side_Ioo_of_map {B : Set (EuclideanHalfSpace 2)}
    {φ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hside : ∀ p : EuclideanHalfSpace 2, p.1 0 = 0 → (φ p).1 0 = 0 ∧
      ∀ β : ℝ, pt 0 β le_rfl ∈ B → (p.1 1 < β → (φ p).1 1 < β) ∧ (β < p.1 1 → β < (φ p).1 1))
    {a b : ℝ} (ha : pt 0 a le_rfl ∈ B) (hb : pt 0 b le_rfl ∈ B) {p : EuclideanHalfSpace 2}
    (hp : p ∈ side (Ioo a b)) : φ p ∈ side (Ioo a b) :=
  ⟨(hside p hp.1).1, ((hside p hp.1).2 a ha).2 hp.2.1, ((hside p hp.1).2 b hb).1 hp.2.2⟩

/-- The map `φ` of `Skein.SurfaceDiagram.IsotopicB.exists_map_halfSpace` keeps a boundary point
beyond a marked boundary point beyond it. -/
theorem mem_side_Ioi_of_map {B : Set (EuclideanHalfSpace 2)}
    {φ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hside : ∀ p : EuclideanHalfSpace 2, p.1 0 = 0 → (φ p).1 0 = 0 ∧
      ∀ β : ℝ, pt 0 β le_rfl ∈ B → (p.1 1 < β → (φ p).1 1 < β) ∧ (β < p.1 1 → β < (φ p).1 1))
    {a : ℝ} (ha : pt 0 a le_rfl ∈ B) {p : EuclideanHalfSpace 2}
    (hp : p ∈ side (Ioi a)) : φ p ∈ side (Ioi a) :=
  ⟨(hside p hp.1).1, ((hside p hp.1).2 a ha).2 hp.2⟩

/-- A diagram isotopic to one that has an end between two marked boundary points has an end
between them. -/
theorem nonempty_inter_side_Ioo_of_isotopic {B : Set (EuclideanHalfSpace 2)}
    {C C' : SurfaceDiagram B} (h : C.IsotopicB C') {a b : ℝ} (ha : pt 0 a le_rfl ∈ B)
    (hb : pt 0 b le_rfl ∈ B) {p : EuclideanHalfSpace 2} (hp : p ∈ C.carrier)
    (hps : p ∈ side (Ioo a b)) : (C'.carrier ∩ side (Ioo a b)).Nonempty := by
  obtain ⟨φ, -, -, him, hside⟩ := h.exists_map_halfSpace
  exact ⟨φ p, him ▸ mem_image_of_mem φ hp, mem_side_Ioo_of_map hside ha hb hps⟩

/-- A diagram isotopic to one that has an end beyond a marked boundary point has an end beyond
it. -/
theorem nonempty_inter_side_Ioi_of_isotopic {B : Set (EuclideanHalfSpace 2)}
    {C C' : SurfaceDiagram B} (h : C.IsotopicB C') {a : ℝ} (ha : pt 0 a le_rfl ∈ B)
    {p : EuclideanHalfSpace 2} (hp : p ∈ C.carrier) (hps : p ∈ side (Ioi a)) :
    (C'.carrier ∩ side (Ioi a)).Nonempty := by
  obtain ⟨φ, -, -, him, hside⟩ := h.exists_map_halfSpace
  exact ⟨φ p, him ▸ mem_image_of_mem φ hp, mem_side_Ioi_of_map hside ha hps⟩

/-- A diagram isotopic to one that has two ends between two marked boundary points has two ends
between them. -/
theorem two_le_encard_inter_side_Ioo_of_isotopic {B : Set (EuclideanHalfSpace 2)}
    {C C' : SurfaceDiagram B} (h : C.IsotopicB C') {a b : ℝ} (ha : pt 0 a le_rfl ∈ B)
    (hb : pt 0 b le_rfl ∈ B) {p p' : EuclideanHalfSpace 2} (hne : p ≠ p') (hp : p ∈ C.carrier)
    (hp' : p' ∈ C.carrier) (hps : p ∈ side (Ioo a b)) (hps' : p' ∈ side (Ioo a b)) :
    2 ≤ (C'.carrier ∩ side (Ioo a b)).encard := by
  obtain ⟨φ, -, hinj, him, hside⟩ := h.exists_map_halfSpace
  have hsub : {φ p, φ p'} ⊆ C'.carrier ∩ side (Ioo a b) := by
    rintro x (rfl | rfl)
    · exact ⟨him ▸ mem_image_of_mem φ hp, mem_side_Ioo_of_map hside ha hb hps⟩
    · exact ⟨him ▸ mem_image_of_mem φ hp', mem_side_Ioo_of_map hside ha hb hps'⟩
  exact (encard_pair (hinj.ne hne)).symm.le.trans (encard_le_encard hsub)

/-- A diagram isotopic to one that contains a parabola arc has infinitely many points. -/
theorem infinite_carrier_of_isotopic {B : Set (EuclideanHalfSpace 2)} {c : ℝ}
    {C C' : SurfaceDiagram B} (hC : arc c ⊆ C.carrier) (h : C.IsotopicB C') :
    C'.carrier.Infinite := by
  obtain ⟨φ, -, hinj, him, -⟩ := h.exists_map_halfSpace
  rw [← him]
  exact ((infinite_arc c).mono hC).image hinj.injOn

/-! ### A parabola arc and the boundary line -/

/-- A parabola arc has no point on a piece of the boundary line that contains neither of its
two ends. -/
theorem arc_inter_side_eq_empty {c : ℝ} {s : Set ℝ} (h1 : c + 1 ∉ s) (h2 : c + -1 ∉ s) :
    arc c ∩ side s = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  rcases eq_pt_of_mem_arc hx.1 hx.2.1 with h | h
  · exact h1 (by simpa [h] using hx.2.2)
  · exact h2 (by simpa [h] using hx.2.2)

/-- A parabola arc has at most one point on a piece of the boundary line that does not contain
both of its ends. -/
theorem encard_arc_inter_side_le_one {c : ℝ} {s : Set ℝ} (h : c + 1 ∉ s ∨ c + -1 ∉ s) :
    (arc c ∩ side s).encard ≤ 1 := by
  refine encard_le_one_iff.2 fun x y hx hy => ?_
  have key : ∀ z ∈ arc c ∩ side s, (z = pt 0 (c + 1) le_rfl ∧ c + 1 ∈ s) ∨
      (z = pt 0 (c + -1) le_rfl ∧ c + -1 ∈ s) := fun z hz => by
    rcases eq_pt_of_mem_arc hz.1 hz.2.1 with h' | h'
    · exact Or.inl ⟨h', by simpa [h'] using hz.2.2⟩
    · exact Or.inr ⟨h', by simpa [h'] using hz.2.2⟩
  rcases key x hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases key y hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
  · rw [hx1, hy1]
  · exact absurd hy2 (h.resolve_left (not_not.2 hx2))
  · exact absurd hx2 (h.resolve_left (not_not.2 hy2))
  · rw [hx1, hy1]

/-! ### The square, its edges and its corner arcs -/

/-- The three marked points `(0, -3)`, `(0, 0)` and `(0, 3)` on the boundary line of the
half-plane: with the point at infinity of the boundary line, the vertices of a square. -/
def B₃ : Set (EuclideanHalfSpace 2) :=
  {pt 0 (-3) le_rfl, pt 0 0 le_rfl, pt 0 3 le_rfl}

/-- The diagonal of the square: the open ray `x₁ = 0`, `0 < x₀`, from the vertex `(0, 0)`
towards the vertex at infinity. -/
def diagonal : Set (EuclideanHalfSpace 2) := {x | 0 < x.1 0 ∧ x.1 1 = 0}

/-- The five edges of the triangulated square: the four sides `x₁ < -3`, `-3 < x₁ < 0`,
`0 < x₁ < 3` and `3 < x₁` on the boundary line `x₀ = 0`, and the diagonal.  The first two sides
and the diagonal bound one triangle, the last two sides and the diagonal the other. -/
def edges : Fin 5 → Set (EuclideanHalfSpace 2) :=
  ![side (Iio (-3)), side (Ioo (-3) 0), side (Ioo 0 3), side (Ioi 3), diagonal]

/-- A parabola arc `x₀ = 1 - (x₁ - c)²` whose ends are both on one side of the vertex `(0, 0)`
does not meet the diagonal. -/
theorem arc_inter_diagonal_eq_empty {c : ℝ} (hc : 1 ≤ c ^ 2) : arc c ∩ diagonal = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have h1 : x.1 0 = 1 - (x.1 1 - c) ^ 2 := hx.1
  have h2 : 0 < x.1 0 := hx.2.1
  have h3 : x.1 1 = 0 := hx.2.2
  rw [h3] at h1
  nlinarith

/-- A parabola arc meets the diagonal in at most one point. -/
theorem encard_arc_inter_diagonal_le_one (c : ℝ) : (arc c ∩ diagonal).encard ≤ 1 := by
  refine encard_le_one_iff.2 fun x y hx hy => ?_
  have h1 : x.1 0 = 1 - (x.1 1 - c) ^ 2 := hx.1
  have h2 : y.1 0 = 1 - (y.1 1 - c) ^ 2 := hy.1
  have h3 : x.1 1 = 0 := hx.2.2
  have h4 : y.1 1 = 0 := hy.2.2
  rw [eq_pt x x.2 rfl h3, eq_pt y y.2 rfl h4]
  congr 1
  rw [h1, h2, h3, h4]

/-- No vertex of the square lies on the parabola arc `x₀ = 1 - (x₁ - c)²`, unless the arc ends
at a vertex. -/
theorem disjoint_B₃_arc {c : ℝ} (h1 : (-3 - c) ^ 2 ≠ 1) (h2 : (0 - c) ^ 2 ≠ 1)
    (h3 : (3 - c) ^ 2 ≠ 1) : Disjoint B₃ (arc c) := by
  refine disjoint_left.2 fun x hx hxc => ?_
  rcases hx with rfl | rfl | rfl
  · have h : (0 : ℝ) = 1 - (-3 - c) ^ 2 := hxc
    exact h1 (by linarith)
  · have h : (0 : ℝ) = 1 - (0 - c) ^ 2 := hxc
    exact h2 (by linarith)
  · have h : (0 : ℝ) = 1 - (3 - c) ^ 2 := hxc
    exact h3 (by linarith)

/-- The vertex `(0, 0)` is a marked point of the square. -/
theorem pt_zero_mem_B₃ : pt 0 0 le_rfl ∈ B₃ := Or.inr (Or.inl rfl)

/-- The vertex `(0, -3)` is a marked point of the square. -/
theorem pt_neg_three_mem_B₃ : pt 0 (-3) le_rfl ∈ B₃ := Or.inl rfl

/-- The vertex `(0, 3)` is a marked point of the square. -/
theorem pt_three_mem_B₃ : pt 0 3 le_rfl ∈ B₃ := Or.inr (Or.inr rfl)

/-- The arc that cuts the vertex `(0, 0)` off the square: the parabola arc `x₀ = 1 - x₁²`, from
the side `-3 < x₁ < 0` to the side `0 < x₁ < 3` across the diagonal. -/
noncomputable def cornerArc : SurfaceDiagram B₃ :=
  arcDiagram B₃ 0 (disjoint_B₃_arc (by norm_num) (by norm_num) (by norm_num)) (pt 0 0 le_rfl)
    pt_zero_mem_B₃ rfl

/-- The arc that cuts the vertex `(0, 3)` off the square: the parabola arc
`x₀ = 1 - (x₁ - 3)²`, from the side `0 < x₁ < 3` to the side `3 < x₁`. -/
noncomputable def upperArc : SurfaceDiagram B₃ :=
  arcDiagram B₃ 3 (disjoint_B₃_arc (by norm_num) (by norm_num) (by norm_num)) (pt 0 0 le_rfl)
    pt_zero_mem_B₃ rfl

/-- The curve of the arc around the vertex `(0, 0)`. -/
@[simp] theorem cornerArc_carrier : cornerArc.carrier = arc 0 := rfl

/-- The curve of the arc around the vertex `(0, 3)`. -/
@[simp] theorem upperArc_carrier : upperArc.carrier = arc 3 := rfl

/-- The two corner arcs are disjoint. -/
theorem disjoint_arc_zero_arc_three : Disjoint (arc 0) (arc 3) := by
  refine disjoint_left.2 fun x h0 h3 => ?_
  have h1 : x.1 0 = 1 - (x.1 1 - 0) ^ 2 := h0
  have h2 : x.1 0 = 1 - (x.1 1 - 3) ^ 2 := h3
  have h4 : (0 : ℝ) ≤ x.1 0 := x.2
  nlinarith

/-- The two corner arcs together, as one link diagram on the marked square: a multi-curve with
two components. -/
noncomputable def bothArcs : SurfaceDiagram B₃ where
  carrier := arc 0 ∪ arc 3
  mark p := ((fun _ => False : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop)
  isCompact_carrier := (isCompact_arc 0).union (isCompact_arc 3)
  local_model p hp := by
    rcases hp with hp | hp
    · exact (isArcAt_or_isEndAt_union hp (disjoint_left.1 disjoint_arc_zero_arc_three hp)).elim
        Or.inl fun h => Or.inr (Or.inr h)
    · rw [union_comm]
      exact (isArcAt_or_isEndAt_union hp (disjoint_right.1 disjoint_arc_zero_arc_three hp)).elim
        Or.inl fun h => Or.inr (Or.inr h)
  mark_eq _ _ := rfl
  end_mem p hp hpb := by
    refine ⟨fun h => ?_, pt 0 0 le_rfl, pt_zero_mem_B₃,
      mem_connectedComponentIn_boundary_halfSpace hpb
        ((isBoundaryPoint_halfSpace_iff _).2 rfl)⟩
    rcases hp with hp | hp
    · exact disjoint_left.1 (disjoint_B₃_arc (by norm_num) (by norm_num) (by norm_num)) h hp
    · exact disjoint_left.1 (disjoint_B₃_arc (by norm_num) (by norm_num) (by norm_num)) h hp

/-- The curves of the two corner arcs. -/
@[simp] theorem bothArcs_carrier : bothArcs.carrier = arc 0 ∪ arc 3 := rfl

/-! ### The corner arcs and the edges of the square -/

/-- The number of common points of a union of two sets with a third set is at most the sum of
the numbers for the two sets. -/
theorem encard_union_inter_le {α : Type*} {s t e : Set α} {m n : ℕ∞} (hs : (s ∩ e).encard ≤ m)
    (ht : (t ∩ e).encard ≤ n) : ((s ∪ t) ∩ e).encard ≤ m + n := by
  rw [union_inter_distrib_right]
  exact (encard_union_le _ _).trans (add_le_add hs ht)

/-- The arc around the vertex `(0, 0)` meets the five edges of the square in at most
`0, 1, 1, 0, 1` points. -/
theorem encard_arc_zero_inter_edges_le (i : Fin 5) :
    (arc 0 ∩ edges i).encard ≤ (![0, 1, 1, 0, 1] : Fin 5 → ℕ∞) i := by
  fin_cases i
  · exact (encard_eq_zero.2 (arc_inter_side_eq_empty (c := 0) (s := Iio (-3))
      (by norm_num) (by norm_num))).le
  · exact encard_arc_inter_side_le_one (c := 0) (s := Ioo (-3) 0) (Or.inl (by norm_num))
  · exact encard_arc_inter_side_le_one (c := 0) (s := Ioo 0 3) (Or.inr (by norm_num))
  · exact (encard_eq_zero.2 (arc_inter_side_eq_empty (c := 0) (s := Ioi 3)
      (by norm_num) (by norm_num))).le
  · exact encard_arc_inter_diagonal_le_one 0

/-- The arc around the vertex `(0, 3)` meets the five edges of the square in at most
`0, 0, 1, 1, 0` points. -/
theorem encard_arc_three_inter_edges_le (i : Fin 5) :
    (arc 3 ∩ edges i).encard ≤ (![0, 0, 1, 1, 0] : Fin 5 → ℕ∞) i := by
  fin_cases i
  · exact (encard_eq_zero.2 (arc_inter_side_eq_empty (c := 3) (s := Iio (-3))
      (by norm_num) (by norm_num))).le
  · exact (encard_eq_zero.2 (arc_inter_side_eq_empty (c := 3) (s := Ioo (-3) 0)
      (by norm_num) (by norm_num))).le
  · exact encard_arc_inter_side_le_one (c := 3) (s := Ioo 0 3) (Or.inl (by norm_num))
  · exact encard_arc_inter_side_le_one (c := 3) (s := Ioi 3) (Or.inr (by norm_num))
  · exact (encard_eq_zero.2 (arc_inter_diagonal_eq_empty (c := 3) (by norm_num))).le

/-- The two corner arcs together meet the five edges of the square in at most `0, 1, 2, 1, 1`
points. -/
theorem encard_bothArcs_inter_edges_le (i : Fin 5) :
    (bothArcs.carrier ∩ edges i).encard ≤ (![0, 1, 2, 1, 1] : Fin 5 → ℕ∞) i := by
  have h := encard_union_inter_le (encard_arc_zero_inter_edges_le i)
    (encard_arc_three_inter_edges_le i)
  refine h.trans_eq ?_
  fin_cases i
  · exact add_zero 0
  · exact add_zero 1
  · exact one_add_one_eq_two
  · exact zero_add 1
  · exact add_zero 1

/-- The end `(0, -1)` of the arc around the vertex `(0, 0)` lies on the arc and on the side
`-3 < x₁ < 0` of the square. -/
theorem pt_neg_one_mem : pt 0 (-1) le_rfl ∈ arc 0 ∩ side (Ioo (-3) 0) := by
  refine ⟨?_, rfl, ?_⟩
  · show (0 : ℝ) = 1 - (-1 - 0) ^ 2
    norm_num
  · show (-1 : ℝ) ∈ Ioo (-3 : ℝ) 0
    norm_num

/-- The end `(0, 1)` of the arc around the vertex `(0, 0)` lies on the arc and on the side
`0 < x₁ < 3` of the square. -/
theorem pt_one_mem : pt 0 1 le_rfl ∈ arc 0 ∩ side (Ioo 0 3) := by
  refine ⟨?_, rfl, ?_⟩
  · show (0 : ℝ) = 1 - (1 - 0) ^ 2
    norm_num
  · show (1 : ℝ) ∈ Ioo (0 : ℝ) 3
    norm_num

/-- The end `(0, 2)` of the arc around the vertex `(0, 3)` lies on the arc and on the side
`0 < x₁ < 3` of the square. -/
theorem pt_two_mem : pt 0 2 le_rfl ∈ arc 3 ∩ side (Ioo 0 3) := by
  refine ⟨?_, rfl, ?_⟩
  · show (0 : ℝ) = 1 - (2 - 3) ^ 2
    norm_num
  · show (2 : ℝ) ∈ Ioo (0 : ℝ) 3
    norm_num

/-- The end `(0, 4)` of the arc around the vertex `(0, 3)` lies on the arc and on the side
`3 < x₁` of the square. -/
theorem pt_four_mem : pt 0 4 le_rfl ∈ arc 3 ∩ side (Ioi 3) := by
  refine ⟨?_, rfl, ?_⟩
  · show (0 : ℝ) = 1 - (4 - 3) ^ 2
    norm_num
  · show (4 : ℝ) ∈ Ioi (3 : ℝ)
    norm_num

/-- **The arc around `(0, 0)` cannot be moved off its edges.**  Every diagram on the marked
square isotopic to the arc around the vertex `(0, 0)` meets the sides `-3 < x₁ < 0` and
`0 < x₁ < 3` and the diagonal. -/
theorem nonempty_inter_edges_of_isotopic_cornerArc {C' : SurfaceDiagram B₃}
    (h : cornerArc.IsotopicB C') :
    (C'.carrier ∩ edges 1).Nonempty ∧ (C'.carrier ∩ edges 2).Nonempty ∧
      (C'.carrier ∩ edges 4).Nonempty := by
  refine ⟨nonempty_inter_side_Ioo_of_isotopic h pt_neg_three_mem_B₃ pt_zero_mem_B₃
      pt_neg_one_mem.1 pt_neg_one_mem.2,
    nonempty_inter_side_Ioo_of_isotopic h pt_zero_mem_B₃ pt_three_mem_B₃ pt_one_mem.1
      pt_one_mem.2, ?_⟩
  obtain ⟨q, hq, hq0, hq1⟩ := exists_mem_ray_of_isotopic (c := 0) pt_zero_mem_B₃ (by norm_num)
    (by norm_num) (subset_refl _) h
  exact ⟨q, hq, hq0, hq1⟩

/-- **The arc around `(0, 3)` cannot be moved off its sides.**  Every diagram on the marked
square isotopic to the arc around the vertex `(0, 3)` meets the sides `0 < x₁ < 3` and
`3 < x₁`. -/
theorem nonempty_inter_edges_of_isotopic_upperArc {C' : SurfaceDiagram B₃}
    (h : upperArc.IsotopicB C') :
    (C'.carrier ∩ edges 2).Nonempty ∧ (C'.carrier ∩ edges 3).Nonempty :=
  ⟨nonempty_inter_side_Ioo_of_isotopic h pt_zero_mem_B₃ pt_three_mem_B₃ pt_two_mem.1
      pt_two_mem.2,
    nonempty_inter_side_Ioi_of_isotopic h pt_three_mem_B₃ pt_four_mem.1 pt_four_mem.2⟩

/-- **The two corner arcs together.**  Every diagram on the marked square isotopic to the two
corner arcs meets the side `-3 < x₁ < 0`, the side `3 < x₁` and the diagonal, and meets the side
`0 < x₁ < 3` at least twice. -/
theorem inter_edges_of_isotopic_bothArcs {C' : SurfaceDiagram B₃} (h : bothArcs.IsotopicB C') :
    (C'.carrier ∩ edges 1).Nonempty ∧ 2 ≤ (C'.carrier ∩ edges 2).encard ∧
      (C'.carrier ∩ edges 3).Nonempty ∧ (C'.carrier ∩ edges 4).Nonempty := by
  refine ⟨nonempty_inter_side_Ioo_of_isotopic h pt_neg_three_mem_B₃ pt_zero_mem_B₃
      (Or.inl pt_neg_one_mem.1) pt_neg_one_mem.2,
    two_le_encard_inter_side_Ioo_of_isotopic h pt_zero_mem_B₃ pt_three_mem_B₃ ?_
      (Or.inl pt_one_mem.1) (Or.inr pt_two_mem.1) pt_one_mem.2 pt_two_mem.2,
    nonempty_inter_side_Ioi_of_isotopic h pt_three_mem_B₃ (Or.inr pt_four_mem.1)
      pt_four_mem.2, ?_⟩
  · intro h12
    have h' : (pt 0 1 le_rfl).1 1 = (pt 0 2 le_rfl).1 1 := by rw [h12]
    norm_num at h'
  · obtain ⟨q, hq, hq0, hq1⟩ := exists_mem_ray_of_isotopic (c := 0) pt_zero_mem_B₃
      (by norm_num) (by norm_num) subset_union_left h
    exact ⟨q, hq, hq0, hq1⟩

/-- Sliding the half-plane by `3` along its boundary line is a diffeomorphism that carries the
arc around the vertex `(0, 0)` onto the arc around the vertex `(0, 3)`.  It moves the marked
points. -/
theorem exists_diffeomorph_image_arc_zero :
    ∃ φ : EuclideanHalfSpace 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2, φ '' arc 0 = arc 3 := by
  refine ⟨timeDiffeo (slide !₂[0, 3] rfl) (fun _ => rfl) 1, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y.1 0 = 1 - (y.1 1 - 0) ^ 2 := hy
    show (slideMap !₂[0, 3] rfl (1, y)).2.1 0 = 1 - ((slideMap !₂[0, 3] rfl (1, y)).2.1 1 - 3) ^ 2
    simp only [slideMap, one_smul, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_zero, add_sub_cancel_right]
    linarith
  · intro hx
    have hx' : x.1 0 = 1 - (x.1 1 - 3) ^ 2 := hx
    refine ⟨(slideMap (-!₂[0, 3]) (by simp) (1, x)).2, ?_, ?_⟩
    · show (slideMap (-!₂[0, 3]) (by simp) (1, x)).2.1 0 =
        1 - ((slideMap (-!₂[0, 3]) (by simp) (1, x)).2.1 1 - 0) ^ 2
      simp only [slideMap, one_smul, PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_zero, add_zero, sub_zero]
      linarith
    · exact congrArg Prod.snd ((slide !₂[0, 3] rfl).apply_symm_apply (1, x))

/-! ### The one-arc diagram and the diagonal -/

/-- The parabola arc `x₀ = 1 - x₁²` meets the diagonal in the single point `(1, 0)`. -/
theorem arc_zero_inter_diagonal : arc 0 ∩ diagonal = {pt 1 0 zero_le_one} := by
  ext x
  constructor
  · intro hx
    have h1 : x.1 0 = 1 - (x.1 1 - 0) ^ 2 := hx.1
    have h3 : x.1 1 = 0 := hx.2.2
    rw [h3] at h1
    exact eq_pt x zero_le_one (by linarith) h3
  · rintro rfl
    refine ⟨?_, ?_, rfl⟩
    · show (1 : ℝ) = 1 - (0 - 0) ^ 2
      norm_num
    · show (0 : ℝ) < 1
      norm_num

end MarkedSquare

end Skein.SurfaceDiagram
