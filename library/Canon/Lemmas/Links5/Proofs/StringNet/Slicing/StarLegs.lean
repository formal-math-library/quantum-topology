/-
The legs of stars of a coloured graph as edge pieces of a picture.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Closed.StarPart
import Canon.Lemmas.Links5.Proofs.StringNet.Collar
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Defs

/-!
# The legs of stars in the slices of a picture

A vertex of a coloured graph with straight legs in a column of the square is cut by the middle line.
Above the line it is again a star, with legs that end on the line. Below the line there are the
lower parts of the legs, which are edge pieces of the last slice of a picture.

## Main definitions

* `Links5.StringNet.crossing`: where a segment passes the middle line.

## Main results

* `Links5.StringNet.exists_runsAlong_leg`: a half-edge runs along every part of its leg.
* `Links5.StringNet.isStar_squeeze`: the upper part of a star.
* `Links5.StringNet.isSlab_vertex`: the slice of a vertex whose legs go down.
* `Links5.StringNet.isDrawn_empty`: nothing is drawn by the empty picture.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (castLine GraphData)
open BordismPresentation.StringNets (IsPiece mem_segment_iff_exists)
open Canon.StringNet (SlicedNet unitSquare)
open Canon.StringNet.SlicedNet (endSegment squeeze)

universe s v u

/-! ### Columns of the square -/

/-- A column of the square. -/
theorem isPiece_column {u w t : ℝ} (hu : 0 ≤ u) (hw : w ≤ 1) (ht : 0 ≤ t) :
    IsPiece (Icc u w ×ℂ Icc t 1) :=
  ⟨isClosed_Icc.reProdIm isClosed_Icc, ((convex_Icc u w).linear_preimage Complex.reLm).inter
    ((convex_Icc t 1).linear_preimage Complex.imLm), fun _ hz =>
    ⟨⟨hu.trans hz.1.1, hz.1.2.trans hw⟩, ht.trans hz.2.1, hz.2.2⟩⟩

/-- The points of the bottom side and the wall are on the frontier of a column. -/
theorem mem_frontier_column {u w : ℝ} {z : ℂ} (hz : z ∈ Icc u w ×ℂ Icc (0 : ℝ) 1)
    (h : z.im = 0 ∨ z.re = u ∨ z.re = w) : z ∈ frontier (Icc u w ×ℂ Icc (0 : ℝ) 1) := by
  rw [(isClosed_Icc.reProdIm isClosed_Icc).frontier_eq, Complex.interior_reProdIm, interior_Icc,
    interior_Icc]
  refine ⟨hz, fun h' => ?_⟩
  rcases h with h | h | h
  · exact h'.2.1.ne' h
  · exact h'.1.1.ne' h
  · exact h'.1.2.ne h

/-- The upper half of an embedded square is an embedded square. -/
theorem injOn_squeeze {S : Type s} {g : ℂ → S} (hg : InjOn g unitSquare) :
    InjOn (g ∘ squeeze) unitSquare := by
  refine hg.comp (fun z _ w _ h => ?_) fun z hz => ⟨hz.1, ?_, ?_⟩
  · have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [squeeze] at h1 h2
    exact Complex.ext h1 (by linarith)
  · show 0 ≤ (1 + z.im) / 2
    linarith [hz.2.1]
  · show (1 + z.im) / 2 ≤ 1
    linarith [hz.2.2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  {D : GraphData C S} {g : ℂ → S}

/-! ### Stars in a piece -/

/-- A point of an edge in a star is on a leg. -/
theorem exists_mem_segment_of_isStar
    (hg : InjOn g unitSquare) {Q : Set ℂ} (hQ : IsPiece Q) {v : Fin D.numVertices} {a : ℂ}
    {p : List ℂ} (hs : D.IsStar g Q v a p) {e : Fin D.numEdges} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {x : ℂ} (hx : x ∈ Q) (he : D.edge e t = g x) : ∃ z ∈ p, x ∈ segment ℝ a z := by
  obtain ⟨z, hz, y, hy, hyx⟩ := hs.2.2.2.2.2.2 e t ht (he ▸ mem_image_of_mem g hx)
  obtain rfl := hg (hQ.subset (hQ.segment_subset hs.1 (hs.2.1 z hz) hy)) (hQ.subset hx)
    (hyx.trans he)
  exact ⟨z, hz, hy⟩

/-- The only vertex of a star is its centre. -/
theorem eq_of_isStar_of_vertex_eq
    (hg : InjOn g unitSquare) {Q : Set ℂ} (hQ : IsPiece Q) {v w : Fin D.numVertices} {a : ℂ}
    {p : List ℂ} (hs : D.IsStar g Q v a p) {x : ℂ} (hx : x ∈ Q) (hw : D.vertex w = g x) :
    w = v ∧ x = a := by
  obtain rfl := hs.2.2.2.2.2.1 w (hw ▸ mem_image_of_mem g hx)
  exact ⟨rfl, hg (hQ.subset hx) (hQ.subset (interior_subset hs.1)) (hw.symm.trans hs.2.2.2.1)⟩

/-- The edges and vertices of a star with legs that go down are below its centre. -/
theorem im_le_of_isStar (hg : InjOn g unitSquare) {Q : Set ℂ} (hQ : IsPiece Q)
    {v : Fin D.numVertices} {a : ℂ} {p : List ℂ} (hs : D.IsStar g Q v a p)
    (hp : ∀ z ∈ p, z.im ≤ a.im) {x : ℂ} (hx : x ∈ Q) (hxD : g x ∈ D.support) : x.im ≤ a.im := by
  rcases hxD with ⟨w, hw⟩ | hxD
  · exact (eq_of_isStar_of_vertex_eq hg hQ hs hx hw).2 ▸ le_rfl
  · obtain ⟨e, t, ht, he⟩ := mem_iUnion.1 hxD
    obtain ⟨z, hz, hxz⟩ := exists_mem_segment_of_isStar hg hQ hs ht hx he
    exact (convex_halfSpace_im_le a.im).segment_subset (le_refl a.im : a.im ≤ a.im)
      (hp z hz) hxz

/-- A star of a column is a star of its upper half, when the vertex is there. -/
theorem isStar_squeeze (hg : InjOn g unitSquare) {u w : ℝ} (hu : 0 ≤ u) (hw : w ≤ 1)
    {v : Fin D.numVertices} {a : ℂ} {p p' : List ℂ}
    (hs : D.IsStar g (Icc u w ×ℂ Icc 0 1) v (squeeze a) p) (ha : a.im ∈ Ioo (0 : ℝ) 1)
    (hp : List.Forall₂ (fun z z' => z' ∈ frontier (Icc u w ×ℂ Icc (0 : ℝ) 1) ∧
      squeeze z' ∈ segment ℝ (squeeze a) z) p p') :
    D.IsStar (g ∘ squeeze) (Icc u w ×ℂ Icc 0 1) v a p' := by
  have hlen := hp.length_eq.symm
  replace hp : ∀ (i : ℕ) z z', p[i]? = some z → p'[i]? = some z' →
      z' ∈ frontier (Icc u w ×ℂ Icc (0 : ℝ) 1) ∧ squeeze z' ∈ segment ℝ (squeeze a) z := by
    intro i z z' hz hz'
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hz
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hz'
    exact hp.get hi hi'
  have hre : a.re ∈ Ioo u w := by
    have h := hs.1
    rw [Complex.interior_reProdIm, interior_Icc, interior_Icc] at h
    exact h.1
  have himg : squeeze '' (Icc u w ×ℂ Icc 0 1) = Icc u w ×ℂ Icc (1 / 2) 1 := by
    refine Subset.antisymm ?_ fun z hz => ⟨⟨z.re, 2 * z.im - 1⟩, ⟨hz.1, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨z, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨h1, by show (1 / 2 : ℝ) ≤ (1 + z.im) / 2; linarith,
        by show (1 + z.im) / 2 ≤ 1; linarith⟩
    · show (0 : ℝ) ≤ 2 * z.im - 1
      linarith [hz.2.1]
    · show 2 * z.im - 1 ≤ 1
      linarith [hz.2.2]
    · exact Complex.ext rfl (by show (1 + (2 * z.im - 1)) / 2 = z.im; ring)
  have hfr : ∀ z, z ∈ frontier (Icc u w ×ℂ Icc (0 : ℝ) 1) →
      squeeze z ∈ frontier (Icc u w ×ℂ Icc (1 / 2 : ℝ) 1) := by
    intro z hz
    rw [(isClosed_Icc.reProdIm isClosed_Icc).frontier_eq, Complex.interior_reProdIm, interior_Icc,
      interior_Icc] at hz ⊢
    exact ⟨himg ▸ mem_image_of_mem _ hz.1, fun h => hz.2 ⟨h.1, by
      have h1 : (1 / 2 : ℝ) < (1 + z.im) / 2 := h.2.1
      have h2 : (1 + z.im) / 2 < (1 : ℝ) := h.2.2
      constructor <;> linarith⟩⟩
  have h := BordismPresentation.StringNets.IsStar.part hg (isPiece_column hu hw le_rfl)
    (isPiece_column hu hw (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (fun z hz => ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩) hs (q' := p'.map squeeze) (by
      rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
      exact ⟨hre, by show (1 / 2 : ℝ) < (1 + a.im) / 2; linarith [ha.1],
        by show (1 + a.im) / 2 < 1; linarith [ha.2]⟩) ((List.length_map _).trans hlen)
    fun i z z' hz hz' => by
      rw [List.getElem?_map, Option.map_eq_some_iff] at hz'
      obtain ⟨y, hy, rfl⟩ := hz'
      exact ⟨hfr y (hp i z y hz hy).1, (hp i z y hz hy).2⟩
  obtain ⟨-, -, hl, hv, hlegs, huniq, hedge⟩ := h
  refine ⟨?_, fun z hz => ?_, (List.length_map _).symm.trans hl, hv, fun i α z hα hz => ?_,
    fun x hx => huniq x ?_, fun e t ht he => ?_⟩
  · rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
    exact ⟨hre, ha⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    exact (hp i _ _ (List.getElem?_eq_getElem (hlen ▸ hi)) (List.getElem?_eq_getElem hi)).1
  · obtain ⟨ψ, h0, hm, hc, hI, hψ⟩ := hlegs i α (squeeze z) hα (by simp [hz])
    exact ⟨ψ, h0, hm, hc, hI, fun t ht =>
      (hψ t ht).trans (congrArg g (Collar.squeeze_line _ _ _).symm)⟩
  · rwa [image_comp, himg] at hx
  · rw [image_comp, himg] at he
    obtain ⟨z, hz, y, hy, hye⟩ := hedge e t ht he
    obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hz
    obtain ⟨r, hr, rfl⟩ := mem_segment_iff_exists.1 hy
    exact ⟨z, hz', _, mem_segment_iff_exists.2 ⟨r, hr, rfl⟩,
      (congrArg g (Collar.squeeze_line _ _ _)).trans hye⟩

/-- Where there is nothing, the empty picture is drawn. -/
theorem isDrawn_empty {G : Canon.StringNet.GraphData (∅ : Canon.StringNet.BoundaryValue S C)}
    (he : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, G.edge e t ∉ g '' unitSquare)
    (hv : ∀ v, G.vertex v ∉ g '' unitSquare) (b : ℕ → ℝ) :
    IsDrawn G g (.empty : SlicedNet C []) b := by
  refine ⟨id, continuousOn_id, fun _ _ => rfl, fun y _ => ⟨fun x _ x' _ h => h, rfl, rfl⟩,
    fun x hx => ?_, ⟨by simp [SlicedNet.segments], fun e t ht h => ?_,
      by simp [SlicedNet.vertices], fun v h => ?_⟩⟩
  · rw [bottomChange, Canon.nodeInterp_of_mem (by simp) _ (Nat.zero_lt_succ _) (by simpa using hx)]
    simp
  · exact (he e t ht (by simpa using h)).elim
  · exact (hv v (by simpa using h)).elim

/-! ### Legs -/

variable [TopologicalSpace S] {Q : Set ℂ} {v : Fin D.numVertices} {a : ℂ} {p : List ℂ}

/-- A half-edge of a star runs along every part of its leg. -/
theorem exists_runsAlong_leg (hs : D.IsStar g Q v a p) {i : ℕ} {x : C × Bool} {z : ℂ}
    (hx : (D.ends v)[i]? = some x) (hz : p[i]? = some z) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t)
    (ht1 : t ≤ 1) :
    ∃ α φ, (D.halfEdges v)[i]? = some α ∧ (topData D).RunsAlong g
      (endSegment ((1 - s : ℝ) * a + (s : ℝ) * z) ((1 - t : ℝ) * a + (t : ℝ) * z) x) α.1 φ ∧
        (s = 0 → cond α.2 (φ 0 = 0) (φ 1 = 1)) := by
  rw [List.getElem?_map, Option.map_eq_some_iff] at hx
  obtain ⟨⟨e, d⟩, hα, rfl⟩ := hx
  obtain ⟨ψ, h0, hm, hc, hI, hψ⟩ := hs.2.2.2.2.1 i _ z hα hz
  have hθ : MapsTo (fun r : ℝ => s + (t - s) * r) (Icc 0 1) (Icc 0 1) := fun r hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hθm : StrictMono fun r : ℝ => s + (t - s) * r := fun r r' h => by
    have := mul_lt_mul_of_pos_left h (sub_pos.2 hst)
    simp only
    linarith
  have hpt : ∀ r : ℝ, (1 - (s + (t - s) * r) : ℝ) * a + ((s + (t - s) * r : ℝ) : ℂ) * z =
      (1 - r : ℝ) * ((1 - s : ℝ) * a + (s : ℝ) * z) +
        (r : ℝ) * ((1 - t : ℝ) * a + (t : ℝ) * z) := fun r => by
    push_cast
    ring
  cases d with
  | true =>
    refine ⟨_, fun r => ψ (s + (t - s) * r), hα, ⟨rfl, fun r hr r' hr' h => hm (hθ hr) (hθ hr')
      (hθm h), hc.comp (by fun_prop) hθ, hI.comp hθ, fun r hr => ?_⟩, fun h => by simp [h, h0]⟩
    rw [endSegment_path]
    exact (hψ _ (hθ hr)).trans (congrArg g (hpt r))
  | false =>
    have hsub : ∀ r ∈ Icc (0 : ℝ) 1, 1 - r ∈ Icc (0 : ℝ) 1 := fun r hr =>
      ⟨by linarith [hr.2], by linarith [hr.1]⟩
    refine ⟨_, fun r => 1 - ψ (s + (t - s) * (1 - r)), hα, ⟨rfl, fun r hr r' hr' h => ?_, ?_,
      fun r hr => hsub _ (hI (hθ (hsub r hr))), fun r hr => ?_⟩, fun h => by simp [h, h0]⟩
    · have := hm (hθ (hsub r' hr')) (hθ (hsub r hr)) (hθm (by linarith))
      simp only
      linarith
    · exact continuousOn_const.sub (hc.comp (by fun_prop) fun r hr => hθ (hsub r hr))
    · rw [endSegment_path]
      exact (hψ _ (hθ (hsub r hr))).trans (congrArg g (hpt (1 - r)))

/-- A half-edge of a star runs along its leg. -/
theorem exists_runsAlong_whole (hs : D.IsStar g Q v a p) {i : ℕ} {x : C × Bool} {z : ℂ}
    (hx : (D.ends v)[i]? = some x) (hz : p[i]? = some z) :
    ∃ α φ, (D.halfEdges v)[i]? = some α ∧ (topData D).RunsAlong g (endSegment a z x) α.1 φ ∧
      cond α.2 (φ 0 = 0) (φ 1 = 1) := by
  obtain ⟨α, φ, h1, h2, h3⟩ := exists_runsAlong_leg hs hx hz le_rfl zero_lt_one le_rfl
  exact ⟨α, φ, h1, by simpa using h2, h3 rfl⟩

/-- The abscissa at which the segment from `a` to `z` passes the middle line. -/
def crossing (a z : ℂ) : ℝ :=
  a.re + (a.im - 1 / 2) / (a.im - z.im) * (z.re - a.re)

/-- The point at which the segment passes the middle line. -/
theorem crossing_eq {a z : ℂ} (h : z.im < a.im) :
    ((1 - (a.im - 1 / 2) / (a.im - z.im) : ℝ) : ℂ) * a +
      ((a.im - 1 / 2) / (a.im - z.im) : ℝ) * z = ⟨crossing a z, 1 / 2⟩ := by
  have h0 : a.im - z.im ≠ 0 := (sub_pos.2 h).ne'
  apply Complex.ext
  · simp only [crossing, Complex.add_re, Complex.re_ofReal_mul]
    ring
  · simp only [Complex.add_im, Complex.im_ofReal_mul]
    field_simp
    ring

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The lower part of a leg. -/
theorem exists_path_eq {a z x : ℂ} (ha : 1 / 2 < a.im) (hz : z.im < 1 / 2) (hx : x ∈ segment ℝ a z)
    (hx' : x.im ≤ 1 / 2) (c : C × Bool) :
    ∃ u ∈ Icc (0 : ℝ) 1, x = (endSegment ⟨crossing a z, 1 / 2⟩ z c).path u := by
  obtain ⟨r, hr, rfl⟩ := mem_segment_iff_exists.1 hx
  set τ := (a.im - 1 / 2) / (a.im - z.im) with hτ
  have h0 : 0 < a.im - z.im := by linarith
  have hτ1 : τ < 1 := (div_lt_one h0).2 (by linarith)
  have hle : τ ≤ r := by
    rw [hτ, div_le_iff₀ h0]
    simp only [Complex.add_im, Complex.im_ofReal_mul] at hx'
    linarith
  set u := (r - τ) / (1 - τ) with hu
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.2 hle) (sub_pos.2 hτ1).le,
    (div_le_one (sub_pos.2 hτ1)).2 (by linarith [hr.2])⟩
  have hru : r = τ + (1 - τ) * u := by
    rw [hu, mul_div_cancel₀ _ (sub_pos.2 hτ1).ne']
    ring
  refine ⟨cond c.2 u (1 - u), ?_, ?_⟩
  · cases c.2
    · exact ⟨by simpa using hu'.2, by simpa using hu'.1⟩
    · exact hu'
  · have h1 : cond c.2 (cond c.2 u (1 - u)) (1 - cond c.2 u (1 - u)) = u := by
      cases c.2 <;> simp
    rw [endSegment_path, h1, ← crossing_eq (by linarith), ← hτ, hru]
    push_cast
    ring

/-- The lower part of a leg of a star. -/
theorem exists_runsAlong_low (hs : D.IsStar g Q v a p) {i : ℕ} {x : C × Bool} {z : ℂ}
    (hx : (D.ends v)[i]? = some x) (hz : p[i]? = some z) (ha : 1 / 2 < a.im) (hz' : z.im < 1 / 2) :
    ∃ e φ, (topData D).RunsAlong g (endSegment ⟨crossing a z, 1 / 2⟩ z x) e φ := by
  have h0 : 0 < a.im - z.im := by linarith
  obtain ⟨α, φ, -, h, -⟩ := exists_runsAlong_leg hs hx hz (div_pos (sub_pos.2 ha) h0).le
    ((div_lt_one h0).2 (by linarith)) le_rfl
  rw [crossing_eq (by linarith)] at h
  exact ⟨α.1, φ, by simpa using h⟩

/-- The crossing is between the ends of the segment. -/
theorem crossing_mem {a z : ℂ} (ha : 1 / 2 < a.im) (hz : z.im < 1 / 2) :
    (⟨crossing a z, 1 / 2⟩ : ℂ) ∈ segment ℝ a z := by
  have h0 : 0 < a.im - z.im := by linarith
  exact mem_segment_iff_exists.2 ⟨_, ⟨(div_pos (sub_pos.2 ha) h0).le,
    ((div_lt_one h0).2 (by linarith)).le⟩, crossing_eq (by linarith)⟩

/-- The crossing as a point of the bottom side of the upper half. -/
theorem squeeze_crossing_mem {a z : ℂ} (ha : 1 / 2 < a.im) (hz : z.im < 1 / 2) :
    squeeze ⟨crossing a z, 0⟩ ∈ segment ℝ a z := by
  simpa [squeeze] using crossing_mem ha hz

/-! ### Slices -/

/-- The slab of a vertex beside the strands `l`. -/
theorem isSlab_vertex {l m : List (C × Bool)} {b b₀ : ℕ → ℝ} {x₀ u w : ℝ}
    (hu : 0 ≤ u) (hw : w ≤ 1) (e₀ : D.ends v = m) (hg : InjOn g unitSquare)
    (hs : D.IsStar g (Icc u w ×ℂ Icc 0 1) v ⟨x₀, 1 / 4⟩ p)
    (hp : ∀ i < m.length, p[i]? = some ⟨b (l.length + i), 0⟩)
    (hp' : ∀ z ∈ p, ∃ i < m.length, z = ⟨b (l.length + i), 0⟩)
    (hl : ∀ i (hi : i < l.length), ∃ e φ,
      (topData D).RunsAlong g (endSegment ⟨b₀ i, 1 / 2⟩ ⟨b i, 0⟩ l[i]) e φ)
    (hedge : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (1 / 2),
      x.re ∉ Icc u w → D.edge e t = g x → ∃ i, ∃ hi : i < l.length, ∃ r ∈ Icc (0 : ℝ) 1,
        x = (endSegment ⟨b₀ i, 1 / 2⟩ ⟨b i, 0⟩ l[i]).path r)
    (hvertex : ∀ v', ∀ x ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (1 / 2), x.re ∉ Icc u w →
      D.vertex v' ≠ g x) :
    IsSlab (topData D) g (besides l [] 0 m.length b₀ b ++ List.ofFn (leaving l.length x₀ b m))
      [⟨⟨x₀, 1 / 4⟩, m, (D.vertexColour v ≫ castLine e₀) ≫ toEnds m, leaving l.length x₀ b m⟩] := by
  have hleg : ∀ i : Fin m.length, ∃ α φ, (D.halfEdges v)[i.1]? = some α ∧
      (topData D).RunsAlong g (leaving l.length x₀ b m i) α.1 φ ∧ cond α.2 (φ 0 = 0) (φ 1 = 1) := by
    intro i
    exact exists_runsAlong_whole hs (by rw [e₀]; exact List.getElem?_eq_getElem i.2) (hp i i.2)
  have hQ := isPiece_column hu hw le_rfl
  have hsq : ∀ x ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (1 / 2), x.im ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨hx.2.1, by linarith [hx.2.2]⟩
  refine ⟨fun s hs => ?_, fun e t ht he => ?_, fun w' hw' => ?_, fun v' hv' => ?_⟩
  · simp only [besides, List.mem_append, List.mem_mapIdx, List.mem_ofFn', List.mapIdx_nil,
      List.not_mem_nil, or_false] at hs
    rcases hs with ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
    · exact hl i hi
    · obtain ⟨α, φ, -, h, -⟩ := hleg i
      exact ⟨α.1, φ, h⟩
  · obtain ⟨x, hx, hxe⟩ := he
    by_cases hxQ : x.re ∈ Icc u w
    · obtain ⟨z, hz, hxz⟩ := exists_mem_segment_of_isStar hg hQ hs ht ⟨hxQ, hsq x hx⟩ hxe.symm
      obtain ⟨i, hi, rfl⟩ := hp' z hz
      obtain ⟨r, hr, rfl⟩ := mem_segment_iff_exists.1 hxz
      refine ⟨_, List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨⟨i, hi⟩, rfl⟩),
        cond m[i].2 r (1 - r), ?_, hxe.symm.trans (congrArg g ?_)⟩
      · cases m[i].2
        · exact ⟨by simpa using hr.2, by simpa using hr.1⟩
        · exact hr
      · rw [leaving, endSegment_path]
        cases m[i].2 <;> simp
    · obtain ⟨i, hi, r, hr, rfl⟩ := hedge e t ht x hx hxQ hxe.symm
      exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_mapIdx.2 ⟨i, hi, rfl⟩)),
        r, hr, hxe.symm⟩
  · obtain rfl := List.mem_singleton.1 hw'
    refine ⟨v, hs.2.2.2.1, e₀, ?_, hleg⟩
    subst e₀
    simp [topData]
  · obtain ⟨x, hx, hxv⟩ := hv'
    by_cases hxQ : x.re ∈ Icc u w
    · obtain ⟨rfl, rfl⟩ := eq_of_isStar_of_vertex_eq hg hQ hs ⟨hxQ, hsq x hx⟩ hxv.symm
      exact ⟨_, List.mem_singleton_self _, hxv.symm⟩
    · exact absurd hxv.symm (hvertex v' x hx hxQ)

end Links5.StringNet

end
