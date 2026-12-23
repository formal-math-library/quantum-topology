/-
The simplices on the circles of a triangulated surface are those of the disc sides.
-/
import Canon.Lemmas.Combinatorics.FinePattern.SurfaceComplex
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.CircleSimplices
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.CollapsedGluing
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.TrianglesAtEdge
import Canon.Lemmas.TopManifold.Basic

/-!
# The circles of a triangulated surface and the sides of its discs

An edge of a triangulated surface lies in one triangle exactly when its middle is a boundary
point, so the edges on the circles are the sides of the discs; no triangle lies on the circles and
a vertex there is an end of an edge there.

## Main results

* `ShortProofs.TuraevViroExtended.onCircles_pair_iff`
* `ShortProofs.TuraevViroExtended.card_le_two_of_onCircles`
* `ShortProofs.TuraevViroExtended.exists_discDart_of_onCircles`
-/

open Set Function Topology BordismB TuraevViro PreAbstractSimplicialComplex
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S : BordismB (ClosedOrientedManifold.empty 1) N} {T : SurfaceTriangulation reversed S p}

/-- **The edges on the circles are the sides of the discs.** -/
theorem onCircles_pair_iff (d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart) :
    T.OnCircles {d.1.1, d.1.2} ↔
      (∃ j, T.closure.face d = Sum.inr j) ∨ ∃ j, T.closure.face d.swap = Sum.inr j := by
  classical
  have hS : TopManifold.IsTopologicalManifold 2 S.carrier :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩
  have hK : TopManifold.IsTopologicalManifold 2 T.triangulation.complex.stdRealization :=
    hS.of_homeomorph T.triangulation.toHomeomorph.symm
  set a := d.1.1 with ha
  set c := d.1.2 with hc
  have hne : a ≠ c := d.2.1
  have he : ({a, c} : Finset (Fin T.triangulation.numVertices)) ∈
      FinePattern.smallFaces T.triangulation.complex :=
    ⟨d.2.2, Or.inl (Finset.card_pair hne)⟩
  set m := FinePattern.middle T.triangulation.complex he.1 with hm
  have hval : ∀ i, (m : Fin T.triangulation.numVertices → ℝ) i =
      if i ∈ ({a, c} : Finset _) then (2 : ℝ)⁻¹ else 0 := fun i => by
    rw [hm]
    show (if i ∈ ({a, c} : Finset _) then (({a, c} : Finset _).card : ℝ)⁻¹ else 0) = _
    rw [Finset.card_pair hne]
    norm_num
  have hms : (m : Fin T.triangulation.numVertices → ℝ) ∈
      stdSimplex ℝ (Fin T.triangulation.numVertices) := by
    obtain ⟨s, -, hs, -⟩ := mem_iUnion₂.1 m.2
    exact hs
  -- the middle is a point of the circles exactly when the edge is on them
  have hcirc : m ∈ TopManifold.boundary 2 T.triangulation.complex.stdRealization ↔
      T.OnCircles {a, c} := by
    rw [← TopManifold.preimage_boundary T.triangulation.toHomeomorph, mem_preimage,
      topBoundary_eq_range_outCollar]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨⟨_, hms⟩, y, ⟨m.2, hy.symm⟩, fun i hi => ?_⟩
      show 0 < (m : Fin T.triangulation.numVertices → ℝ) i
      rw [hval, if_pos hi]
      norm_num
    · intro h
      obtain ⟨y, hx, hy⟩ := exists_isCirclePoint_of_onCircles h ⟨_, hms⟩ fun i hi => by
        show (m : Fin T.triangulation.numVertices → ℝ) i = 0
        rw [hval, if_neg hi]
      exact ⟨y, hy.symm⟩
  rw [← hcirc, ← FinePattern.ncard_trianglesAt_eq_one_iff T.triangulation.complex hK hne he]
  -- the triangles at the edge are on the two sides
  have hmem : ∀ e,
      e ∈ FinePattern.trianglesAt (FinePattern.smallFaces T.triangulation.complex) a c ↔ ∃ t,
        (T.closure.face d = Sum.inl t ∨ T.closure.face d.swap = Sum.inl t) ∧
        e ≠ a ∧ e ≠ c ∧ triangleVertices t = {a, c, e} := by
    intro e
    constructor
    · rintro ⟨hea, hec, hf, -⟩
      obtain ⟨t, ht⟩ := exists_triangle_of_mem_linkEdges
        (K := T.triangulation.complex.toPreAbstractSimplicialComplex) (x := a) (e := {c, e})
        (mem_linkEdges.2 ⟨Finset.card_pair hec.symm, by simp [hne, hea.symm], hf⟩)
      refine ⟨t, face_eq_or_face_swap_eq T.closure (ht ▸ ?_), hea, hec, ht⟩
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto
    · rintro ⟨t, -, hea, hec, ht⟩
      obtain ⟨hf, h3⟩ := triangleVertices_mem t
      rw [ht] at hf h3
      exact ⟨hea, hec, hf, Or.inr h3⟩
  have hthird : ∀ t, (T.closure.face d = Sum.inl t ∨ T.closure.face d.swap = Sum.inl t) →
      ∃ e, e ≠ a ∧ e ≠ c ∧ triangleVertices t = {a, c, e} := by
    intro t ht
    have hsub : ({a, c} : Finset _) ⊆ triangleVertices t := by
      rcases ht with h | h
      · exact pair_subset_of_face T.closure h
      · exact (Finset.pair_comm a c).le.trans (pair_subset_of_face T.closure h)
    obtain ⟨e, hen, hins⟩ := Finset.exists_eq_insert_iff.2
      ⟨hsub, by rw [Finset.card_pair hne, (triangleVertices_mem t).2]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hen
    refine ⟨e, hen.1, hen.2, hins.symm.trans ?_⟩
    rw [Finset.insert_comm, Finset.pair_comm e c]
  constructor
  · intro h1
    rcases h : T.closure.face d with t | j
    swap
    · exact Or.inl ⟨j, rfl⟩
    rcases h' : T.closure.face d.swap with t' | j
    swap
    · exact Or.inr ⟨j, rfl⟩
    exfalso
    obtain ⟨e, hea, hec, ht⟩ := hthird t (Or.inl h)
    obtain ⟨e', hea', hec', ht'⟩ := hthird t' (Or.inr h')
    obtain ⟨u, hu⟩ := Set.ncard_eq_one.1 h1
    have i1 := (hmem e).2 ⟨t, Or.inl h, hea, hec, ht⟩
    have i2 := (hmem e').2 ⟨t', Or.inr h', hea', hec', ht'⟩
    rw [hu, mem_singleton_iff] at i1 i2
    refine face_ne_face_swap T.closure h ?_
    rw [h', triangleVertices_injective (ht.trans (i1.trans i2.symm ▸ ht'.symm))]
  · intro h
    refine le_antisymm ((Set.ncard_le_one (toFinite _)).2 fun e he' e' he'' => ?_)
      (FinePattern.ncard_trianglesAt_of_surface T.triangulation.complex hK hne he).1
    obtain ⟨t, ht, hea, hec, hv⟩ := (hmem e).1 he'
    obtain ⟨t', ht', hea', hec', hv'⟩ := (hmem e').1 he''
    have htt : t = t' := by
      rcases h with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp only [hj, reduceCtorEq, false_or, or_false] at ht ht'
      all_goals exact Sum.inl_injective (ht.symm.trans ht')
    subst htt
    have hi : e ∈ ({a, c, e'} : Finset _) := by rw [← hv', hv]; simp
    simpa [hea, hec] using hi

/-- **No triangle lies on the circles.** -/
theorem card_le_two_of_onCircles {a : Finset (Fin T.triangulation.numVertices)}
    (h : T.OnCircles a) : a.card ≤ 2 := by
  classical
  by_contra hlt
  set O := {z : T.triangulation.complex.stdRealization |
    ∀ v ∈ a, 0 < (z : Fin T.triangulation.numVertices → ℝ) v}
  have hO : IsOpen O := by
    have e : O = ⋂ v ∈ a, {z : T.triangulation.complex.stdRealization |
        0 < (z : Fin T.triangulation.numVertices → ℝ) v} := by
      ext z; simp only [O, mem_iInter, mem_ofPred_eq]
    rw [e]
    exact isOpen_biInter_finset fun v _ =>
      isOpen_Ioi.preimage ((continuous_apply v).comp continuous_subtype_val)
  obtain ⟨x₀, y₀, ⟨hx₀, he₀⟩, hpos⟩ := id h
  -- the open triangle is on the circles
  have hsub : T.triangulation.toHomeomorph '' O ⊆
      range fun y => S.outCollar ((⟨0, le_rfl⟩ : EuclideanHalfSpace 1), y) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 z.2
    have has : a ⊆ s := fun v hv => by_contra fun hn => (hz v hv).ne' (hzs.2 v hn)
    have e : a = s := Finset.eq_of_subset_of_card_le has
      ((T.closure.card_le_three s hs).trans (by omega))
    obtain ⟨y, hx, hy⟩ := exists_isCirclePoint_of_onCircles h ⟨z.1, hzs.1⟩ (e ▸ hzs.2)
    exact ⟨y, hy.symm⟩
  -- but the collar leaves them
  have hopen : IsOpen ((fun t : ℝ => S.outCollar (Manifold.halfLineMk t, y₀)) ⁻¹'
      (T.triangulation.toHomeomorph '' O)) :=
    (T.triangulation.toHomeomorph.isOpenMap _ hO).preimage
      (S.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
        (Manifold.continuous_halfLineMk.prodMk continuous_const))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0
    ⟨⟨_, hx₀⟩, hpos, he₀.trans (by rw [zero_eq_halfLineMk])⟩
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  obtain ⟨y, hy⟩ := hsub (hball hmem)
  have e := congrArg (fun q => (Prod.fst q).1 0) (S.injective_outCollar hy)
  simp [Manifold.halfLineMk] at e
  linarith

/-- A vertex on the circles is an end of an edge on the circles. -/
theorem exists_pair_of_onCircles {v : Fin T.triangulation.numVertices} (h : T.OnCircles {v}) :
    ∃ w, w ≠ v ∧ {v, w} ∈ T.triangulation.faces ∧ T.OnCircles {v, w} := by
  classical
  obtain ⟨x₀, y₀, ⟨hx₀, he₀⟩, hpos⟩ := h
  have hv₀ := hpos v (Finset.mem_singleton_self v)
  -- the coordinates of the points of the circles
  let X : N.carrier → T.triangulation.complex.stdRealization := fun y =>
    T.triangulation.toHomeomorph.symm (S.outCollar (⟨0, le_rfl⟩, y))
  have hX : Continuous X := T.triangulation.toHomeomorph.symm.continuous.comp
    (S.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hXinj : Injective X := fun y y' e => congrArg Prod.snd (S.injective_outCollar
    (T.triangulation.toHomeomorph.symm.injective e))
  have hopen : IsOpen {y | 0 < (X y : Fin T.triangulation.numVertices → ℝ) v} :=
    isOpen_Ioi.preimage ((continuous_apply v).comp (continuous_subtype_val.comp hX))
  have h₀ : y₀ ∈ {y | 0 < (X y : Fin T.triangulation.numVertices → ℝ) v} := by
    show 0 < (X y₀ : Fin T.triangulation.numVertices → ℝ) v
    rwa [show X y₀ = ⟨_, hx₀⟩ from T.triangulation.toHomeomorph.symm_apply_eq.2 he₀.symm]
  obtain ⟨y, hy, w, hwv, hw⟩ : ∃ y, 0 < (X y : Fin T.triangulation.numVertices → ℝ) v ∧
      ∃ w, w ≠ v ∧ (X y : Fin T.triangulation.numVertices → ℝ) w ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : {y | 0 < (X y : Fin T.triangulation.numVertices → ℝ) v} ⊆ {y₀} := fun y hy => by
      refine hXinj (Subtype.ext (funext fun i => ?_))
      have key : ∀ y' ∈ {y | 0 < (X y : Fin T.triangulation.numVertices → ℝ) v},
          (X y' : Fin T.triangulation.numVertices → ℝ) i = if i = v then 1 else 0 := by
        intro y' hy'
        obtain ⟨s, -, ⟨-, h1⟩, -⟩ := mem_iUnion₂.1 (X y').2
        split_ifs with hi
        · subst hi
          rw [← h1]
          exact (Finset.sum_eq_single i (fun j _ hj => hall y' hy' j hj)
            (fun hh => absurd (Finset.mem_univ i) hh)).symm
        · exact hall y' hy' i hi
      rw [key y hy, key y₀ h₀]
    have hsingle : IsOpen ({y₀} : Set N.carrier) := by
      rwa [← (hsub.antisymm (singleton_subset_iff.2 h₀))]
    set φ := chartAt (EuclideanSpace ℝ (Fin 1)) y₀
    have himg : IsOpen (φ '' {y₀}) := φ.isOpen_image_of_subset_source hsingle
      (singleton_subset_iff.2 (mem_chart_source _ y₀))
    rw [image_singleton] at himg
    exact not_isOpen_singleton _ himg
  obtain ⟨s, hs, hXs⟩ := mem_iUnion₂.1 (X y).2
  have hmem : ∀ i, (X y : Fin T.triangulation.numVertices → ℝ) i ≠ 0 → i ∈ s :=
    fun i hi => by_contra fun hn => hi (hXs.2 i hn)
  refine ⟨w, hwv, T.triangulation.down_closed s hs _ ?_ (Finset.insert_nonempty _ _),
    ⟨_, hXs.1⟩, y, ⟨(X y).2, T.triangulation.toHomeomorph.apply_symm_apply _⟩, fun i hi => ?_⟩
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hmem v hy.ne', hmem w hw⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    exacts [hy, (hXs.1.1 i).lt_of_ne' hw]

/-- **A simplex on the circles lies in a side of a disc.** -/
theorem exists_discDart_of_onCircles {a : Finset (Fin T.triangulation.numVertices)}
    (ha : a ∈ T.triangulation.faces) (h : T.OnCircles a) :
    ∃ j, ∃ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      T.closure.face d = Sum.inr j ∧ a ⊆ {d.1.1, d.1.2} := by
  classical
  obtain ⟨x, y, hxy, hpos⟩ := id h
  suffices hp : ∃ u w, u ≠ w ∧ {u, w} ∈ T.triangulation.faces ∧ T.OnCircles {u, w} ∧
      a ⊆ {u, w} by
    obtain ⟨u, w, hne, hf, hc, hsub⟩ := hp
    rcases (onCircles_pair_iff ⟨(u, w), hne, hf⟩).1 hc with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨j, _, hj, hsub⟩
    · exact ⟨j, _, hj, hsub.trans (Finset.pair_comm u w).le⟩
  obtain hc | hc : a.card = 1 ∨ a.card = 2 := by
    have := Finset.card_pos.2 (T.triangulation.nonempty_of_mem a ha)
    have := card_le_two_of_onCircles h
    omega
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
    obtain ⟨w, hwv, hf, hw⟩ := exists_pair_of_onCircles h
    exact ⟨v, w, hwv.symm, hf, hw, by simp⟩
  · obtain ⟨u, w, hne, rfl⟩ := Finset.card_eq_two.1 hc
    exact ⟨u, w, hne, ha, h, subset_rfl⟩

end ShortProofs.TuraevViroExtended
