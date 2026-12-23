/-
General facts on ribbon graphs in an oriented manifold.
-/
import Canon.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Analysis.Complex.Circle

/-!
# Ribbon graphs in a manifold: general facts

* `RibbonGraphB.InManifold.Drawing.mk`: the drawing with a given diagram, domain and embedding;
  `RibbonGraphB.InManifold.Drawing.isOpen_nhd`, `RibbonGraphB.InManifold.Drawing.support_subset_nhd`,
  `RibbonGraphB.InManifold.Drawing.contMDiffOn_chart`, `RibbonGraphB.InManifold.Drawing.injOn_chart`,
  `RibbonGraphB.InManifold.Drawing.preservesAt_chart`: the conditions that a drawing satisfies.
* `RibbonGraphB.InManifold.Drawing.chart_mem_support_iff`: through the embedding of a drawing, the
  points of the graph are the points of the diagram.
* `RibbonGraphB.InManifold.void`: the empty ribbon graph, which every oriented manifold has;
  `RibbonGraphB.InManifold.Drawing.void_graph`: in a manifold with a point it is drawn.
* `RibbonGraphB.InManifold.eq_void_or_exists_graph_eq`, `RibbonGraphB.InManifold.exists_graph_eq`:
  every ribbon graph is the empty graph or the graph of a drawing, and in a manifold with a point
  every ribbon graph is the graph of a drawing.
* `RibbonGraphB.InManifold.support_eq_figure`, `RibbonGraphB.InManifold.ext_figure`: the points of
  a ribbon graph are those of its ribbons and coupons, and a ribbon graph is determined by its
  figure.
* `RibbonGraphB.InManifold.isCompact_support`: the set of points of a ribbon graph is compact.
* `RibbonGraphB.InManifold.finrank_eq_three`: a manifold that contains a ribbon graph with at
  least one point has dimension three.
* `RibbonGraphB.InManifold.Drawing.disjoint_nhd_of_chart_eq`: an embedding does not draw a graph
  both for an orientation and for the opposite one.
* `RibbonGraphB.IsSameCoupon.refl`, `RibbonGraphB.IsSameCoupon.symm`,
  `RibbonGraphB.IsSameCoupon.trans`, `RibbonGraphB.IsSameCoupon.range_eq`,
  `RibbonGraphB.IsSameCoupon.comp_left`: being the same coupon is reflexive, symmetric and
  transitive, the two squares have the same points, and their images under a map are the same
  coupon.
* `RibbonGraphB.InManifold.carries_id`: the identity carries every ribbon graph onto itself.
* `RibbonGraphB.InManifold.Drawing.exists_circleMap_of_disc`: the boundary of a flat disc of the
  domain of a drawing, which meets the diagram at most in its centre, is carried by the embedding
  to a closed curve in the complement of the graph.
* `RibbonGraphB.InManifold.Drawing.restrict`: the same drawing, with its embedding restricted to
  a smaller open set; it draws the same graph.
* `RibbonGraphB.disc_eq_of_circle_eq`: a flat disc is determined by its boundary circle.
-/

open CategoryTheory MonoidalCategory Set Module
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- A flat disc is determined by its boundary circle: if the closed curves
`z ↦ p + (re z) u + (im z) v` and `z ↦ p' + (re z) u' + (im z) v'` coincide, then the two discs
have the same centre and the same radii. -/
theorem disc_eq_of_circle_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {p u v p' u' v' : V}
    (h : ∀ z : Circle, p + (z : ℂ).re • u + (z : ℂ).im • v =
      p' + (z : ℂ).re • u' + (z : ℂ).im • v') : p = p' ∧ u = u' ∧ v = v' := by
  have h1 : p + u = p' + u' := by simpa using h 1
  have h2 : p - u = p' - u' := by
    have := h (-1)
    simpa [sub_eq_add_neg] using this
  have h3 : p + v = p' + v' := by
    have := h ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
    simpa using this
  have hp : p = p' := by
    have h4 : (2 : ℝ) • p = (2 : ℝ) • p' := by
      rw [two_smul, two_smul]
      calc p + p = (p + u) + (p - u) := by abel
        _ = (p' + u') + (p' - u') := by rw [h1, h2]
        _ = p' + p' := by abel
    exact smul_right_injective V (two_ne_zero' ℝ) h4
  subst hp
  exact ⟨rfl, add_left_cancel h1, add_left_cancel h3⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A parametrised square is the same coupon as itself. -/
theorem IsSameCoupon.refl {X : Type*} (w : unitSquare → X) :
    IsSameCoupon w w :=
  ⟨Homeomorph.refl _, fun _ => rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ _ _ h => h⟩

/-- Two parametrised squares that are the same coupon have the same points. -/
theorem IsSameCoupon.range_eq {X : Type*} {w w' : unitSquare → X}
    (h : IsSameCoupon w w') : range w' = range w := by
  obtain ⟨ρ, hρ, -⟩ := h
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨ρ q, (hρ q).symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨ρ.symm q, by rw [hρ, ρ.apply_symm_apply]⟩

/-- Being the same coupon is symmetric: the inverse change of parametrisation also carries each
base onto itself from left to right. -/
theorem IsSameCoupon.symm {X : Type*} {w w' : unitSquare → X}
    (h : IsSameCoupon w w') : IsSameCoupon w' w := by
  obtain ⟨ρ, hρ, hb, hm⟩ := h
  have hb' : ∀ q : unitSquare, ((ρ.symm q : ℝ × ℝ).2 = 0 ↔ (q : ℝ × ℝ).2 = 0) ∧
      ((ρ.symm q : ℝ × ℝ).2 = 1 ↔ (q : ℝ × ℝ).2 = 1) := fun q => by
    have h1 := hb (ρ.symm q)
    rw [ρ.apply_symm_apply] at h1
    exact ⟨h1.1.symm, h1.2.symm⟩
  refine ⟨ρ.symm, fun q => by rw [hρ, ρ.apply_symm_apply], hb', fun q q' hqq hq hle => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have h2 : (ρ.symm q' : ℝ × ℝ).2 = (ρ.symm q : ℝ × ℝ).2 := by
    rcases hq with h0 | h1
    · rw [(hb' q).1.2 h0, (hb' q').1.2 (hqq ▸ h0)]
    · rw [(hb' q).2.2 h1, (hb' q').2.2 (hqq ▸ h1)]
  have h3 : (ρ.symm q' : ℝ × ℝ).2 = 0 ∨ (ρ.symm q' : ℝ × ℝ).2 = 1 := by
    rcases hq with h0 | h1
    · exact Or.inl ((hb' q').1.2 (hqq ▸ h0))
    · exact Or.inr ((hb' q').2.2 (hqq ▸ h1))
  have h4 := hm (ρ.symm q') (ρ.symm q) h2 h3 hlt.le
  rw [ρ.apply_symm_apply, ρ.apply_symm_apply] at h4
  have h5 : q = q' := Subtype.ext (Prod.ext (le_antisymm hle h4) hqq)
  rw [h5] at hlt
  exact lt_irrefl _ hlt

/-- Being the same coupon is transitive: changes of parametrisation compose. -/
theorem IsSameCoupon.trans {X : Type*} {w w' w'' : unitSquare → X}
    (h : IsSameCoupon w w') (h' : IsSameCoupon w' w'') : IsSameCoupon w w'' := by
  obtain ⟨ρ, hρ, hb, hm⟩ := h
  obtain ⟨ρ', hρ', hb', hm'⟩ := h'
  refine ⟨ρ'.trans ρ, fun q => by rw [hρ', hρ]; rfl,
    fun q => ⟨(hb (ρ' q)).1.trans (hb' q).1, (hb (ρ' q)).2.trans (hb' q).2⟩,
    fun q q' hqq hq hle => ?_⟩
  have h2 : (ρ' q : ℝ × ℝ).2 = (ρ' q' : ℝ × ℝ).2 := by
    rcases hq with h0 | h1
    · rw [(hb' q).1.2 h0, (hb' q').1.2 (hqq ▸ h0)]
    · rw [(hb' q).2.2 h1, (hb' q').2.2 (hqq ▸ h1)]
  have h3 : (ρ' q : ℝ × ℝ).2 = 0 ∨ (ρ' q : ℝ × ℝ).2 = 1 := hq.imp (hb' q).1.2 (hb' q).2.2
  exact hm (ρ' q) (ρ' q') h2 h3 (hm' q q' hqq hq hle)

/-- The images under any map of two squares that are the same coupon are the same coupon. -/
theorem IsSameCoupon.comp_left {X Y : Type*} {w w' : unitSquare → X}
    (h : IsSameCoupon w w') (f : X → Y) : IsSameCoupon (f ∘ w) (f ∘ w') := by
  obtain ⟨ρ, hρ, hb, hm⟩ := h
  exact ⟨ρ, fun q => congrArg f (hρ q), hb, hm⟩

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold I ∞ M] in
/-- The points of the image of a figure of space in a manifold are the images of its points. -/
theorem Figure.image_fst_union_iUnion_range (ψ : ℝ × ℝ × ℝ → M) (F : Figure C) :
    Sigma.fst '' (Figure.image I ψ F).1 ∪ ⋃ w ∈ (Figure.image I ψ F).2, range w.1 =
      ψ '' (Prod.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1) := by
  ext p
  simp only [Figure.image, mem_union, mem_iUnion, mem_image, mem_range, exists_prop,
    mem_ofPred_eq]
  constructor
  · rintro (⟨z, ⟨z', hz', rfl⟩, rfl⟩ | ⟨w, ⟨w', hw', -, hs⟩, q, rfl⟩)
    · exact ⟨z'.1, Or.inl ⟨z', hz', rfl⟩, rfl⟩
    · obtain ⟨q', hq'⟩ : w.1 q ∈ range (ψ ∘ w'.1) := hs.range_eq ▸ mem_range_self q
      exact ⟨w'.1 q', Or.inr ⟨w', hw', q', rfl⟩, hq'⟩
  · rintro ⟨p', (⟨z', hz', rfl⟩ | ⟨w', hw', q, rfl⟩), rfl⟩
    · exact Or.inl ⟨_, ⟨z', hz', rfl⟩, rfl⟩
    · exact Or.inr ⟨(ψ ∘ w'.1, w'.2), ⟨w', hw', rfl, IsSameCoupon.refl _⟩, q, rfl⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [IsManifold I ∞ M] in
/-- Two coloured points of a manifold with tangent and framing vectors are equal when the points
are equal and the vectors and colours, read in the model vector space, are equal. -/
theorem sigma_tangent_ext {x y : M} (h : x = y)
    {a : TangentSpace I x × TangentSpace I x × C} {b : TangentSpace I y × TangentSpace I y × C}
    (hab : (a : E × E × C) = b) :
    (⟨x, a⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) = ⟨y, b⟩ := by
  subst h
  exact congrArg _ hab

omit [IsManifold I ∞ M] in
/-- The differential of a map of space into a manifold composed with a map of space, read in
the model vector space, at a point whose image under the inner map is known. -/
theorem mfderiv_comp_apply_of_eq {g : ℝ × ℝ × ℝ → M} {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {q p : ℝ × ℝ × ℝ} (hq : f q = p) (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I g p)
    (hf : DifferentiableAt ℝ f q) (w : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (g ∘ f) q w : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I g p (fderiv ℝ f q w) := by
  subst hq
  rw [mfderiv_comp q hg hf.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

/-- The points of a diagram are the points of its figure: the points of its ribbons and the
points of its squares. -/
theorem Diagram.support_eq_figure {A B : Boundary C} (D : Diagram A B) :
    D.support = Prod.fst '' D.figure.1 ∪ ⋃ w ∈ D.figure.2, range w.1 := by
  ext p
  simp only [Diagram.support, Diagram.figure, Diagram.strandFigure, Diagram.couponFigure,
    mem_union, mem_iUnion, mem_image, mem_ofPred_eq, mem_range, exists_prop]
  constructor
  · rintro (⟨r, s, hs, rfl⟩ | ⟨c, q, hq, rfl⟩)
    · exact Or.inl ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨c, rfl⟩, ⟨q, hq⟩, rfl⟩
  · rintro (⟨z, ⟨r, s, hs, a, -, b, -, c, rfl⟩, rfl⟩ | ⟨w, ⟨c, rfl⟩, ⟨q, hq⟩, rfl⟩)
    · exact Or.inl ⟨r, s, hs, rfl⟩
    · exact Or.inr ⟨c, q, hq, rfl⟩

namespace InManifold

namespace Drawing

/-- The drawing with the diagram `D`, the domain `U` and the embedding `φ`. -/
def mk (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) (U : Set (ℝ × ℝ × ℝ))
    (φ : ℝ × ℝ × ℝ → M) (hU : IsOpen U) (hD : D.support ⊆ U)
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ φ U) (hinj : InjOn φ U)
    (ho : ∀ p ∈ U,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o φ p) :
    Drawing C o :=
  ⟨(D, U, φ), hU, hD, hφ, hinj, ho⟩

/-- The domain of a drawing is open. -/
theorem isOpen_nhd (P : Drawing C o) : IsOpen P.nhd :=
  P.2.1

/-- The domain of a drawing contains its diagram. -/
theorem support_subset_nhd (P : Drawing C o) : P.diagram.support ⊆ P.nhd :=
  P.2.2.1

/-- The embedding of a drawing is smooth on its domain. -/
theorem contMDiffOn_chart (P : Drawing C o) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ P.chart P.nhd :=
  P.2.2.2.1

/-- The embedding of a drawing is injective on its domain. -/
theorem injOn_chart (P : Drawing C o) : InjOn P.chart P.nhd :=
  P.2.2.2.2.1

/-- The embedding of a drawing preserves orientation at every point of its domain. -/
theorem preservesAt_chart (P : Drawing C o) (p : ℝ × ℝ × ℝ) (hp : p ∈ P.nhd) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o P.chart p :=
  P.2.2.2.2.2 p hp

/-- The embedding of a drawing is continuous on its domain. -/
theorem continuousOn_chart (P : Drawing C o) : ContinuousOn P.chart P.nhd :=
  P.contMDiffOn_chart.continuousOn

/-- The points of the graph of a drawing are the images of the points of its diagram. -/
theorem support_graph (P : Drawing C o) : P.graph.support = P.chart '' P.diagram.support := by
  ext x
  constructor
  · rintro ⟨P', hP', hx⟩
    have h : P'.chart '' P'.diagram.support = P.chart '' P.diagram.support :=
      congrArg InManifold.carrier hP'
    rw [← h]
    exact hx
  · exact fun hx => ⟨P, rfl, hx⟩

/-- The ribbons and coupons of the graph of a drawing are the image of the figure of its
diagram. -/
theorem figure_graph (P : Drawing C o) :
    P.graph.figure = Figure.image I P.chart P.diagram.figure :=
  rfl

/-- A point of the domain of a drawing goes to a point of the graph only if it is a point of the
diagram. -/
theorem chart_mem_support_iff (P : Drawing C o) {q : ℝ × ℝ × ℝ} (hq : q ∈ P.nhd) :
    P.chart q ∈ P.graph.support ↔ q ∈ P.diagram.support := by
  rw [support_graph]
  constructor
  · rintro ⟨q', hq', h⟩
    rw [← P.injOn_chart (P.support_subset_nhd hq') hq h]
    exact hq'
  · exact fun h => ⟨q, h, rfl⟩

/-- The embedding of a drawing is defined on a neighbourhood of the diagram. -/
theorem nhd_mem_nhdsSet (P : Drawing C o) : P.nhd ∈ 𝓝ˢ P.diagram.support :=
  P.isOpen_nhd.mem_nhdsSet.2 P.support_subset_nhd

/-- A manifold in which a diagram with at least one point is drawn has dimension three: the
differential of the embedding is a linear isomorphism from space. -/
theorem finrank_eq_three (P : Drawing C o) (h : P.diagram.support.Nonempty) :
    finrank ℝ E = 3 := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨A, -, -⟩ := P.preservesAt_chart p (P.support_subset_nhd hp)
  exact A.finrank_eq.symm.trans finrank_space

/-- An embedding does not draw a ribbon graph both for an orientation of the manifold and for
the opposite orientation: two such drawings have disjoint domains. -/
theorem disjoint_nhd_of_chart_eq (P : Drawing C o) (P' : Drawing C (-o))
    (h : P.chart = P'.chart) : Disjoint P.nhd P'.nhd := by
  rw [Set.disjoint_left]
  intro p hp hp'
  exact (P.preservesAt_chart p hp).not_neg (h ▸ P'.preservesAt_chart p hp')

/-- **Boundaries of discs.**  If the flat disc `{p + x u + y v : x² + y² ≤ 1}` lies in the domain
of a drawing and meets the diagram at most in its centre, the image of its boundary is a closed
curve in the complement of the graph. -/
theorem exists_circleMap_of_disc (P : Drawing C o) {p u v : ℝ × ℝ × ℝ}
    (hdisc : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • u + y • v ∈ P.diagram.support →
      x = 0 ∧ y = 0)
    (hnhd : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • u + y • v ∈ P.nhd) :
    ∃ μ : C(Circle, ↥(P.graph.support)ᶜ),
      ∀ z : Circle, (μ z : M) = P.chart (p + (z : ℂ).re • u + (z : ℂ).im • v) := by
  have hz : ∀ z : Circle, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    intro z
    have h1 := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h1
    linarith
  have hmem : ∀ z : Circle,
      P.chart (p + (z : ℂ).re • u + (z : ℂ).im • v) ∈ (P.graph.support)ᶜ := by
    intro z hzm
    have hn := hnhd _ _ (hz z).le
    obtain ⟨hx, hy⟩ := hdisc _ _ (hz z).le ((P.chart_mem_support_iff hn).1 hzm)
    have h1 := hz z
    rw [hx, hy] at h1
    norm_num at h1
  have hcont : Continuous fun z : Circle => P.chart (p + (z : ℂ).re • u + (z : ℂ).im • v) := by
    refine P.continuousOn_chart.comp_continuous ?_ fun z => hnhd _ _ (hz z).le
    fun_prop
  exact ⟨⟨fun z => ⟨_, hmem z⟩, Continuous.subtype_mk hcont _⟩, fun z => rfl⟩

/-- The same drawing, with its embedding restricted to a smaller open set that still contains
the diagram. -/
def restrict (P : Drawing C o) (U : Set (ℝ × ℝ × ℝ)) (hU : IsOpen U)
    (hsub : P.diagram.support ⊆ U) (hUP : U ⊆ P.nhd) : Drawing C o :=
  Drawing.mk P.diagram U P.chart hU hsub (P.contMDiffOn_chart.mono hUP) (P.injOn_chart.mono hUP)
    fun p hp => P.preservesAt_chart p (hUP hp)

/-- Restricting the embedding of a drawing does not change the graph that it draws. -/
theorem restrict_graph (P : Drawing C o) (U : Set (ℝ × ℝ × ℝ)) (hU : IsOpen U)
    (hsub : P.diagram.support ⊆ U) (hUP : U ⊆ P.nhd) :
    (P.restrict U hU hsub hUP).graph = P.graph :=
  rfl

end Drawing

/-- The diagram without ribbons and coupons has no point. -/
theorem _root_.RibbonGraphB.Diagram.void_support {A B : Boundary C} (hA : A.pts = ∅)
    (hB : B.pts = ∅) : (Diagram.void hA hB : Diagram A B).support = ∅ := by
  ext q
  simp only [Diagram.support, mem_union, mem_iUnion, mem_empty_iff_false, iff_false]
  rintro (⟨r, -⟩ | ⟨c, -⟩)
  · exact r.elim0
  · exact c.elim0

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The boundary without points has no point. -/
theorem _root_.RibbonGraphB.Boundary.empty_pts : (Boundary.empty : Boundary C).pts = ∅ :=
  rfl

/-- Two ribbon graphs of a manifold with the same points, the same ribbons and the same coupons
are equal. -/
theorem ext {T T' : InManifold C o} (hc : T.carrier = T'.carrier) (hs : T.strands = T'.strands)
    (hk : T.coupons = T'.coupons) : T = T' := by
  obtain ⟨c, s, k, h⟩ := T
  obtain ⟨c', s', k', h'⟩ := T'
  change c = c' at hc
  change s = s' at hs
  change k = k' at hk
  subst hc hs hk
  rfl

/-- The empty ribbon graph of an oriented manifold: no ribbon and no coupon.  Every oriented
manifold has it, the manifold without points included. -/
def void (o : Manifold.Orientation I M) : InManifold C o where
  carrier := ∅
  strands := ∅
  coupons := ∅
  exists_drawing := Or.inl ⟨rfl, rfl, rfl⟩

/-- The empty ribbon graph has no point. -/
theorem void_support (o : Manifold.Orientation I M) : (void o : InManifold C o).support = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨P, hP, hx⟩
  have h : P.chart '' P.diagram.support = (∅ : Set M) := congrArg InManifold.carrier hP
  rw [h] at hx
  exact hx

/-- The empty ribbon graph has no ribbon and no coupon. -/
theorem void_figure (o : Manifold.Orientation I M) :
    (void o : InManifold C o).figure = (∅, ∅) :=
  rfl

/-- The empty drawing in an oriented manifold with a point: no ribbon, no coupon, and an
embedding with empty domain, to which the point `x` only serves to give values. -/
def Drawing.void (o : Manifold.Orientation I M) (x : M) : Drawing C o :=
  Drawing.mk (Diagram.void Boundary.empty_pts Boundary.empty_pts) ∅ (fun _ => x) isOpen_empty
    (by rw [Diagram.void_support]) contMDiffOn_const (injOn_empty _)
    fun p hp => absurd hp (notMem_empty p)

/-- The empty drawing draws the empty ribbon graph. -/
theorem Drawing.void_graph (o : Manifold.Orientation I M) (x : M) :
    (Drawing.void o x : Drawing C o).graph = InManifold.void o := by
  have h1 : (fun _ : ℝ × ℝ × ℝ => x) '' (Diagram.void Boundary.empty_pts Boundary.empty_pts :
      Diagram (Boundary.empty : Boundary C) Boundary.empty).support = ∅ := by
    rw [Diagram.void_support, image_empty]
  have h2 : Figure.image I (fun _ : ℝ × ℝ × ℝ => x)
      (Diagram.void Boundary.empty_pts Boundary.empty_pts :
        Diagram (Boundary.empty : Boundary C) Boundary.empty).figure = (∅, ∅) := by
    rw [Diagram.void_figure]
    refine Prod.ext (image_empty _) (eq_empty_iff_forall_notMem.2 ?_)
    rintro w ⟨w₀, hw₀, -⟩
    exact hw₀
  exact ext h1 (congrArg Prod.fst h2) (congrArg Prod.snd h2)

/-- Every ribbon graph of a manifold is the empty graph or the graph of a drawing. -/
theorem eq_void_or_exists_graph_eq (T : InManifold C o) :
    T = void o ∨ ∃ P : Drawing C o, P.graph = T := by
  obtain ⟨carrier, strands, coupons, ⟨rfl, rfl, rfl⟩ | ⟨P, hc, hf⟩⟩ := T
  · exact Or.inl rfl
  · refine Or.inr ⟨P, ?_⟩
    subst hc
    obtain ⟨h1, h2⟩ := Prod.mk.inj hf
    subst h1 h2
    rfl

/-- Every ribbon graph of a manifold with a point is the graph of a drawing. -/
theorem exists_graph_eq [Nonempty M] (T : InManifold C o) : ∃ P : Drawing C o, P.graph = T := by
  obtain rfl | h := T.eq_void_or_exists_graph_eq
  · exact ⟨Drawing.void o (Classical.arbitrary M), Drawing.void_graph o _⟩
  · exact h

/-- The points of a ribbon graph form its set `carrier`: the empty set for the empty graph, and
the image of the points of the diagram for a graph that is drawn. -/
theorem support_eq_carrier (T : InManifold C o) : T.support = T.carrier := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact void_support o
  · exact P.support_graph

/-- The points of a ribbon graph are the points of its ribbons and the points of its coupons. -/
theorem support_eq_figure (T : InManifold C o) :
    T.support = Sigma.fst '' T.strands ∪ ⋃ w ∈ T.coupons, range w.1 := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · rw [void_support]
    simp [void]
  · rw [Drawing.support_graph, Diagram.support_eq_figure,
      ← Figure.image_fst_union_iUnion_range (I := I)]
    rfl

/-- **A ribbon graph is its figure.**  Two ribbon graphs of a manifold with the same ribbons and
the same coupons are equal: how a graph is drawn plays no role. -/
theorem ext_figure {T T' : InManifold C o} (h : T.figure = T'.figure) : T = T' := by
  have hs : T.carrier = T'.carrier := by
    rw [← support_eq_carrier, ← support_eq_carrier, support_eq_figure, support_eq_figure]
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1, h2]
  obtain ⟨carrier, strands, coupons, hT⟩ := T
  obtain ⟨carrier', strands', coupons', hT'⟩ := T'
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  change carrier = carrier' at hs
  change strands = strands' at h1
  change coupons = coupons' at h2
  subst hs h1 h2
  rfl

/-- The set of points of a ribbon graph is compact. -/
theorem isCompact_support (T : InManifold C o) : IsCompact T.support := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · rw [void_support]
    exact isCompact_empty
  · rw [Drawing.support_graph]
    exact P.diagram.isCompact_support.image_of_continuousOn
      (P.continuousOn_chart.mono P.support_subset_nhd)

/-- A manifold that contains a ribbon graph with at least one point has dimension three. -/
theorem finrank_eq_three (T : InManifold C o) (h : T.support.Nonempty) : finrank ℝ E = 3 := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · rw [void_support] at h
    exact absurd h not_nonempty_empty
  · rw [Drawing.support_graph] at h
    exact P.finrank_eq_three h.of_image

/-- A coupon of a ribbon graph comes with all its parametrisations: a square that is the same
coupon as a coupon of the graph, with the same colour, is a coupon of the graph. -/
theorem mem_coupons_of_isSameCoupon (T : InManifold C o) {w w' : unitSquare → M} {f : Arrow C}
    (h : (w, f) ∈ T.coupons) (hw : IsSameCoupon w w') : (w', f) ∈ T.coupons := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact absurd h (notMem_empty _)
  obtain ⟨w₀, hw₀, hf, hsame⟩ := h
  exact ⟨w₀, hw₀, hf, hsame.trans hw⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'} in
/-- A map carries a ribbon graph onto another one exactly when the ribbons of the second are the
images of the ribbons of the first and the coupons of the second are the images `φ ∘ w` of the
coupons `w` of the first, with the same colours: a coupon comes with all its parametrisations,
so that comparing squares as coupons amounts to comparing the sets of squares. -/
theorem carries_iff {φ : M → M'} {T : InManifold C o} {T' : InManifold C o'} :
    T.Carries φ T' ↔
      T'.strands = (fun z => ⟨φ z.1, mfderiv I I' φ z.1 z.2.1, mfderiv I I' φ z.1 z.2.2.1,
        z.2.2.2⟩) '' T.strands ∧
      T'.coupons = (fun w => (φ ∘ w.1, w.2)) '' T.coupons := by
  constructor
  · rintro ⟨hs, h1, h2⟩
    refine ⟨hs, Set.ext fun w' => ⟨fun hw' => ?_, ?_⟩⟩
    · obtain ⟨w, hw, hcol, ρ, hρ, hb, hm⟩ := h2 w' hw'
      refine ⟨(w.1 ∘ ρ, w.2),
        T.mem_coupons_of_isSameCoupon (f := w.2) hw ⟨ρ, fun _ => rfl, hb, hm⟩, ?_⟩
      exact Prod.ext (funext fun q => (hρ q).symm) hcol.symm
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨w', hw', hcol, hsame⟩ := h1 w hw
      have h := T'.mem_coupons_of_isSameCoupon (f := w'.2) hw' hsame.symm
      rwa [hcol] at h
  · rintro ⟨hs, hc⟩
    refine ⟨hs, fun w hw => ⟨(φ ∘ w.1, w.2), hc ▸ mem_image_of_mem _ hw, rfl,
      IsSameCoupon.refl _⟩, fun w' hw' => ?_⟩
    rw [hc] at hw'
    obtain ⟨w, hw, rfl⟩ := hw'
    exact ⟨w, hw, rfl, IsSameCoupon.refl _⟩

/-- The identity carries every ribbon graph onto itself. -/
theorem carries_id (T : InManifold C o) : Carries id T T := by
  refine carries_iff.2 ⟨?_, ?_⟩
  · ext z
    simp only [mem_image, id_eq, mfderiv_id]
    constructor
    · intro hz
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z', hz', rfl⟩
      exact hz'
  · ext w
    simp only [mem_image, Function.id_comp]
    constructor
    · intro hw
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w', hw', rfl⟩
      exact hw'

end InManifold

end RibbonGraphB
