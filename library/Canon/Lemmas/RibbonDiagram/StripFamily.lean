/-
Maps of space that put the coloured ribbon graphs in the strip upright and into the cube.
-/
import Canon.Lemmas.Analysis.CompactFamilyIsotopy
import Canon.Lemmas.RibbonDiagram.StripGraph
import Canon.Lemmas.RibbonGraph.DeformationFamily
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.EvalLaws.MotionDeformable
import Canon.Lemmas.RibbonGraph.OpenCube
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.GermMotion

/-!
# Ribbon graphs in the strip and maps of space

A diffeomorphism of space that moves only points between the planes of the strip carries a ribbon
graph in the strip to another one.  If the coupons of the image climb and if the image lies over the
unit square, then it is a ribbon diagram over the square.  In a smooth family of ribbon graphs a map
that has this effect at one time has it at all times near by, and the diagrams that arise can be
deformed into each other.

## Main definitions and results

* `RibbonGraphB.StripGraph.IsMap`: the maps of space.
* `RibbonGraphB.StripGraph.map`, `RibbonGraphB.StripGraph.figure_map`: the image of a graph.
* `RibbonGraphB.StripGraph.toDiagram`: a graph over the square with climbing coupons as a diagram.
* `RibbonGraphB.StripGraph.Family`: smooth families of graphs.
* `RibbonGraphB.StripGraph.Family.eventually_upright`,
  `RibbonGraphB.StripGraph.Family.isDeformableTo`: the effect of one map at near times.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology
open CompactFamily (IsIsotopy)

universe v u

noncomputable section

namespace RibbonGraphB.StripGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K : Set (ℝ × ℝ × ℝ)}

/-- The set of points of a ribbon graph in the strip. -/
def support (E : StripGraph A B) : Set (ℝ × ℝ × ℝ) :=
  (⋃ r, E.strand r '' Icc 0 1) ∪ ⋃ c, E.plaque c '' unitSquare

/-- The points between the two planes of the strip. -/
abbrev inner : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 ∈ Ioo (0 : ℝ) 1}

/-! ### Maps of space -/

/-- A smooth injective map of space with positive Jacobian that moves only points of the compact set
`K` between the planes. -/
structure IsMap (K : Set (ℝ × ℝ × ℝ)) (Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ Θ
  injective : Function.Injective Θ
  det_pos : ∀ p, 0 < (fderiv ℝ Θ p).det
  isCompact : IsCompact K
  subset : K ⊆ inner
  eq_self : ∀ p ∉ K, Θ p = p

/-- The members of an isotopy. -/
theorem IsMap.of_isIsotopy {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : IsIsotopy K G) (hK : K ⊆ inner)
    (t : ℝ) : IsMap K (G t) :=
  ⟨h.contDiff_apply t, (h.bijective t).1, h.det_pos t, h.isCompact, hK, fun p => h.eq_self t p⟩

namespace IsMap

/-- The points between the planes stay there, and the others stay outside. -/
theorem mem_inner_iff (h : IsMap K Θ) {p : ℝ × ℝ × ℝ} : Θ p ∈ inner ↔ p ∈ inner := by
  by_cases hp : p ∈ K
  · have : Θ p ∈ K := by
      by_contra hn
      exact hn ((h.injective (h.eq_self _ hn)).symm ▸ hp)
    exact iff_of_true (h.subset this) (h.subset hp)
  · rw [h.eq_self p hp]

/-- Near a point of one of the planes nothing moves. -/
theorem eventually_eq (h : IsMap K Θ) (top : Bool) (x : ℝ × ℝ) :
    ∀ᶠ q in 𝓝 ((x.1, x.2, level top) : ℝ × ℝ × ℝ), Θ q = q := by
  have hn : ((x.1, x.2, level top) : ℝ × ℝ × ℝ) ∈ Kᶜ := fun hK => by
    have := h.subset hK
    cases top <;> simp [level, inner] at this
  filter_upwards [h.isCompact.isClosed.isOpen_compl.mem_nhds hn] with q hq using h.eq_self q hq

/-- The Jacobian in coordinates. -/
theorem det3_pos (h : IsMap K Θ) (p : ℝ × ℝ × ℝ) : 0 < det3 (fderiv ℝ Θ p (1, 0, 0))
    (fderiv ℝ Θ p (0, 1, 0)) (fderiv ℝ Θ p (0, 0, 1)) := by
  rw [← clm_det_eq_det3]
  exact h.det_pos p

theorem differentiable (h : IsMap K Θ) : Differentiable ℝ Θ :=
  h.contDiff.differentiable (by simp)

end IsMap

/-- The image of a ribbon graph in the strip under a map of space. -/
def map (E : StripGraph A B) (h : IsMap K Θ) : StripGraph A B where
  graph := E.graph
  colouring := E.colouring
  strand r s := Θ (E.strand r s)
  framing r s := fderiv ℝ Θ (E.strand r s) (E.framing r s)
  plaque c q := Θ (E.plaque c q)
  boundary_covered top a ha := by
    obtain ⟨b, hb, hb'⟩ := E.boundary_covered top a ha
    exact ⟨b, hb, by rw [hb']; exact (h.eventually_eq top a.1).self_of_nhds⟩
  strand_contDiff r := h.contDiff.comp (E.strand_contDiff r)
  framing_contDiff r :=
    contDiff_fderiv_comp_apply h.contDiff (E.strand_contDiff r) (E.framing_contDiff r)
  plaque_contDiff c := h.contDiff.comp (E.plaque_contDiff c)
  framing_independent r s hs := by
    rw [deriv_comp_space (h.differentiable _)
      (((E.strand_contDiff r).differentiable (by simp)).differentiableAt)]
    have e : ![fderiv ℝ Θ (E.strand r s) (deriv (E.strand r) s),
        fderiv ℝ Θ (E.strand r s) (E.framing r s)] =
        fderiv ℝ Θ (E.strand r s) ∘ ![deriv (E.strand r) s, E.framing r s] :=
      funext fun i => by fin_cases i <;> rfl
    rw [e]
    exact (E.framing_independent r s hs).map' (fderiv ℝ Θ (E.strand r s)).toLinearMap
      (LinearMap.ker_eq_bot.2 (injective_of_det3_pos _ (h.det3_pos _)))
  plaque_immersion c q hq := by
    intro x y hxy
    rw [fderiv_comp_space (h.differentiable _)
      (((E.plaque_contDiff c).differentiable (by simp)).differentiableAt),
      fderiv_comp_space (h.differentiable _)
      (((E.plaque_contDiff c).differentiable (by simp)).differentiableAt)] at hxy
    exact E.plaque_immersion c q hq (injective_of_det3_pos _ (h.det3_pos _) hxy)
  annular_periodic r hr :=
    ⟨fun s => by simp only [(E.annular_periodic r hr).1 s],
      fun s => by simp only [(E.annular_periodic r hr).1 s, (E.annular_periodic r hr).2 s]⟩
  strand_injective r r' s s' hs hs' e := E.strand_injective r r' s s' hs hs' (h.injective e)
  plaque_injective c c' q q' hq hq' e := E.plaque_injective c c' q q' hq hq' (h.injective e)
  strand_plaque r c s q hs hq e := E.strand_plaque r c s q hs hq (h.injective e)
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := E.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    refine ⟨h3.1, fun {b x} hbx => ?_⟩
    exact (h3.2 hbx).mapSpace h.differentiable (h.det3_pos _)
      ((E.strand_contDiff b.1).differentiable (by simp))
      ((E.plaque_contDiff c).differentiable (by simp))
  strand_height r s hs e := h.mem_inner_iff.2 (E.strand_height r s hs e)
  plaque_height c q hq := h.mem_inner_iff.2 (E.plaque_height c q hq)
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3⟩ := E.free_end b hb
    exact ⟨top, a, ha, h1, h2, h3.mapSpace (E.strand_contDiff b.1).continuous
      (h.eventually_eq top a.1)⟩

/-- The figure of the image of a graph is the image of its figure. -/
theorem figure_map (E : StripGraph A B) (h : IsMap K Θ) : (E.map h).figure = E.figure.map Θ := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, Figure.map, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
      simp only [map, map_add, map_smul]
      rw [deriv_comp_space (h.differentiable _)
        (((E.strand_contDiff r).differentiable (by simp)).differentiableAt)]
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      simp only [map, map_add, map_smul]
      rw [deriv_comp_space (h.differentiable _)
        (((E.strand_contDiff r).differentiable (by simp)).differentiableAt)]
  · simp only [figure, Figure.map]
    rw [← range_comp]
    rfl

/-- **Motions are isotopies.** A motion of the points between the planes leads from a graph to its
image. -/
theorem isIsotopic_map (E : StripGraph A B) {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : IsIsotopy K G)
    (hK : K ⊆ inner) : E.IsIsotopic (E.map (.of_isIsotopy h hK 1)) := by
  refine .rel _ _ (.inr ⟨fun r z => G z.1 (E.strand r z.2),
    fun r z => fderiv ℝ (G z.1) (E.strand r z.2) (E.framing r z.2),
    fun c z => G z.1 (E.plaque c z.2), fun r => ?_, fun r => ?_, fun c => ?_,
    fun t _ => ⟨E.map (.of_isIsotopy h hK t), rfl⟩, ?_, rfl⟩)
  · exact (h.contDiff.comp
      (contDiff_fst.prodMk ((E.strand_contDiff r).comp contDiff_snd))).contDiffOn
  · exact (contDiff_fderiv_slice_apply h.contDiff contDiff_fst
      ((E.strand_contDiff r).comp contDiff_snd)
      ((E.framing_contDiff r).comp contDiff_snd)).contDiffOn
  · exact (h.contDiff.comp
      (contDiff_fst.prodMk ((E.plaque_contDiff c).comp contDiff_snd))).contDiffOn
  · have h0 : G 0 = id := funext h.zero
    simp only [data, h0, id_eq, fderiv_id, ContinuousLinearMap.id_apply]

/-- A ribbon graph over the open square whose coupons climb is a ribbon diagram over the square. -/
def toDiagram (E : StripGraph A B)
    (hup : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (E.plaque c) q (0, 1)).2.2)
    (hcube : ∀ p ∈ E.support, p ∈ inner → p ∈ openCube) : Diagram A B where
  __ := E
  plaque_upward := hup
  strand_mem_openCube r s hs h :=
    hcube _ (.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)) (E.strand_height r s hs h)
  plaque_mem_openCube c q hq :=
    hcube _ (.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)) (E.plaque_height c q hq)

/-! ### Smooth families -/

/-- A ribbon graph in the strip is determined by its data. -/
theorem data_injective : Function.Injective (data (A := A) (B := B)) := by
  intro E E' h
  cases E
  cases E'
  simp only [data, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst h1 h2 h3 h4
  rfl

/-- The graph `E`, with the data `S` that it is known to have in place of its own. -/
def ofData (E : StripGraph A B) (S : Shape C) (h : E.data = S) : StripGraph A B where
  graph := S.graph
  colouring := S.colouring
  strand := S.strand
  framing := S.framing
  plaque := S.plaque
  boundary_covered := by subst h; exact E.boundary_covered
  strand_contDiff := by subst h; exact E.strand_contDiff
  framing_contDiff := by subst h; exact E.framing_contDiff
  plaque_contDiff := by subst h; exact E.plaque_contDiff
  framing_independent := by subst h; exact E.framing_independent
  plaque_immersion := by subst h; exact E.plaque_immersion
  annular_periodic := by subst h; exact E.annular_periodic
  strand_injective := by subst h; exact E.strand_injective
  plaque_injective := by subst h; exact E.plaque_injective
  strand_plaque := by subst h; exact E.strand_plaque
  legs_attached := by subst h; exact E.legs_attached
  strand_height := by subst h; exact E.strand_height
  plaque_height := by subst h; exact E.plaque_height
  free_end := by subst h; exact E.free_end

/-- A smooth family of ribbon graphs in the strip over all times: curves, framings and squares on
one coloured ribbon graph that depend smoothly on the time and the parameter together and form at
every time a ribbon graph in the strip. -/
structure Family (A B : Boundary C) where
  /-- The ribbon graph. -/
  graph : RibbonGraphB
  /-- Its colouring. -/
  colouring : graph.Colouring C
  /-- The core curves of the ribbons, as maps of the time and the parameter. -/
  strand : Fin graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The framings of the ribbons, as maps of the time and the parameter. -/
  framing : Fin graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The squares of the coupons, as maps of the time and the point of the plane. -/
  plaque : Fin graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  strand_contDiff : ∀ r, ContDiff ℝ ∞ (strand r)
  framing_contDiff : ∀ r, ContDiff ℝ ∞ (framing r)
  plaque_contDiff : ∀ c, ContDiff ℝ ∞ (plaque c)
  exists_graph : ∀ t, ∃ E : StripGraph A B, E.data = ⟨graph, colouring,
    fun r s => strand r (t, s), fun r s => framing r (t, s), fun c q => plaque c (t, q)⟩

namespace Family

variable (F : Family A B)

/-- The graph of a family at a time. -/
def member (t : ℝ) : StripGraph A B :=
  (F.exists_graph t).choose.ofData _ (F.exists_graph t).choose_spec

variable {F}

/-- **One map for near times.** A map that puts the graph of one time upright and over the square
does so at all times near by. -/
theorem eventually_upright (h : IsMap K Θ) {t₀ : ℝ}
    (hup : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (((F.member t₀).map h).plaque c) q (0, 1)).2.2)
    (hcube : ∀ p ∈ ((F.member t₀).map h).support, p ∈ inner → p ∈ openCube) :
    ∀ᶠ t in 𝓝 t₀,
      (∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (((F.member t).map h).plaque c) q (0, 1)).2.2) ∧
      ∀ p ∈ ((F.member t).map h).support, p ∈ inner → p ∈ openCube := by
  have hsq : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have h1 : ∀ c : Fin F.graph.coupons, ∀ᶠ t in 𝓝 t₀, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ (fun q => Θ (F.plaque c (t, q))) q (0, 1)).2.2 := by
    intro c
    refine hsq.eventually_forall_of_forall_eventually fun q hq => ?_
    have hc : Continuous fun z : ℝ × ℝ × ℝ =>
        (fderiv ℝ (fun q => Θ (F.plaque c (z.1, q))) z.2 (0, 1)).2.2 := by
      have hs : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => Θ (F.plaque c z) :=
        h.contDiff.comp (F.plaque_contDiff c)
      have e : ∀ z : ℝ × ℝ × ℝ, fderiv ℝ (fun q => Θ (F.plaque c (z.1, q))) z.2 (0, 1) =
          fderiv ℝ (fun z : ℝ × ℝ × ℝ => Θ (F.plaque c z)) z (0, 0, 1) := fun z => by
        have hd := ((hs.differentiable (by simp)) z).hasFDerivAt.comp z.2
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
        exact congrArg (fun L => L (0, 1)) hd.fderiv
      simp only [e]
      exact continuous_snd.comp (continuous_snd.comp
        ((hs.continuous_fderiv (by simp)).clm_apply continuous_const))
    exact hc.continuousAt.eventually_const_lt (hup c q hq)
  have h2 : ∀ c : Fin F.graph.coupons, ∀ᶠ t in 𝓝 t₀, ∀ q ∈ unitSquare,
      Θ (F.plaque c (t, q)) ∈ openCube := by
    intro c
    refine hsq.eventually_forall_of_forall_eventually fun q hq => ?_
    have hc : Continuous fun z : ℝ × ℝ × ℝ => Θ (F.plaque c z) :=
      h.contDiff.continuous.comp (F.plaque_contDiff c).continuous
    exact hc.continuousAt.eventually_mem (isOpen_openCube.mem_nhds (hcube _
      (.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)) (((F.member t₀).map h).plaque_height c q hq)))
  have h3 : ∀ r : Fin F.graph.ribbons, ∀ᶠ t in 𝓝 t₀, ∀ s ∈ Icc (0 : ℝ) 1,
      Θ (F.strand r (t, s)) ∈ inner → Θ (F.strand r (t, s)) ∈ openCube := by
    intro r
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hc : Continuous fun z : ℝ × ℝ => Θ (F.strand r z) :=
      h.contDiff.continuous.comp (F.strand_contDiff r).continuous
    by_cases hfree : ∀ e, F.graph.IsFree (r, e) → s ≠ level e
    · have := hc.continuousAt.eventually_mem (isOpen_openCube.mem_nhds (hcube _
        (.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)) (((F.member t₀).map h).strand_height r s hs hfree)))
      exact this.mono fun z hz _ => hz
    · push Not at hfree
      obtain ⟨e, he, rfl⟩ := hfree
      obtain ⟨top, a, ha, -, -, h4, -⟩ := ((F.member t₀).map h).free_end (r, e) he
      have ha' : a.1 ∈ openSquare := by
        cases top
        · exact A.mem_openSquare a ha
        · exact B.mem_openSquare a ha
      have h5 : ∀ᶠ z in 𝓝 ((t₀, level e) : ℝ × ℝ), ((Θ (F.strand r z)).1, (Θ (F.strand r z)).2.1) ∈
          openSquare := by
        refine ContinuousAt.eventually_mem (f := fun z => ((Θ (F.strand r z)).1,
          (Θ (F.strand r z)).2.1)) ?_ ((isOpen_Ioo.prod isOpen_Ioo : IsOpen openSquare).mem_nhds ?_)
        · exact (hc.fst.prodMk hc.snd.fst).continuousAt
        have h4' : Θ (F.strand r (t₀, level e)) = (a.1.1, a.1.2, level top) := h4
        show ((Θ (F.strand r (t₀, level e))).1, (Θ (F.strand r (t₀, level e))).2.1) ∈ openSquare
        rw [h4']
        exact ha'
      exact h5.mono fun z hz hz' => ⟨hz, hz'⟩
  filter_upwards [eventually_all.2 h1, eventually_all.2 h2, eventually_all.2 h3] with t g1 g2 g3
  refine ⟨g1, ?_⟩
  rintro p (hp | hp) hps
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
    exact g3 r s hs hps
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact g2 c q hq

/-- **The diagrams of near times.** A map that puts the graphs of all times between `t₀` and `t₁`
upright and over the square gives at these two times diagrams that can be deformed into each
other. -/
theorem isDeformableTo (h : IsMap K Θ) {t₀ t₁ : ℝ}
    (hup : ∀ t ∈ uIcc t₀ t₁, ∀ c, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ (((F.member t).map h).plaque c) q (0, 1)).2.2)
    (hcube : ∀ t ∈ uIcc t₀ t₁, ∀ p ∈ ((F.member t).map h).support, p ∈ inner → p ∈ openCube) :
    (((F.member t₀).map h).toDiagram (hup _ left_mem_uIcc) (hcube _ left_mem_uIcc)).IsDeformableTo
      (((F.member t₁).map h).toDiagram (hup _ right_mem_uIcc) (hcube _ right_mem_uIcc)) := by
  have hτ : ∀ u ∈ Icc (0 : ℝ) 1, t₀ + u * (t₁ - t₀) ∈ uIcc t₀ t₁ := fun u hu => by
    rw [← segment_eq_uIcc]
    exact ⟨1 - u, u, by linarith [hu.2], hu.1, by ring, by simp; ring⟩
  have hτs : ContDiff ℝ ∞ fun u : ℝ => t₀ + u * (t₁ - t₀) := by fun_prop
  have hΘ : ContDiff ℝ ∞ Θ := h.contDiff
  let Φ : Diagram.Family A B (Icc (0 : ℝ) 1) :=
    { graph := F.graph
      colouring := F.colouring
      strand := fun r z => Θ (F.strand r (t₀ + z.1 * (t₁ - t₀), z.2))
      framing := fun r z => fderiv ℝ Θ (F.strand r (t₀ + z.1 * (t₁ - t₀), z.2))
        (F.framing r (t₀ + z.1 * (t₁ - t₀), z.2))
      plaque := fun c z => Θ (F.plaque c (t₀ + z.1 * (t₁ - t₀), z.2))
      strand_contDiffOn := fun r => (hΘ.comp ((F.strand_contDiff r).comp
        ((hτs.comp contDiff_fst).prodMk contDiff_snd))).contDiffOn
      framing_contDiffOn := fun r => (((hΘ.fderiv_right (m := ∞) (by simp)).comp
        ((F.strand_contDiff r).comp ((hτs.comp contDiff_fst).prodMk contDiff_snd))).clm_apply
        ((F.framing_contDiff r).comp ((hτs.comp contDiff_fst).prodMk contDiff_snd))).contDiffOn
      plaque_contDiffOn := fun c => (hΘ.comp ((F.plaque_contDiff c).comp
        ((hτs.comp contDiff_fst).prodMk contDiff_snd))).contDiffOn
      exists_diagram := fun u hu =>
        ⟨((F.member _).map h).toDiagram (hup _ (hτ u hu)) (hcube _ (hτ u hu)), rfl⟩ }
  refine .rel _ _ (.inr (Diagram.isDeformationStep_iff_exists_family.2 ⟨Φ, ?_, ?_⟩))
  · simp only [Φ, Diagram.Family.shapeAt, zero_mul, add_zero]
    rfl
  · simp only [Φ, Diagram.Family.shapeAt, one_mul, add_sub_cancel]
    rfl

end Family

/-- The two ends of an isotopy step are two members of a smooth family over all times. -/
theorem IsIsotopyStep.exists_family {E E' : StripGraph A B} (h : E.IsIsotopyStep E') :
    ∃ F : Family A B, F.member 0 = E ∧ F.member 1 = E' := by
  obtain ⟨γ, ν, κ, h1, h2, h3, h4, h5, h6⟩ := h
  have hst : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let F : Family A B :=
    { graph := E.graph
      colouring := E.colouring
      strand := fun r z => γ r (Real.smoothTransition z.1, z.2)
      framing := fun r z => ν r (Real.smoothTransition z.1, z.2)
      plaque := fun c z => κ c (Real.smoothTransition z.1, z.2)
      strand_contDiff := fun r => contDiffOn_univ.1 ((h1 r).comp
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
        fun z _ => ⟨hst z.1, trivial⟩)
      framing_contDiff := fun r => contDiffOn_univ.1 ((h2 r).comp
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
        fun z _ => ⟨hst z.1, trivial⟩)
      plaque_contDiff := fun c => contDiffOn_univ.1 ((h3 c).comp
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
        fun z _ => ⟨hst z.1, trivial⟩)
      exists_graph := fun t => h4 _ (hst t) }
  have hF : ∀ t, (F.member t).data = ⟨E.graph, E.colouring,
      fun r s => γ r (Real.smoothTransition t, s), fun r s => ν r (Real.smoothTransition t, s),
      fun c q => κ c (Real.smoothTransition t, q)⟩ := fun t => rfl
  refine ⟨F, data_injective ((hF 0).trans ?_), data_injective ((hF 1).trans ?_)⟩
  · rw [Real.smoothTransition.zero_of_nonpos le_rfl]
    exact h5.symm
  · rw [Real.smoothTransition.one_of_one_le le_rfl]
    exact h6.symm

end RibbonGraphB.StripGraph

end
