/-
Framed graphs in the cube whose coupons may turn in space, and their motions.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.SquareMotion
import Canon.Lemmas.FurtherNotions.KirbyValue.LocalMotion
import Canon.Lemmas.RibbonGraph.DeformationFamily
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.EvalLaws.Image

/-!
# Framed graphs in the cube and their motions

A framed graph in the cube consists of framed curves, its edges, and of small discs, its vertices,
at whose boundary the edges end. The discs may lie in any position in space; ribbon diagrams
(`RibbonGraphB.Diagram`) are the framed graphs whose discs are upward. A motion moves the edges and
the discs smoothly through framed graphs. If it leads from a ribbon diagram to a ribbon diagram,
then the one can be deformed into the other through ribbon diagrams.

## Main definitions

The names are in the namespace `RefinedNotions.TrivalentIsotopy`.

* `IsFramedGraph`: framed curves and squares that form a framed graph in the cube.
* `FramedGraph`: framed graphs in the cube.
* `FramedGraph.ofDiagram`: a ribbon diagram as a framed graph.
* `FramedGraph.IsMotion`: smooth motions of framed graphs.

## Main results

* `FramedGraph.IsMotion.isDeformableTo`: ribbon diagrams at the two ends of a motion can be deformed
  into each other through ribbon diagrams.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Manifold
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RefinedNotions.TrivalentIsotopy

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The curves `γ` with the framings `ν` and the squares `κ` form a framed graph in the cube with
the coloured ribbon graph `Γ` and the ends `A` on the bottom and `B` on the top. These are the
conditions on a ribbon diagram (`RibbonGraphB.Diagram`) except that the squares of the coupons may
lie in any position in space. -/
structure IsFramedGraph (A B : Boundary C) {Γ : RibbonGraphB} (x : Γ.Colouring C)
    (γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) (κ : Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  boundary_covered : ∀ top, ∀ a ∈ (if top then B else A).pts, ∃ b : Fin Γ.ribbons × Bool,
    Γ.IsFree b ∧ γ b.1 (level b.2) = (a.1.1, a.1.2, level top)
  strand_contDiff (r : Fin Γ.ribbons) : ContDiff ℝ ∞ (γ r)
  framing_contDiff (r : Fin Γ.ribbons) : ContDiff ℝ ∞ (ν r)
  plaque_contDiff (c : Fin Γ.coupons) : ContDiff ℝ ∞ (κ c)
  framing_independent (r : Fin Γ.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (γ r) s, ν r s]
  plaque_immersion (c : Fin Γ.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    Function.Injective (fderiv ℝ (κ c) q)
  annular_periodic (r : Fin Γ.ribbons) (hr : Γ.annular r = true) :
    Function.Periodic (γ r) 1 ∧ Function.Periodic (ν r) 1
  strand_injective (r r' : Fin Γ.ribbons) (s s' : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : γ r s = γ r' s') :
    r = r' ∧ (s = s' ∨ Γ.annular r = true ∧ |s - s'| = 1)
  plaque_injective (c c' : Fin Γ.coupons) (q q' : ℝ × ℝ) (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : κ c q = κ c' q') : c = c' ∧ q = q'
  strand_plaque (r : Fin Γ.ribbons) (c : Fin Γ.coupons) (s : ℝ) (q : ℝ × ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare) (h : γ r s = κ c q) :
    ∃ e top, (r, e) ∈ Γ.legs c top ∧ s = level e ∧ q.2 = level top
  legs_attached (c : Fin Γ.coupons) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b x => IsLegAt (γ b.1) (ν b.1) (κ c) b.2 top x) (Γ.legs c top) xs
  strand_mem_openCube (r : Fin Γ.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ e, Γ.IsFree (r, e) → s ≠ level e) : γ r s ∈ openCube
  plaque_mem_openCube (c : Fin Γ.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) : κ c q ∈ openCube
  free_end (b : Fin Γ.ribbons × Bool) (hb : Γ.IsFree b) :
    ∃ top, ∃ a ∈ (if top then B else A).pts, x.ribbon b.1 = a.2.2.1 ∧
      a.2.2.2 = Γ.upward b top ∧ IsVerticalEnd (γ b.1) (ν b.1) b.2 top a.1 a.2.1

/-- A ribbon diagram is a framed graph. -/
theorem isFramedGraph (D : Diagram A B) :
    IsFramedGraph A B D.colouring D.strand D.framing D.plaque where
  boundary_covered := D.boundary_covered
  strand_contDiff := D.strand_contDiff
  framing_contDiff := D.framing_contDiff
  plaque_contDiff := D.plaque_contDiff
  framing_independent := D.framing_independent
  plaque_immersion := D.plaque_immersion
  annular_periodic := D.annular_periodic
  strand_injective := D.strand_injective
  plaque_injective := D.plaque_injective
  strand_plaque := D.strand_plaque
  legs_attached := D.legs_attached
  strand_mem_openCube := D.strand_mem_openCube
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end := D.free_end

/-- A leg at a point of a base of a square is attached at the same point to every square with the
same value and differential there. -/
theorem _root_.RibbonGraphB.IsLegAt.congr_square {γ ν : ℝ → ℝ × ℝ × ℝ}
    {κ κ' : ℝ × ℝ → ℝ × ℝ × ℝ} {e top : Bool} {x : ℝ} (h : IsLegAt γ ν κ e top x)
    (h0 : κ' (x, level top) = κ (x, level top))
    (h1 : fderiv ℝ κ' (x, level top) = fderiv ℝ κ (x, level top)) : IsLegAt γ ν κ' e top x := by
  rw [IsLegAt, h0, h1]
  exact h

namespace IsFramedGraph

variable {Γ : RibbonGraphB} {x : Γ.Colouring C} {γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ}
  {κ : Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The ribbon diagram of a framed graph whose squares are upward. -/
def diagram (h : IsFramedGraph A B x γ ν κ)
    (hup : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (κ c) q (0, 1)).2.2) : Diagram A B where
  graph := Γ
  colouring := x
  strand := γ
  framing := ν
  plaque := κ
  boundary_covered := h.boundary_covered
  plaque_upward := hup
  strand_contDiff := h.strand_contDiff
  framing_contDiff := h.framing_contDiff
  plaque_contDiff := h.plaque_contDiff
  framing_independent := h.framing_independent
  plaque_immersion := h.plaque_immersion
  annular_periodic := h.annular_periodic
  strand_injective := h.strand_injective
  plaque_injective := h.plaque_injective
  strand_plaque := h.strand_plaque
  legs_attached := h.legs_attached
  strand_mem_openCube := h.strand_mem_openCube
  plaque_mem_openCube := h.plaque_mem_openCube
  free_end := h.free_end

/-- **The image of a framed graph** under a motion of space in the open cube. The squares may be
changed outside the unit square. -/
theorem map (h : IsFramedGraph A B x γ ν κ) {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : IsSupportedFamily openCube Θ) (t : ℝ) {κ' : Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hκ' : ∀ c, ContDiff ℝ ∞ (κ' c)) (hκ : ∀ c, ∀ q ∈ unitSquare, κ' c q = Θ t (κ c q)) :
    IsFramedGraph A B x (fun r s => Θ t (γ r s)) (fun r s => fderiv ℝ (Θ t) (γ r s) (ν r s))
      κ' := by
  have hd := (hΘ.contDiff t).differentiable (by simp)
  have hdet : ∀ y, 0 < det3 (fderiv ℝ (Θ t) y (1, 0, 0)) (fderiv ℝ (Θ t) y (0, 1, 0))
      (fderiv ℝ (Θ t) y (0, 0, 1)) := fun y => by
    rw [det3_eq_det]
    exact hΘ.det_fderiv_pos t y
  have hid : ∀ p ∉ openCube, ∀ᶠ y in 𝓝 p, Θ t y = y := fun p hp => by
    obtain ⟨-, -, -, K, hKc, hK, hid⟩ := hΘ
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun h => hp (hK h)] with y hy
    exact hid t y hy
  have hκd : ∀ c, ∀ q ∈ unitSquare, fderiv ℝ (κ' c) q = fderiv ℝ (fun q => Θ t (κ c q)) q :=
    fun c q hq => Diagram.fderiv_eq_of_eqOn_unitSquare ((hκ' c).differentiable (by simp))
      (hd.comp ((h.plaque_contDiff c).differentiable (by simp))) (hκ c) hq
  refine ⟨fun top a ha => ?_, fun r => (hΘ.contDiff t).comp (h.strand_contDiff r), fun r =>
    contDiff_fderiv_comp_apply (hΘ.contDiff t) (h.strand_contDiff r) (h.framing_contDiff r), hκ',
    fun r s hs => ?_, fun c q hq y z hyz => ?_, fun r hr => ⟨fun s => ?_, fun s => ?_⟩,
    fun r r' s s' hs hs' e => h.strand_injective r r' s s' hs hs' ((hΘ.bijective t).1 e),
    fun c c' q q' hq hq' e => h.plaque_injective c c' q q' hq hq'
      ((hΘ.bijective t).1 ((hκ c q hq).symm.trans (e.trans (hκ c' q' hq')))),
    fun r c s q hs hq e => h.strand_plaque r c s q hs hq
      ((hΘ.bijective t).1 (e.trans (hκ c q hq))), fun c top => ?_,
    fun r s hs e => hΘ.mapsTo t (h.strand_mem_openCube r s hs e),
    fun c q hq => hκ c q hq ▸ hΘ.mapsTo t (h.plaque_mem_openCube c q hq), fun b hb => ?_⟩
  · obtain ⟨b, hb, hb'⟩ := h.boundary_covered top a ha
    exact ⟨b, hb, by rw [hb']; exact (hid _ (Diagram.face_notMem_openCube _ top)).self_of_nhds⟩
  · rw [deriv_comp_space (hd _) ((h.strand_contDiff r).differentiable (by simp) _)]
    have h1 := (h.framing_independent r s hs).map' (fderiv ℝ (Θ t) (γ r s)).toLinearMap
      (LinearMap.ker_eq_bot.2 (injective_of_det3_pos _ (hdet _)))
    refine (congrArg (LinearIndependent (v := ·) ℝ) (funext fun i => ?_)).mp h1
    fin_cases i <;> rfl
  · rw [hκd c q hq, fderiv_comp_space (hd _) ((h.plaque_contDiff c).differentiable (by simp) _),
      fderiv_comp_space (hd _) ((h.plaque_contDiff c).differentiable (by simp) _)] at hyz
    exact h.plaque_immersion c q hq (injective_of_det3_pos _ (hdet _) hyz)
  · simp only [(h.annular_periodic r hr).1 s]
  · simp only [(h.annular_periodic r hr).1 s, (h.annular_periodic r hr).2 s]
  · obtain ⟨xs, h1, h2, h3⟩ := h.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    refine ⟨h3.1, fun {b x} hbx => ?_⟩
    have hx := h2 x (List.of_mem_zip hbx).2
    have hq : (x, level top) ∈ unitSquare := ⟨⟨hx.1.le, hx.2.le⟩, level_mem_Icc top⟩
    exact ((h3.2 hbx).mapSpace hd (hdet _) ((h.strand_contDiff b.1).differentiable (by simp))
      ((h.plaque_contDiff c).differentiable (by simp))).congr_square (hκ c _ hq) (hκd c _ hq)
  · obtain ⟨top, a, ha, h1, h2, h3⟩ := h.free_end b hb
    exact ⟨top, a, ha, h1, h2, h3.mapSpace (h.strand_contDiff b.1).continuous
      (hid _ (Diagram.face_notMem_openCube _ top))⟩

end IsFramedGraph

/-- A **framed graph** in the cube with the ends `A` on the bottom and `B` on the top. -/
structure FramedGraph (A B : Boundary C) where
  /-- The graph: its edges are ribbons and its vertices are coupons. -/
  graph : RibbonGraphB
  /-- The colours of the edges and the vertices. -/
  colouring : graph.Colouring C
  /-- The curves of the edges. -/
  strand (r : Fin graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ
  /-- The framings of the edges. -/
  framing (r : Fin graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ
  /-- The squares of the vertices. -/
  plaque (c : Fin graph.coupons) (q : ℝ × ℝ) : ℝ × ℝ × ℝ
  isFramedGraph : IsFramedGraph A B colouring strand framing plaque

namespace FramedGraph

/-- The figure of a framed graph, as for ribbon diagrams (`RibbonGraphB.Diagram.figure`): it forgets
how the edges are numbered and parametrised. -/
def figure (G : FramedGraph A B) : Figure C :=
  ({z | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = (G.strand r s, (a * outward (G.graph.dir r)) • deriv (G.strand r) s,
        b • G.framing r s + c • deriv (G.strand r) s, G.colouring.ribbon r)},
    range fun c => (unitSquare.domRestrict (G.plaque c), Arrow.mk (G.colouring.coupon c)))

/-- A map of space maps the figure of a framed graph to that of its image. -/
theorem figure_map {Γ : RibbonGraphB} {x : Γ.Colouring C}
    {γ ν γ' ν' : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ} {κ κ' : Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : IsFramedGraph A B x γ ν κ) (h' : IsFramedGraph A B x γ' ν' κ')
    {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : Differentiable ℝ Θ) (hγ : ∀ r s, γ' r s = Θ (γ r s))
    (hν : ∀ r s, ν' r s = fderiv ℝ Θ (γ r s) (ν r s))
    (hκ : ∀ c, ∀ q ∈ unitSquare, κ' c q = Θ (κ c q)) :
    (mk Γ x γ' ν' κ' h').figure = (mk Γ x γ ν κ h).figure.map Θ := by
  have hd : ∀ r s, deriv (γ' r) s = fderiv ℝ Θ (γ r s) (deriv (γ r) s) := fun r s => by
    rw [show γ' r = fun s => Θ (γ r s) from funext (hγ r)]
    exact deriv_comp_space (hΘ _) ((h.strand_contDiff r).differentiable (by simp) s)
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, Figure.map, mem_image, mem_ofPred_eq, hγ, hν, hd]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, by simp only [map_add, map_smul]⟩
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      exact ⟨r, s, hs, a, ha, b, hb, c, by simp only [map_add, map_smul]⟩
  · simp only [figure, Figure.map]
    rw [← range_comp]
    exact congrArg range (funext fun c => Prod.ext (funext fun q => hκ c q q.2) rfl)

/-- A ribbon diagram as a framed graph. -/
def ofDiagram (D : Diagram A B) : FramedGraph A B where
  graph := D.graph
  colouring := D.colouring
  strand := D.strand
  framing := D.framing
  plaque := D.plaque
  isFramedGraph := TrivalentIsotopy.isFramedGraph D

/-- **A smooth motion** from the framed graph `G` to the framed graph `G'`: curves, framings and
squares that depend smoothly on a time in `[0, 1]` and form a framed graph with the coloured graph
of `G` at every time. -/
def IsMotion (G G' : FramedGraph A B) : Prop :=
  ∃ (γ ν : Fin G.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ)
    (κ : Fin G.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, IsFramedGraph A B G.colouring (fun r s => γ r (t, s))
      (fun r s => ν r (t, s)) fun c q => κ c (t, q)),
    (∀ r, ContDiffOn ℝ ∞ (γ r) (Icc (0 : ℝ) 1 ×ˢ univ)) ∧
      (∀ r, ContDiffOn ℝ ∞ (ν r) (Icc (0 : ℝ) 1 ×ˢ univ)) ∧
      (∀ c, ContDiffOn ℝ ∞ (κ c) (Icc (0 : ℝ) 1 ×ˢ univ)) ∧
      G = ⟨G.graph, G.colouring, _, _, _, h 0 ⟨le_rfl, zero_le_one⟩⟩ ∧
      G' = ⟨G.graph, G.colouring, _, _, _, h 1 ⟨zero_le_one, le_rfl⟩⟩

/-- A motion of space deforms a ribbon diagram. -/
theorem isDeformableTo_of_supportedFamily {D E : Diagram A B} {Ψ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΨ : IsSupportedFamily openCube Ψ) (h : E.figure = D.figure.map (Ψ 1)) :
    D.IsDeformableTo E := by
  obtain ⟨-, -, -, K, hKc, hK, hid⟩ := id hΨ
  exact FurtherNotions.KirbyValue.isDeformableTo_of_localMotion isOpen_univ (subset_univ _)
    hΨ.1.contDiffOn (fun y _ => hΨ.2.1 y) hKc.isClosed.isOpen_compl (fun s y hy => hid s y hy.1)
    (fun s _ => (hΨ.bijective s).1.injOn) (fun s _ y _ => (hΨ.bijective_fderiv s y).1)
    (fun s _ y _ => (em (y ∈ K)).imp_left fun h => hΨ.mapsTo s (hK h)) h

/-- A motion of framed graphs between ribbon diagrams can be replaced by deformations through ribbon
diagrams. -/
theorem IsMotion.isDeformableTo {E E' : Diagram A B} (h : (ofDiagram E).IsMotion (ofDiagram E')) :
    E.IsDeformableTo E' := by
  obtain ⟨γ, ν, κ, hG, hγ, hν, hκ, h0, h1⟩ := h
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσI : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hσc : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσs : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : ℝ × P → ℝ × ℝ × ℝ},
      ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1 ×ˢ univ) → ContDiff ℝ ∞ fun z : ℝ × P => f (σ z.1, z.2) :=
    fun {P} _ _ {f} hf => contDiffOn_univ.1 (hf.comp
      ((hσc.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun z _ => ⟨hσI z.1, trivial⟩)
  obtain ⟨Θ, τ, hΘ, hτ, hτ0, hτ1, hmove⟩ := exists_squareMotion
    (κ := fun c z => κ c (σ z.1, z.2)) (fun c => hσs (hκ c))
    (fun c t => (hG _ (hσI t)).plaque_immersion c)
    (fun t c c' q hq q' hq' => (hG _ (hσI t)).plaque_injective c c' q q' hq hq')
    isOpen_openCube' (fun c t => (hG _ (hσI t)).plaque_mem_openCube c)
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one
  obtain ⟨Γ', x', γ', ν', κ'⟩ := E'
  simp only [ofDiagram, mk.injEq, heq_eq_eq, true_and] at h0 h1
  obtain ⟨hE1, hE2, hE3⟩ := h0
  obtain ⟨rfl, h1⟩ := h1
  simp only [heq_eq_eq] at h1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
  have hmap : ∀ t, IsFramedGraph A B E.colouring (fun r s => Θ' t (γ r (σ (τ t), s)))
      (fun r s => fderiv ℝ (Θ' t) (γ r (σ (τ t), s)) (ν r (σ (τ t), s))) E.plaque := fun t =>
    (hG _ (hσI (τ t))).map hΘ' t E.plaque_contDiff fun c q hq => by
      have h2 := hmove c t q hq
      simp only [hσ0] at h2
      rw [← h2, (hinv t _).1, hE3]
  have hpath : ContDiff ℝ ∞ fun z : ℝ × ℝ => (τ z.1, z.2) :=
    (hτ.comp contDiff_fst).prodMk contDiff_snd
  have hstep : E.IsDeformationStep ((hmap 1).diagram fun c => E.plaque_upward c) := by
    refine ⟨fun r z => Θ' z.1 (γ r (σ (τ z.1), z.2)), fun r z =>
      fderiv ℝ (Θ' z.1) (γ r (σ (τ z.1), z.2)) (ν r (σ (τ z.1), z.2)), fun c z => E.plaque c z.2,
      fun r => ?_, fun r => ?_, fun c => ((E.plaque_contDiff c).comp contDiff_snd).contDiffOn,
      fun t _ => ⟨(hmap t).diagram fun c => E.plaque_upward c, rfl⟩, ?_, rfl⟩
    · exact (hΘ'.1.comp (contDiff_fst.prodMk ((hσs (hγ r)).comp hpath))).contDiffOn
    · exact (contDiff_fderiv_slice_apply hΘ'.1 contDiff_fst ((hσs (hγ r)).comp hpath)
        ((hσs (hν r)).comp hpath)).contDiffOn
    · have hid0 : Θ' 0 = id := funext hΘ'.2.1
      simp only [hτ0, hσ0, hid0, fderiv_id, id_eq, ContinuousLinearMap.id_apply]
      rw [← hE1, ← hE2]
      rfl
  refine .trans (Relation.EqvGen.rel _ _ (Or.inr hstep)) ?_
  refine isDeformableTo_of_supportedFamily hΘ (figure_map (hmap 1) (hG 1 ⟨zero_le_one, le_rfl⟩)
    ((hΘ.contDiff 1).differentiable (by simp)) (fun r s => ?_) (fun r s => ?_) fun c q hq => ?_)
  · rw [(hinv 1 _).2, hτ1, hσ1]
  · have h2 : Θ 1 ∘ Θ' 1 = id := funext fun y => (hinv 1 y).2
    have h3 := congrArg (fun f => fderiv ℝ f (γ r (σ (τ 1), s)) (ν r (σ (τ 1), s))) h2
    simp only [fderiv_id, ContinuousLinearMap.id_apply] at h3
    rw [fderiv_comp _ ((hΘ.contDiff 1).differentiable (by simp) _)
      ((hΘ'.contDiff 1).differentiable (by simp) _)] at h3
    rw [hτ1, hσ1] at h3 ⊢
    exact h3.symm
  · have h2 := hmove c 1 q hq
    simp only [hσ0, hτ1, hσ1] at h2
    rw [← h2, hE3]

end FramedGraph

end RefinedNotions.TrivalentIsotopy
