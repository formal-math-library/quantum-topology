/-
Isotopy of framed graphs in the cube.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Upright

/-!
# Isotopy of framed graphs

The vertices of a framed graph in the cube are small discs in any position in space. A motion of
space that makes the discs upward makes a ribbon diagram of a framed graph, and isotopic framed
graphs give ribbon diagrams that can be deformed into each other.

## Main definitions

The names are in the namespace `RefinedNotions.TrivalentIsotopy`.

* `FramedGraph.IsIsotopic`: isotopy of framed graphs.
* `FramedGraph.moved`: the ribbon diagram that a motion of space makes of a framed graph.

## Main results

* `FramedGraph.isIsotopic_moved`: a framed graph is isotopic to the ribbon diagram that a motion of
  space makes of it.
* `FramedGraph.isIsotopic_ofDiagram_iff`: isotopy of framed graphs is, for ribbon diagrams,
  deformation through ribbon diagrams.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Manifold
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RefinedNotions.TrivalentIsotopy

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace FramedGraph

variable {A B : Boundary C}

/-- **Isotopy of framed graphs**: finitely many steps lead from the one to the other, each a smooth
motion through framed graphs, forwards or backwards, or a change of the numbers and the
parametrisations of the edges. -/
def IsIsotopic (G G' : FramedGraph A B) : Prop :=
  Relation.EqvGen (fun G G' : FramedGraph A B => G.figure = G'.figure ∨ G.IsMotion G') G G'

/-- A motion of space applied to a framed graph. -/
theorem isFramedGraph_map {Γ : RibbonGraphB} {x : Γ.Colouring C}
    {γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ} {κ : Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : IsFramedGraph A B x γ ν κ) {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : IsSupportedFamily openCube Θ) (t : ℝ) : IsFramedGraph A B x (fun r s => Θ t (γ r s))
      (fun r s => fderiv ℝ (Θ t) (γ r s) (ν r s)) fun c q => Θ t (κ c q) :=
  h.map hΘ t (fun c => (hΘ.contDiff t).comp (h.plaque_contDiff c)) fun _ _ _ => rfl

/-- The framed graph `G` stands upright after the motion `Θ` of space. -/
def IsUprightAfter (G : FramedGraph A B) (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Θ 1 (G.plaque c q)) q (0, 1)).2.2

/-- The ribbon diagram that a motion of space makes of a framed graph. -/
def moved (G : FramedGraph A B) {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : IsSupportedFamily openCube Θ) (h : G.IsUprightAfter Θ) : Diagram A B :=
  (isFramedGraph_map G.isFramedGraph hΘ 1).diagram h

/-- The figure of a framed graph that a motion of space has moved. -/
theorem figure_moved (G : FramedGraph A B) {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : IsSupportedFamily openCube Θ) (h : G.IsUprightAfter Θ) :
    (G.moved hΘ h).figure = G.figure.map (Θ 1) :=
  figure_map G.isFramedGraph (isFramedGraph_map G.isFramedGraph hΘ 1)
    ((hΘ.contDiff 1).differentiable (by simp)) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ _ => rfl

/-- Framed graphs with the same figure, moved in two ways. -/
theorem isDeformableTo_moved_of_figure_eq {G G' : FramedGraph A B} (e : G.figure = G'.figure)
    {Θ Θ' : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : IsSupportedFamily openCube Θ)
    (hΘ' : IsSupportedFamily openCube Θ') (h : G.IsUprightAfter Θ) (h' : G'.IsUprightAfter Θ') :
    (G.moved hΘ h).IsDeformableTo (G'.moved hΘ' h') := by
  obtain ⟨Φ, hΦ, hinv⟩ := hΘ.exists_inverse
  refine isDeformableTo_of_supportedFamily (hΘ'.comp hΦ) ?_
  rw [figure_moved, figure_moved, e, Figure.map_map ((hΘ.contDiff 1).differentiable (by simp))
    (((hΘ'.comp hΦ).contDiff 1).differentiable (by simp))]
  exact congrArg (Figure.map · _) (funext fun y => congrArg (Θ' 1) (hinv 1 y).1.symm)

/-- Framed graphs at the two ends of a motion, moved in two ways. -/
theorem isDeformableTo_moved_of_isMotion {G G' : FramedGraph A B} (e : G.IsMotion G')
    {Θ Θ' : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : IsSupportedFamily openCube Θ)
    (hΘ' : IsSupportedFamily openCube Θ') (h : G.IsUprightAfter Θ) (h' : G'.IsUprightAfter Θ') :
    (G.moved hΘ h).IsDeformableTo (G'.moved hΘ' h') := by
  obtain ⟨Γ, x, γ₀, ν₀, κ₀, hG₀⟩ := G
  simp only [IsMotion, mk.injEq, heq_eq_eq, true_and] at e
  obtain ⟨γ, ν, κ, ⟨hG, hγ, hν, hκ, ⟨rfl, rfl, rfl⟩, rfl⟩⟩ := e
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσI : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one
  have hσ : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : ℝ × P → ℝ × ℝ × ℝ},
      ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1 ×ˢ univ) → ContDiff ℝ ∞ fun z : ℝ × P => f (σ z.1, z.2) :=
    fun {P} _ _ {f} hf => contDiffOn_univ.1 (hf.comp ((Real.smoothTransition.contDiff.comp
      contDiff_fst).prodMk contDiff_snd).contDiffOn fun z _ => ⟨hσI z.1, trivial⟩)
  have hrev : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P],
      ContDiff ℝ ∞ fun z : ℝ × P => 1 - z.1 := fun {P} _ _ => contDiff_const.sub contDiff_fst
  have hmove : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : ℝ × P → ℝ × ℝ × ℝ},
      ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1 ×ˢ univ) →
        ContDiff ℝ ∞ fun z : ℝ × P => Θ (1 - z.1) (f (σ z.1, z.2)) :=
    fun {P} _ _ {f} hf => hΘ.1.comp (hrev.prodMk (hσ hf))
  have h0 : Θ 0 = id := funext hΘ.2.1
  have h0' : Θ' 0 = id := funext hΘ'.2.1
  refine IsMotion.isDeformableTo ⟨fun r z => Θ' z.1 (Θ (1 - z.1) (γ r (σ z.1, z.2))),
    fun r z => fderiv ℝ (Θ' z.1) (Θ (1 - z.1) (γ r (σ z.1, z.2)))
      (fderiv ℝ (Θ (1 - z.1)) (γ r (σ z.1, z.2)) (ν r (σ z.1, z.2))),
    fun c z => Θ' z.1 (Θ (1 - z.1) (κ c (σ z.1, z.2))),
    fun t _ => isFramedGraph_map (isFramedGraph_map (hG _ (hσI t)) hΘ (1 - t)) hΘ' t,
    fun r => (hΘ'.1.comp (contDiff_fst.prodMk (hmove (hγ r)))).contDiffOn,
    fun r => (contDiff_fderiv_slice_apply hΘ'.1 contDiff_fst (hmove (hγ r))
      (contDiff_fderiv_slice_apply hΘ.1 hrev (hσ (hγ r)) (hσ (hν r)))).contDiffOn,
    fun c => (hΘ'.1.comp (contDiff_fst.prodMk (hmove (hκ c)))).contDiffOn, ?_, ?_⟩
  · simp only [hσ0, h0', sub_zero, fderiv_id, id_eq, ContinuousLinearMap.id_apply]
    rfl
  · simp only [hσ1, h0, sub_self, fderiv_id, id_eq, ContinuousLinearMap.id_apply]
    rfl

/-- Isotopic framed graphs, moved in two ways. -/
theorem IsIsotopic.isDeformableTo_moved {G G' : FramedGraph A B} (e : G.IsIsotopic G') :
    ∀ {Θ Θ' : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : IsSupportedFamily openCube Θ)
      (hΘ' : IsSupportedFamily openCube Θ') (h : G.IsUprightAfter Θ) (h' : G'.IsUprightAfter Θ'),
      (G.moved hΘ h).IsDeformableTo (G'.moved hΘ' h') := by
  induction e with
  | rel _ _ e =>
    exact fun hΘ hΘ' h h' => e.elim (isDeformableTo_moved_of_figure_eq · hΘ hΘ' h h')
      (isDeformableTo_moved_of_isMotion · hΘ hΘ' h h')
  | refl _ => exact isDeformableTo_moved_of_figure_eq rfl
  | symm _ _ _ ih => exact fun hΘ hΘ' h h' => (ih hΘ' hΘ h' h).symm
  | trans _ G _ _ _ ih ih' =>
    obtain ⟨Φ, hΦ, h₁⟩ := exists_uprightMotion G.isFramedGraph
    exact fun hΘ hΘ' h h' => (ih hΘ hΦ h h₁).trans (ih' hΦ hΘ' h₁ h')

/-- **A framed graph is isotopic to the ribbon diagram that a motion of space makes of it.** -/
theorem isIsotopic_moved (G : FramedGraph A B) {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : IsSupportedFamily openCube Θ) (h : G.IsUprightAfter Θ) :
    G.IsIsotopic (ofDiagram (G.moved hΘ h)) := by
  have h0 : Θ 0 = id := funext hΘ.2.1
  refine .rel _ _ (Or.inr ⟨fun r z => Θ z.1 (G.strand r z.2),
    fun r z => fderiv ℝ (Θ z.1) (G.strand r z.2) (G.framing r z.2),
    fun c z => Θ z.1 (G.plaque c z.2), fun t _ => isFramedGraph_map G.isFramedGraph hΘ t,
    fun r => (hΘ.1.comp (contDiff_fst.prodMk
      ((G.isFramedGraph.strand_contDiff r).comp contDiff_snd))).contDiffOn,
    fun r => (contDiff_fderiv_slice_apply hΘ.1 contDiff_fst
      ((G.isFramedGraph.strand_contDiff r).comp contDiff_snd)
      ((G.isFramedGraph.framing_contDiff r).comp contDiff_snd)).contDiffOn,
    fun c => (hΘ.1.comp (contDiff_fst.prodMk
      ((G.isFramedGraph.plaque_contDiff c).comp contDiff_snd))).contDiffOn, ?_, rfl⟩)
  simp only [h0, fderiv_id, id_eq, ContinuousLinearMap.id_apply]

/-- A ribbon diagram with the data of a framed graph is this framed graph. -/
theorem ofDiagram_eq {D : Diagram A B} {Γ : RibbonGraphB} {x : Γ.Colouring C}
    {γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ} {κ : Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : IsFramedGraph A B x γ ν κ) (e : D.data = ⟨Γ, x, γ, ν, κ⟩) :
    ofDiagram D = ⟨Γ, x, γ, ν, κ, h⟩ := by
  cases D
  cases e
  rfl

/-- **Ribbon diagrams are isotopic as framed graphs exactly when the one can be deformed into the
other through ribbon diagrams.** -/
theorem isIsotopic_ofDiagram_iff {D D' : Diagram A B} :
    (ofDiagram D).IsIsotopic (ofDiagram D') ↔ D.IsDeformableTo D' := by
  constructor
  · intro h
    have hup : ∀ D : Diagram A B, (ofDiagram D).IsUprightAfter fun _ y => y :=
      fun D => D.plaque_upward
    have hfig : ∀ D : Diagram A B, ((ofDiagram D).moved (.refl _) (hup D)).figure = D.figure :=
      fun D => (figure_moved _ _ _).trans (Figure.map_id _)
    exact (Diagram.isDeformableTo_of_figure_eq (hfig D).symm).trans
      ((h.isDeformableTo_moved (.refl _) (.refl _) (hup D) (hup D')).trans
        (Diagram.isDeformableTo_of_figure_eq (hfig D')))
  · intro h
    induction h with
    | rel D D' h =>
      refine .rel _ _ (h.imp id fun h => ?_)
      obtain ⟨γ, ν, κ, hγ, hν, hκ, hS, h0, h1⟩ := h
      refine ⟨γ, ν, κ, fun t ht => ?_, hγ, hν, hκ, ofDiagram_eq _ h0, ofDiagram_eq _ h1⟩
      obtain ⟨S, hS⟩ := hS t ht
      exact TrivalentIsotopy.isFramedGraph (S.ofShape _ (Diagram.shape_eq_of_data_eq hS))
    | refl _ => exact .refl _
    | symm _ _ _ h => exact .symm _ _ h
    | trans _ _ _ _ _ h h' => exact .trans _ _ _ h h'

end FramedGraph

end RefinedNotions.TrivalentIsotopy
