/-
General facts on meridian discs of ribbon diagrams and meridians of ribbon graphs in manifolds.
-/
import Canon.RibbonGraph.Meridian
import Canon.Lemmas.RibbonGraph.Det3
import Canon.Lemmas.RibbonGraph.Edge
import Canon.Lemmas.RibbonGraph.FlatDisc
import Canon.Lemmas.RibbonGraph.TransverseDisc

/-!
# Meridian discs and meridians

* `RibbonGraphB.Diagram.IsMeridianDisc.not_neg_right`, `RibbonGraphB.Diagram.IsMeridianDisc.not_swap`:
  a meridian disc with the opposite orientation is not a meridian disc.
* `RibbonGraphB.Diagram.IsMeridianDisc.neg_neg`: a meridian disc may be turned by a half-turn in
  its plane.
* `RibbonGraphB.Diagram.IsMeridianDisc.mem_support`: the centre of a meridian disc is a point of
  the diagram.
* `RibbonGraphB.Diagram.exists_isMeridianDisc`: every ribbon of a diagram has a meridian disc,
  inside any given open set that contains the diagram.
* `RibbonGraphB.InManifold.Drawing.isMeridian_of_isMeridianDisc`,
  `RibbonGraphB.InManifold.Drawing.exists_isMeridian_of_isMeridianDisc`: a meridian disc of the
  diagram of a drawing that lies in the domain of the embedding gives a meridian of the graph
  in the manifold, the image of its boundary.
* `RibbonGraphB.InManifold.Drawing.exists_isMeridian`,
  `RibbonGraphB.InManifold.IsEdge.exists_isMeridian`,
  `RibbonGraphB.InManifold.exists_isMeridian_of_mem_strands`: every ribbon of the diagram of a
  drawing, and every edge of a ribbon graph, has a meridian in the manifold.
* `RibbonGraphB.InManifold.IsMeridian.injective`,
  `RibbonGraphB.InManifold.IsMeridian.exists_isEdge`: a meridian is a simple closed curve,
  and it is a meridian of an edge of the graph.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B} {ρ : Fin D.graph.ribbons} {p u v : ℝ × ℝ × ℝ}

/-- The centre of a meridian disc is a point of the diagram. -/
theorem IsMeridianDisc.mem_support (h : D.IsMeridianDisc ρ p u v) : p ∈ D.support := by
  obtain ⟨s, hs, rfl, -, -⟩ := h
  exact Or.inl (mem_iUnion.2 ⟨ρ, s, ⟨hs.1.le, hs.2.le⟩, rfl⟩)

/-- The parameter of the centre of a meridian disc is determined by the centre. -/
theorem IsMeridianDisc.param_unique {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1)
    (h : D.strand ρ s = D.strand ρ s') : s = s' := by
  rcases (D.strand_injective ρ ρ s s' ⟨hs.1.le, hs.2.le⟩ ⟨hs'.1.le, hs'.2.le⟩ h).2 with h1 | h1
  · exact h1
  · exfalso
    have h2 : |s - s'| < 1 := abs_lt.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
    rw [h1.2] at h2
    exact lt_irrefl _ h2

/-- A meridian disc with its second radius reversed is not a meridian disc: it has intersection
number `-1` with the directed ribbon. -/
theorem IsMeridianDisc.not_neg_right (h : D.IsMeridianDisc ρ p u v) :
    ¬ D.IsMeridianDisc ρ p u (-v) := by
  obtain ⟨s, hs, hp, -, hdet⟩ := h
  rintro ⟨s', hs', hp', -, hdet'⟩
  have hss : s = s' := IsMeridianDisc.param_unique hs hs' (hp.symm.trans hp')
  subst hss
  rw [det3_neg_middle] at hdet'
  linarith

/-- A meridian disc with its two radii exchanged is not a meridian disc: it has intersection
number `-1` with the directed ribbon. -/
theorem IsMeridianDisc.not_swap (h : D.IsMeridianDisc ρ p u v) : ¬ D.IsMeridianDisc ρ p v u := by
  obtain ⟨s, hs, hp, -, hdet⟩ := h
  rintro ⟨s', hs', hp', -, hdet'⟩
  have hss : s = s' := IsMeridianDisc.param_unique hs hs' (hp.symm.trans hp')
  subst hss
  rw [det3_swap] at hdet'
  linarith

/-- A meridian disc turned by a half-turn in its plane is a meridian disc: it is the same disc,
with the same orientation. -/
theorem IsMeridianDisc.neg_neg (h : D.IsMeridianDisc ρ p u v) :
    D.IsMeridianDisc ρ p (-u) (-v) := by
  obtain ⟨s, hs, hp, hdisc, hdet⟩ := h
  refine ⟨s, hs, hp, fun x y hxy hmem => ?_, ?_⟩
  · have e : p + x • -u + y • -v = p + (-x) • u + (-y) • v := by
      rw [smul_neg, smul_neg, neg_smul, neg_smul]
    rw [e] at hmem
    obtain ⟨hx, hy⟩ := hdisc (-x) (-y) (by nlinarith) hmem
    exact ⟨neg_eq_zero.1 hx, neg_eq_zero.1 hy⟩
  · rw [det3_neg_neg]
    exact hdet

/-- **Every ribbon has a meridian disc.**  For every ribbon of a ribbon diagram and every open
set containing the diagram, the ribbon has a meridian disc inside the open set. -/
theorem exists_isMeridianDisc (D : Diagram A B) (ρ : Fin D.graph.ribbons)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hsub : D.support ⊆ U) :
    ∃ p u v : ℝ × ℝ × ℝ, D.IsMeridianDisc ρ p u v ∧
      ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • u + y • v ∈ U :=
  D.exists_transverse_disc ρ hU hsub

end Diagram

namespace InManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **Meridian discs give meridians.**  If a meridian disc of the diagram of a drawing lies in
the domain of the embedding, a closed curve in the complement of the graph that is the image of
its boundary is a meridian of the edge drawn by the ribbon: the embedding, after the
affine map of space that sends the flat unit disc to the disc, embeds the disc in the
manifold. -/
theorem Drawing.isMeridian_of_isMeridianDisc (P : Drawing C o)
    {ρ : Fin P.diagram.graph.ribbons} {p u v : ℝ × ℝ × ℝ}
    (h : P.diagram.IsMeridianDisc ρ p u v)
    (hnhd : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • u + y • v ∈ P.nhd)
    {μ : C(Circle, ↥(P.graph.support)ᶜ)}
    (hμ : ∀ z : Circle, (μ z : M) = P.chart (p + (z : ℂ).re • u + (z : ℂ).im • v)) :
    P.graph.IsMeridian (P.edge ρ) μ := by
  obtain ⟨s, hs, rfl, hdisc, hdet⟩ := h
  obtain ⟨N, β, hN, hsub, hsm, hinj, hpres, hmeet, hβ, hstr⟩ :=
    P.exists_embedding_of_flatDisc ρ hs hdisc hnhd hdet
  obtain ⟨ν, hν⟩ := hstr 1 (one_smul ℝ _)
  have h0 : β 0 ∈ P.edge ρ := by
    refine ⟨_, ⟨s, Ioo_subset_Icc_self hs, rfl⟩, ?_⟩
    refine Eq.trans ?_ (hβ 0 0).symm
    simp
  exact ⟨N, β, hN, hsub, hsm, hinj, hpres, hmeet,
    ⟨_, (0, 0, 1), ν, P.isEdge ρ, h0, one_pos, hν⟩, fun z => (hμ z).trans (hβ _ _).symm⟩

/-- If a meridian disc of the diagram of a drawing lies in the domain of the embedding, the
image of its boundary is a closed curve in the complement of the graph, and it is a meridian of
the edge of the ribbon. -/
theorem Drawing.exists_isMeridian_of_isMeridianDisc (P : Drawing C o)
    {ρ : Fin P.diagram.graph.ribbons} {p u v : ℝ × ℝ × ℝ}
    (h : P.diagram.IsMeridianDisc ρ p u v)
    (hnhd : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • u + y • v ∈ P.nhd) :
    ∃ μ : C(Circle, ↥(P.graph.support)ᶜ),
      P.graph.IsMeridian (P.edge ρ) μ ∧
        ∀ z : Circle, (μ z : M) = P.chart (p + (z : ℂ).re • u + (z : ℂ).im • v) := by
  have hdisc : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • u + y • v ∈ P.diagram.support →
      x = 0 ∧ y = 0 := by
    obtain ⟨s, -, -, hd, -⟩ := h
    exact hd
  obtain ⟨μ, hμ⟩ := P.exists_circleMap_of_disc hdisc hnhd
  exact ⟨μ, P.isMeridian_of_isMeridianDisc h hnhd hμ, hμ⟩

/-- **Every ribbon has a meridian.**  Every ribbon of the diagram of a drawing has a meridian in
the manifold: the image of the boundary of a small flat disc of the diagram
across the ribbon. -/
theorem Drawing.exists_isMeridian (P : Drawing C o) (ρ : Fin P.diagram.graph.ribbons) :
    ∃ μ : C(Circle, ↥(P.graph.support)ᶜ),
      P.graph.IsMeridian (P.edge ρ) μ := by
  obtain ⟨p, u, v, hdisc, hnhd⟩ :=
    P.diagram.exists_isMeridianDisc ρ P.isOpen_nhd P.support_subset_nhd
  obtain ⟨μ, hμ, -⟩ := P.exists_isMeridian_of_isMeridianDisc hdisc hnhd
  exact ⟨μ, hμ⟩

/-- **Every edge has a meridian.** -/
theorem IsEdge.exists_isMeridian {T : InManifold C o} {e : Set M} {X : C} (h : T.IsEdge e X) :
    ∃ μ : C(Circle, ↥(T.support)ᶜ), T.IsMeridian e μ := by
  obtain ⟨P, ρ, rfl, rfl, -⟩ := h
  exact P.exists_isMeridian ρ

/-- **Every ribbon of a ribbon graph has a meridian.**  Every coloured point of a ribbon graph of
a manifold lies on an edge of its colour, and that edge has a meridian. -/
theorem exists_isMeridian_of_mem_strands (T : InManifold C o)
    {z : Σ x : M, TangentSpace I x × TangentSpace I x × C} (hz : z ∈ T.strands) :
    ∃ (e : Set M) (μ : C(Circle, ↥(T.support)ᶜ)),
      z.1 ∈ e ∧ T.IsEdge e z.2.2.2 ∧ T.IsMeridian e μ := by
  obtain ⟨e, hx, he⟩ := T.exists_isEdge_of_mem_strands hz
  obtain ⟨μ, hμ⟩ := he.exists_isMeridian
  exact ⟨e, μ, hx, he, hμ⟩

/-- A meridian of a ribbon graph is a simple closed curve: it is injective. -/
theorem IsMeridian.injective {T : InManifold C o} {e : Set M} {μ : C(Circle, ↥(T.support)ᶜ)}
    (h : T.IsMeridian e μ) : Function.Injective μ := by
  obtain ⟨N, β, -, hdisc, -, hinj, -, -, -, hμ⟩ := h
  intro z z' hzz
  have h1 : β ((z : ℂ).re, (z : ℂ).im, 0) = β ((z' : ℂ).re, (z' : ℂ).im, 0) := by
    rw [← hμ z, ← hμ z', hzz]
  have h2 := hinj (hdisc z (mem_closedBall_zero_iff.2 (Circle.norm_coe z).le))
    (hdisc z' (mem_closedBall_zero_iff.2 (Circle.norm_coe z').le)) h1
  have h3 : (z : ℂ).re = (z' : ℂ).re := congrArg Prod.fst h2
  have h4 : (z : ℂ).im = (z' : ℂ).im := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h2
  exact Circle.ext (Complex.ext h3 h4)

/-- What has a meridian is an edge of the graph. -/
theorem IsMeridian.exists_isEdge {T : InManifold C o} {e : Set M}
    {μ : C(Circle, ↥(T.support)ᶜ)} (h : T.IsMeridian e μ) : ∃ X, T.IsEdge e X := by
  obtain ⟨N, β, -, -, -, -, -, -, ⟨X, a, ν, he, -⟩, -⟩ := h
  exact ⟨X, he⟩

end InManifold

end RibbonGraphB
