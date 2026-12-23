/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing

/-!
# The ribbon graph of a composite

Two coloured cobordisms are composed by gluing their manifolds.  The ribbon graph of the composite
consists of both ribbon graphs, whose arcs are shortened where they end in the surface between them,
and of a small coupon at every marked point of this surface.

## Main definitions

* `Supplements.GraphHQFT.IsCarried`: a ribbon graph is carried into another one.
* `Supplements.GraphHQFT.IsInserted`: a coupon is inserted at a marked point.
* `Supplements.GraphHQFT.GluedGraph`: the glued manifold with the glued ribbon graph.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

/-- The map `j` of manifolds carries the ribbon graph `Γ` into the ribbon graph `Δ`, where arcs are
shortened if they end in a part of the boundary that is carried to the interior. -/
def IsCarried {V W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph V) (Δ : RibbonGraph W) (j : V.W → W.W)
    (arc : Fin Γ.arcs → Fin Δ.arcs) (coupon : Fin Γ.coupons → Fin Δ.coupons) : Prop :=
  (∀ c top, Δ.legs (coupon c) top = (Γ.legs c top).map (Prod.map arc id)) ∧
  (∀ c, EqOn (Δ.coupon (coupon c)) (j ∘ Γ.coupon c) box) ∧
  ∀ r, ∀ p ∈ box, ∃ t ∈ Icc (0 : ℝ) 1, Δ.arc (arc r) p = j (Γ.arc r (p.1, t, p.2.2)) ∧
    (t = p.2.1 ∨ ∃ e, Γ.tip (r, e) ∈ (𝓡∂ (2 + 1)).boundary V.W ∧
      j (Γ.tip (r, e)) ∈ (𝓡∂ (2 + 1)).interior W.W ∧ |p.2.1 - level e| < 1 / 2 ∧
        |t - level e| < 1 / 2)

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- A part of a `G`-graph is carried into it. -/
theorem _root_.FurtherTheory.GraphHQFT.GGraph.IsPart.isCarried {P Q : GGraph X x}
    {g : P.mapClass.Rep} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
    {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
    {coupon : Fin P.graph.coupons → Fin Q.graph.coupons} (F : GGraph.IsPart g h j arc coupon) :
    IsCarried P.graph Q.graph j arc coupon :=
  ⟨F.1, F.2.1, F.2.2.1⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} (P : ColouredCobordism L M) (R : ColouredCobordism M N)

/-- The identification of the outgoing end of `P` with the incoming end of `R`. -/
def seam : P.bare.xBase₁.XHomeomorph R.bare.xBase₀ :=
  ⟨P.target.toDiffeomorph.symm.trans R.source.toDiffeomorph, P.isPreserving_seam R,
    P.image_basepoints_seam R, fun _ => rfl⟩

section Seam

variable {P R} {W : XCobordism.{0} PUnit.{1} PUnit.unit 2}
  (g : XCobordism.Gluing P.bare R.bare W (seam P R))

/-- The surface `M` lies in both parts of a glued manifold. -/
theorem glue_target (m : M.M) : g.j₀ (P.target.toFun m) = g.j₁ (R.source.toFun m) :=
  (g.glue _).trans (congrArg (g.j₁ ∘ R.space.incl₀ ∘ R.source.toDiffeomorph)
    (P.target.toDiffeomorph.symm_apply_apply m))

/-- Both parts meet in the surface `M`. -/
theorem exists_target_eq {p : P.space.W} {q : R.space.W} (h : g.j₀ p = g.j₁ q) :
    ∃ m, P.target.toFun m = p ∧ R.source.toFun m = q := by
  obtain ⟨m, hm⟩ : g.j₀ p ∈ range (g.j₀ ∘ P.space.incl₁) := g.range_inter ▸ ⟨⟨p, rfl⟩, q, h.symm⟩
  obtain ⟨m, rfl⟩ := P.target.toDiffeomorph.surjective m
  exact ⟨m, g.isClosedEmbedding₀.injective hm,
    g.isClosedEmbedding₁.injective ((glue_target g m).symm.trans (hm.trans h))⟩

end Seam

/-- The coupon `c` of the ribbon graph `Γ` in the manifold glued from those of `P` and `R` is
inserted at the marked point `a`: its middle line runs along the two arcs that meet in this point,
with their framing. -/
structure IsInserted {W : XCobordism.{0} PUnit.{1} PUnit.unit 2}
    (g : XCobordism.Gluing P.bare R.bare W (seam P R)) (Γ : RibbonGraph W.toCobordism)
    (arc₀ : Fin P.graph.arcs → Fin Γ.arcs) (arc₁ : Fin R.graph.arcs → Fin Γ.arcs) (a : M.marks)
    (c : Fin Γ.coupons) : Prop where
  coupon_mid : Γ.coupon c (1 / 2, 1 / 2, 0) = g.j₀ (P.target.toFun a)
  legs_bottom : Γ.legs c false = [(arc₀ (P.target.tip a).1, (P.target.tip a).2)]
  legs_top : Γ.legs c true = [(arc₁ (R.source.tip a).1, (R.source.tip a).2)]
  bottom_eq : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∃ t' ∈ Icc (0 : ℝ) 1,
    let b := Γ.rise (.inr c) (1 / 2, t)
    let d z := g.j₀ (P.graph.rise (.inl (P.target.tip a).1) (1 / 2, t') z)
    b 0 = d 0 ∧ SameRay ℝ (velocity b) (velocity d)
  top_eq : ∀ t ∈ Icc (1 / 2 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
    let b := Γ.rise (.inr c) (1 / 2, t)
    let d z := g.j₁ (R.graph.rise (.inl (R.source.tip a).1) (1 / 2, t') z)
    b 0 = d 0 ∧ SameRay ℝ (velocity b) (velocity d)

/-- **The glued ribbon graph** of two coloured cobordisms `P` from `L` to `M` and `R` from `M` to
`N`: the manifold glued from those of both, with a ribbon graph that consists of both ribbon graphs
and of one coupon at every marked point of `M`. -/
structure GluedStrata where
  /-- The glued manifold. -/
  bare : XCobordism.{0} PUnit.{1} PUnit.unit 2
  /-- It is glued from those of `P` and `R`. -/
  gluing : XCobordism.Gluing P.bare R.bare bare (seam P R)
  /-- The ribbon graph. -/
  graph : RibbonGraph bare.toCobordism
  /-- The image of an arc of `P`. -/
  arc₀ : Fin P.graph.arcs → Fin graph.arcs
  /-- The image of an arc of `R`. -/
  arc₁ : Fin R.graph.arcs → Fin graph.arcs
  /-- The image of a coupon of `P`. -/
  coupon₀ : Fin P.graph.coupons → Fin graph.coupons
  /-- The image of a coupon of `R`. -/
  coupon₁ : Fin R.graph.coupons → Fin graph.coupons
  /-- The coupon at a marked point. -/
  inserted : M.marks → Fin graph.coupons
  isCarried₀ : IsCarried P.graph graph gluing.j₀ arc₀ coupon₀
  isCarried₁ : IsCarried R.graph graph gluing.j₁ arc₁ coupon₁
  isInserted : ∀ a, IsInserted P R gluing graph arc₀ arc₁ a (inserted a)
  bijective_arc : Function.Bijective (Sum.elim arc₀ arc₁)
  bijective_coupon : Function.Bijective (Sum.elim inserted (Sum.elim coupon₀ coupon₁))

/-- A glued ribbon graph whose inserted coupons are so small that they meet no base point. -/
structure GluedGraph extends GluedStrata P R where
  notMem_basepoints : ∀ m ∈ M.basepoints, gluing.j₀ (P.target.toFun m) ∉ graph.support
  notMem_points₀ : ∀ p ∈ P.points, gluing.j₀ p ∉ graph.support
  notMem_points₁ : ∀ p ∈ R.points, gluing.j₁ p ∉ graph.support

variable {P R} {Q : ColouredCobordism L N}

/-- The ribbon graph of a composite. -/
def _root_.FurtherTheory.GraphHQFT.ColouredCobordism.Composite.strata (K : P.Composite R Q) :
    GluedStrata P R where
  bare := Q.bare
  gluing := K.toManifoldGluing
  graph := Q.graph
  arc₀ := K.part₀.arc
  arc₁ := K.part₁.arc
  coupon₀ := K.part₀.coupon
  coupon₁ := K.part₁.coupon
  inserted a := (K.junction a).coupon
  isCarried₀ := K.part₀.isPart.isCarried
  isCarried₁ := K.part₁.isPart.isCarried
  isInserted a := ⟨(K.junction a).coupon_mid, (K.junction a).legs_bottom, (K.junction a).legs_top,
    (K.junction a).bottom_eq, (K.junction a).top_eq⟩
  bijective_arc := K.bijective_arc
  bijective_coupon := K.bijective_coupon

end Supplements.GraphHQFT

end
