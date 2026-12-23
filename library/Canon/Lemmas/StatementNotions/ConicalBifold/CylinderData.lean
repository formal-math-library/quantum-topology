/-
Auxiliary data on the cylinder of a web.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Instanton
import Canon.Lemmas.FurtherNotions.FoamSeams.TetrahedralPoints
import Canon.Lemmas.FurtherProofs.ConicalBifolds.TetrahedralFoam

/-!
# Data on the cylinder of a web

The completed cobordism of the cylinder of a web is the line times the 3-sphere with the web and the
Hopf link.  If the product of the data of the web with the line is good, it is auxiliary data of the
cylinder.  This holds whenever the data have no critical connection.

## Main results

* `StatementNotions.ConicalBifold.foamSharpSet_cylinder`: the completed cobordism is a product.
* `StatementNotions.ConicalBifold.tetrahedralPoints_cylinder`: cylinders have no tetrahedral points.
* `StatementNotions.ConicalBifold.exists_cobordismData`: the product data on the cylinder, with the
  map of the product.
* `StatementNotions.ConicalBifold.nonempty_cobordismData`: there are data on the cylinder.
-/

noncomputable section

namespace StatementNotions.ConicalBifold

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.CylinderModel
open GaugeAnalysis GaugeAnalysis.WebProductCylinder

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S}

/-- The product of a bifold in normal coordinates with the line is in normal coordinates. -/
theorem isConicalAt_atlas {q : ℝ × M} (h : A.IsConicalAt q.2) : (atlas A).IsConicalAt q := by
  refine isConicalAt_line (e := id) h ((Diffeomorph.refl _ _ _).isLocalDiffeomorph _)
    fun i x hx _ => ⟨(none, i), rfl, ⟨trivial, ?_⟩, Eventually.of_forall fun _ => rfl⟩
  simpa using hx

end Atlas

/-- The completed cobordism of a cylinder, with balls of one size, is the line times the singular
set of the web. -/
theorem foamSharpSet_cylinder (K : Web) (r : ℝ) :
    foamSharpSet (Foam.cylinder K) (fun _ => r) = univ ×ˢ sharpSet K r := by
  ext ⟨t, p⟩
  constructor
  · rintro (⟨x, hx | hx | hx, rfl⟩ | h)
    · exact ⟨trivial, Or.inl ⟨x, hx.2, rfl⟩⟩
    · exact ⟨trivial, Or.inl ⟨x, hx.2, rfl⟩⟩
    · exact ⟨trivial, Or.inl ⟨x, hx.2, rfl⟩⟩
    · exact ⟨trivial, Or.inr h⟩
  · rintro ⟨-, ⟨x, hx, rfl⟩ | h⟩
    · refine Or.inl ⟨x, ?_, rfl⟩
      rcases lt_or_ge t 0 with h0 | h0
      · exact Or.inr (Or.inl ⟨h0, hx⟩)
      · rcases le_or_gt t 1 with h1 | h1
        · exact Or.inl ⟨⟨h0, h1⟩, hx⟩
        · exact Or.inr (Or.inr ⟨h1, hx⟩)
    · exact Or.inr h

/-- Points of the cylinder of a web lie on facets or seams. -/
private theorem hasLocalModel_cylinder {K : Web} {q : SpaceTime}
    (hq : q ∈ (Foam.cylinder K).carrier) (hq1 : q.1 ∈ Ioo 0 1) :
    HasLocalModel (Foam.cylinder K).carrier q facetModel ∨
      ∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧ (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧
        HasLocalModel (Foam.cylinder K).carrier q (seamModel d) := by
  have h (r : SpaceTime) (hr : r ∈ Ioo (0 : ℝ) 1 ×ˢ univ) :
      r ∈ {r : SpaceTime | r.2 ∈ K.carrier} ↔ r ∈ (Foam.cylinder K).carrier :=
    ⟨fun h => ⟨Ioo_subset_Icc_self hr.1, h⟩, And.right⟩
  by_cases hv : q.2 ∈ K.vertices
  · obtain ⟨d, h1, h2, -, h3⟩ := K.planar_vertex _ hv
    exact .inr ⟨d, h1, h2, (h3.line_prod q.1).congr (isOpen_Ioo.prod isOpen_univ) ⟨hq1, trivial⟩ h⟩
  · exact .inl (((K.smooth_edge _ ⟨hq.2, hv⟩).line_prod q.1).congr
      (isOpen_Ioo.prod isOpen_univ) ⟨hq1, trivial⟩ h)

/-- The cylinder of a web has no tetrahedral points which are not cones on a tetrahedron. -/
theorem isTetrahedral_cylinder (K : Web) : (Foam.cylinder K).IsTetrahedral := fun _ hq hq1 =>
  (hasLocalModel_cylinder hq hq1).imp_right .inl

/-- The cylinder of a web has no tetrahedral points. -/
theorem tetrahedralPoints_cylinder (K : Web) : (Foam.cylinder K).tetrahedralPoints = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨hq, hq1, _, _, hd, hm⟩ =>
    FurtherNotions.FoamSeams.not_hasSeamModel_of_data hd hm (hasLocalModel_cylinder hq hq1)

/-- A ball which avoids a web avoids its cylinder at all times. -/
private theorem isBallPath_cylinder {K : Web} (a : SharpData K) :
    IsBallPath (Foam.cylinder K) a.radius a.radius fun _ => a.radius :=
  ⟨contDiff_const, fun _ => a.ball.2.1, fun _ _ => rfl, fun _ _ => rfl, fun _ x hx hx' =>
    disjoint_left.1 a.ball.2.2 ⟨x, hx.2, rfl⟩ hx'⟩

/-- The product of the data of a web with the line. -/
abbrev lineProduct {K : Web} (a : SharpData K) :=
  cobordism a.data.isOriented a.data.convex_domain a.data.metric a.data.perturbation

/-- **Product data on a cylinder.**  Data of a web whose product with the line is good give
auxiliary data on the cylinder of the web, which induce the same maps as the product. -/
theorem exists_cobordismData {K : Web} {a : SharpData K} (h : (lineProduct a).IsGoodUpTo 1) :
    ∃ D : CobordismData (Foam.cylinder K) a a, ∀ f : a.homology →ₗ[ZMod 2] a.homology,
      D.InducesMap f ↔ (lineProduct a).InducesMap f := by
  have key : ∀ S₄ U₄ w₄ : Set (ℝ × ThreeSphere), S₄ = univ ×ˢ sharpSet K a.radius →
      U₄ = univ ×ˢ markedBall a.radius → w₄ = univ ×ˢ hopfArc a.radius →
      ∃ X : CylinderCobordism a.data.metric a.data.perturbation a.data.metric a.data.perturbation
        S₄ U₄ w₄, X.IsGoodUpTo 1 ∧ (∀ p ∈ S₄, X.atlas.IsConicalAt p) ∧
          ∀ f : a.homology →ₗ[ZMod 2] a.homology, X.InducesMap f ↔
            CylinderCobordism.InducesMap (a := a.data) (b := a.data) (lineProduct a) f := by
    rintro _ _ _ rfl rfl rfl
    exact ⟨_, h, fun p hp => isConicalAt_atlas (a.orientedData.2.2 _ hp.2), fun _ => .rfl⟩
  obtain ⟨X, h1, h2, h3⟩ := key _ _ _ (foamSharpSet_cylinder K a.radius)
    (Set.ext fun _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩ :
      markedTube (fun _ => a.radius) = univ ×ˢ markedBall a.radius)
    (Set.ext fun _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩ :
      hopfBand (fun _ => a.radius) = univ ×ˢ hopfArc a.radius)
  exact ⟨⟨⟨_, isBallPath_cylinder a⟩, X, h1, X.convex_domain, h2, fun _ hq =>
    ((tetrahedralPoints_cylinder K).le hq).elim⟩, h3⟩

/-- There are auxiliary data on the cylinder of a web, if the product of the data of the web with
the line is good. -/
theorem nonempty_cobordismData {K : Web} (a : SharpData K) (h : (lineProduct a).IsGoodUpTo 1) :
    Nonempty (CobordismData (Foam.cylinder K) a a) :=
  (exists_cobordismData h).nonempty

end StatementNotions.ConicalBifold

end
