/-
Composites of the cobordisms of morphisms, and the decorated surfaces of unions and reversals.
-/
import Canon.Bordism.MarkedSurfaceReverse
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.Bordism.MarkedTorusComp
import Canon.Lemmas.CGP.CylinderPullLagrangian
import Canon.Lemmas.DGGPR.Operations.Cylinder
import Canon.Lemmas.DGGPR.Operations.Gluing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.RealSpan

/-!
# Composites of morphism cobordisms and operations on decorated marked surfaces

A gluing of the cobordisms of two morphisms has the weight of the cobordism of the composite: the
Maslov index of the gluing is minus Wall's index of the composition.  On the torus this weight is
`1` for two morphisms of weight `0`.

A decorated marked surface remembers of its framing vectors only the rays, is carried to itself by
reversal of the orientation apart from the orientation, and respects disjoint unions.

## Main results

* `QuantisationTheory.SkeinFunctor.exists_isMorphismCobordism_id`: the unit cylinder.
* `QuantisationTheory.SkeinFunctor.weight_eq_of_isGluing_isMorphismCobordism`: composites.
* `QuantisationTheory.SkeinFunctor.exists_isGluing_originTorus`: the composite on the torus.
* `QuantisationTheory.SkeinFunctor.image_decorate_marks`: the marked points and their rays.
* `QuantisationTheory.SkeinFunctor.image_decorationOf_sum_marks`,
  `QuantisationTheory.SkeinFunctor.decorationOf_lagrangian_sum`: disjoint unions.
* `QuantisationTheory.SkeinFunctor.decorate_opposite`: reversal.
-/

open AlgebraicTopology FarTopology.ConformalBlocks BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace QuantisationTheory.SkeinFunctor

variable {C : Type u} {Λ : Type} {δ : ∀ S, SurfaceDecoration S} {col : Λ → C}

section Cylinder

variable [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] {X Y Z : Labeled Λ}

/-- **The unit cylinder is the cobordism of the identity morphism.** -/
theorem exists_isMorphismCobordism_id (X : Labeled Λ) :
    ∃ M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col X),
      M.IsMappingCylinder (Diffeomorph.refl _ X.toMarkedSurface.surface.carrier _) ∧
        IsMorphismCobordism δ col (𝟙 X) M := by
  obtain ⟨M, -, ψ, hψ, hfig, hw⟩ :=
    DecoratedCobordism.exists_isMappingCylinder_refl (decorationOf δ col X)
  exact ⟨M, ⟨ψ, hψ, hfig, hw⟩, hw.trans neg_zero.symm,
    ⟨Diffeomorph.refl _ _ _, Morphism.isMarkedDiffeo_refl X.toMarkedSurface⟩, rfl,
    ψ, hψ, hfig, rfl⟩

/-- **Composition**: a gluing of the cobordisms of `f` and `g` has the weight of the cobordisms
of `f ≫ g`. -/
theorem weight_eq_of_isGluing_isMorphismCobordism {f : X ⟶ Y} {g : Y ⟶ Z}
    {M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y)}
    {N : DecoratedCobordism (decorationOf δ col Y) (decorationOf δ col Z)}
    {P W : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Z)}
    (hM : IsMorphismCobordism δ col f M) (hN : IsMorphismCobordism δ col g N)
    (hP : IsMorphismCobordism δ col (f ≫ g) P) (hW : M.IsGluing N W) : W.weight = P.weight := by
  obtain ⟨wf, φ, hφ, a, ha, -⟩ := hM
  obtain ⟨wg, ψ, hψ, b, hb, -⟩ := hN
  obtain ⟨-, -, -, -, -, -, β, hβ, wW⟩ := hW
  have hfg : (f ≫ g).toMorphism = Morphism.comp ⟨Quot.mk _ ψ, g.toMorphism.weight⟩
      ⟨Quot.mk _ φ, f.toMorphism.weight⟩ := by
    rw [hφ, hψ]
    rfl
  have hcomp := comp_weight_eq_add_maslovIndexB φ ψ f.toMorphism.weight g.toMorphism.weight hβ
  rw [← hfg] at hcomp
  rw [wW, ha.pushLagrangian_eq, hb.pullLagrangian_eq, wf, wg, hP.1, hcomp]
  simp only [decorationOf, SurfaceDecoration.decorate]
  ring!

end Cylinder

section Decoration

variable {S : MarkedSurface}

/-- The point, ray, sign and colour of a marked point. -/
def markData {F : ClosedOrientedManifold 2} (m : MarkedPoint C F) :
    F.carrier × Module.Ray ℝ (EuclideanSpace ℝ (Fin 2)) × Bool × C :=
  (m.pt, rayOfNeZero ℝ m.vec m.vec_ne_zero, m.positive, m.colour)

/-- **The marked points of a decorated surface do not depend on the framing vectors up to
positive factors**: they are the kept points with the rays of the marked surface, positive. -/
theorem image_decorate_marks (δ : SurfaceDecoration S) (col : S.points → C) (kept : Set S.points) :
    markData '' (δ.decorate col kept).marks =
      (fun p : S.points => ((p : S.surface.carrier), S.ray p, true, col p)) '' kept :=
  (image_image markData _ kept).trans <| image_congr fun p _ =>
    congrArg (fun r => ((p : S.surface.carrier), r, true, col p)) (δ p).2.2

/-- **Disjoint unions**: the decorated surface of a union has the marked points of the union of
the decorated surfaces, up to positive factors of the framings. -/
theorem image_decorationOf_sum_marks (X Y : Labeled Λ) :
    markData '' (decorationOf δ col (X.sum Y)).marks =
      markData '' ((decorationOf δ col X).sum (decorationOf δ col Y)).marks := by
  have hl := image_decorate_marks (δ X.toMarkedSurface) (fun p => col (X.label p)) univ
  have hr := image_decorate_marks (δ Y.toMarkedSurface) (fun p => col (Y.label p)) univ
  refine (image_decorate_marks _ _ univ).trans (Set.ext fun v => ⟨?_, ?_⟩)
  · rintro ⟨⟨a | b, h⟩, -, rfl⟩
    · obtain ⟨m, hm, e⟩ := hl.symm.subset ⟨⟨a, Finset.inl_mem_disjSum.1 h⟩, mem_univ _, rfl⟩
      exact ⟨m.inl, Or.inl ⟨m, hm, rfl⟩, congrArg (Prod.map Sum.inl id) e⟩
    · obtain ⟨m, hm, e⟩ := hr.symm.subset ⟨⟨b, Finset.inr_mem_disjSum.1 h⟩, mem_univ _, rfl⟩
      exact ⟨m.inr, Or.inr ⟨m, hm, rfl⟩, congrArg (Prod.map Sum.inr id) e⟩
  · rintro ⟨_, (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩), rfl⟩
    · obtain ⟨p, -, e⟩ := hl.subset ⟨m, hm, rfl⟩
      exact ⟨⟨Sum.inl p.1, Finset.inl_mem_disjSum.2 p.2⟩, mem_univ _,
        congrArg (Prod.map Sum.inl id) e⟩
    · obtain ⟨p, -, e⟩ := hr.subset ⟨m, hm, rfl⟩
      exact ⟨⟨Sum.inr p.1, Finset.inr_mem_disjSum.2 p.2⟩, mem_univ _,
        congrArg (Prod.map Sum.inr id) e⟩

/-- **Disjoint unions**: the Lagrangian subspace is the sum of those of the two surfaces. -/
theorem decorationOf_lagrangian_sum (X Y : Labeled Λ) :
    (decorationOf δ col (X.sum Y)).lagrangian =
      ((decorationOf δ col X).sum (decorationOf δ col Y)).lagrangian :=
  span_intClassMap_union X.toMarkedSurface Y.toMarkedSurface

/-- **Reversal**: the opposite marked surface has the reversed surface, the same marked points
and rays, all positive again, and the same Lagrangian subspace. -/
theorem decorate_opposite (δ : SurfaceDecoration S) (δ' : SurfaceDecoration S.opposite)
    (col : S.points → C) (kept : Set S.points) :
    (δ'.decorate col kept).surface = S.surface.reverse ∧
      markData '' (δ'.decorate col kept).marks = markData '' (δ.decorate col kept).marks ∧
      (δ'.decorate col kept).lagrangian = (δ.decorate col kept).lagrangian :=
  ⟨rfl, (image_decorate_marks δ' col kept).trans (image_decorate_marks δ col kept).symm, rfl⟩

end Decoration

section Torus

variable [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] (a : C)

/-- Framing vectors chosen by the rays alone. -/
def rayVectors (S : MarkedSurface) : SurfaceDecoration S := fun p =>
  ⟨(S.ray p).someVector, (S.ray p).someVector_ne_zero, (S.ray p).someVector_ray⟩

/-- The identity morphism of weight `0` between tori with two Lagrangian subgroups. -/
def torusShift {L L' : Submodule ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}
    (hL : flatTorus.IsCupLagrangian L)
    (hL' : flatTorus.IsCupLagrangian L') :
    (Labeled.mk (originTorus hL) (fun _ => ()) : Labeled Unit) ⟶
      Labeled.mk (originTorus hL') fun _ => () :=
  ⟨⟨Quot.mk _ (originTorusRefl hL hL'), 0⟩, fun _ _ _ => rfl⟩

/-- The unit cylinder read towards the same decorated surface with another Lagrangian subspace. -/
theorem exists_cylinder_lagrangian (D : DecoratedSurface C)
    (V : Submodule ℝ (singularCohomologyB ℝ D.surface.carrier ℝ 1))
    (hV : D.surface.IsLagrangianB V) :
    ∃ M : DecoratedCobordism D { D with lagrangian := V, isLagrangian := hV },
      DecoratedCobordism.IsMappingCylinder (S := D)
        (S' := { D with lagrangian := V, isLagrangian := hV })
        (Diffeomorph.refl _ D.surface.carrier _) M := by
  obtain ⟨M, -, ψ, hψ, hfig, hw⟩ := DecoratedCobordism.exists_isMappingCylinder_refl D
  let G := M.graph
  exact ⟨⟨M.toBordismB, { G with }, M.weight⟩, ψ, hψ, hfig, hw⟩

/-- Between the tori the morphisms of weight `0` have cobordisms. -/
theorem exists_isMorphismCobordism_torusShift
    {L L' : Submodule ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}
    (hL : flatTorus.IsCupLagrangian L)
    (hL' : flatTorus.IsCupLagrangian L') :
    ∃ M, IsMorphismCobordism rayVectors (fun _ : Unit => a) (torusShift hL hL') M := by
  let D := decorationOf rayVectors (fun _ : Unit => a)
    (Labeled.mk (originTorus hL) fun _ => ())
  let D' := decorationOf rayVectors (fun _ : Unit => a)
    (Labeled.mk (originTorus hL') fun _ => ())
  obtain ⟨M, ψ, hψ, hfig, hw⟩ := exists_cylinder_lagrangian D D'.lagrangian D'.isLagrangian
  exact ⟨M, hw.trans neg_zero.symm, originTorusRefl hL hL', rfl, ψ, hψ, hfig, rfl⟩

/-- **The composite on the torus.**  The cobordisms of the identities of weight `0` from the
torus with `ℤ a` to that with `ℤ b` and on to that with `ℤ (a + b)` glue to weight `1`, and the
composite morphism has the weight `-1`. -/
theorem exists_isGluing_originTorus :
    ∃ (X Y Z : Labeled Unit) (f : X ⟶ Y) (g : Y ⟶ Z)
      (M : DecoratedCobordism (decorationOf rayVectors (fun _ => a) X)
        (decorationOf rayVectors (fun _ => a) Y))
      (N : DecoratedCobordism (decorationOf rayVectors (fun _ => a) Y)
        (decorationOf rayVectors (fun _ => a) Z))
      (W : DecoratedCobordism (decorationOf rayVectors (fun _ => a) X)
        (decorationOf rayVectors (fun _ => a) Z)),
      IsMorphismCobordism rayVectors (fun _ => a) f M ∧
        IsMorphismCobordism rayVectors (fun _ => a) g N ∧ M.IsGluing N W ∧
        M.weight = 0 ∧ N.weight = 0 ∧ W.weight = 1 ∧ (f ≫ g).toMorphism.weight = -1 := by
  let hA := isIntegralLagrangian_flatTorus_span_windingClassOne
  let hB := isIntegralLagrangian_flatTorus_span_windingClassTwo
  let hC :=
    isIntegralLagrangian_flatTorus_span_windingClassOne_add_windingClassTwo
  obtain ⟨M, hM⟩ := exists_isMorphismCobordism_torusShift a hA hB
  obtain ⟨N, hN⟩ := exists_isMorphismCobordism_torusShift a hB hC
  obtain ⟨P, hP⟩ := exists_isMorphismCobordism_torusShift a hA hC
  obtain ⟨W, hW⟩ := DecoratedCobordism.exists_isGluing M N
  have hfg : (torusShift hA hB ≫ torusShift hB hC).toMorphism =
      ⟨Quot.mk _ (originTorusRefl hA hC), -1⟩ :=
    (Morphism.comp_originTorusRefl 0 0).trans rfl
  let P' : DecoratedCobordism _ _ := { P with weight := 1 }
  have hP' : IsMorphismCobordism rayVectors (fun _ => a)
      (torusShift hA hB ≫ torusShift hB hC) P' := by
    obtain ⟨-, h, hh, hcyl⟩ := hP
    exact ⟨by rw [hfg]; rfl, h, hh.trans (by rw [hfg]; rfl), hcyl⟩
  exact ⟨_, _, _, _, _, M, N, W, hM, hN, hW, hM.1.trans neg_zero, hN.1.trans neg_zero,
    weight_eq_of_isGluing_isMorphismCobordism hM hN hP' hW, by rw [hfg]⟩

end Torus

end QuantisationTheory.SkeinFunctor

end
