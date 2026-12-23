/-
Disjoint unions of ribbon graphs over a surface given by band vectors and by normals.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Drawn
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.Union
import Canon.Lemmas.RibbonGraph.Surface.StackSupport
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Join
import Canon.Published5.RibbonUnion

/-!
# Disjoint unions of ribbon diagrams over a surface

Diagrams given by band vectors that have no point in common are joined by
`Canon.SkeinDiagram.join`, those given by normals have a disjoint union
(`Published5.IsRibbonUnion`). Both say the same: the join is drawn from the disjoint union.

## Main results

* `Links5.SurfaceSkein.isJoin_iff`: joins of objects are unions of their sets of points.
* `Links5.SurfaceSkein.IsDrawnFrom.join`: the join of diagrams drawn from two others is drawn from
  the disjoint union of these.
* `Links5.SurfaceSkein.exists_isRibbonUnion`: when there is a join, there is a disjoint union.

This file contains auxiliary lemmas only.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (CouponColour SkeinObject SkeinDiagram)
open Canon.Skein (RibbonPicture)
open Published5 (IsRibbonUnion)
open RibbonSkein.OtherBridge (squarePoint)
open RibbonGraphB (SurfaceBoundary SurfaceDiagram SurfaceFigure IsOrientedAtlas unitSquare shear)

variable {C : Type u} {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The points of an object are seen in the vertical lines over it. -/
theorem mem_column_iff {Coupon : List (Canon.TangleEnd C) → List (Canon.TangleEnd C) → Type v}
    (Z X : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M) (i : Fin Z.size) {J : Set ℝ} {h r : ℝ} (hh : h ∈ J)
    (hr : 0 < r) :
    (⟨((Z.point i).proj, h), ((Z.point i).2, (0 : ℝ))⟩,
      ⟨((Z.point i).proj, h), ((0 : ℝ × ℝ), if Z.upward i then r else -r)⟩, Z.colour i) ∈
        (X.column Coupon J).ribbons ↔ framedPoint Z i ∈ (boundaryOf X).pts := by
  constructor
  · rintro ⟨j, h', -, r', hr', e⟩
    have e₁ := congrArg (fun d : Canon.Skein.RibbonPoint C (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ) =>
      (⟨d.1.proj.1, (d.1.2 : (ℝ × ℝ) × ℝ).1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) e
    have e₂ := congrArg (fun d : Canon.Skein.RibbonPoint C (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ) =>
      (d.2.1.2 : (ℝ × ℝ) × ℝ).2) e
    refine ⟨j, (framedPoint_eq_iff.2 ⟨e₁, congrArg (fun d => d.2.2) e, ?_⟩).symm⟩
    dsimp only at e₂
    cases hZ : Z.upward i <;> cases hX : X.upward j <;> simp only [hZ, hX] at e₂ ⊢ <;>
      simp at e₂ <;> linarith
  · rintro ⟨j, hj⟩
    obtain ⟨h₁, h₂, h₃⟩ := framedPoint_eq_iff.1 hj
    exact ⟨j, h, hh, r, hr, by rw [h₁, h₂, h₃]⟩

/-- **An object is the join of two others when its set of points is the union of theirs.** -/
theorem isJoin_iff [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {Z X X' : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M} :
    Z.IsJoin X X' ↔ (boundaryOf Z).pts = (boundaryOf X).pts ∪ (boundaryOf X').pts := by
  have hsub : ∀ {Y Z : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M} (J : Set ℝ),
      (boundaryOf Y).pts ⊆ (boundaryOf Z).pts →
        (Y.column (CouponColour C) J).ribbons ⊆ (Z.column (CouponColour C) J).ribbons := by
    rintro Y Z J hYZ _ ⟨i, h, hh, r, hr, rfl⟩
    exact (mem_column_iff Y Z i hh hr).2 (hYZ ⟨i, rfl⟩)
  constructor
  · intro h
    have e := congrArg Prod.fst (h univ)
    have h₀ := mem_univ (0 : ℝ)
    refine Subset.antisymm ?_ (union_subset ?_ ?_) <;> rintro _ ⟨i, rfl⟩
    · exact (e.subset ((mem_column_iff Z Z i h₀ one_pos).2 ⟨i, rfl⟩)).imp
        (mem_column_iff Z X i h₀ one_pos).1 (mem_column_iff Z X' i h₀ one_pos).1
    · exact (mem_column_iff X Z i h₀ one_pos).1
        (e.superset (.inl ((mem_column_iff X X i h₀ one_pos).2 ⟨i, rfl⟩)))
    · exact (mem_column_iff X' Z i h₀ one_pos).1
        (e.superset (.inr ((mem_column_iff X' X' i h₀ one_pos).2 ⟨i, rfl⟩)))
  · refine fun h J => Prod.ext (Subset.antisymm ?_ (union_subset (hsub J ?_) (hsub J ?_)))
      (union_self _).symm
    · rintro _ ⟨i, t, ht, r, hr, rfl⟩
      exact (h.subset ⟨i, rfl⟩).imp (mem_column_iff Z X i ht hr).2 (mem_column_iff Z X' i ht hr).2
    · exact h ▸ subset_union_left
    · exact h ▸ subset_union_right

section

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A picture and its figure have the same points. -/
theorem IsFigureOf.points_eq
    {P : RibbonPicture C (CouponColour C) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)}
    {F : SurfaceFigure M C} (h : IsFigureOf P F) :
    P.points = Prod.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1 := by
  obtain ⟨-, h₁, h₂⟩ := FurtherNotions.CouponTurn.forgetParameters_eq_iff.1 h.coupons_eq
  refine congrArg₂ (· ∪ ·) (Set.ext fun x => ⟨?_, ?_⟩)
    (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨z, hz, h⟩ := h.exists_normal d hd
    exact ⟨z, hz, h.proj_eq.symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨d, hd, h⟩ := h.exists_ribbon z hz
    exact ⟨d, hd, h.proj_eq⟩
  · obtain ⟨c, hc, p, rfl⟩ := mem_iUnion₂.1 hx
    obtain ⟨ρ, -, hρ⟩ := h₁ _ ⟨c, hc, rfl⟩
    refine mem_iUnion₂.2 ⟨_, hρ, ρ.symm ⟨p, ⟨p.2.1.1, p.2.2.1⟩, p.2.1.2, p.2.2.2⟩, ?_⟩
    exact congrArg (fun q => c.1 (squarePoint q)) (ρ.apply_symm_apply _)
  · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hx
    obtain ⟨ρ, -, c, hc, e⟩ := h₂ w hw
    exact mem_iUnion₂.2 ⟨c, hc, squarePoint (ρ.symm q), (congrFun (congrArg Prod.fst e) _).trans
      (congrArg w.1 (ρ.apply_symm_apply q))⟩

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {X Y X' Y' Z W : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M} {T : SkeinDiagram X Y} {T' : SkeinDiagram X' Y'}
  {S : SurfaceDiagram (⊤ : Opens M) (boundaryOf X) (boundaryOf Y)}
  {S' : SurfaceDiagram (⊤ : Opens M) (boundaryOf X') (boundaryOf Y')}

/-- A diagram has the points of the diagram from which it is drawn. -/
theorem IsDrawnFrom.image_eq (h : IsDrawnFrom T S) : T.graph.image = S.support := by
  rw [← RibbonPicture.points_ofGraph, S.support_eq_figure]
  exact h.isFigureOf.points_eq

/-- **The join of diagrams drawn from two others is drawn from the disjoint union of these.** -/
theorem IsDrawnFrom.join (hT : IsDrawnFrom T S) (hT' : IsDrawnFrom T' S')
    {H : SurfaceDiagram (⊤ : Opens M) (boundaryOf Z) (boundaryOf W)} (h : IsRibbonUnion S S' H) :
    ∃ (hZ : Z.IsJoin X X') (hW : W.IsJoin Y Y') (hd : Disjoint T.graph.image T'.graph.image),
      IsDrawnFrom (T.join T' hZ hW hd) H := by
  obtain ⟨hd, hZ, hW, hH⟩ := h
  rw [← hT.image_eq, ← hT'.image_eq] at hd
  refine ⟨isJoin_iff.2 hZ, isJoin_iff.2 hW, hd, ?_, fun c => ?_⟩
  · rw [SkeinDiagram.picture_join, hH]
    exact hT.isFigureOf.union hT'.isFigureOf
  · show ∃ c' g, IsSideShift g ∧ ∀ q ∈ unitSquare,
      Sum.elim T.graph.coupon T'.graph.coupon (finSumFinEquiv.symm c) q = H.plaque c' (shear g q)
    have key : ∀ {κ : ℝ × ℝ → M × ℝ} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens M) C}
        {S : SurfaceDiagram ⊤ A B} {c : Fin S.graph.coupons} {g : ℝ × ℝ → ℝ}, IsSideShift g →
        (∀ q ∈ unitSquare, κ q = S.plaque c (shear g q)) → S.figure.2 ⊆ H.figure.2 →
        ∃ c' g, IsSideShift g ∧ ∀ q ∈ unitSquare, κ q = H.plaque c' (shear g q) := by
      intro κ A B S c g hg hc hS
      obtain ⟨c', h'⟩ := exists_plaque_eqOn hS c
      exact ⟨c', g, hg, fun q hq => (hc q hq).trans
        (h' ((RibbonGraphB.bijOn_shear hg.contDiff hg.side hg.pos).mapsTo hq))⟩
    rcases finSumFinEquiv.symm c with c | c
    · obtain ⟨_, g, hg, hc⟩ := hT.coupon c
      exact key hg hc (hH ▸ subset_union_left)
    · obtain ⟨_, g, hg, hc⟩ := hT'.coupon c
      exact key hg hc (hH ▸ subset_union_right)

/-- **When there is a join, there is a disjoint union.** -/
theorem exists_isRibbonUnion (hT : IsDrawnFrom T S) (hT' : IsDrawnFrom T' S')
    (hZ : Z.IsJoin X X') (hW : W.IsJoin Y Y') (hd : Disjoint T.graph.image T'.graph.image) :
    ∃ H : SurfaceDiagram (⊤ : Opens M) (boundaryOf Z) (boundaryOf W), IsRibbonUnion S S' H := by
  rw [hT.image_eq, hT'.image_eq] at hd
  exact ⟨S.union S' hd (isJoin_iff.1 hZ) (isJoin_iff.1 hW), hd, isJoin_iff.1 hZ, isJoin_iff.1 hW,
    S.figure_union S' hd _ _⟩

end

end Links5.SurfaceSkein

end
