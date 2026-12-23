/-
The points dual to a triangulation of a disjoint union.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.SurfaceWithPunctures
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Models.FurtherTheory.DefectTQFT.Renumbering

/-!
# The points dual to a triangulation of a disjoint union

The points dual to a triangulation of a disjoint union that is made of two are those of the two,
with their signs and framings, however the vertices of the parts are numbered against each other.

## Main results

* `DefectTQFT.dualPuncture_eq_inl`, `DefectTQFT.dualPuncture_eq_inr`: the points of a part.
* `DefectTQFT.OrderedTriangulation.IsSum.exists_equiv`: the triangles are those of the parts.
* `DefectTQFT.sum_surfaceWithPunctures`: so is the surface with the dual points.
-/

open scoped Manifold
open BordismB CategoryTheory MonoidalCategory DGGPR FurtherTheory.Renumbering TriangulationB
open Supplements (surfaceWithPunctures)

noncomputable section

universe v u

namespace DefectTQFT

variable {S S' : ClosedOrientedManifold 2} {τ : OrderedTriangulation S}
  {τ' : OrderedTriangulation S'} {σ : OrderedTriangulation (S.sum S')}

theorem dualPuncture_eq_mk {C : Type u} {s : τ.toTriangulation.Simplex 2} {f : ℝ → S.carrier}
    {p : Bool} {v : TangentSpace (𝓡 2) (f 0)} {hv : v ≠ 0} (h : triangleLine s = f)
    (h' : decide (τ.sign s = -1) = p) (hf : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f 0 1 = v) (X : C) :
    dualPuncture τ s X = ⟨f 0, p, v, hv, X⟩ := by
  subst h h' hf
  rfl

/-- A triangle of the first part has the point of this part. -/
theorem dualPuncture_eq_inl {C : Type u} {F : τ.toTriangulation.Simplex 2}
    {s : σ.toTriangulation.Simplex 2} (h : triangleLine s = Sum.inl ∘ triangleLine F)
    (h' : σ.sign s = τ.sign F) (X : C) : dualPuncture σ s X = (dualPuncture τ F X).inl :=
  dualPuncture_eq_mk h (congrArg (fun x => decide (x = -1)) h')
    (DFunLike.congr_fun (Manifold.mfderiv_inl_comp (triangleLine F) 0) 1) X

/-- A triangle of the second part has the point of this part. -/
theorem dualPuncture_eq_inr {C : Type u} {F : τ'.toTriangulation.Simplex 2}
    {s : σ.toTriangulation.Simplex 2} (h : triangleLine s = Sum.inr ∘ triangleLine F)
    (h' : σ.sign s = τ'.sign F) (X : C) : dualPuncture σ s X = (dualPuncture τ' F X).inr :=
  dualPuncture_eq_mk h (congrArg (fun x => decide (x = -1)) h')
    (DFunLike.congr_fun (Manifold.mfderiv_inr_comp (triangleLine F) 0) 1) X

/-- **The triangles of a triangulation made of two** are those of the two, with their signs. -/
theorem OrderedTriangulation.IsSum.exists_equiv
    {a : Fin τ.toTriangulation.numVertices → Fin σ.toTriangulation.numVertices}
    {b : Fin τ'.toTriangulation.numVertices → Fin σ.toTriangulation.numVertices}
    (h : IsSum (X := S) (Y := S') σ τ τ' a b) :
    ∃ e : τ.toTriangulation.Simplex 2 ⊕ τ'.toTriangulation.Simplex 2 ≃
        σ.toTriangulation.Simplex 2,
      (∀ F, triangleLine (e (Sum.inl F)) = Sum.inl ∘ triangleLine F ∧
        σ.sign (e (Sum.inl F)) = τ.sign F) ∧
      ∀ F, triangleLine (e (Sum.inr F)) = Sum.inr ∘ triangleLine F ∧
        σ.sign (e (Sum.inr F)) = τ'.sign F := by
  obtain ⟨π, hπ, rfl, -, -⟩ := exists_renumber_of_isSum h
  let ρ : OrderedTriangulation (S.sum S') := SumModel.sum (X := S) (Y := S') τ τ'
  have point : ∀ (s : ρ.toTriangulation.Simplex 2) u,
      triangleLine ((reindexSimplexEquiv π 2).symm s) u = triangleLine s u := fun s u =>
    (DFunLike.congr_fun (toSingular_reindexSimplexEquiv hπ _) _).trans
      (congrArg (fun s => triangleLine s u) (Equiv.apply_symm_apply _ s))
  have sign : ∀ s : τ.toTriangulation.Simplex 2 ⊕ τ'.toTriangulation.Simplex 2,
      (ρ.renumber π hπ).sign ((reindexSimplexEquiv π 2).symm (Simplex.sumEquiv s)) =
        Sum.elim τ.sign τ'.sign s := fun s =>
    (congrArg ρ.sign (Equiv.apply_symm_apply _ _)).trans
      (congrArg (Sum.elim τ.sign τ'.sign) (Equiv.symm_apply_apply _ s))
  exact ⟨Simplex.sumEquiv.trans (reindexSimplexEquiv π 2).symm,
    fun F => ⟨funext fun u => (point _ u).trans (F.sumInl_toSingular _), sign (Sum.inl F)⟩,
    fun F => ⟨funext fun u => (point _ u).trans (F.sumInr_toSingular _), sign (Sum.inr F)⟩⟩

/-- **The surface with the points dual to a triangulation made of two** is the union of those of the
two, when the points have the same colours `y` as in the parts. -/
theorem sum_surfaceWithPunctures {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {S S' : BordismB.ExtendedSurface} {τ : OrderedTriangulation S.surface}
    {τ' : OrderedTriangulation S'.surface} {σ : OrderedTriangulation (S.sum S').surface}
    {a : Fin τ.toTriangulation.numVertices → Fin σ.toTriangulation.numVertices}
    {b : Fin τ'.toTriangulation.numVertices → Fin σ.toTriangulation.numVertices}
    (h : OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) σ τ τ' a b)
    {x : τ.toTriangulation.Simplex 2 → C} {x' : τ'.toTriangulation.Simplex 2 → C}
    {y : σ.toTriangulation.Simplex 2 → C}
    (hx : ∀ s F, triangleLine s = Sum.inl ∘ triangleLine F → σ.sign s = τ.sign F → y s = x F)
    (hx' : ∀ s F, triangleLine s = Sum.inr ∘ triangleLine F → σ.sign s = τ'.sign F → y s = x' F) :
    (surfaceWithPunctures S τ x).sum (surfaceWithPunctures S' τ' x') =
      surfaceWithPunctures (S.sum S') σ y := by
  obtain ⟨e, hl, hr⟩ := h.exists_equiv
  have hl' : ∀ F, dualPuncture σ (e (Sum.inl F)) (y (e (Sum.inl F))) =
      (dualPuncture τ F (x F)).inl := fun F =>
    (dualPuncture_eq_inl (hl F).1 (hl F).2 _).trans
      (congrArg (fun X => (dualPuncture τ F X).inl) (hx _ F (hl F).1 (hl F).2))
  have hr' : ∀ F, dualPuncture σ (e (Sum.inr F)) (y (e (Sum.inr F))) =
      (dualPuncture τ' F (x' F)).inr := fun F =>
    (dualPuncture_eq_inr (hr F).1 (hr F).2 _).trans
      (congrArg (fun X => (dualPuncture τ' F X).inr) (hx' _ F (hr F).1 (hr F).2))
  have hm : ((surfaceWithPunctures S τ x).sum (surfaceWithPunctures S' τ' x')).marks =
      (surfaceWithPunctures (S.sum S') σ y).marks := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ (⟨_, ⟨F, rfl⟩, rfl⟩ | ⟨_, ⟨F, rfl⟩, rfl⟩)
      exacts [⟨_, hl' F⟩, ⟨_, hr' F⟩]
    · rintro _ ⟨s, rfl⟩
      obtain ⟨F | F, rfl⟩ := e.surjective s
      exacts [Or.inl ⟨_, ⟨F, rfl⟩, (hl' F).symm⟩, Or.inr ⟨_, ⟨F, rfl⟩, (hr' F).symm⟩]
  simp only [DecoratedSurface.sum] at hm ⊢
  congr

end DefectTQFT

end
