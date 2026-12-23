import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ChainRows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointFibration

/-!
# The simplicial infinity-category of algebras with points
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat

noncomputable section

namespace Supplements

/-- Families of infinity-categories isomorphic to coCartesian fibrations whose operators keep
coCartesian edges have the same property. -/
theorem isCoCartesianEdge_map_of_iso {D : Type*} [Category* D] {Ψ Φ Λ C : D ⥤ SSet.{u}} (α : Ψ ≅ Λ)
    (β : Φ ≅ C) {π : Ψ ⟶ Φ} {φ : Λ ⟶ C} (w : α.hom ≫ φ = π ≫ β.hom)
    (hφ : ∀ d, IsCoCartesianFibration (φ.app d)) {d d' : D} (f : d ⟶ d')
    (hf : ∀ e, IsCoCartesianEdge (φ.app d) e → IsCoCartesianEdge (φ.app d') ((Λ.map f).app _ e)) :
    IsCoCartesianFibration (π.app d) ∧ ∀ e, IsCoCartesianEdge (π.app d) e →
      IsCoCartesianEdge (π.app d') ((Ψ.map f).app _ e) := by
  have sq (d : D) : IsPullback (α.hom.app d) (π.app d) (φ.app d) (β.hom.app d) :=
    IsPullback.of_horiz_isIso ⟨congrArg (fun t => t.app d) w⟩
  refine ⟨(hφ d).of_isPullback (sq d), fun e he => ?_⟩
  have hc (d : D) := Straightening.isCoCartesianEdge_app_iff_of_isPullback (hφ d) (sq d)
  rw [← hc] at he ⊢
  exact (congrArg (IsCoCartesianEdge _) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (α.hom.naturality f) (op ⦋1⦌)) e)).mpr (hf _ he)

namespace PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ} (P : PointedMorita q w n)

/-- The simplicial infinity-category of composite algebras with points. -/
abbrev pointedLast : SimplicialObject SSet.{u} :=
  lastFamily (P.pointed.obj (1 : ℕ))

/-- The simplicial infinity-category of composite algebras. -/
abbrev plainLast : SimplicialObject SSet.{u} :=
  lastFamily (P.plain.obj (1 : ℕ))

/-- The map that forgets the points. -/
abbrev forgetLast : P.pointedLast ⟶ P.plainLast :=
  Functor.whiskerRight ((CobordismLurie.AnyUniverse.cellsFunctor n).map (P.forget.app (1 : ℕ)))
    pointsOf

variable {P} (h : IsPointing q w) (hn : 1 ≤ n)
include h hn

/-- **Forgetting the points is a coCartesian fibration** at each level, and the operators keep
coCartesian maps of algebras with points. -/
theorem isCoCartesianFibration_forgetLast {k k' : SimplexCategoryᵒᵖ} (f : k ⟶ k') :
    IsCoCartesianFibration (P.forgetLast.app k) ∧ ∀ e, IsCoCartesianEdge (P.forgetLast.app k) e →
      IsCoCartesianEdge (P.forgetLast.app k') ((P.pointedLast.map f).app _ e) := by
  obtain ⟨α, β, hαβ⟩ := P.exists_family_iso h hn (1 : ℕ)
  exact isCoCartesianEdge_map_of_iso α β hαβ
    (fun d => h.isMonoidalFibration.isCoCartesianFibration_forgetAlg _ _) f fun e he =>
      h.isMonoidalFibration.isCoCartesianEdge_restrAlg hn ((lastShape n).map f.unop) he

end PointedMorita

end Supplements

end
