import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictSpanPreservation
import Canon.Bridge.Proofs.InfinityCat.PrLDuality.Quasicategories
import Canon.Bridge.Proofs.InfinityCat.PrLimits.MappingPullback
import Canon.Lemmas.InfinityCat.CoherentOpposite
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.PrLDuality.RightMapTerminalArrows
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.PrRLimits.PullbackPresentable

/-!
# Pullbacks in `PrR`

A cospan of presentable infinity-categories and accessible functors preserving small limits is
equivalent to a cospan of isofibrations whose strict pullback is presentable, and mapping objects
into it, in `PrR` and in infinity-categories, form strict pullbacks along Kan fibrations.  So in the
opposite categories every span has a colimit, preserved by forgetting presentability (Lurie,
*Higher topos theory*, Theorem 5.5.3.18).
-/

universe w u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite Limits HomotopicalAlgebra InfinityCat CoherentNerve
open SSet.modelCategoryQuillen

namespace SatakeTheory.RankOne.CoherentNerve

variable {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]

/-- A span in a coherent nerve consists of two morphisms out of one object. -/
theorem exists_span_eq_edgeMap
    (σ : pushout intervalZero.{u + 1} intervalZero.{u + 1} ⟶ SimplicialNerve C) :
    ∃ (x y z : C) (g : x ⟶ y) (g' : x ⟶ z),
      pushout.inl _ _ ≫ σ = edgeMap g ∧ pushout.inr _ _ ≫ σ = edgeMap g' := by
  have h : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ SimplicialNerve C,
      ∃ (x y : C) (g : x ⟶ y), e = edgeMap g := fun e => by
    obtain ⟨S, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
    exact ⟨_, _, _, congrArg SSet.yonedaEquiv.symm (eq_ofOrderFunctor_mk₁ S)⟩
  obtain ⟨x, y, g, hg⟩ := h (pushout.inl _ _ ≫ σ)
  obtain ⟨x', z, g', hg'⟩ := h (pushout.inr _ _ ≫ σ)
  obtain rfl : x = x' := by
    have e := congrArg (intervalZero.{u + 1} ≫ ·) hg
    rw [← Category.assoc, pushout.condition, Category.assoc, hg'] at e
    simp only [intervalZero_edgeMap] at e
    have e' := congrArg SSet.yonedaEquiv e
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e'
    exact (congrArg (fun v : (SimplicialNerve C) _⦋0⦌ => v.obj ⟨⟨0⟩⟩) e').symm
  exact ⟨x, y, z, g, g', hg, hg'⟩

variable {P M N B : C} {a : P ⟶ M} {b : P ⟶ N} {f : M ⟶ B} {g : N ⟶ B}

/-- Pullbacks of mapping objects out of a square are pullbacks of those into the opposite one. -/
theorem isPullback_eHomWhiskerRight_op (h : ∀ T : C, IsPullback (eHomWhiskerLeft SSet T a)
    (eHomWhiskerLeft SSet T b) (eHomWhiskerLeft SSet T f) (eHomWhiskerLeft SSet T g)) (T : Cᵒᵖ) :
    IsPullback (eHomWhiskerRight SSet a.op T) (eHomWhiskerRight SSet b.op T)
      (eHomWhiskerRight SSet f.op T) (eHomWhiskerRight SSet g.op T) :=
  h T.unop

/-- Postcomposition that is a Kan fibration is precomposition in the opposite category. -/
theorem fibration_eHomWhiskerRight_op (h : ∀ T : C, Fibration (eHomWhiskerLeft SSet T f))
    (T : Cᵒᵖ) : Fibration (eHomWhiskerRight SSet f.op T) :=
  h T.unop

end SatakeTheory.RankOne.CoherentNerve
