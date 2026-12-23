/-
Cones over a diagram in an ∞-category as natural transformations from a constant diagram.
-/
import Canon.AlgebraicTopology.Quasicategory.Limit.ConeSpaceMap
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Cones are natural transformations from a constant diagram

A cone over a diagram `p : K ⟶ X` consists of its apex, a vertex of `X`, and its legs, a diagram of
edges of `X` indexed by `K`.  The edges start at the constant diagram at the apex and end at `p`,
and nothing else is asked of them.

## Main result

* `SSet.existsUnique_coneApex_coneLegs_iff`
-/

universe u

open CategoryTheory Limits SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Simplicial

namespace SSet

/-- **Cones are natural transformations from a constant diagram**: a vertex `x` and a diagram `a` of
edges are the apex and the legs of exactly one cone over `p` when the edges run from the constant
diagram at `x` to `p`, and of none otherwise. -/
theorem existsUnique_coneApex_coneLegs_iff {K X : SSet.{u}} {p : K ⟶ X} (x : X _⦋0⦌)
    (a : ((ihom K).obj (sHom Δ[1] X)) _⦋0⦌) :
    (∃! c : (coneSpace p) _⦋0⦌, coneApex c = x ∧ coneLegs c = a) ↔
      ((ihom K).map (X.evVertex 0)).app _ a =
          (curry (snd K X ≫ X.toEHomStdSimplexZero)).app _ x ∧
        ((ihom K).map (X.evVertex 1)).app _ a = diagramVertex (p ≫ X.toEHomStdSimplexZero) := by
  constructor
  · rintro ⟨c, ⟨rfl, rfl⟩, -⟩
    have h := congrArg (fun φ => φ.app (Opposite.op ⦋0⦌) c)
      (pullback.condition (f := lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)))
        (g := lift (curry (snd K X ≫ X.toEHomStdSimplexZero))
          (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)))))
    exact ⟨congrArg Prod.fst h, (congrArg Prod.snd h).trans
      (const_app_vertex (diagramVertex (p ≫ X.toEHomStdSimplexZero)) (coneApex c))⟩
  · rintro ⟨h₀, h₁⟩
    let c : Δ[0] ⟶ coneSpace p := pullback.lift (yonedaEquiv.symm a) (yonedaEquiv.symm x) (by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact Prod.ext h₀ (h₁.trans (const_app_vertex _ x).symm))
    have hx : coneApex (yonedaEquiv c) = x := by
      rw [coneApex, ← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
    have ha : coneLegs (yonedaEquiv c) = a := by
      rw [coneLegs, ← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    exact ⟨yonedaEquiv c, ⟨hx, ha⟩, fun c' hc =>
      coneSpace_ext_of_legs_apex (hc.2.trans ha.symm) (hc.1.trans hx.symm)⟩

end SSet
