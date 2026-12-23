/-
Spatial refinements from little boxes that depend on the points of permutohedra.
-/
import Canon.Lemmas.Burnside.CoherentExists
import Canon.Lemmas.StatementNotions.KhovanovFlow.ChainPoint

/-!
# Spatial refinements from little boxes over permutohedra

Let `F` be a diagram on the cube in the Burnside category. A framed embedding of the flow category
of the cube gives, for every arrow `f` from `u` to `v`, a collection of little boxes labelled by
`F f` that depends on a point of the permutohedron on the coordinates that drop from `u` to `v`; on
the facets of the permutohedron the collections are composites. This file makes a spatial refinement
of `F` out of them: the collection of a sequence of morphisms with parameters is that of its point.

## Main results

* `StatementNotions.KhovanovFlow.exists_spatialRefinement_of_permutohedra`: the spatial refinement.
-/

universe u

open CategoryTheory Burnside BoxMap

namespace StatementNotions.KhovanovFlow

variable {n K : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}

/-- **Spatial refinements from little boxes over permutohedra.** Let a collection `e f x` of
`K`-dimensional little boxes labelled by `F f` be given for every arrow `f` of the cube category and
every point `x` of the permutohedron on the coordinates that drop along `f`, continuous in `x`, and
composed at the points that are made up of two points. Then `F` has a spatial refinement in which
the collection of a sequence of non-identity morphisms with parameters is that of its point. -/
theorem exists_spatialRefinement_of_permutohedra
    (e : ∀ ⦃v w : Cube n⦄ (f : v ⟶ w),
      C(permutohedron (dropped v w), Config K (F.map f.toLoc).source))
    (he : ∀ ⦃v w x : Cube n⦄ (f : v ⟶ w) (g : w ⟶ x), (∀ h, f ≠ eqToHom h) →
      (∀ h, g ≠ eqToHom h) → ∀ (a : permutohedron (dropped v w)) (b : permutohedron (dropped w x))
      (c : permutohedron (dropped v x)), c.1 = glue (dropped v w) (dropped w x) a b →
        e (f ≫ g) c = relabel (F.mapComp f.toLoc g.toLoc) (boxComp (e g b) (e f a))) :
    ∃ R : SpatialRefinement F K, ∀ ⦃v w : Cube n⦄ (p : Quiver.Path v w), NoIdentity p →
      0 < p.length → ∀ t : ℕ → unitInterval, R.boxes p (fun j => t j) =
        e (composePath p) ⟨chainPoint p t, chainPoint_mem_permutohedron p t⟩ := by
  have hcomp : ∀ {v w : Cube n} (p : Quiver.Path v w), NoIdentity p → 0 < p.length →
      ∀ h, composePath p ≠ eqToHom h := by
    rintro v w p hp h0 rfl
    have := Cube.weight_add_length_le p hp
    omega
  have h₁ : ∀ {v w x : Cube n} (f : v ⟶ w) (g : w ⟶ x) (fg : v ⟶ x) (h : f ≫ g = fg),
      (∀ h, f ≠ eqToHom h) → (∀ h, g ≠ eqToHom h) → ∀ (a : permutohedron (dropped v w))
      (b : permutohedron (dropped w x)) (c : permutohedron (dropped v x)),
      c.1 = glue (dropped v w) (dropped w x) a b →
        e fg c = relabel (compHom F f g fg h) (boxComp (e g b) (e f a)) := by
    rintro v w x f g _ rfl hf hg a b c hc
    exact he f g hf hg a b c hc
  have h₂ : ∀ {v w : Cube n} (f f' : v ⟶ w) (h : f = f') (a : permutohedron (dropped v w)),
      e f' a = relabel (castHom F h) (e f a) := by
    rintro v w f _ rfl a
    rfl
  have hE : Coherent F K (fun _ _ p _ t =>
      e (composePath p) ⟨chainPoint p t, chainPoint_mem_permutohedron p t⟩ : BoxFamily F K n) := by
    refine ⟨fun v w p _ => (e (composePath p)).continuous.comp
      ((continuous_chainPoint p).subtype_mk _), fun v w p _ t t' h => ?_, ?_, ?_⟩
    · exact congrArg (e (composePath p)) (Subtype.ext (chainPoint_congr p h))
    · rintro v x P hP t _ ⟨w, p, q, hp, hq, rfl, ht, rfl⟩
      exact h₁ _ _ _ _ (hcomp p hp.1 hp.2.1) (hcomp q hq.1 hq.2.1) _ _ _
        (chainPoint_comp_of_zero p q t hp.2.1 ht)
    · rintro v y P hP t _ ⟨w, x, z, p, f, g, q, hP', rfl, ht, rfl⟩
      refine Eq.trans (congrArg (e _) (Subtype.ext ?_)) (h₂ _ _ _ _)
      exact chainPoint_contract p f g q t ht
  obtain ⟨R, hR⟩ := exists_spatialRefinement_of_coherent (chainLengthLE_cube n) hE
  exact ⟨R, fun v w p hp h0 t => hR p ⟨hp, h0, chainLengthLE_cube n p hp⟩ t⟩

end StatementNotions.KhovanovFlow
