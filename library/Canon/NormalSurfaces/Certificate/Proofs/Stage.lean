/-
The checks of a crushing step hold on unions of spheres.
-/
import Canon.Manifold3.SphereRecognition.Proofs.Algorithm

/-!
# Unions of spheres pass the checks

A closed manifold gluing all of whose components are 3-spheres has signs, and its edge cocycles
with values in a finite group are exact: both are glued from the components, which are spheres.

## Main results

* `NormalSurfaces.hasSigns_of_isSphereUnion`.
* `NormalSurfaces.hasExactSmallCocycles_of_isSphereUnion`.

This file contains lemmas and auxiliary definitions only.
-/

open Metric TetrahedralGluing

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)}

/-- One tetrahedron chosen in every component. -/
theorem exists_componentRoot (g : TetrahedralGluing (Fin n)) :
    ∃ root : Fin n → Fin n, (∀ t, InComponent g (root t) t) ∧
      ∀ f, root (g.partner f).1 = root f.1 := by
  let S : Setoid (Fin n) :=
    ⟨InComponent g, fun t _ _ => rfl, fun h s hs => (h s hs).symm,
      fun h h' s hs => (h' s hs).trans (h s hs)⟩
  refine ⟨fun t => (Quotient.mk S t).out, fun t => Quotient.exact (s := S)
      (Quotient.out_eq (Quotient.mk S t)), fun f => ?_⟩
  exact congrArg Quotient.out (Quotient.sound (s := S) fun s hs => (hs f).symm)

/-- A function on the tetrahedra assembled from functions on the components, each read in the
component of the chosen tetrahedron, with its law across the faces. -/
theorem exists_glued_components {β : Type*} (F : ∀ r, Fin (componentCard g r) → β)
    (R : Fin n × Fin 4 → β → β → Prop)
    (hF : ∀ r i a,
      R (componentEmb g r i, a) (F r i) (F r ((componentGluing g r).partner (i, a)).1)) :
    ∃ h : Fin n → β, (∀ f, R f (h f.1) (h (g.partner f).1)) ∧
      ∀ t, ∃ r i, componentEmb g r i = t ∧ h t = F r i := by
  obtain ⟨root, hroot, hpartner⟩ := exists_componentRoot g
  refine ⟨fun t => F (root t) (exists_componentEmb_eq g (hroot t)).choose, fun f => ?_,
    fun t => ⟨_, _, (exists_componentEmb_eq g (hroot t)).choose_spec, rfl⟩⟩
  have key : ∀ (t : Fin n) (r : Fin n) (i : Fin (componentCard g r)), root t = r →
      componentEmb g r i = t →
      F (root t) (exists_componentEmb_eq g (hroot t)).choose = F r i := by
    rintro t r i rfl hi
    exact congrArg _ (componentEmb_injective g _
      ((exists_componentEmb_eq g (hroot t)).choose_spec.trans hi.symm))
  obtain ⟨i, hi⟩ := exists_componentEmb_eq g (hroot f.1)
  have h2 := congrArg Prod.fst (componentGluing_partner g (root f.1) i f.2).1
  rw [show (componentEmb g (root f.1) i, f.2) = f from Prod.ext hi rfl] at h2
  dsimp only
  rw [key f.1 _ i rfl hi, key (g.partner f).1 _ _ (hpartner f) h2]
  have := hF (root f.1) i f.2
  rwa [show (componentEmb g (root f.1) i, f.2) = f from Prod.ext hi rfl] at this

/-- A union of spheres has signs. -/
theorem hasSigns_of_isSphereUnion (hM : TopManifold.IsClosedManifold 3 g.space)
    (h : IsSphereUnion g.space) : HasSigns g := by
  have hc : ∀ r, HasSigns (componentGluing g r) := fun r =>
    (connectedSpace_and_hasSigns_of_homeomorph_sphere _ (isClosedManifold_componentGluing g hM r)
      (((isSphereUnion_iff_componentGluing g).1 h r).some)).2
  choose μ hμ using hc
  obtain ⟨ν, hν, -⟩ := exists_glued_components μ
    (fun f a b => b = a + if Equiv.Perm.sign (g.vertexMap f) = 1 then 1 else 0) fun r i a => by
      rw [← (componentGluing_partner g r i a).2]
      exact hμ r (i, a)
  exact ⟨ν, hν⟩

/-- On a union of spheres every cocycle with values in a finite group is exact. -/
theorem isExactCocycle_of_isSphereUnion {A : Type} [AddCommGroup A] [Finite A]
    (hM : TopManifold.IsClosedManifold 3 g.space) (h : IsSphereUnion g.space)
    {c : Fin n → Fin 4 → Fin 4 → A} (hc : IsEdgeCocycle g c) : IsExactCocycle g c := by
  have hex : ∀ r, IsExactCocycle (componentGluing g r)
      fun i a b => c (componentEmb g r i) a b := fun r => by
    refine IsEdgeCocycle.isExactCocycle_of_homeomorph_sphere ⟨fun i a b d => hc.add _ a b d, ?_⟩
      ((componentGluing g r).hasNoReversedEdge_of_isClosedManifold
        (isClosedManifold_componentGluing g hM r))
      ((isSphereUnion_iff_componentGluing g).1 h r).some
    rintro ⟨i, a⟩ x y hx hy
    obtain ⟨h1, h2⟩ := componentGluing_partner g r i a
    dsimp only
    rw [h2, show componentEmb g r _ = _ from congrArg Prod.fst h1]
    exact hc.glued _ x y hx hy
  choose u hu hu' using hex
  obtain ⟨w, hw, hw'⟩ := exists_glued_components u
    (fun f a b => ∀ x, x ≠ f.2 → b (g.vertexMap f x) = a x) fun r i a x hx => by
      rw [← (componentGluing_partner g r i a).2]
      exact hu r (i, a) x hx
  refine ⟨w, hw, fun t i j => ?_⟩
  obtain ⟨r, k, rfl, e⟩ := hw' t
  rw [e]
  exact hu' r k i j

/-- A union of spheres passes the check on cocycles of orders two and three. -/
theorem hasExactSmallCocycles_of_isSphereUnion (hM : TopManifold.IsClosedManifold 3 g.space)
    (h : IsSphereUnion g.space) : HasExactSmallCocycles g :=
  ⟨fun _ => isExactCocycle_of_isSphereUnion hM h, fun _ => isExactCocycle_of_isSphereUnion hM h⟩

end NormalSurfaces
