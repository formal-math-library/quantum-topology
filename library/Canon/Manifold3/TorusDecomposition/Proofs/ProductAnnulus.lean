/-
Essential annuli in a product of the torus and the interval.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.EssentialAnnulus
import Canon.Manifold3.TorusDecomposition.Proofs.ThickenedTorusPiece

/-!
# The far rim of an annulus in a product

In a product of the torus with the interval an essential annulus from the end of one boundary
point reaches the end of a boundary point of the other.

## Main results

* `NormalSurfaces.TorusUniqueness.IsEssentialAnnulus.mem_connectedComponentIn_of_product`
-/

noncomputable section

open Set Function
open scoped unitInterval

namespace NormalSurfaces.TorusUniqueness

variable {X : Type*} [TopologicalSpace X]

/-- In a product with two given boundary points in different ends, an essential annulus from the
end of the first reaches that of the second. -/
theorem IsEssentialAnnulus.mem_connectedComponentIn_of_product {a : C(Circle × I, X)}
    (ha : IsEssentialAnnulus a) (e : X ≃ₜ (Circle × Circle) × I) {q q' : X}
    (hq : q ∈ Canon.manifoldBoundary 3 X) (hq' : q' ∈ Canon.manifoldBoundary 3 X)
    (hne : q' ∉ connectedComponentIn (Canon.manifoldBoundary 3 X) q)
    (h0 : a (1, 0) ∈ connectedComponentIn (Canon.manifoldBoundary 3 X) q) :
    a (1, 1) ∈ connectedComponentIn (Canon.manifoldBoundary 3 X) q' := by
  have hb : ∀ x, x ∈ Canon.manifoldBoundary 3 X ↔ (e x).2 = 0 ∨ (e x).2 = 1 := fun x => by
    rw [← Canon.mem_manifoldBoundary_torus_prod_interval_iff, ← Canon.image_manifoldBoundary e,
      e.injective.mem_set_image]
  have hlevel : ∀ {x y}, x ∈ Canon.manifoldBoundary 3 X → (e y).2 = (e x).2 →
      y ∈ connectedComponentIn (Canon.manifoldBoundary 3 X) x := fun {x y} hx hy => by
    let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    refine (isPreconnected_range (f := fun k => e.symm (k, (e x).2)) (by fun_prop)
      ).subset_connectedComponentIn ⟨(e x).1, e.symm_apply_apply x⟩ ?_ ⟨(e y).1, ?_⟩
    · rintro _ ⟨k, rfl⟩
      rw [hb, e.apply_symm_apply]
      exact (hb x).1 hx
    · show e.symm ((e y).1, (e x).2) = y
      rw [← hy]
      exact e.symm_apply_apply y
  have h1 := (ha.mem_boundary_iff (1, 1)).2 (.inr rfl)
  have hne' : (e q').2 ≠ (e q).2 := fun h => hne (hlevel hq h)
  have h00 : (e (a (1, 0))).2 = (e q).2 :=
    TorusUniqueness.snd_eq_of_isPreconnected (isPreconnected_connectedComponentIn.image e
      e.continuous.continuousOn) (by
        rintro _ ⟨x, hx, rfl⟩
        exact (hb x).1 (connectedComponentIn_subset _ _ hx))
      (mem_image_of_mem e h0) (mem_image_of_mem e (mem_connectedComponentIn hq))
  have h10 := ha.not_sameComponent_of_product e
  refine hlevel hq' ?_
  rcases (hb _).1 h1 with u | u <;> rcases (hb _).1 hq' with v | v <;>
    rcases (hb _).1 hq with w | w <;>
    first
      | exact u.trans v.symm
      | exact absurd (v.trans w.symm) hne'
      | exact absurd ((h00.trans w).trans u.symm) h10

end NormalSurfaces.TorusUniqueness

end
