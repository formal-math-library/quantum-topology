import Canon.Other.Proofs.Lemmas.Manifold.Retraction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Transport
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The product of a sphere and a circle is reducible

A level sphere of `S² × S¹` is two-sided and a retract, so it bounds no ball.

## Main results

* `Canon.exists_sphere_not_boundsBall_sphere_prod_circle`
* `Canon.not_isIrreducible_of_homeomorph_circle_prod_sphere`
-/

noncomputable section

open Set Metric Topology

namespace Canon

private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

private abbrev SphereCircle : Type := sphere (0 : E) 1 × Circle

/-- The product of the sphere and a circle has a two-sided sphere that bounds no ball. -/
theorem exists_sphere_not_boundsBall_sphere_prod_circle :
    ∃ S : Set SphereCircle, Nonempty (S ≃ₜ sphere (0 : E) 1) ∧ IsTwoSided S ∧ ¬ BoundsBall S := by
  let e : ({q : SphereCircle | q.2 = 1} : Set SphereCircle) ≃ₜ sphere (0 : E) 1 :=
    { toFun := fun q => q.1.1
      invFun := fun u => ⟨(u, 1), rfl⟩
      left_inv := fun q => Subtype.ext (Prod.ext rfl q.2.symm)
      right_inv := fun _ => rfl }
  have hexp : IsOpenEmbedding fun t : Ioo (-1 : ℝ) 1 => Circle.exp t := by
    refine (Circle.isCoveringMap_exp.isLocalHomeomorph.comp
      isOpen_Ioo.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
      fun a b h => Subtype.ext ?_
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hm₁ : (m : ℝ) < 1 := by nlinarith [Real.two_le_pi, a.2.1, a.2.2, b.2.1, b.2.2]
    have hm₂ : (-1 : ℝ) < m := by nlinarith [Real.two_le_pi, a.2.1, a.2.2, b.2.1, b.2.2]
    obtain rfl : m = 0 := by
      have : m < 1 := by exact_mod_cast hm₁
      have : -1 < m := by exact_mod_cast hm₂
      omega
    simpa using hm
  refine ⟨{q | q.2 = 1}, ⟨e⟩,
    ⟨fun p => (e p.1, Circle.exp (p.2 : ℝ)), (IsOpenEmbedding.id.prodMap hexp).comp
      (e.prodCongr (Homeomorph.refl _)).isOpenEmbedding,
      fun q => Prod.ext rfl (by simpa using q.2.symm)⟩,
    not_boundsBall_of_retraction ⟨fun q => (q.1, 1), by fun_prop⟩ (fun _ => rfl)
      fun q hq => Prod.ext rfl (Eq.symm hq)⟩

/-- A space homeomorphic to `S¹ × S²` is not irreducible. -/
theorem not_isIrreducible_of_homeomorph_circle_prod_sphere {N : Type*} [TopologicalSpace N]
    (e : N ≃ₜ Circle × sphere (0 : E) 1) : ¬ IsIrreducible N := fun h => by
  let e' : N ≃ₜ SphereCircle := e.trans (Homeomorph.prodComm _ _)
  obtain ⟨S, ⟨g⟩, hc, hb⟩ := exists_sphere_not_boundsBall_sphere_prod_circle
  have hball := (h.2 (e'.symm '' S) ⟨(e'.symm.image S).symm.trans g⟩ (hc.image e'.symm)).image e'
  rw [← image_comp] at hball
  exact hb (by simpa using hball)

end Canon
