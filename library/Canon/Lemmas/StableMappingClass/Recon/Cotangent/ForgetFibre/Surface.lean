/-
The classes of degree two of a compact surface.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Acyclic
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.ProductAtlas
import Canon.Lemmas.StableMappingClass.Recon.Comparison.SurfaceFibre

/-!
# Surfaces as orbifolds

A Riemann surface is an orbifold of dimension one with trivial groups, so its points have no
local cohomology; when it is compact and connected, two cocycles of degree two differ by a
multiple up to an exact one, unless the second is exact.

## Main results

* `StableMappingClass.Recon.isAcyclicAt_surface`: the points.
* `StableMappingClass.Recon.exists_killsRelCycles_sub_smul`: the cocycles of degree two.
-/

open AlgebraicTopology DirectSum Set StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The points of a surface have no local cohomology. -/
theorem isAcyclicAt_surface (x : X) : IsAcyclicAt x :=
  let ⟨_, h⟩ := exists_isOrbifoldAtlas_of_homeomorph (Homeomorph.refl X)
  isAcyclicAt_of_isOrbifoldAtlas h x

variable [CompactSpace X] [ConnectedSpace X]

/-- **Degree two**: a cocycle differs from a multiple of one that is not exact by an exact one. -/
theorem exists_killsRelCycles_sub_smul {w e : singularCochain X ℂ 2}
    (hw : IsRelCocycleOn univ univ w) (he : IsRelCocycleOn univ univ e)
    (hne : ¬ KillsRelCycles univ univ e) : ∃ r : ℂ, KillsRelCycles univ univ (w - r • e) := by
  classical
  obtain ⟨chart, h⟩ := exists_isOrbifoldAtlas_of_homeomorph (Homeomorph.refl X)
  have hz : ∀ f : singularCochain X ℂ 2, IsRelCocycleOn univ univ f →
      f ∈ singularCocyclesB ℂ X ℂ 2 := fun f hf =>
    mem_singularCocycles_iff.2 (funext fun σ => hf.2 σ fun t => mem_univ _)
  set a : singularCohomologyB ℂ X ℂ 2 := Submodule.Quotient.mk ⟨w, hz w hw⟩ with ha
  set b : singularCohomologyB ℂ X ℂ 2 := Submodule.Quotient.mk ⟨e, hz e he⟩ with hb
  -- a class of degree two whose integral vanishes is zero
  have hzero : ∀ c : singularCohomologyB ℂ X ℂ 2,
      h.integral (ComplexCohomology.of 2 c) = 0 → c = 0 := fun c hc => by
    have key : ∀ γ, h.integral (ComplexCohomology.of 2 c * γ) = 0 := fun γ => by
      induction γ using DirectSum.induction_on with
      | zero => rw [mul_zero, map_zero]
      | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
      | of m q =>
        rcases m with _ | m
        · obtain ⟨r, hr⟩ := h.exists_eq_smul_one q
          show h.integral (ComplexCohomology.of 2 c * ComplexCohomology.of 0 q) = 0
          rw [hr, mul_smul_comm, mul_one, map_smul, hc, smul_zero]
        · exact (congrArg h.integral (of_mul_of_eq c q)).trans (h.integral_of_ne (by omega) _)
    have h2 := DFunLike.congr_fun (h.eq_zero_of_forall_integral_mul one_ne_zero key) 2
    exact (DirectSum.of_eq_same (β := fun k => singularCohomologyB ℂ X ℂ k) 2 c).symm.trans h2
  have hIb : h.integral (ComplexCohomology.of 2 b) ≠ 0 := fun h0 => hne <| by
    refine (map_restrict_mk_eq_zero_iff ⟨e, hz e he⟩ univ).1 ?_
    rw [← hb, hzero b h0, map_zero]
  refine ⟨h.integral (ComplexCohomology.of 2 a) / h.integral (ComplexCohomology.of 2 b), ?_⟩
  have hab := hzero (a - (h.integral (ComplexCohomology.of 2 a) /
    h.integral (ComplexCohomology.of 2 b)) • b)
    (by rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hIb, sub_self])
  have hk := (map_restrict_mk_eq_zero_iff (⟨w, hz w hw⟩ -
    (h.integral (ComplexCohomology.of 2 a) / h.integral (ComplexCohomology.of 2 b)) •
      ⟨e, hz e he⟩) univ).1 (by
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, ← ha, ← hb]
    exact (congrArg _ hab).trans (map_zero _))
  exact hk

end StableMappingClass.Recon
