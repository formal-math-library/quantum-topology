/-
Diffeomorphisms between lens spaces with congruent parameters.
-/
import Canon.Lemmas.Manifold3.LensSpace.Projection

/-!
# Diffeomorphisms between lens spaces with congruent parameters

A projection of the sphere onto `L(p, q)` preceded by `(z, w) ↦ (z, conj w)` is a projection onto
`L(p, -q)`, and preceded by the exchange of the coordinates it is one onto `L(p, q')` for
`q q' ≡ 1`. So for `q' ≡ ± q` or `q q' ≡ ± 1` modulo `p` the two lens spaces are diffeomorphic.

## Main results

* `Manifold3.ComplexSphere.isLocalDiffeomorph_conjSnd`: the conjugation of the second coordinate
  is a smooth local diffeomorphism of the sphere.
* `Manifold3.IsLensSpaceProjection.comp_conjSnd`: the projection onto `L(p, -q)`.
* `Manifold3.IsLensSpaceProjection.nonempty_diffeomorph_of_modEq`: the diffeomorphism.
-/

open Metric Topology
open scoped Manifold ContDiff

namespace Manifold3

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

namespace ComplexSphere

/-- The map `(z, w) ↦ (z, conj w)` of the unit sphere of `ℂ²` is a smooth local diffeomorphism:
it is the restriction of a linear isometry, and its own inverse. -/
theorem isLocalDiffeomorph_conjSnd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ conjSnd := by
  let L : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 2 =>
      (![LinearIsometryEquiv.refl ℝ ℂ, Complex.conjLIE] i)
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ conjSnd := by
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞
        (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 => L (x : EuclideanSpace ℂ (Fin 2))) :=
      L.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp contMDiff_coe_sphere
    exact h1.codRestrict_sphere fun x => (conjSnd x).2
  have hsymm : (conjSnd.symm : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → _) = conjSnd := by
    funext x
    rw [Homeomorph.symm_apply_eq, conjSnd_conjSnd]
  let D : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    { toEquiv := conjSnd.toEquiv
      contMDiff_toFun := hs
      contMDiff_invFun := by
        change ContMDiff (𝓡 3) (𝓡 3) ∞ conjSnd.symm
        rw [hsymm]
        exact hs }
  exact D.isLocalDiffeomorph

end ComplexSphere

namespace IsLensSpaceProjection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {p : ℕ} {q q' : ℤ} {π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}
  {π' : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M'}

/-- A projection onto `L(p, q)` preceded by `(z, w) ↦ (z, conj w)` is a projection onto
`L(p, q')` for `q' ≡ -q` modulo `p`. -/
theorem comp_conjSnd (h : IsLensSpaceProjection I p q π) (hq : q' ≡ -q [ZMOD p]) :
    IsLensSpaceProjection I p q' (π ∘ ComplexSphere.conjSnd) := by
  obtain ⟨e, he⟩ := ComplexSphere.exists_homeomorph_of_modEq_neg
    (f := LensSpace.mk p q') isQuotientMap_quotient_mk' (isQuotientMap h)
    (Circle.exp_two_pi_div_pow_self p) (LensSpace.mk_eq_mk_iff p q') (eq_iff_exists_zpow h)
    (by simpa using hq.neg.symm)
  refine ⟨fun x => (ComplexSphere.isLocalDiffeomorph_conjSnd x).comp I M
    (h.1 (ComplexSphere.conjSnd x)), h.2.1.comp ComplexSphere.conjSnd.surjective, fun x y => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, ← he, ← he, e.injective.eq_iff]

/-- For `q' ≡ ± q` or `q q' ≡ ± 1` modulo `p`, manifolds with projections onto `L(p, q)` and
`L(p, q')` are diffeomorphic. -/
theorem nonempty_diffeomorph_of_modEq (h : IsLensSpaceProjection I p q π)
    (h' : IsLensSpaceProjection I' p q' π')
    (hq : q' ≡ q [ZMOD p] ∨ q' ≡ -q [ZMOD p] ∨ q * q' ≡ 1 [ZMOD p] ∨ q * q' ≡ -1 [ZMOD p]) :
    Nonempty (M ≃ₘ^∞⟮I, I'⟯ M') := by
  rcases hq with hq | hq | hq | hq
  · obtain ⟨Φ, -⟩ := exists_diffeomorph h (of_modEq h' hq)
    exact ⟨Φ⟩
  · obtain ⟨Φ, -⟩ := exists_diffeomorph (comp_conjSnd h hq) h'
    exact ⟨Φ⟩
  · obtain ⟨Φ, -⟩ := exists_diffeomorph (comp_swap h hq) h'
    exact ⟨Φ⟩
  · have hq' : q * -q' ≡ 1 [ZMOD p] := by simpa using hq.neg
    obtain ⟨Φ, -⟩ := exists_diffeomorph
      (comp_conjSnd (comp_swap h hq') (q' := q') (by simp)) h'
    exact ⟨Φ⟩

end IsLensSpaceProjection

end Manifold3
