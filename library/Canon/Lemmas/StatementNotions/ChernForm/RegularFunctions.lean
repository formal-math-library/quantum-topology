import Canon.Lemmas.StatementNotions.CompactSupport.SchemePoints
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Regular functions on a manifold of complex points

Let `j : M → X(ℂ)` be continuous.  Near a point a regular function on `X` is a quotient of
polynomials in generators of the functions on an affine open set.  So if these generators are smooth
on `M`, so are all regular functions, and if they have complex-linear differentials, so have all
regular functions.

## Main results

* `StatementNotions.exists_eq_comp_coordinates`: a regular function as a holomorphic function of
  generators.
-/

open AlgebraicGeometry CategoryTheory Scheme.ValuedPoints Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions

open SchemePoints

variable {X : Over (Spec (CommRingCat.of ℂ))}

/-- The value of a regular function at a point where it is defined. -/
theorem evalOrZero_of_mem {U : X.left.Opens} (f : Γ(X.left, U)) {p : analyticPoints X}
    (h : p ∈ pointsIn U) : evalOrZero f p = evalHom p h f :=
  dif_pos h

/-- Near a point a regular function is a quotient of functions on an affine open set. -/
theorem exists_eq_div {U V : X.left.Opens} (hU : IsAffineOpen U) (f : Γ(X.left, V))
    {p : analyticPoints X} (hpU : p ∈ pointsIn U) (hpV : p ∈ pointsIn V) :
    ∃ a b : Γ(X.left, U), evalHom p hpU b ≠ 0 ∧ ∀ q (hq : q ∈ pointsIn U), evalHom q hq b ≠ 0 →
      ∃ h : q ∈ pointsIn V, evalHom q h f = evalHom q hq a / evalHom q hq b := by
  obtain ⟨g, hgV, hg⟩ := hU.exists_basicOpen_le (V := V) ⟨basePoint p, mem_pointsIn_iff.1 hpV⟩
    (mem_pointsIn_iff.1 hpU)
  have := hU.isLocalization_basicOpen g
  obtain ⟨m, r, hr⟩ := IsLocalization.Away.surj g (X.left.presheaf.map (homOfLE hgV).op f)
  refine ⟨r * g, g ^ (m + 1), ?_, fun q hq hb => ?_⟩
  · rw [map_pow]
    exact pow_ne_zero _ ((mem_pointsIn_basicOpen hU _ _ hpU).1 (mem_pointsIn_iff.2 hg))
  · have hgq : evalHom q hq g ≠ 0 := by
      rw [map_pow] at hb
      exact fun h => hb (by rw [h, zero_pow m.succ_ne_zero])
    have hmem := (mem_pointsIn_basicOpen hU _ _ hq).2 hgq
    refine ⟨pointsIn_mono hgV hmem, ?_⟩
    have h1 := congrArg (evalHom q hmem) hr
    have hres : ∀ s : Γ(X.left, U), evalHom q hmem
        (algebraMap Γ(X.left, U) Γ(X.left, X.left.basicOpen g) s) = evalHom q hq s := fun s =>
      evalHom_res (X.left.basicOpen_le g) q hmem s
    rw [map_mul, map_pow, hres, hres, evalHom_res] at h1
    rw [map_mul, map_pow, eq_div_iff (pow_ne_zero _ hgq), ← h1]
    ring

/-- **Regular functions are holomorphic functions of coordinates.** -/
theorem exists_eq_comp_coordinates {σ : Type} [Fintype σ] {U V : X.left.Opens} (hU : IsAffineOpen U)
    {π : MvPolynomial σ ℂ →+* Γ(X.left, U)} (hπ : Function.Surjective π)
    (hC : π.comp MvPolynomial.C = constHom U) {M : Type*} [TopologicalSpace M]
    {j : M → analyticPoints X} {x : M} (hj : ContinuousAt j x) (hxU : j x ∈ pointsIn U)
    (f : Γ(X.left, V)) (hxV : j x ∈ pointsIn V) :
    ∃ G : (σ → ℂ) → ℂ, AnalyticAt ℂ G (fun i => evalOrZero (π (MvPolynomial.X i)) (j x)) ∧
      (fun y => evalOrZero f (j y)) =ᶠ[𝓝 x]
        fun y => G fun i => evalOrZero (π (MvPolynomial.X i)) (j y) := by
  obtain ⟨a, b, hb, hab⟩ := exists_eq_div hU f hxU hxV
  obtain ⟨P, rfl⟩ := hπ a
  obtain ⟨Q, rfl⟩ := hπ b
  have ht : ∀ p (hp : p ∈ pointsIn U) (R : MvPolynomial σ ℂ), evalHom p hp (π R) =
      MvPolynomial.eval (fun i => evalOrZero (π (MvPolynomial.X i)) p) R := fun p hp R => by
    rw [evalHom_presentation hC ⟨p, hp⟩]
    refine congrArg (fun c => MvPolynomial.eval c R) (funext fun i => ?_)
    exact (evalOrZero_of_mem _ hp).symm
  have han : ∀ R : MvPolynomial σ ℂ, AnalyticAt ℂ (fun c : σ → ℂ => MvPolynomial.eval c R)
      (fun i => evalOrZero (π (MvPolynomial.X i)) (j x)) := fun R =>
    AnalyticOnNhd.eval_mvPolynomial R _ trivial
  refine ⟨fun c => MvPolynomial.eval c P / MvPolynomial.eval c Q,
    (han P).div (han Q) (by rwa [← ht _ hxU]), ?_⟩
  have hU' : ∀ᶠ y in 𝓝 x, j y ∈ pointsIn U := hj.eventually_mem ((isOpen_pointsIn U).mem_nhds hxU)
  have hb' : ∀ᶠ y in 𝓝 x, j y ∈ pointsIn (X.left.basicOpen (π Q)) :=
    hj.eventually_mem ((isOpen_pointsIn _).mem_nhds ((mem_pointsIn_basicOpen hU _ _ hxU).2 hb))
  filter_upwards [hU', hb'] with y hy hyb
  obtain ⟨h, e⟩ := hab (j y) hy ((mem_pointsIn_basicOpen hU _ _ hy).1 hyb)
  rw [evalOrZero_of_mem f h, e, ht, ht]

end StatementNotions
