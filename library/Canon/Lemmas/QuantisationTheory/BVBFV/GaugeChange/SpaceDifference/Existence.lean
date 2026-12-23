/-
The difference of the propagators of two spaces of residual fields on one complex.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Cocycles
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Primitives
import Canon.Lemmas.FieldTheoryResults.BV.ProductClasses
import Canon.Lemmas.FieldTheoryResults.BV.RegularDifference

/-!
# Two propagators on one complex

The forms of two spaces of residual fields on one complex differ by homotopy primitives, and the
propagators by the products of the primitives with the forms and by the derivative of a form
smooth on the blown-up pairs with the conditions.

## Main definitions

* `QuantisationTheory.BVBFV.SpaceChange`: the primitives.

## Main results

* `QuantisationTheory.BVBFV.nonempty_spaceChange`: they exist.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology Classical
open Module Manifold Manifold.LocalCohomology FieldTheoryResults.BV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

/-- The value of a form in a list of one is additive. -/
theorem wedgeValue_add_form {n : ℕ} {P : PolarisedManifold n} {p N : ℕ}
    (η η' : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) (x : P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue [⟨p, (η + η') x⟩] w = wedgeValue [⟨p, η x⟩] w + wedgeValue [⟨p, η' x⟩] w :=
  (degreeCast_apply (η + η') x w).symm.trans <| (congrArg (fun f : (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin N]→L[ℝ] ℝ => f x w) (degreeCast_add η η')).trans
    (congrArg₂ (· + ·) (degreeCast_apply η x w) (degreeCast_apply η' x w))

section Propagator

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)

/-- The propagator of a space is smooth on the blown-up pairs with the conditions. -/
theorem isAdmissible_propagator : IsAdmissible P univ W.propagator := by
  refine ⟨isSmoothOnTwoPointsIn_univ_iff.2 W.smooth_propagator, fun z hz y hne _ => ?_,
    fun z hz x hne _ => ?_⟩
  · ext v
    rw [pullback_apply, mfderiv_prodMap (P.smooth_incl.mdifferentiableAt (by simp))
      mdifferentiableAt_id, mfderiv_id]
    exact W.propagator_aPart z hz y hne (fun i => (v i).1) fun i => (v i).2
  · ext v
    rw [pullback_apply, mfderiv_prodMap mdifferentiableAt_id
      (P.smooth_incl.mdifferentiableAt (by simp)), mfderiv_id]
    exact W.propagator_bPart z hz x hne (fun i => (v i).2) fun i => (v i).1

variable {W} {W' : ResidualSpace P} {e : W.Res ≃ W'.Res} (h : IsSameComplex W W' e)

include h in
/-- The kernel of the second space in the coordinates of the first. -/
theorem extDeriv_propagator_eq (x : P.M × P.M) (hx : x.1 ≠ x.2)
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) W'.propagator x w =
      ∑ r, kernelSign W r * crossValue (degreeCast (W.deg r) (W'.chi (e r)).1 x.1)
        (degreeCast (n + 1 - W.deg r) (W'.chiDual (e r)).1 x.2) w := by
  refine (W'.extDeriv_propagator x hx w).trans ((e.sum_comp _).symm.trans ?_)
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr : W.deg r + (n + 1 - W.deg r) = n + 1 := by have := W.deg_le r; omega
  refine congrArg₂ (· * ·) (by rw [h.deg_eq])
    (Eq.trans ?_ (crossValue_degreeCast_left hr _ _ _ _).symm)
  exact (crossValue_degreeCast_right (by rw [h.deg_eq]; exact hr) _ _ _ _).symm

variable {a : PrimitivesA W} {b : PrimitivesB W}
  (hb : ∀ s, degreeCast (n + 1 - W.deg s) (W'.chiDual (e s)).1 =
    (W.chiDual s).1 + (changeFormB b s).1)

include h hb in
/-- The change on the `B`-side is a family on the complex. -/
theorem extDeriv_changeFormB (s : W.Res) (x : P.M)
    (w : Fin (n + 1 - W.deg s + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (changeFormB b s).1 x w = ∑ r, dualSign W r *
      W.differential r s * wedgeValue [⟨n + 1 - W.deg r, (changeFormB b r).1 x⟩] w := by
  have e₀ : Manifold.extDeriv (𝓡∂ (n + 1)) (changeFormB b s).1 =
      degreeCast (n + 1 - W.deg s + 1) (Manifold.extDeriv (𝓡∂ (n + 1)) (W'.chiDual (e s)).1) -
        Manifold.extDeriv (𝓡∂ (n + 1)) (W.chiDual s).1 := by
    rw [← extDeriv_degreeCast, hb]
    refine eq_sub_iff_add_eq.2 ((add_comm _ _).trans ?_)
    exact (funext fun y => ((W.chiDual s).2.1.isSmoothFormOn univ).extDeriv_add
      ((changeFormB b s).2.1.isSmoothFormOn univ) (mem_univ y)).symm
  rw [e₀]
  show degreeCast _ _ x w - Manifold.extDeriv _ (W.chiDual s).1 x w = _
  rw [W.extDeriv_chiDual s x w]
  have e₁ : degreeCast (n + 1 - W.deg s + 1)
      (Manifold.extDeriv (𝓡∂ (n + 1)) (W'.chiDual (e s)).1) x w = ∑ r, dualSign W r *
        W.differential r s *
          wedgeValue [⟨n + 1 - W.deg r,
            degreeCast (n + 1 - W.deg r) (W'.chiDual (e r)).1 x⟩] w := by
    have hcast : ∀ (q : ℕ) (hq : n + 1 - W'.deg (e s) + 1 = q)
        (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        degreeCast q (Manifold.extDeriv (𝓡∂ (n + 1)) (W'.chiDual (e s)).1) x v =
          ∑ t, (-1) ^ (n + 1 + W'.deg t) * W'.differential t (e s) *
            wedgeValue [⟨n + 1 - W'.deg t, (W'.chiDual t).1 x⟩] v := by
      rintro q rfl v
      rw [degreeCast_self]
      exact W'.extDeriv_chiDual (e s) x v
    refine (hcast _ (by rw [h.deg_eq]) w).trans ((e.sum_comp _).symm.trans ?_)
    refine Finset.sum_congr rfl fun r _ => ?_
    refine congrArg₂ (· * ·) (by rw [h.differential_eq, h.deg_eq]) ?_
    have hwv : ∀ {p q N : ℕ} (hpq : p = q)
        (η : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin p]→L[ℝ] ℝ)
        (v : Fin N → EuclideanSpace ℝ (Fin (n + 1))),
        wedgeValue [⟨p, η x⟩] v = wedgeValue [⟨q, degreeCast q η x⟩] v := by
      rintro p _ N rfl η v
      rw [degreeCast_self]
    exact hwv (by rw [h.deg_eq]) _ w
  rw [e₁, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_sub, hb r]
  refine congrArg (_ * ·) (sub_eq_iff_eq_add'.2 ?_)
  exact wedgeValue_add_form (W.chiDual r).1 (changeFormB b r).1 x w

end Propagator

variable {m : ℕ} {P : PolarisedManifold (m + 1)}

/-- Primitives of the change from one space of residual fields to another on the same complex. -/
structure SpaceChange (W W' : ResidualSpace P) (e : W.Res ≃ W'.Res) where
  /-- Primitives on the side of the `A`-fields. -/
  a : PrimitivesA W
  /-- Primitives on the side of the `B`-fields. -/
  b : PrimitivesB W
  /-- The primitive on pairs. -/
  lam : P.PairForm m
  /-- It is smooth on the blown-up pairs with the conditions. -/
  admissible : IsAdmissible P univ lam
  /-- The representatives of the second space. -/
  chi_eq : ∀ r, degreeCast (W.deg r) (W'.chi (e r)).1 = (W.chi r).1 + (changeFormA a r).1
  /-- Its dual representatives. -/
  chiDual_eq : ∀ s, degreeCast (m + 1 + 1 - W.deg s) (W'.chiDual (e s)).1 =
    (W.chiDual s).1 + (changeFormB b s).1
  /-- The difference of the propagators. -/
  propagator_sub : ∀ z : P.M × P.M, z.1 ≠ z.2 → W'.propagator z - W.propagator z =
    (firstSum W a W.chiDual + secondSum W W.chi b + firstSum W a (changeFormB b)) z +
      Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam z

variable {W W' : ResidualSpace P} {e : W.Res ≃ W'.Res} (h : IsSameComplex W W' e)
  {a : PrimitivesA W} {b : PrimitivesB W}
  (ha : ∀ r, degreeCast (W.deg r) (W'.chi (e r)).1 = (W.chi r).1 + (changeFormA a r).1)
  (hb : ∀ s, degreeCast (m + 1 + 1 - W.deg s) (W'.chiDual (e s)).1 =
    (W.chiDual s).1 + (changeFormB b s).1)

include h ha hb in
/-- The difference less the products is closed. -/
theorem extDeriv_spaceDifference_eq_zero {S : P.PairForm (m + 1)}
    (hS : S = firstSum W a W.chiDual + secondSum W W.chi b + firstSum W a (changeFormB b))
    (z : P.M × P.M) (hne : z.1 ≠ z.2) :
    Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
      (W'.propagator - W.propagator - S) z = 0 := by
  subst hS
  set II := (𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))
  have hη := isAdmissible_propagator W
  have hη' := isAdmissible_propagator W'
  have hm : ∀ {B : ∀ r, relativeForms (𝓡∂ (m + 1 + 1)) P.M (𝓡 (m + 1)) P.incl P.bPart
      (m + 1 + 1 - W.deg r)}, Manifold.IsSmoothFormOn II univ (firstSum W a B) := fun {B} =>
    (isSmoothForm_productSum _ _ _ _).isSmoothFormOn univ
  have hm₂ : Manifold.IsSmoothFormOn II univ (secondSum W W.chi b) :=
    (isSmoothForm_productSum _ _ _ _).isSmoothFormOn univ
  have hz : z ∈ (univ : Set (P.M × P.M)) ∩ {z | z.1 ≠ z.2} := ⟨mem_univ z, hne⟩
  refine ((hη'.sub hη).smooth.1.extDeriv_sub
    (((hm.add hm₂).add hm).mono inter_subset_left) hz).trans ?_
  refine (congrArg₂ (· - ·) (hη'.smooth.1.extDeriv_sub hη.smooth.1 hz)
    ((((hm.add hm₂)).extDeriv_add hm (mem_univ z)).trans
      (congrArg₂ (· + ·) (hm.extDeriv_add hm₂ (mem_univ z)) rfl))).trans ?_
  refine ContinuousAlternatingMap.ext fun w => ?_
  refine (congrArg₂ (· - ·)
    (congrArg₂ (· - ·) (extDeriv_propagator_eq h z hne w) (W.extDeriv_propagator z hne w))
    (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (extDeriv_firstSum W a W.chiDual W.extDeriv_chiDual z w)
      (extDeriv_secondSum W W.chi W.extDeriv_chi b z w))
      (extDeriv_firstSum W a (changeFormB b) (extDeriv_changeFormB h hb) z w))).trans ?_
  refine sub_eq_zero.2 ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ha r, hb r]
  show kernelSign W r * _ - kernelSign W r * _ = _
  refine (congrArg (fun t => kernelSign W r * t - _)
    ((crossValue_add_left (W.chi r).1 (changeFormA a r).1 _ z.1 w).trans (congrArg₂ (· + ·)
      (crossValue_add_right _ (W.chiDual r).1 (changeFormB b r).1 z.2 w)
      (crossValue_add_right _ (W.chiDual r).1 (changeFormB b r).1 z.2 w)))).trans ?_
  ring

variable (W) in
/-- The middle sum of primitives that change no representative. -/
theorem extDeriv_middleSum_closed {a₁ : PrimitivesA W} (h0 : ∀ r, changeFormA a₁ r = 0)
    (b : PrimitivesB W) (z : P.M × P.M) :
    Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (middleSum W a₁ b) z =
      -firstSum W a₁ (changeFormB b) z := by
  refine ContinuousAlternatingMap.ext fun w => (extDeriv_middleSum W a₁ b z w).trans ?_
  have hzero : secondSum W (changeFormA a₁) b z w = 0 :=
    (productSum_apply _ _ _ _ z w).trans (Finset.sum_eq_zero fun r _ => by
      rw [h0 r]; exact mul_eq_zero_of_right _ (crossValue_zero_form_left _ _ _))
  exact (congrArg (· - _) hzero).trans (zero_sub _)

/-- The closed part moves into the primitives. -/
theorem spaceDifference_eq (a₀ : PrimitivesA W) {a₁ : PrimitivesA W} {b : PrimitivesB W}
    {σ dν dmid dβ η η' : P.PairForm (m + 1)} {z : P.M × P.M}
    (hσ : σ = firstSum W a₁ W.chiDual + dν)
    (hmid : dmid z = -firstSum W a₁ (changeFormB b) z)
    (he : (η' - η - (firstSum W a₀ W.chiDual + secondSum W W.chi b +
      firstSum W a₀ (changeFormB b))) z = σ z + dβ z) :
    η' z - η z = (firstSum W (a₀ + a₁) W.chiDual + secondSum W W.chi b +
      firstSum W (a₀ + a₁) (changeFormB b)) z + (dβ z + (dν z + dmid z)) := by
  subst hσ
  simp only [Pi.sub_apply, Pi.add_apply, productSum_add_left] at he ⊢
  rw [sub_eq_iff_eq_add.1 he, hmid]
  abel

variable (W) in
/-- A closed smooth form with the conditions is a sum of products of primitives that change no
representative, up to a derivative. -/
theorem exists_closedPrimitives_eq {σ : P.PairForm (m + 1)} (hσ : σ ∈ pairForms P (m + 1))
    (hσd : Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) σ = 0) :
    ∃ a₁ : PrimitivesA W, (∀ r, changeFormA a₁ r = 0) ∧ ∃ ν ∈ pairForms P m,
      σ = firstSum W a₁ W.chiDual +
        Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ν := by
  obtain ⟨gf⟩ := nonempty_gaugeFixing (P := P)
  obtain ⟨c⟩ := nonempty_residualBases gf
  obtain ⟨repB, hrepB, hcoef⟩ := exists_cocycleSections W
  have hdual : ∀ (p : Fin (m + 1 + 2)) (i j : Fin (c.rank p)),
      P.wedgeIntegral (repB _ (c.basisB p i)).1.1 (gf.repA _ (c.basisA p j)).1.1 =
        if i = j then 1 else 0 := fun p i j => by
    obtain ⟨D, hD⟩ := P.exists_cohomologyPairing (p : ℕ) (m + 1 + 1 - p)
    refine ((hD (repB _ (c.basisB p i)) (gf.repA _ (c.basisA p j))).symm.trans
      (Eq.trans ?_ (hD (gf.repB _ (c.basisB p i)) (gf.repA _ (c.basisA p j))))).trans
      (c.duality p i j)
    exact congrArg (fun y => D y _) ((hrepB _ _).trans (gf.classB_repB _ _).symm)
  obtain ⟨γ, ν, hν, hσν⟩ := exists_firstPrimitive_add_extDeriv gf.classA_repA hrepB
    c.basisA c.basisB hdual hσ hσd
  choose coef hcoef₀ hcoef₁ using fun (p : Fin (m + 1 + 2)) (i : Fin (c.rank p)) =>
    hcoef _ (c.basisB p i)
  refine ⟨closedPrimitives W γ coef, changeFormA_closedPrimitives W γ coef hcoef₀, ν, hν, ?_⟩
  rw [← firstPrimitive_eq_firstSum W γ coef (fun p i => repB _ (c.basisB p i)) hcoef₁]
  exact hσν

set_option maxHeartbeats 400000 in
include h in
/-- **Primitives of a change on one complex exist.** -/
theorem nonempty_spaceChange : Nonempty (SpaceChange W W' e) := by
  obtain ⟨a₀, ha₀⟩ := exists_primitivesA h
  obtain ⟨b, hb₀⟩ := exists_primitivesB h
  have ha : ∀ r, degreeCast (W.deg r) (W'.chi (e r)).1 = (W.chi r).1 + (changeFormA a₀ r).1 :=
    fun r => (ha₀ r).trans (add_assoc _ _ _)
  have hb : ∀ s, degreeCast (m + 1 + 1 - W.deg s) (W'.chiDual (e s)).1 =
      (W.chiDual s).1 + (changeFormB b s).1 :=
    fun s => (hb₀ s).trans (add_assoc _ _ _)
  set II := (𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))
  have hη := isAdmissible_propagator W
  have hη' := isAdmissible_propagator W'
  set S₀ := firstSum W a₀ W.chiDual + secondSum W W.chi b + firstSum W a₀ (changeFormB b) with hS₀
  have hSr : IsRegular P univ S₀ :=
    isRegular_of_mem_pairForms (Submodule.add_mem _ (Submodule.add_mem _
      (productSum_mem _ _ _ _) (productSum_mem _ _ _ _)) (productSum_mem _ _ _ _))
  obtain ⟨σ, hσ, hσd, β, hβ, he⟩ := exists_eq_regular_add_extDeriv
    ((hη'.sub hη).sub hSr.isAdmissible) (extDeriv_spaceDifference_eq_zero h ha hb hS₀)
    fun y hy => by
      have h0 := tendsto_integral_spherePair_diff W.smooth_propagator W'.smooth_propagator hy
        (W.propagator_sphere y hy) (W'.propagator_sphere y hy)
      rw [sub_self] at h0
      exact tendsto_integral_spherePair_sub_smooth isOpen_univ hy (mem_univ _)
        (hη'.sub hη).smooth.1 hSr.smooth h0
  obtain ⟨a₁, h0, ν, hν, hσν⟩ := exists_closedPrimitives_eq W hσ hσd
  have hmidr := isRegular_of_mem_pairForms
    (productSum_mem (fun r => kernelSign W r * (-1) ^ W.deg r) a₁ b m)
  have hνr := isRegular_of_mem_pairForms hν
  have hchange : ∀ r, changeFormA (a₀ + a₁) r = changeFormA a₀ r := fun r => by
    rw [changeFormA_add, h0, add_zero]
  refine ⟨⟨a₀ + a₁, b, β + (ν + middleSum W a₁ b), hβ.add (hνr.add hmidr).isAdmissible,
    fun r => (ha r).trans (by rw [hchange]), hb, fun z hne => ?_⟩⟩
  have hz : z ∈ (univ : Set (P.M × P.M)) ∩ {z | z.1 ≠ z.2} := ⟨mem_univ z, hne⟩
  rw [(hβ.smooth.1.extDeriv_add ((hνr.add hmidr).smooth.mono inter_subset_left) hz).trans
    (congrArg₂ (· + ·) rfl (hνr.smooth.extDeriv_add hmidr.smooth (mem_univ z)))]
  exact spaceDifference_eq a₀ hσν (extDeriv_middleSum_closed W h0 b z) (he z hne)

end QuantisationTheory.BVBFV

end
