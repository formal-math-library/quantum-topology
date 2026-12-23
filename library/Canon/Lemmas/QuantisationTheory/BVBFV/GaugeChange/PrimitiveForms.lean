/-
Differentials of products of forms on pairs of points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Probe.Data
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossForm
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdgeProduct

/-!
# The differential of a sum of external products

For forms `a s`, vanishing on `∂₁M`, and `b s`, vanishing on `∂₂M`, with degrees adding up to one
less than that of a propagator, the form `d Σ a s × b s` on pairs is smooth and closed and meets
both boundary conditions of a propagator.

## Main definitions

* `QuantisationTheory.BVBFV.pairDifferential`: the form.

## Main results

* `QuantisationTheory.BVBFV.pairDifferential_apply`
* `QuantisationTheory.BVBFV.pairDifferential_aPart`, `QuantisationTheory.BVBFV.pairDifferential_bPart`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {S : Type} [Fintype S] {pa pb : S → ℕ}
  (hpq : ∀ s, pa s + pb s + 1 = n)
  (a : ∀ s, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (pa s)]→L[ℝ] ℝ)
  (b : ∀ s, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (pb s)]→L[ℝ] ℝ)

/-- `d Σ a s × b s`. -/
def pairDifferential : P.PairForm n :=
  ∑ s, castForm (hpq s)
    (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (externalWedge (a s) (b s)))

variable {a b} (ha : ∀ s, IsSmoothForm (𝓡∂ (n + 1)) (a s))
  (hb : ∀ s, IsSmoothForm (𝓡∂ (n + 1)) (b s))

include ha hb in
/-- It is smooth and closed. -/
theorem pairDifferential_smooth_closed :
    IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (pairDifferential hpq a b) ∧
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (pairDifferential hpq a b) = 0 := by
  set L := extDerivLinear ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.M × P.M) n
  have hterm := fun s => castForm_smooth_closed (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    (X := P.M × P.M) (hpq s) (isSmoothForm_externalWedge (ha s) (hb s)).extDeriv
    (Manifold.extDeriv_extDeriv (isSmoothForm_externalWedge (ha s) (hb s)))
  let F : S → smoothForms ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.M × P.M) n :=
    fun s => ⟨_, (hterm s).1⟩
  have hsum : pairDifferential hpq a b = (∑ s, F s).1 := by
    simp [pairDifferential, F]
  rw [hsum]
  refine ⟨(∑ s, F s).2, ?_⟩
  show L (∑ s, F s) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun s _ => (hterm s).2

omit [Fintype S] in
/-- The value of a renamed combination. -/
theorem castForm_add_smul_apply {p q m : ℕ} (h₁ : p = q) (h : q = m) (h₂ : p = m) (c : ℝ)
    (θφ : P.PairForm p × P.PairForm q) (x : P.M × P.M)
    (v : Fin m → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x) :
    castForm h (castForm h₁ θφ.1 + c • θφ.2) x v =
      castForm h₂ θφ.1 x v + c * castForm h θφ.2 x v := by
  subst h₁ h
  rfl

include ha hb in
/-- **The value**: `Σ (da × b + (-1) ^ deg a a × db)`. -/
theorem pairDifferential_apply (x : P.M × P.M)
    (u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    pairDifferential hpq a b x u = ∑ s,
      (crossValue (Manifold.extDeriv (𝓡∂ (n + 1)) (a s) x.1) (b s x.2) u +
        (-1) ^ pa s * crossValue (a s x.1) (Manifold.extDeriv (𝓡∂ (n + 1)) (b s) x.2) u) := by
  simp only [pairDifferential, Finset.sum_apply]
  refine (ContinuousAlternatingMap.sum_apply _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
  refine Eq.trans ?_ (congrArg₂ (fun c d : ℝ => c + (-1) ^ pa s * d)
    (crossValue_eq_externalWedge (show pa s + 1 + pb s = n by have := hpq s; omega)
      (Manifold.extDeriv (𝓡∂ (n + 1)) (a s)) (b s) x u)
    (crossValue_eq_externalWedge (show pa s + (pb s + 1) = n by have := hpq s; omega)
      (a s) (Manifold.extDeriv (𝓡∂ (n + 1)) (b s)) x u)).symm
  rw [extDeriv_externalWedge (ha s) (hb s)]
  exact castForm_add_smul_apply _ _ _ _ (_, _) x u

/-- A product with a first factor vanishing along a map is zero along it. -/
theorem crossValue_eq_zero_left {p q N : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (g : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)
    (A B : W →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (h : f.compContinuousLinearMap A = 0)
    (w : Fin N → W) : crossValue f g (A.prod B ∘ w) = 0 := by
  rw [crossValue_comp]
  exact wedgeValue_eq_zero_of_mem (List.mem_cons.2 (Or.inl (congrArg (Sigma.mk p) h.symm))) w

/-- A product with a second factor vanishing along a map is zero along it. -/
theorem crossValue_eq_zero_right {p q N : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (g : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)
    (A B : W →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (h : g.compContinuousLinearMap B = 0)
    (w : Fin N → W) : crossValue f g (A.prod B ∘ w) = 0 := by
  rw [crossValue_comp]
  exact wedgeValue_eq_zero_of_mem
    (List.mem_cons_of_mem _ (List.mem_singleton.2 (congrArg (Sigma.mk q) h.symm))) w

include ha hb in
/-- It vanishes with the first point on `∂₁M`. -/
theorem pairDifferential_aPart
    (ha0 : ∀ s, ∀ y ∈ P.aPart, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (a s) y = 0)
    (z : P.N) (hz : z ∈ P.aPart) (y : P.M) (u : Fin n → TangentSpace (𝓡 n) z)
    (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y) :
    pairDifferential hpq a b (P.incl z, y)
      (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0 := by
  refine (pairDifferential_apply hpq ha hb _ _).trans (Finset.sum_eq_zero fun s _ => ?_)
  set A : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) :=
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z).comp (ContinuousLinearMap.fst ℝ _ _) with hA
  have hcomp : ∀ {q : ℕ} (f : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ),
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl f z = 0 →
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ from f
          (P.incl z)).compContinuousLinearMap
        A = 0 := fun {q} f hf => ContinuousAlternatingMap.ext fun v =>
    DFunLike.congr_fun hf fun i => (v i).1
  have ha' : Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
      (Manifold.extDeriv (𝓡∂ (n + 1)) (a s)) z = 0 :=
    pullback_probeForm (T := S) (β := a) ha P.isClopen_aPart.isOpen (ha0 s) true z hz
  refine (congrArg₂ (fun c d : ℝ => c + (-1) ^ pa s * d)
    (crossValue_eq_zero_left _ (b s y) A (ContinuousLinearMap.snd ℝ _ _) (hcomp _ ha')
      fun i => (u i, w i))
    (crossValue_eq_zero_left _ (Manifold.extDeriv (𝓡∂ (n + 1)) (b s) y) A
      (ContinuousLinearMap.snd ℝ _ _) (hcomp _ (ha0 s z hz)) fun i => (u i, w i))).trans ?_
  simp

include ha hb in
/-- It vanishes with the second point on `∂₂M`. -/
theorem pairDifferential_bPart
    (hb0 : ∀ s, ∀ y ∈ P.bPart, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (b s) y = 0)
    (z : P.N) (hz : z ∈ P.bPart) (x : P.M) (u : Fin n → TangentSpace (𝓡 n) z)
    (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x) :
    pairDifferential hpq a b (x, P.incl z)
      (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0 := by
  refine (pairDifferential_apply hpq ha hb _ _).trans (Finset.sum_eq_zero fun s _ => ?_)
  set B : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) :=
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z).comp (ContinuousLinearMap.snd ℝ _ _) with hB
  have hcomp : ∀ {q : ℕ} (f : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ),
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl f z = 0 →
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ from f
          (P.incl z)).compContinuousLinearMap
        B = 0 := fun {q} f hf => ContinuousAlternatingMap.ext fun v =>
    DFunLike.congr_fun hf fun i => (v i).2
  have hb' : Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
      (Manifold.extDeriv (𝓡∂ (n + 1)) (b s)) z = 0 :=
    pullback_probeForm (T := S) (β := b) hb P.isClopen_aPart.compl.isOpen (hb0 s) true z hz
  refine (congrArg₂ (fun c d : ℝ => c + (-1) ^ pa s * d)
    (crossValue_eq_zero_right (Manifold.extDeriv (𝓡∂ (n + 1)) (a s) x) _
      (ContinuousLinearMap.fst ℝ _ _) B (hcomp _ (hb0 s z hz)) fun i => (w i, u i))
    (crossValue_eq_zero_right (a s x) _
      (ContinuousLinearMap.fst ℝ _ _) B (hcomp _ hb') fun i => (w i, u i))).trans ?_
  simp

end QuantisationTheory.BVBFV
