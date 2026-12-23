import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Genus
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Manifold
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Topology.CircleCollapse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Maps of a handlebody to the circle

A handlebody has a map to the circle with any given degrees on free generators of its fundamental
group: the angles about the holes have a unimodular matrix of degrees, since the circles round
the holes are words in the generators.

## Main results

* `Canon.IsHandlebody.pathConnectedSpace`
* `Canon.IsHandlebody.exists_circleMap`
-/

noncomputable section

open Set Topology Matrix
open scoped unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {g : ℕ} {W : Type*} [TopologicalSpace W]

/-- A handlebody is path connected. -/
theorem IsHandlebody.pathConnectedSpace (h : IsHandlebody g W) : PathConnectedSpace W :=
  have := h.connectedSpace
  have := h.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  pathConnectedSpace_iff_connectedSpace.2 inferInstance

/-- Away from its own hole the angle about a centre lifts to the line along a circle round
another hole. -/
theorem HandlebodyGenus.exists_lift_angle_loop {i j : Fin g} (h : i ≠ j) :
    ∃ L : C(Circle, ℝ), ∀ u, Circle.exp (L u) = angle i (loop j u) := by
  set c : ℂ := centre j - centre i
  have hc : 3 ≤ ‖c‖ := three_le_norm_centre_sub (Ne.symm h)
  have hc0 : c ≠ 0 := norm_pos_iff.1 (by linarith)
  have hs : ∀ u : Circle, (c + (5 / 4 : ℝ) • (u : ℂ)) / c ∈ Complex.slitPlane := fun u => by
    have hn : ‖(5 / 4 : ℝ) • (u : ℂ) / c‖ < 1 := by
      rw [norm_div, norm_smul, Circle.norm_coe, Real.norm_of_nonneg (by norm_num),
        div_lt_one (by linarith)]
      linarith
    rw [add_div, div_self hc0]
    refine Or.inl ?_
    have := (abs_le.1 (Complex.abs_re_le_norm ((5 / 4 : ℝ) • (u : ℂ) / c))).1
    rw [Complex.add_re, Complex.one_re]
    linarith
  refine ⟨⟨fun u => c.arg + Complex.arg ((c + (5 / 4 : ℝ) • (u : ℂ)) / c),
    continuous_const.add (ContinuousOn.comp_continuous
      (fun w hw => (Complex.continuousAt_arg hw).continuousWithinAt) (by fun_prop) hs)⟩,
    fun u => Circle.ext ?_⟩
  set w : ℂ := c + (5 / 4 : ℝ) • (u : ℂ)
  have hw : w ≠ 0 := fun e => by
    have : w / c ∈ Complex.slitPlane := hs u
    rw [e, zero_div] at this
    exact Complex.zero_notMem_slitPlane this
  show (Circle.exp (c.arg + (w / c).arg) : ℂ) =
    ((centre j + (5 / 4 : ℝ) • (u : ℂ)) - centre i) /
      (‖(centre j + (5 / 4 : ℝ) • (u : ℂ)) - centre i‖ : ℝ)
  rw [show centre j + (5 / 4 : ℝ) • (u : ℂ) - centre i = w by simp [w, c]; ring,
    Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Circle.coe_exp,
    eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))]
  have key : w = (‖c‖ * Complex.exp (c.arg * Complex.I)) *
      (‖w / c‖ * Complex.exp ((w / c).arg * Complex.I)) := by
    rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I, mul_div_cancel₀ w hc0]
  conv_rhs => rw [key]
  rw [show ‖w‖ = ‖c‖ * ‖w / c‖ by rw [← norm_mul, mul_div_cancel₀ w hc0]]
  push_cast
  ring

open HandlebodyGenus in
/-- A handlebody has a map to the circle with any degrees on free generators of its group. -/
theorem IsHandlebody.exists_circleMap (h : IsHandlebody g W) {x : W}
    (free : FreeGroup (Fin g) ≃* FundamentalGroup W x) (c : Fin g → ℤ) :
    ∃ f : C(W, Circle),
      ∀ k, windingHom f x (free (FreeGroup.of k)) = Multiplicative.ofAdd (c k) := by
  have := h.pathConnectedSpace
  obtain ⟨e⟩ := id h
  let f : Fin g → C(W, Circle) := fun i => (angle i).comp ⟨e, e.continuous⟩
  let A : Matrix (Fin g) (Fin g) ℤ := fun k i =>
    (windingHom (f i) x (free (FreeGroup.of k))).toAdd
  -- the circles round the holes, carried to the base point
  let l : ∀ j, Path (e.symm (loop j 1)) (e.symm (loop j 1)) := fun j =>
    circlePath.map (f := e.symm ∘ loop j) (e.symm.continuous.comp (loop j).continuous)
  let γ : Fin g → FundamentalGroup W x := fun j => FundamentalGroup.fromPath
    (mk (((PathConnectedSpace.somePath x _).trans (l j)).trans
      (PathConnectedSpace.somePath x _).symm))
  have hl : ∀ i j s, f i (l j s) = angle i (loop j (circlePath s)) := fun i j s =>
    congrArg (angle i) (e.apply_symm_apply (loop j (circlePath s)))
  have hγ : ∀ i j, (windingHom (f i) x (γ j)).toAdd = if i = j then 1 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      refine congrArg Multiplicative.toAdd (windingHom_conj (f i) _ (l i)
        ⟨fun s => 2 * Real.pi * s, by fun_prop⟩ (fun s => ?_) (k := 1) (by simp))
      rw [hl]
      exact (DFunLike.congr_fun (angle_loop_self i) (circlePath s)).symm
    · obtain ⟨L, hL⟩ := exists_lift_angle_loop hij
      refine congrArg Multiplicative.toAdd (windingHom_conj (f i) _ (l j)
        (L.comp circlePath.toContinuousMap) (fun s => ?_) (k := 0) ?_)
      · rw [hl]
        exact hL _
      · simp
  -- words in the generators
  let ab : FreeGroup (Fin g) →* Multiplicative (Fin g → ℤ) :=
    FreeGroup.lift fun k => Multiplicative.ofAdd (Pi.single k 1)
  let B : Matrix (Fin g) (Fin g) ℤ := fun j => (ab (free.symm (γ j))).toAdd
  have hdeg : ∀ i w, (windingHom (f i) x (free w)).toAdd = ((ab w).toAdd ᵥ* A) i := by
    intro i w
    induction w using FreeGroup.induction_on with
    | C1 =>
      rw [map_one free, map_one (windingHom (f i) x), map_one ab]
      simp
    | of k =>
      show A k i = ((ab (FreeGroup.of k)).toAdd ᵥ* A) i
      simp [ab, vecMul, dotProduct, Pi.single_apply]
    | inv_of k hk => simp only [map_inv, toAdd_inv, neg_vecMul, Pi.neg_apply, hk]
    | mul a b ha hb => simp only [map_mul, toAdd_mul, add_vecMul, Pi.add_apply, ha, hb]
  have hBA : B * A = 1 := Matrix.ext fun j i => by
    have := hdeg i (free.symm (γ j))
    rw [MulEquiv.apply_symm_apply, hγ] at this
    rw [one_apply, ← if_congr eq_comm rfl rfl, this]
    rfl
  refine ⟨∏ i, f i ^ (B *ᵥ c) i, fun k => Multiplicative.toAdd.injective ?_⟩
  rw [windingHom_prod_zpow, toAdd_ofAdd]
  calc ∑ i, (B *ᵥ c) i * A k i = (A *ᵥ (B *ᵥ c)) k :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = c k := by rw [mulVec_mulVec, mul_eq_one_comm.1 hBA, one_mulVec]

end Canon

end
