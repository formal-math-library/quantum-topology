/-
What the shape along solid tori says about the difference and the integral along the core.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.TubeStep

/-!
# Shapes and differences

Where a split propagator is shaped along a solid torus with a one-form, this form is the integral
along the core and the difference is the wedge of the angle with it.  A propagator shaped along
two solid tori is shaped along the first over the second, and the other way round two shapes
along single solid tori give one along the two.

## Main results

* `Manifold.SplitPropagator.tubeDifference_apply`: the difference on vectors.
* `Manifold.SplitPropagator.coreIntegral_eq_of_isTubeShaped`,
  `Manifold.SplitPropagator.tubeDifference_eq_of_isTubeShaped`.
* `Manifold.SplitPropagator.isTubeShaped_of_isPairShaped`,
  `Manifold.SplitPropagator.coreIntegral_apply_of_isPairShaped`.
* `Knot.Tube.IsPairShaped.of_isTubeShaped`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SplitPropagator

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

/-- The model of covered pairs. -/
private abbrev J₀ : ModelWithCorners ℝ ((E₃ × ℂ) × ℝ) (ModelProd (ModelProd E₃ ℂ) ℝ) :=
  ((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {i j : Fin n} {e : E₃ → M}
  {S β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {y : M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The difference on vectors, away from infinity. -/
theorem tubeDifference_apply (hy : y ≠ e 0) (θ : ℝ) (w : ℂ) (a b : (E₃ × ℂ) × ℝ) :
    tubeDifference T i e S β ((y, w), θ) ![a, b] =
      (S + β) (T i (θ, w), y)
          ![(T.deriv i (θ, w) (a.2, a.1.2), a.1.1), (T.deriv i (θ, w) (b.2, b.1.2), b.1.1)] -
        (S + β) (T i (0, 0), y) ![(0, a.1.1), (0, b.1.1)] := by
  set p : (M × ℂ) × ℝ := ((y, w), θ)
  have e0 := congrArg (fun A : TangentSpace J₀ p [⋀^Fin 2]→L[ℝ] ℝ => A ![a, b])
    (pullback_pairMap_eq (T := T) (i := i) (e := e) (S := S) (β := β) (p := p) hy)
  have e1 : pullback J₀ I₂ (T.pairMap i) (S + β) p ![a, b] = (S + β) (T i (θ, w), y)
      ![(T.deriv i (θ, w) (a.2, a.1.2), a.1.1), (T.deriv i (θ, w) (b.2, b.1.2), b.1.1)] := by
    refine (pullback_apply _ _ p _).trans (congrArg ((S + β) (T i (θ, w), y)) (funext fun l => ?_))
    refine (T.mfderiv_pairMap_apply i p (![a, b] l)).trans ?_
    fin_cases l <;> rfl
  have hb : HasMFDerivAt J₀ I₂ (fun q : (M × ℂ) × ℝ => (T i (0, 0), q.1.1)) p _ :=
    (hasMFDerivAt_const (I' := 𝓡 3) (T i (0, 0)) p).prodMk
      ((hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ, ℂ)) p.1).comp p
        (hasMFDerivAt_fst (I := (𝓡 3).prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) p))
  have e2 : pullback J₀ I₂ (baseMap T i) (S + β) p ![a, b] =
      (S + β) (T i (0, 0), y) ![(0, a.1.1), (0, b.1.1)] := by
    refine (pullback_apply _ _ p _).trans (congrArg ((S + β) (T i (0, 0), y)) (funext fun l => ?_))
    rw [show baseMap T i = fun q : (M × ℂ) × ℝ => (T i (0, 0), q.1.1) from rfl, hb.mfderiv]
    fin_cases l <;> rfl
  exact eq_sub_of_add_eq ((congrArg (fun r : ℝ => _ + r) e2.symm).trans
    ((ContinuousAlternatingMap.add_apply _ _ _).symm.trans (e0.symm.trans e1)))

variable [T2Space M] {o : Orientation (𝓡 3) M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {G : M × M → E₃} {N : Set (M × M)}
  (h : SplitPropagator o e r τ S β G N)
  (hfar : ∀ (θ : ℝ) (w : ℂ), ‖w‖ < 1 → T i (θ, w) ∉ e '' closedBall 0 (r / 2))
include h hfar

/-- The integral along the core where the propagator is constant along the core. -/
theorem coreIntegral_apply_of_const (hy : y ∈ (range (L i))ᶜ) (hye : y ≠ e 0) (v : E₃) {c : ℝ}
    (hc : ∀ t : ℝ, (S + β) (T i (t, 0), y) ![(T.deriv i (t, 0) (1, 0), 0), (0, v)] = c) :
    coreIntegral T i e S β y ![v] = 2 * Real.pi * c := by
  refine (timeIntegral_apply (isSmoothFormOn_tubeCore_tubeDifference h hfar) hy ![v]).trans ?_
  refine (intervalIntegral.integral_congr (g := fun _ => c) fun t _ => ?_).trans ?_
  · have hd : HasMFDerivAt ((𝓡 3).prod 𝓘(ℝ)) J₀ (tubeCore (M := M)) (y, t) _ :=
      ((hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ)) (y, t)).prodMk
        (hasMFDerivAt_const (I' := 𝓘(ℝ, ℂ)) (0 : ℂ) (y, t))).prodMk
        (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ)) (y, t))
    refine (pullback_apply _ _ (y, t) _).trans ?_
    refine (congrArg (tubeDifference T i e S β ((y, 0), t))
      (show _ = ![(((0 : E₃), (0 : ℂ)), (1 : ℝ)), ((v, (0 : ℂ)), (0 : ℝ))] from
        funext fun l => ?_)).trans ?_
    · rw [hd.mfderiv]
      fin_cases l <;> rfl
    · refine ((tubeDifference_apply hye t 0 _ _).trans
        (congrArg₂ (fun a b : ℝ => a - b) ((congrArg ((S + β) (T i (t, 0), y))
          (funext fun l => ?_)).trans (hc t)) ?_)).trans (sub_zero c)
      · fin_cases l
        · rfl
        · exact Prod.ext (map_zero (T.deriv i (t, 0))) rfl
      · exact ContinuousMultilinearMap.map_coord_zero _ 0 rfl
  · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

variable {ρ : ℝ} {Y₀ : Set M} {φ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] h hfar in
/-- Where it is shaped the difference is the wedge of the angle with the one-form. -/
theorem tubeDifference_eq_tubeWedge [IsManifold (𝓡 3) ∞ M]
    (hs : T.IsTubeShaped i ρ Y₀ (S + β) φ) (hy : y ∈ Y₀) (hye : y ≠ e 0) {w : ℂ} (hw : ‖w‖ < ρ)
    (θ : ℝ) : tubeDifference T i e S β ((y, w), θ) = tubeWedge φ ((y, w), θ) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  obtain ⟨a, b, rfl⟩ : ∃ a b : (E₃ × ℂ) × ℝ, v = ![a, b] :=
    ⟨v 0, v 1, funext fun l => by fin_cases l <;> rfl⟩
  refine (tubeDifference_apply hye θ w a b).trans ?_
  have e1 := hs θ w hw y hy ((a.2, a.1.2), a.1.1) ((b.2, b.1.2), b.1.1)
  refine (sub_eq_of_eq_add e1).trans ((tubeWedge_apply φ _ _).trans
    ((angleWedge_apply φ _ _).trans ?_)).symm
  rw [Fin.sum_univ_two]
  show (-1 : ℤ) ^ 0 • (a.2 / (2 * Real.pi) * φ y _) +
    (-1 : ℤ) ^ 1 • (b.2 / (2 * Real.pi) * φ y _) = _
  rw [pow_zero, pow_one, one_smul, neg_smul, one_smul, ← sub_eq_add_neg]
  congr 3 <;> refine funext fun l => ?_ <;> fin_cases l <;> rfl

/-- **The one-form of a shape is the integral along the core.** -/
theorem coreIntegral_eq_of_isTubeShaped (hs : T.IsTubeShaped i ρ Y₀ (S + β) φ) (hρ : 0 < ρ)
    (hy : y ∈ Y₀) (hyL : y ∈ (range (L i))ᶜ) (hye : y ≠ e 0) :
    coreIntegral T i e S β y = φ y := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ : ∃ u : E₃, v = ![u] :=
    ⟨v 0, funext fun l => by fin_cases l; rfl⟩
  refine (coreIntegral_apply_of_const h hfar hyL hye v (c := φ y ![v] / (2 * Real.pi))
    fun t => ?_).trans (mul_div_cancel₀ _ (by positivity))
  have e1 := hs t 0 (by rwa [norm_zero]) y hy ((1, 0), 0) (0, v)
  simp only [Prod.fst_zero, map_zero] at e1
  refine e1.trans ?_
  rw [show (S + β) (T i (0, 0), y) ![((0 : E₃), (0 : E₃)), ((0 : E₃), v)] = 0 from
    ContinuousMultilinearMap.map_coord_zero _ 0 rfl]
  simp [div_eq_mul_inv, mul_comm]

/-- **Where it is shaped the difference is the wedge of the angle with the integral along the
core.** -/
theorem tubeDifference_eq_of_isTubeShaped (hs : T.IsTubeShaped i ρ Y₀ (S + β) φ) (hy : y ∈ Y₀)
    (hyL : y ∈ (range (L i))ᶜ) (hye : y ≠ e 0) {w : ℂ} (hw : ‖w‖ < ρ) (θ : ℝ) :
    tubeDifference T i e S β ((y, w), θ) = tubeWedge (coreIntegral T i e S β) ((y, w), θ) := by
  rw [tubeDifference_eq_tubeWedge hs hy hye hw θ]
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine ((tubeWedge_apply _ _ v).trans (angleWedge_apply _ _ _)).trans (Eq.trans ?_
    ((tubeWedge_apply _ _ v).trans (angleWedge_apply _ _ _)).symm)
  rw [show (tubeProj ((y, w), θ)).1 = y from rfl,
    coreIntegral_eq_of_isTubeShaped h hfar hs ((norm_nonneg w).trans_lt hw) hy hyL hye]

variable {k : ℝ}

/-- On the other solid torus the integral along the core is the multiple of the angle. -/
theorem coreIntegral_apply_of_isPairShaped (hs : T.IsPairShaped i j ρ (S + β) k) (hρ : 0 < ρ)
    {q : ℝ × ℂ} (hq : ‖q.2‖ < ρ) (hyL : T j q ∈ (range (L i))ᶜ) (hye : T j q ≠ e 0) (u : ℝ × ℂ) :
    coreIntegral T i e S β (T j q) ![T.deriv j q u] = k / (2 * Real.pi) * u.1 := by
  refine (coreIntegral_apply_of_const h hfar hyL hye _
    (c := k / (2 * Real.pi) ^ 2 * u.1) fun t => ?_).trans ?_
  · have e1 := hs (t, 0) q (by rwa [norm_zero]) hq ((1, 0), 0) (0, u)
    simp only [map_zero] at e1
    refine e1.trans ?_
    simp
  · field_simp

/-- **Shaped along two solid tori, shaped along the first over the second.** -/
theorem isTubeShaped_of_isPairShaped (hs : T.IsPairShaped i j ρ (S + β) k) (hρ : 0 < ρ)
    (hfar' : ∀ q : ℝ × ℂ, ‖q.2‖ < ρ → T j q ∈ (range (L i))ᶜ ∧ T j q ≠ e 0) :
    T.IsTubeShaped i ρ (T j '' (univ ×ˢ ball 0 ρ)) (S + β) (coreIntegral T i e S β) := by
  rintro θ w hw _ ⟨q, ⟨-, hq⟩, rfl⟩ u v
  have hq' : ‖q.2‖ < ρ := mem_ball_zero_iff.1 hq
  let A : ℝ × ℂ →L[ℝ] E₃ := T.deriv j q
  have hA : Surjective A := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) (by simp [Complex.finrank_real_complex])).1 (T.mfderiv_injective j q)
  obtain ⟨u', hu⟩ := hA u.2
  obtain ⟨v', hv⟩ := hA v.2
  have e1 := hs (θ, w) q hw hq' (u.1, u') (v.1, v')
  have e0 := hs (0, 0) q (by simpa using hρ) hq' (0, u') (0, v')
  simp only [show T.deriv j q u' = u.2 from hu, show T.deriv j q v' = v.2 from hv, map_zero]
    at e1 e0
  rw [e1, e0, ← show T.deriv j q u' = u.2 from hu, ← show T.deriv j q v' = v.2 from hv,
    coreIntegral_apply_of_isPairShaped h hfar hs hρ hq' (hfar' q hq').1 (hfar' q hq').2,
    coreIntegral_apply_of_isPairShaped h hfar hs hρ hq' (hfar' q hq').1 (hfar' q hq').2]
  simp only [Prod.fst_zero]
  field_simp
  ring

end Manifold.SplitPropagator

namespace Knot.Tube

open Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Tube L} {i j : Fin n}
  {ρ ρ' k : ℝ} {Y Y' : Set M}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
  {ψ ψ' : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Two shapes along single solid tori give one along the two**, if the one-form of the first is
the multiple of the angle on the second and the form is antisymmetric. -/
theorem IsPairShaped.of_isTubeShaped
    (hs : pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) Prod.swap η = -η)
    (hi : T.IsTubeShaped i ρ Y η ψ) (hj : T.IsTubeShaped j ρ Y' η ψ')
    (hjY : T j '' (univ ×ˢ ball 0 ρ) ⊆ Y) (hiY : T i '' (univ ×ˢ ball 0 ρ) ⊆ Y')
    (hψ : ∀ q : ℝ × ℂ, ‖q.2‖ < ρ → ∀ u : ℝ × ℂ,
      ψ (T j q) ![T.deriv j q u] = k / (2 * Real.pi) * u.1) :
    T.IsPairShaped i j ρ η k := by
  intro p q hp hq u v
  have hρ : 0 < ρ := (norm_nonneg p.2).trans_lt hp
  have hy : T j q ∈ Y := hjY ⟨q, ⟨mem_univ _, mem_ball_zero_iff.2 hq⟩, rfl⟩
  have hx : T i (0, 0) ∈ Y' := hiY ⟨(0, 0), ⟨mem_univ _, mem_ball_self hρ⟩, rfl⟩
  refine (hi p.1 p.2 hp (T j q) hy (u.1, T.deriv j q u.2) (v.1, T.deriv j q v.2)).trans ?_
  have hz : η (T i (0, 0), T j q) ![(0, T.deriv j q u.2), (0, T.deriv j q v.2)] = 0 := by
    have e2 := hj q.1 q.2 hq (T i (0, 0)) hx (u.2, 0) (v.2, 0)
    have e3 := congrArg (fun Z => Z (T j q, T i (0, 0))
      ![(T.deriv j q u.2, (0 : EuclideanSpace ℝ (Fin 3))), (T.deriv j q v.2, 0)]) hs
    rw [show η (T j (0, 0), T i (0, 0)) ![((0 : EuclideanSpace ℝ (Fin 3)),
        (0 : EuclideanSpace ℝ (Fin 3))), (0, 0)] = 0 from
      ContinuousMultilinearMap.map_coord_zero _ 0 rfl,
      show ψ' (T i (0, 0)) ![(0 : EuclideanSpace ℝ (Fin 3))] = 0 from
        ContinuousMultilinearMap.map_coord_zero _ 0 rfl] at e2
    refine ((congrArg (η (T i (0, 0), T j q)) (funext fun l => ?_)).trans
      ((pullback_swap_apply η _ _).symm.trans e3)).trans ?_
    · fin_cases l <;> rfl
    · exact neg_eq_zero.2 (e2.trans (by ring))
  rw [hz, hψ q hq, hψ q hq]
  field_simp
  ring

end Knot.Tube

end
