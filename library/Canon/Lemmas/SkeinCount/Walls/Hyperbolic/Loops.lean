/-
Lemmas only: boundary loops which follow the two branches at a hyperbolic crossing.
-/
import Canon.Lemmas.Analysis.PeriodicReparam
import Canon.Lemmas.SkeinCount.Bands.Loops
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Reference

/-!
# Loops adapted to the branches

The parameters of the boundary loops of the crossing curve are changed so that in two windows the
loops follow the real axes of the two branches at constant speed.

## Main results

* `SkeinsOnBranes.Hyperbolic.exists_parameter`: the parameter of one arc along another.
* `SkeinsOnBranes.Hyperbolic.exists_reparam_windows`: changes of parameters with two given pieces.
* `SkeinsOnBranes.HyperbolicData.exists_loops`: the loops.
-/

open Set Filter Topology Skein Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

namespace Hyperbolic

/-- **The parameter of an arc along a loop.**  Two smooth curves in the boundary through one point,
both with positive boundary speeds there, differ near it by a smooth increasing parameter. -/
theorem exists_parameter {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [BorderedRiemannSurface S] {ℓ β : ℝ → S} (hℓ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ ℓ)
    (hℓb : ∀ x, ℓ x ∈ (𝓡∂ 2).boundary S) (hβ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ β)
    (hβb : ∀ x, β x ∈ (𝓡∂ 2).boundary S) {τ : ℝ} (h0 : β 0 = ℓ τ)
    (hℓs : 0 < BorderedRiemannSurface.boundarySpeed ℓ univ τ)
    (hβs : 0 < BorderedRiemannSurface.boundarySpeed β univ 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ φ 0 = τ ∧ 0 < deriv φ 0 ∧
      ∀ᶠ θ in 𝓝 0, ℓ (φ θ) = β θ := by
  set e := chartAt (EuclideanHalfSpace 2) (ℓ τ) with he
  have hcoord : ∀ {f : ℝ → S}, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f → ∀ x, f x ∈ e.source →
      ContDiffAt ℝ ∞ (fun u => (e (f u)).val 1) x := fun {f} hf x hx => by
    have h := (contMDiffAt_extChartAt' (I := 𝓡∂ 2) (n := ∞) hx).comp x (hf x)
    exact (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      ℝ).contDiff.contDiffAt.comp x (contMDiffAt_iff_contDiffAt.1 h)
  set y : ℝ → ℝ := fun u => (e (ℓ u)).val 1 with hy
  set z : ℝ → ℝ := fun u => (e (β u)).val 1 with hz
  have hyd : HasDerivAt y (BorderedRiemannSurface.boundarySpeed ℓ univ τ) τ :=
    hasDerivAt_boundarySpeed hℓ τ
  have hzd : HasDerivAt z (BorderedRiemannSurface.boundarySpeed β univ 0) 0 := by
    have h := hasDerivAt_boundarySpeed hβ 0
    rw [show chartAt (EuclideanHalfSpace 2) (β 0) = e from by rw [h0]] at h
    exact h
  have hℓτ : ℓ τ ∈ e.source := mem_chart_source _ _
  have hys : ContDiffAt ℝ ∞ y τ := hcoord hℓ τ hℓτ
  set F := hys.toOpenPartialHomeomorph y (hyd.hasFDerivAt_equiv hℓs.ne') (by simp) with hF
  have hFτ : τ ∈ F.source := hys.mem_toOpenPartialHomeomorph_source _ _
  have hyτ : y τ = z 0 := by simp only [hy, hz, h0]
  have hFs : F.symm (z 0) = τ := hyτ ▸ F.left_inv hFτ
  -- near the point the inverse is smooth and the parameter is a parameter
  have hgood : ∀ᶠ θ in 𝓝 0, β θ ∈ e.source ∧ z θ ∈ F.target ∧ ℓ (F.symm (z θ)) ∈ e.source ∧
      deriv y (F.symm (z θ)) ≠ 0 := by
    have hzc : ContinuousAt z 0 := hzd.continuousAt
    have hFc : ContinuousAt (fun θ => F.symm (z θ)) 0 :=
      (F.continuousAt_symm (hyτ ▸ F.map_source hFτ)).comp hzc
    have hyn : ∀ᶠ u in 𝓝 τ, deriv y u ≠ 0 := by
      have hc : ContinuousAt (deriv y) τ := by
        have h1 : ContinuousAt (fun u => fderiv ℝ y u 1) τ :=
          (hys.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
        exact h1
      exact hc.eventually_ne (hyd.deriv ▸ hℓs.ne')
    filter_upwards [hβ.continuous.continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds (h0 ▸ hℓτ)),
      hzc.preimage_mem_nhds (F.open_target.mem_nhds (hyτ ▸ F.map_source hFτ)),
      hFc.preimage_mem_nhds (hℓ.continuous.continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds (hFs.symm ▸ hℓτ))),
      hFc.eventually (hFs.symm ▸ hyn)] with θ h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff.1 hgood
  obtain ⟨r, hr, hrb, hrid⟩ := exists_contDiff_retract_ball (P := ℝ) hδ
  have hr0 : r 0 = 0 := hrid 0 (by rw [norm_zero]; positivity)
  have hmem : ∀ θ, dist (r θ) 0 < δ := fun θ => by simpa using hrb θ
  refine ⟨fun θ => F.symm (z (r θ)), contDiff_iff_contDiffAt.2 fun θ => ?_,
    by simp only [hr0]; exact hFs, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hδg (hmem θ)
    have hd := hcoord hℓ _ h3
    refine ((F.contDiffAt_symm (f₀' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h4)) h2
      ?_ hd).comp (r θ) (hcoord hβ _ h1)).comp θ hr.contDiffAt
    have h5 := (hd.differentiableAt (by simp)).hasDerivAt
    exact h5.hasFDerivAt_equiv h4
  · have hi : HasDerivAt F.symm (BorderedRiemannSurface.boundarySpeed ℓ univ τ)⁻¹ (z 0) := by
      refine HasDerivAt.of_local_left_inverse (f := y)
        (F.continuousAt_symm (hyτ ▸ F.map_source hFτ)) (hFs.symm ▸ hyd) hℓs.ne' ?_
      filter_upwards [F.open_target.mem_nhds (hyτ ▸ F.map_source hFτ)] with v hv
      exact F.right_inv hv
    have hr1 : HasDerivAt r 1 0 :=
      (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Metric.closedBall_mem_nhds (0 : ℝ) (by positivity : 0 < δ / 3))
          fun x hx => hrid x (by simpa using hx))
    have h := (hi.comp (0 : ℝ) (hzd)).comp_of_eq 0 hr1 hr0.symm
    rw [show (fun θ => F.symm (z (r θ))) = (F.symm ∘ z) ∘ r from rfl, h.deriv, mul_one]
    exact mul_pos (inv_pos.2 hℓs) hβs
  · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by positivity : 0 < δ / 3)] with θ hθ
    rw [hrid θ (by simpa using hθ)]
    obtain ⟨h1, h2, h3, -⟩ := hδg (y := θ)
      (lt_of_le_of_lt (by simpa using hθ) (by linarith : δ / 3 < δ))
    refine e.injOn h3 h1 (Subtype.ext (PiLp.ext fun k => ?_))
    fin_cases k
    · exact ((mem_boundary_iff_chart (chart_mem_atlas _ _) h3).1 (hℓb _)).trans
        ((mem_boundary_iff_chart (chart_mem_atlas _ _) h1).1 (hβb _)).symm
    · exact F.right_inv h2

/-- A periodic change of parameter which is a given map near one parameter and the identity
away from it. -/
theorem exists_reparam_near {φ : ℝ → ℝ} {τ δ h : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hpos : ∀ θ, |θ| ≤ h → 0 < deriv φ θ) (hnear : ∀ θ, |θ| ≤ h → |φ θ - τ| < δ) (hh : 0 ≤ h)
    (hhδ : h < δ) (hδ : δ < 1 / 2) :
    ∃ ρ : ℝ → ℝ, (ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < deriv ρ x) ∧ ∀ x, ρ (x + 1) = ρ x + 1) ∧
      (∀ (m : ℤ) θ, |θ| ≤ h → ρ (τ + θ + m) = φ θ + m) ∧
      ∀ x, (∀ m : ℤ, δ ≤ |x - τ - m|) → ρ x = x := by
  have hlo := abs_lt.1 (hnear (-h) (by rw [abs_neg, abs_of_nonneg hh]))
  have hhi := abs_lt.1 (hnear h (by rw [abs_of_nonneg hh]))
  obtain ⟨ρ, hρ, hρpos, hρper, hρφ, hρid⟩ := SmoothReparam.exists_periodic_eq_on_Icc
    (φ := fun x => φ (x - τ)) (a := τ - h) (b := τ + h) (c := τ - δ) (d := τ + δ)
    (hφ.comp (contDiff_id.sub contDiff_const))
    (fun x hx => by
      rw [deriv_comp_sub_const]
      exact hpos _ (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [show τ - h - τ = -h by ring]; linarith [hlo.1])
    (by rw [add_sub_cancel_left]; linarith [hhi.2])
  refine ⟨ρ, ⟨hρ, hρpos, hρper⟩, fun m θ hθ => ?_, fun x hx => ?_⟩
  · obtain ⟨a, b⟩ := abs_le.1 hθ
    rw [SmoothReparam.apply_add_intCast hρper, hρφ _ ⟨by linarith, by linarith⟩,
      add_sub_cancel_left]
  · set m : ℤ := ⌊x - (τ + δ)⌋
    have h1 : (m : ℝ) ≤ x - (τ + δ) := Int.floor_le _
    have h2 : x - (τ + δ) < m + 1 := Int.lt_floor_add_one _
    have h3 : x - m ≤ τ - δ + 1 := by
      rcases le_abs.1 (hx (m + 1)) with h | h <;> push_cast at h <;> linarith
    conv_lhs => rw [show x = x - m + m by ring]
    rw [SmoothReparam.apply_add_intCast hρper, hρid _ ⟨by linarith, h3⟩, sub_add_cancel]

/-- **Changes of parameters with two given pieces.** -/
theorem exists_reparam_windows {n : ℕ} (idx : Fin 2 → Fin n) (τ : Fin 2 → ℝ)
    (φ : Fin 2 → ℝ → ℝ) (hφ : ∀ w, ContDiff ℝ ∞ (φ w)) (hpos : ∀ w, 0 < deriv (φ w) 0)
    (hφ0 : ∀ w, φ w 0 = τ w) (hsep : idx 0 = idx 1 → ∀ m : ℤ, τ 0 ≠ τ 1 + m) {P : ℝ → Prop}
    (hP : ∀ᶠ θ in 𝓝 0, P θ) :
    ∃ (ρ : Fin n → ℝ → ℝ) (Wn : Windows n),
      (∀ k, ContDiff ℝ ∞ (ρ k) ∧ (∀ x, 0 < deriv (ρ k) x) ∧ ∀ x, ρ k (x + 1) = ρ k x + 1) ∧
      Wn.idx = idx ∧ (∀ θ, |θ| ≤ Wn.half → P θ) ∧
      ∀ w (m : ℤ) θ, |θ| ≤ Wn.half →
        ρ (idx w) (Wn.pos w + Wn.speed w * θ + m) = φ w θ + m := by
  classical
  obtain ⟨δ, hδ, hδ2, hδsep⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      (idx 0 = idx 1 → ∀ m : ℤ, 2 * δ ≤ |τ 0 - τ 1 - m|) := by
    by_cases hi : idx 0 = idx 1
    · set D := |τ 0 - τ 1 - round (τ 0 - τ 1)|
      have hD : 0 < D := abs_pos.2 fun h0 => hsep hi (round (τ 0 - τ 1)) (by linarith)
      exact ⟨min (1 / 4) (D / 2), lt_min (by norm_num) (half_pos hD),
        (min_le_left _ _).trans_lt (by norm_num), fun _ m => le_trans
          (by linarith [min_le_right (1 / 4 : ℝ) (D / 2)]) (round_le (τ 0 - τ 1) m)⟩
    · exact ⟨1 / 4, by norm_num, by norm_num, fun h => absurd h hi⟩
  have hev : ∀ᶠ θ in 𝓝 (0 : ℝ), P θ ∧ ∀ w, 0 < deriv (φ w) θ ∧ |φ w θ - τ w| < δ := by
    refine hP.and (eventually_all.2 fun w => ?_)
    refine (((hφ w).continuous_deriv (by simp)).continuousAt.eventually
      (Ioi_mem_nhds (hpos w))).and (ContinuousAt.eventually_lt ?_ continuousAt_const
        (by simp [hφ0, hδ]))
    exact (((hφ w).continuous.sub continuous_const).abs).continuousAt
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.1 hev
  set h := min ε δ / 2 with hh
  have hh0 : 0 < h := half_pos (lt_min hε hδ)
  have hhδ : h < δ := (half_lt_self (lt_min hε hδ)).trans_le (min_le_right _ _)
  have hball : ∀ θ, |θ| ≤ h → P θ ∧ ∀ w, 0 < deriv (φ w) θ ∧ |φ w θ - τ w| < δ := fun θ hθ =>
    hεball (by simpa using hθ.trans_lt ((half_lt_self (lt_min hε hδ)).trans_le (min_le_left _ _)))
  choose r hr hrφ hrid using fun w => exists_reparam_near (τ := τ w) (δ := δ) (h := h) (hφ w)
    (fun θ hθ => ((hball θ hθ).2 w).1) (fun θ hθ => ((hball θ hθ).2 w).2) hh0.le hhδ hδ2
  let f : Fin 2 → Fin n → ℝ → ℝ := fun w k => if idx w = k then r w else id
  let Wn : Windows n :=
    { idx := idx
      pos := τ
      speed := fun _ => 1
      half := h
      half_pos := hh0
      speed_pos := fun _ => one_pos
      short := fun _ => by linarith
      apart := fun hi θ θ' m hθ hθ' he => by
        have h1 := hδsep hi m
        rw [show τ 0 - τ 1 - m = θ' - θ by linarith] at h1
        linarith [abs_sub θ' θ] }
  have hf : ∀ w k, ContDiff ℝ ∞ (f w k) ∧ (∀ x, 0 < deriv (f w k) x) ∧
      ∀ x, f w k (x + 1) = f w k x + 1 := fun w k => by
    by_cases h : idx w = k
    · simp only [f, if_pos h]; exact hr w
    · simp only [f, if_neg h]; exact ⟨contDiff_id, fun x => by simp, fun x => rfl⟩
  refine ⟨fun k => f 0 k ∘ f 1 k, Wn, fun k => ⟨(hf 0 k).1.comp (hf 1 k).1, fun x => ?_,
    fun x => by simp [(hf 0 k).2.2, (hf 1 k).2.2]⟩, rfl, fun θ hθ => (hball θ hθ).1,
    fun w m θ hθ => ?_⟩
  · rw [deriv_comp x (((hf 0 k).1.differentiable (by simp)) _)
      (((hf 1 k).1.differentiable (by simp)) _)]
    exact mul_pos ((hf 0 k).2.1 _) ((hf 1 k).2.1 x)
  · show f 0 (idx w) (f 1 (idx w) (τ w + 1 * θ + m)) = _
    rw [one_mul]
    have hfar : ∀ (w' : Fin 2) (y : ℝ), w' ≠ w → |y - τ w| < δ →
        f w' (idx w) (y + m) = y + m := fun w' y hne hy => by
      by_cases hi : idx w' = idx w
      · simp only [f, if_pos hi]
        refine hrid w' _ fun k => ?_
        have key : 2 * δ ≤ |τ w - τ w' - ((k - m : ℤ) : ℝ)| := by
          fin_cases w <;> fin_cases w'
          · exact absurd rfl hne
          · exact hδsep hi.symm _
          · have := hδsep hi (-(k - m))
            push_cast at this ⊢
            rw [abs_sub_comm]
            refine this.trans_eq (congrArg _ ?_)
            ring
          · exact absurd rfl hne
        push_cast at key
        have := abs_sub_abs_le_abs_sub (τ w - τ w' - (k - m)) (τ w - y)
        rw [show τ w - τ w' - (k - m) - (τ w - y) = y + m - τ w' - k by ring,
          abs_sub_comm (τ w) y] at this
        linarith
      · simp [f, hi]
    fin_cases w <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hfar ⊢
    · rw [hfar 1 (τ 0 + θ) (by simp) (by rw [add_sub_cancel_left]; exact hθ.trans_lt hhδ)]
      simp only [f, if_pos rfl]
      exact hrφ 0 m θ hθ
    · have e : f 1 (idx 1) (τ 1 + θ + m) = φ 1 θ + m := by
        simp only [f, if_pos rfl]
        exact hrφ 1 m θ hθ
      rw [e]
      exact hfar 0 (φ 1 θ) (by simp) ((hball θ hθ).2 1).2

/-- Loops with changed parameters are boundary loops. -/
theorem isBoundaryLoops_comp {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {n : ℕ}
    {ℓ : Fin n → ℝ → S} (hℓ : IsBoundaryLoops ℓ) {ρ : Fin n → ℝ → ℝ}
    (hρ : ∀ k, ContDiff ℝ ∞ (ρ k) ∧ (∀ x, 0 < deriv (ρ k) x) ∧
      ∀ x, ρ k (x + 1) = ρ k x + 1) :
    IsBoundaryLoops fun k => ℓ k ∘ ρ k := by
  refine ⟨fun k => ⟨(hℓ.1 k).1.comp (hρ k).1.contMDiff, fun x => ⟨?_, ((hℓ.1 k).2 _).2.1, ?_⟩⟩,
    fun p hp => ?_⟩
  · simp only [Function.comp_apply, (hρ k).2.2, ((hℓ.1 k).2 _).1]
  · rw [BorderedRiemannSurface.boundarySpeed, derivWithin_univ]
    have h := (hasDerivAt_boundarySpeed (hℓ.1 k).1 (ρ k x)).comp x
      ((hρ k).1.differentiable (by simp) x).hasDerivAt
    exact (h.deriv).symm ▸ mul_pos ((hℓ.1 k).2 _).2.2 ((hρ k).2.1 x)
  · obtain ⟨⟨k, τ⟩, ⟨-, hkτ⟩, -⟩ := hℓ.2 p hp
    obtain ⟨x, hx⟩ := SmoothReparam.surjective_of_add_one (hρ k).1.continuous (hρ k).2.2 τ
    have hper : Function.Periodic (ℓ k ∘ ρ k) 1 := fun y => by
      simp only [Function.comp_apply, (hρ k).2.2, ((hℓ.1 k).2 _).1]
    refine ⟨(k, Int.fract x), ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, ?_⟩, ?_⟩
    · have := hper.int_mul ⌊x⌋ (Int.fract x)
      rw [mul_one, Int.fract_add_floor] at this
      exact this.symm.trans ((congrArg (ℓ k) hx).trans hkτ)
    rintro ⟨j, y⟩ ⟨hy, hjy⟩
    simp only [Function.comp_apply] at hjy hkτ
    obtain ⟨hjk, m, hm⟩ := hℓ.eq_iff (hjy.trans hkτ.symm)
    subst hjk
    rw [← hx, ← SmoothReparam.apply_add_intCast (hρ j).2.2] at hm
    have hym : y = x + m :=
      (strictMono_of_deriv_pos (hρ j).2.1).injective hm
    have : Int.fract x = y := by
      rw [← Int.fract_add_intCast x m, ← hym, Int.fract_eq_self.2 ⟨hy.1, hy.2⟩]
    exact Prod.ext rfl this.symm

end Hyperbolic

open Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

/-- The real axis of a branch is a curve in the boundary with positive speed. -/
theorem HyperbolicData.branch_axis (d : HyperbolicData S γ t₀ c) (t : Bool) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun θ => d.branch t ((2 * θ : ℝ) : ℂ)) ∧
    (∀ θ : ℝ, d.branch t ((2 * θ : ℝ) : ℂ) ∈ (𝓡∂ 2).boundary (S.curve c).carrier) ∧
    ∀ θ : ℝ,
      0 < BorderedRiemannSurface.boundarySpeed (fun x => d.branch t ((2 * x : ℝ) : ℂ)) univ θ := by
  have hch := d.isAdaptedChart t₀ d.mem_times
  have hD : ∀ b : Bool, IsModelDomain upperPlane (hyperbolicBranches 0 b) :=
    isModelDomain_hyperbolicBranches 0
  have hc : ContDiff ℝ ∞ fun x : ℝ => ((2 * x : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  refine ⟨(d.isModelParam.contMDiffOn t).comp_contMDiff hc.contMDiff
      fun x => (ofReal_mem_upperPlane _).1,
    fun θ => (d.isModelParam.mem_boundary_iff hD hch.1 hch.2.2.1.continuousOn
      (ofReal_mem_upperPlane _).1).2 (ofReal_mem_upperPlane _).2, fun θ => ?_⟩
  refine d.isModelParam.boundarySpeed_pos hD hch.1 hch.2.2.1 (i := t) (τ := (2 : ℂ)) ?_
    two_ne_zero (Eventually.of_forall fun x => ofReal_mem_upperPlane _)
    (eventually_nhdsWithin_of_forall fun b (hb : 0 < b) => ?_)
  · simpa using ((hasDerivAt_id θ).const_mul (2 : ℝ)).ofReal_comp
  · show 0 ≤ (((2 * θ : ℝ) : ℂ) + b • (Complex.I * 2)).im
    simpa using hb.le

/-- **Loops adapted to the branches.** -/
theorem HyperbolicData.exists_loops (d : HyperbolicData S γ t₀ c) :
    ∃ (n : ℕ) (loop : Fin n → ℝ → (S.curve c).carrier) (Wn : Windows n), IsBoundaryLoops loop ∧
      ∀ w (m : ℤ) θ, |θ| ≤ Wn.half → loop (Wn.idx w) (Wn.pos w + Wn.speed w * θ + m) =
        d.branch (branchOf w) ((2 * θ : ℝ) : ℂ) := by
  obtain ⟨n, ℓ, hℓ⟩ := exists_isBoundaryLoops (S.curve c).orientation (S.curve c).orientation_eq
  let β : Fin 2 → ℝ → (S.curve c).carrier := fun w θ => d.branch (branchOf w) ((2 * θ : ℝ) : ℂ)
  have hβ := fun w => d.branch_axis (branchOf w)
  choose kτ hkτ huniq using fun w => hℓ.2 (β w 0) ((hβ w).2.1 0)
  choose φ hφ hφ0 hφpos hφeq using fun w => exists_parameter (ℓ := ℓ (kτ w).1) (β := β w)
    (τ := (kτ w).2) (hℓ.1 _).1 (fun x => ((hℓ.1 _).2 x).2.1) (hβ w).1 (hβ w).2.1
    (hkτ w).2.symm ((hℓ.1 _).2 _).2.2 ((hβ w).2.2 0)
  have hper : ∀ k, Function.Periodic (ℓ k) 1 := fun k x => ((hℓ.1 k).2 x).1
  have hsep : (kτ 0).1 = (kτ 1).1 → ∀ m : ℤ, (kτ 0).2 ≠ (kτ 1).2 + m := fun hi m hm => by
    refine d.branch_zero_ne ?_
    have e : ∀ w, ℓ (kτ w).1 (kτ w).2 = d.branch (branchOf w) 0 := fun w => by
      rw [(hkτ w).2]
      simp [β]
    have h0 := e 0
    have h1 := e 1
    have hm' := (hper (kτ 1).1).int_mul m (kτ 1).2
    rw [mul_one] at hm'
    rw [hi, hm, hm', h1] at h0
    exact h0.symm
  obtain ⟨ρ, Wn, hρ, hidx, hP, hwin⟩ := exists_reparam_windows (fun w => (kτ w).1)
    (fun w => (kτ w).2) φ hφ hφpos hφ0 hsep (eventually_all.2 hφeq)
  refine ⟨n, fun k => ℓ k ∘ ρ k, Wn, isBoundaryLoops_comp hℓ hρ, fun w m θ hθ => ?_⟩
  simp only [Function.comp_apply, hidx, hwin w m θ hθ]
  have := (hper (kτ w).1).int_mul m (φ w θ)
  rw [mul_one] at this
  exact this.trans (hP θ hθ w)

end SkeinsOnBranes

end
