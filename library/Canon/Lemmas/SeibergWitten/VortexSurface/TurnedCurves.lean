/-
Curves with the functions on their strips in other frames.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.FramePotentials
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCouplings

/-!
# Turned curves

The functions on the wide strip of a curve may be written in other frames, which do not depend on
the time and are the identity off the pages `[0, 1] × ℝ`.  The curve stays the same.  Its terms and
couplings are those of the first frames, composed with the change of frame.

## Main definition

* `SeibergWitten.VortexSurface.WideCurve.turned`: the curve with the functions in other frames.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsStatic.turned`: curves that do not move.
* `SeibergWitten.VortexSurface.WideCurve.comp_stripTerm_turned`: **the terms** of a turned curve.
* `SeibergWitten.VortexSurface.WideCurve.IsNearCoupling.turned`: **the couplings** of a turned
  curve.
-/

open Complex FloerAnalysis FloerAnalysis.Orientation Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} {g : ℕ} {l l' : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {X : WideCurve Y g}
  {α β : ℝ}

/-- The curve `X` with the functions on its strip in the frames `l`. -/
def WideCurve.turned (l : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) (X : WideCurve Y g) :
    WideCurve Y g :=
  { X with
    L := fun p => X.L p ∘L onHermitian (l (X.π p).re)
    L' := fun p => X.L' p ∘L onHermitian (l (X.π p).re)
    S := Classical.epsilon (IsFramePotential l X.S)
    A := fun z => onHermitian (Ring.inverse (l z.re)) ∘L X.A z ∘L onHermitian (l z.re)
    C := fun z => onHermitian (Ring.inverse (l z.re)) ∘L
      (X.C z ∘L onHermitian (l z.re) - I • onHermitian (deriv l z.re)) }

/-- The potential of a turned curve. -/
theorem WideCurve.isFramePotential_turned (hl : IsUnitaryFrame l) (X : WideCurve Y g) :
    IsFramePotential l X.S (X.turned l).S :=
  Classical.epsilon_spec (hl.exists_isFramePotential X.S)

/-- Turned curves may be turned again. -/
theorem WideCurve.turned_turned (hl : IsUnitaryFrame l) (hl' : IsUnitaryFrame l')
    (X : WideCurve Y g) : (X.turned l).turned l' = X.turned (l * l') := by
  have h1 : ((X.turned l).turned l').S = (X.turned (l * l')).S :=
    (hl.mul hl').unique (hl.isFramePotential_mul hl' (isFramePotential_turned hl X)
      (isFramePotential_turned hl' _)) (isFramePotential_turned (hl.mul hl') X)
  have h2 (s : ℝ) : Ring.inverse (l s * l' s) = Ring.inverse (l' s) * Ring.inverse (l s) :=
    left_inv_eq_right_inv (Ring.inverse_mul_cancel _ ((hl.isUnit s).mul (hl'.isUnit s))) <| by
      rw [mul_assoc, Ring.mul_inverse_cancel_left _ _ (hl'.isUnit s),
        Ring.mul_inverse_cancel _ (hl.isUnit s)]
  have h3 (s : ℝ) : deriv (l * l') s = deriv l s * l' s + l s * deriv l' s :=
    ((hl.contDiff.differentiable (by simp) s).hasDerivAt.mul
      (hl'.contDiff.differentiable (by simp) s).hasDerivAt).deriv
  have h4 (s : ℝ) (T : EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)) :
      onHermitian (Ring.inverse (l s)) ∘L (I • (onHermitian (l s) ∘L T)) = I • T := by
    rw [onHermitian_comp_smul_I (hl.inverse.commute s), ← ContinuousLinearMap.comp_assoc,
      ← onHermitian_mul, Ring.inverse_mul_cancel _ (hl.isUnit s), onHermitian_one,
      ContinuousLinearMap.id_comp]
  rw [turned, turned, turned, WideCurve.mk.injEq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, h1, rfl, rfl, ?_, ?_⟩
  · exact funext fun p => by
      rw [Pi.mul_apply, onHermitian_mul, ContinuousLinearMap.comp_assoc]
  · exact funext fun p => by
      rw [Pi.mul_apply, onHermitian_mul, ContinuousLinearMap.comp_assoc]
  · exact funext fun z => by
      simp only [h2, Pi.mul_apply, onHermitian_mul, ContinuousLinearMap.comp_assoc]
  · exact funext fun z => by
      have h5 := h4 z.re (onHermitian (deriv l' z.re))
      simp only [h2, h3, Pi.mul_apply, onHermitian_mul, map_add, ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, smul_add,
        ContinuousLinearMap.comp_add, h5, ContinuousLinearMap.smul_comp]
      abel

/-- Static changes of frame keep curves that do not move. -/
theorem WideCurve.IsStatic.turned {c : ℝ} (h : X.IsStatic c) : (X.turned l).IsStatic c where
  __ := h
  proj_eq t y h0 hL := h.proj_eq t y h0 <| hL.imp
    (fun h1 h2 => h1 ((congrArg (· ∘L _) h2).trans (ContinuousLinearMap.zero_comp _)))
    fun h1 h2 => h1 ((congrArg (· ∘L _) h2).trans (ContinuousLinearMap.zero_comp _))
  lift_eq t y h0 := by
    obtain ⟨h1, h2⟩ := h.lift_eq t y h0
    have h3 {M : EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
        (hM : M ≠ 0 → X.L (0, y) ≠ 0 ∨ X.L' (0, y) ≠ 0) :
        M ∘L onHermitian (l (X.π (t, y)).re) = M ∘L onHermitian (l (X.π (0, y)).re) := by
      by_cases h4 : M = 0
      · rw [h4, ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp]
      · rw [h.proj_eq t y h0 (hM h4)]
    exact ⟨(congrArg (· ∘L _) h1).trans (h3 .inl), (congrArg (· ∘L _) h2).trans (h3 .inr)⟩

variable {Z : StripSize g} {k c : IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β}

/-- **The terms on the strip** of a turned curve. -/
theorem WideCurve.comp_stripTerm_turned (hl : IsUnitaryFrame l)
    (hX : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, X.m j (s, t) = 0 ∧ X.c j (s, t) = 0) (hZ : Z.α < Z.β)
    (hk : IsFrameTurn l k c) (t : ℝ) :
    k ∘L (X.turned l).stripTerm Z t = c + X.stripTerm Z t ∘L k :=
  hl.comp_stripTerm (isFramePotential_turned hl X) hX hZ hk (t / Z.c)

/-- The paths of functions in other frames. -/
private theorem isPlanePath_turned {α β : ℝ}
    {k : IntervalFunctions g α β →L[ℝ] IntervalFunctions g α β} (hk : IsFrameMul l k)
    {a : ℂ → EuclideanSpace ℂ (Fin g)} {x : SquarePaths (IntervalFunctions g α β)}
    (hx : IsPlanePath a x) :
    IsPlanePath (fun z => onHermitian (l z.re) (a z)) (k.compLpL 2 volume x) := by
  filter_upwards [hx, k.coeFn_compLpL (p := 2) x] with t h1 h2
  rw [h2]
  refine (hk (eq_hermitian (x t))).trans ?_
  filter_upwards [h1] with s h3
  rw [← onHermitian_hermitian, (hermitian g).apply_symm_apply, h3]

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ} {ε ρ : ℝ}
  {A φ : ℝ → Y → ℍ[ℝ]} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
  {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}

/-- **The couplings** of a turned curve. -/
theorem WideCurve.IsNearCoupling.turned (h : X.IsNearCoupling he u Z f η τ ε ρ A φ ι N N')
    (hε : 0 ≤ ε) (hl : IsUnitaryFrame l)
    (hX : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, X.m j (s, t) = 0 ∧ X.c j (s, t) = 0)
    (hη : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, η j s = 1) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (hk : IsFrameMul l k) :
    (X.turned l).IsNearCoupling he u Z f η τ ε ρ A φ ι (N ∘L k.compLpL 2 volume)
      (N' ∘L k.compLpL 2 volume) := by
  have hS := isFramePotential_turned hl X
  have h0 (a : ℂ → EuclideanSpace ℂ (Fin g)) :
      cutStrip η τ (fun z => onHermitian (l z.re) (a z)) =
        fun z => onHermitian (l z.re) (cutStrip η τ a z) := by
    funext z
    by_cases hz : z.re ∈ Icc (0 : ℝ) 1
    · have h1 (a : ℂ → EuclideanSpace ℂ (Fin g)) : cutStrip η τ a z = τ z • a z :=
        PiLp.ext fun j => by
          change (η j z.re * τ z) • a z j = τ z • a z j
          rw [hη j _ hz, one_mul]
      rw [h1, h1, map_smul]
    · rw [hl.eq_one hz, onHermitian_one]
      change _ = cutStrip η τ a z
      exact PiLp.ext fun j => by
        change (η j z.re * τ z) • (onHermitian (l z.re) (a z)) j = (η j z.re * τ z) • a z j
        rw [hl.eq_one hz, onHermitian_one]
        rfl
  have h1 (x : SquarePaths (IntervalFunctions g Z.α Z.β)) : ‖k.compLpL 2 volume x‖ ≤ ‖x‖ :=
    (k.norm_compLp_le x).trans (mul_le_of_le_one_left (norm_nonneg x) (k.opNorm_le_bound zero_le_one
      fun f => ((hl.norm_map hk f).trans (one_mul _).symm).le))
  have h2 (x : SquarePaths (IntervalFunctions g Z.α Z.β)) :
      k.compLpL 2 volume (dilatedPath Z.c_pos x) = dilatedPath Z.c_pos (k.compLpL 2 volume x) :=
    compLpL_dilatedPath Z.c_pos k x
  have h3 {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : HasCompactSupport a) :
      HasCompactSupport fun z => onHermitian (l z.re) (a z) :=
    ha.mono fun z hz (h : a z = 0) => hz ((congrArg _ h).trans (map_zero _))
  constructor
  · intro a x y ha hx hy
    have h4 {t s : ℝ} (hs : l s = 1) :
        onHermitian (l (⟨s, t⟩ : ℂ).re) (a ⟨s, t⟩) = a ⟨s, t⟩ := by
      rw [hs, onHermitian_one]
      rfl
    have hl' := hl.isInnerFrame hα hβ
    have h5 : IsStripTest Z.α Z.β fun z => onHermitian (l z.re) (a z) :=
      ⟨(onHermitian.contDiff.comp (hl.contDiff.comp reCLM.contDiff)).clm_apply ha.contDiff,
        h3 ha.hasCompactSupport,
        fun t => by rw [h4 hl'.left, ha.left], fun t => by rw [h4 hl'.right, ha.right]⟩
    have h6 := isPlanePath_turned hk hy
    change IsPlanePath (fun z => onHermitian (l z.re)
      (wideOperator (X.turned l).S X.m X.c a z)) _ at h6
    rw [← funext (hl.wideOperator_eq hS hX ha.contDiff)] at h6
    have h7 := h.norm_sub_le h5 (isPlanePath_turned hk hx) h6
    rw [← h2, h0] at h7
    exact h7.trans (mul_le_mul_of_nonneg_left (add_le_add (h1 x) (h1 y)) hε)
  · intro b x V χ hx hb hbc hV hχ hχI hχ1
    have h4 := h.abs_inner_sub_le (isPlanePath_turned hk hx) ((h0 b).symm ▸
      (onHermitian.continuous.comp (hl.contDiff.continuous.comp continuous_re)).clm_apply hb)
      ((h0 b).symm ▸ h3 hbc) hV hχ hχI hχ1
    rw [← h2, h0] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1 x) hε)
      (by positivity))
  · exact fun x => (h.norm_le _).trans (mul_le_mul_of_nonneg_left (h1 x) (by
      have := Z.K_pos
      positivity))

end SeibergWitten.VortexSurface
