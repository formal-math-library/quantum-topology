/-
Operators over a line at pairs whose spinor is large.
-/
import Canon.Lemmas.MonopoleFloer.Levels.CutTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.FreeLines
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveFamily
import Canon.Lemmas.SeibergWitten.VortexSurface.PairOperators

/-!
# Operators over a line where the spinor is large

The linearised Seiberg-Witten equations at a static pair are an operator `1 + b R` on paths. Where
the spinor has at least the order `ρ` and is nearly parallel, the values of `R` are of the order
`1 / ρ`. There is one constant for a compact interval of data.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_norm_functionTerm_green_le`
-/

open Manifold MeasureTheory MonopoleFloer SeibergWitten SeibergWitten.VortexSurface Set UniformSpace
open FurtherProofs.MonopoleKnot (SpinorPair)
open SeibergWitten.LargeField (IsFrameFamily exists_norm_le_of_isCompact)
open scoped BoundedContinuousFunction ContDiff Manifold Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

/-- **Test fields times a function** whose support is where the spinor is large. -/
private theorem SeibergWitten.VortexSurface.exists_pathMean_smul_le {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : ℝ → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (hE : IsFrameFamily e)
    (he : ∀ s, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e s) univ) {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) {S : Set ℝ}
    (hS : IsCompact S) {θ : Y → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    let u (s : ℝ) (y : Y) : TangentSpace (𝓡 3) y := ∑ k, m y k • e s k y
    ∃ C ρ₀ : ℝ, ∀ ρ ≥ ρ₀, ∀ s ∈ S, ∀ A φ : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ → (∀ y ∈ tsupport θ, ‖φ y‖ ≤ K * ρ ∧ c * ρ ^ 2 + ∑ k,
        ‖spinorDeriv (he s) (u s) (fun _ => A) (fun _ => φ) 0 y (unit k)‖ ≤ ‖φ y‖ ^ 2) →
      ∀ V, IsTestField univ V → pathMean (e s) (fun t y => θ y • V t y) ≤ C / ρ * (pathMean (e s)
        (fun t y => θ y • pathHessian (he s) (u s) 1 (fun _ => A) (fun _ => φ) V t y) +
          pathMean (e s) V) := by
  intro u
  have hdir (s : ℝ) : direction (he s) (u s) = m := funext fun y =>
    direction_sum_smul (he s) (by simpa only [dotProduct, ← sq] using hm1 y)
  have hu (s : ℝ) : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun y => (⟨y, u s y⟩ : TangentBundle (𝓡 3) Y) :=
    ContMDiff.sum_section fun k _ => (contMDiff_pi_space.1 hm k).smul_section
      (contMDiff_totalSpace_of_isLocalFrameOn (he s) k)
  have hu0 (s : ℝ) (y : Y) : u s y ≠ 0 := fun h => by
    have h1 := hm1 y
    rw [← hdir s] at h1
    simp [direction, h] at h1
  obtain ⟨C, H⟩ := exists_forall_integral_massive_le hE he hm hm1 hS
  obtain ⟨B, hB0, hB⟩ := exists_norm_le_of_isCompact hS fun k => hE.frameDeriv
    (LargeField.isSmoothFunctionFamily_const hθ) k
  have hg (s : ℝ) (hs : s ∈ S) (t : ℝ) (y : Y) : ‖pathGradient (e s) (fun _ => θ) t y‖ ≤ 3 * B := by
    rw [pathGradient]
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_succ, pathDeriv_unit_zero, deriv_const, zero_smul, norm_zero, zero_add]
    refine (Finset.sum_le_sum fun k _ => ?_).trans_eq (by simp : ∑ k : Fin 3, B = _)
    rw [pathDeriv_unit_succ, norm_smul, norm_unit, mul_one]
    exact hB k s hs y
  have hc0 := Real.sqrt_pos.2 hc
  refine ⟨2 * (1 + 3 * B) / √c, max 1 (2 * |C| * |K| / c), fun ρ hρ s hs A φ hA hφ h V hV => ?_⟩
  obtain ⟨hρ1, hρc⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.2 :=
    hA.comp contMDiff_snd
  have hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.2 :=
    hφ.comp contMDiff_snd
  have hmul {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :
      IsTestField univ fun t y => θ y • V t y :=
    hV.of_eq_zero ((hθ.comp contMDiff_snd).smul hV.1) fun t y h => by rw [h, smul_zero]
  have hU := hmul hV
  have hds : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he s) (u s)) := by rwa [hdir]
  have h1 : (√c / 2 * ρ * pathMean (e s) fun t y => θ y • V t y) ^ 2 ≤ pathMean (e s)
      (pathHessian (he s) (u s) 1 (fun _ => A) (fun _ => φ) fun t y => θ y • V t y) ^ 2 := by
    refine le_trans ?_ (H s hs (fun _ => A) (fun _ => φ) _ 1 hA' hφ' hU (.inl rfl))
    rw [mul_pow, pathMean_sq, ← integral_const_mul]
    refine integral_mono ((hU.integrable_norm_sq (he s)).const_mul _)
      (hU.integrable_mul_norm_sq (he s) (((hφ'.continuous.norm.pow 2).sub
        (continuous_finsetSum _ fun k _ => (contMDiff_spinorDeriv hds hA' hφ'
          (unit k)).continuous.norm)).sub (continuous_const.mul hφ'.continuous.norm))) fun p => ?_
    by_cases hp : θ p.2 = 0
    · simp [hp]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    obtain ⟨h2, h3⟩ := h p.2 (subset_tsupport _ hp)
    have h4 : C * ‖φ p.2‖ ≤ |C| * (|K| * ρ) :=
      mul_le_mul (le_abs_self C) (h2.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hρ0.le))
        (norm_nonneg _) (abs_nonneg _)
    have h5 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).1 hρc) hρ0.le
    have h6 : (√c / 2 * ρ) ^ 2 = c * ρ ^ 2 / 4 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hc.le]
      ring
    have h7 : 0 < c * ρ ^ 2 := by positivity
    have h8 (k : Fin 4) : spinorDeriv (he s) (u s) (fun _ => A) (fun _ => φ) p.1 p.2 (unit k) =
        spinorDeriv (he s) (u s) (fun _ => A) (fun _ => φ) 0 p.2 (unit k) := by
      simp [spinorDeriv, pathDeriv]
    rw [h6, Finset.sum_congr rfl fun k _ => congrArg norm (h8 k)]
    linarith
  have h2 := (sq_le_sq₀ (mul_nonneg (by positivity) (pathMean_nonneg _)) (pathMean_nonneg _)).1 h1
  have hL := hmul (hV.pathHessian (he := he s) (A := fun _ => A) (φ := fun _ => φ) (hu s) (hu0 s)
    hA' hφ' 1)
  have h3 := (IsTestField.isCompactPath hL).norm_le_add (he s) (IsTestField.isCompactPath hV)
    zero_le_one (by positivity : 0 ≤ 3 * B) (h := pathHessian (he s) (u s) 1 (fun _ => A)
      (fun _ => φ) fun t y => θ y • V t y) fun t y => ?_
  · have h4 := h2.trans h3.1
    have h5 := pathMean_nonneg (e := e s) fun t y =>
      θ y • pathHessian (he s) (u s) 1 (fun _ => A) (fun _ => φ) V t y
    have h6 := pathMean_nonneg (e := e s) V
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ0, div_mul_eq_mul_div, le_div_iff₀ hc0]
    nlinarith
  · rw [pathHessian_smul (f := fun _ => θ) ((hθ.comp contMDiff_snd).mdifferentiableAt (by simp))
      (hV.1.mdifferentiableAt (by simp)), one_mul]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_pathSymbol (.inl rfl)]
    exact mul_le_mul_of_nonneg_right (hg s hs t y) (norm_nonneg _)

/-- Functions as fields of linear maps. -/
private theorem ContinuousMap.smul_one_apply {Y E : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (θ : C(Y, ℝ)) (y : Y) (v : E) :
    (θ • (1 : C(Y, E →L[ℝ] E))) y v = θ y • v := rfl

namespace FurtherProofs

namespace InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Two signs in an operator `1 + b R` with a constant term. -/
private theorem greenOperator_neg_sub (R : PathOperator H) (β γ : H →L[ℝ] H) :
    greenOperator (-R) (.const ℝ (β - γ)) = greenOperator R (.const ℝ γ - .const ℝ β) := by
  have h : (.const ℝ (β - γ) : ℝ →ᵇ H →L[ℝ] H) = -(.const ℝ γ - .const ℝ β) :=
    BoundedContinuousFunction.ext fun _ => (neg_sub γ β).symm
  rw [h, greenOperator, greenOperator, map_neg, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_neg, neg_neg]

variable {R T : PathOperator H} {M : H →L[ℝ] H} {c : ℝ}

/-- Estimates on a dense set. -/
private theorem norm_compLpL_le_of_dense {S : Set (SquarePaths H)} (hS : Dense S)
    (h : ∀ f ∈ S, ‖M.compLpL 2 volume (R f)‖ ≤ c * (‖M.compLpL 2 volume (T f)‖ + ‖R f‖))
    (f : SquarePaths H) :
    ‖M.compLpL 2 volume (R f)‖ ≤ c * (‖M.compLpL 2 volume (T f)‖ + ‖R f‖) :=
  hS.induction (P := fun f => ‖M.compLpL 2 volume (R f)‖ ≤
    c * (‖M.compLpL 2 volume (T f)‖ + ‖R f‖)) h (isClosed_le (by fun_prop) (by fun_prop)) f

/-- An estimate in terms of the values. -/
private theorem norm_compLpL_le_of_eq {f l p : SquarePaths H} {x y z : ℝ} (hR : R f = p)
    (hT : T f = l) (hx : ‖M.compLpL 2 volume p‖ = x) (hy : ‖M.compLpL 2 volume l‖ = y)
    (hz : ‖p‖ = z) (h : x ≤ c * (y + z)) :
    ‖M.compLpL 2 volume (R f)‖ ≤ c * (‖M.compLpL 2 volume (T f)‖ + ‖R f‖) := by
  rwa [hR, hT, hx, hy, hz]

end InstantonKnot

namespace MonopoleKnot

open InstantonKnot

namespace SliceDatum

variable {D : SliceDatum} {θ : D.Slice → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ)
  {M : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} (hM : ∀ y v, M y v = θ y • v)
  {V : ℝ → D.Slice → SpinorPair}

/-- The norm of a test field. -/
private theorem norm_squarePath (hV : IsTestField univ V) :
    ‖D.squarePath V‖ = pathMean D.frame V :=
  norm_eq_pathMean_of_inner (fun _ _ hV hV' => inner_squarePath hV hV') hV

include hθ hM in
/-- The norm of a test field times a function. -/
private theorem norm_compLpL_squarePath (hV : IsTestField univ V) :
    ‖(D.fieldTerm M).compLpL 2 volume (D.squarePath V)‖ =
      pathMean D.frame fun t y => θ y • V t y := by
  have hW : IsTestField univ fun t y => θ y • V t y :=
    hV.of_eq_zero ((hθ.comp contMDiff_snd).smul hV.1) fun t y h => by rw [h, smul_zero]
  obtain ⟨v, hv⟩ := exists_frameFields hV
  obtain ⟨w, hw⟩ := exists_frameFields hW
  refine (congrArg norm (Lp.ext ?_)).trans (norm_squarePath hW)
  filter_upwards [(D.fieldTerm M).coeFn_compLpL (p := 2) (D.squarePath V),
    coeFn_squarePath hV hv, coeFn_squarePath hW hw] with t h1 h2 h3
  rw [h1, h2, h3]
  exact fieldTerm_coe fun y => by rw [hw, hv, hM]

variable {a : MonopoleFloer.Field D.Slice} (ha : D.perturbation = fun _ => a) {β : D.ZeroTerm}
  (hβ : (D.line (.const ℝ β)).IsInvertible) {x : MonopoleFloer.Field D.Slice}
  (hx : IsSmoothField x)
include ha hβ

/-- The equations at a static pair on test fields. -/
private theorem greenOperator_neg_green (hV : IsTestField univ V)
    {f : SquarePaths (Completion (SmoothSection D.pairs))} (hf : D.green β f = D.squarePath V) :
    greenOperator (-D.green β) (.const ℝ (β - D.limitTerm hx)) f = D.squarePath
      (pathHessian D.isLocalFrameOn D.field 1 (fun _ y => imQ (x.1 y)) (fun _ => x.2) V) := by
  have hz : IsSmoothFamily fun _ : ℝ => x := ⟨hx.1.comp contMDiff_snd, hx.2.comp contMDiff_snd⟩
  have hq (t : ℝ) (k : MonopoleFloer.Field D.Slice) (_ : IsSmoothField k) :
      fieldNorm D.frame 0 (fieldDerivative (D.perturbation - fun _ => a) ![k] x) ≤
        0 * fieldNorm D.frame 0 k := by
    have h1 : D.perturbation - (fun _ => a) = fun _ => 0 := by
      rw [ha, sub_self]
      rfl
    rw [h1, fieldDerivative_const_succ, fieldNorm_zero_right, zero_mul]
  obtain ⟨f', h1, h2⟩ := exists_norm_greenOperator_sub_le hz
    (B := .const ℝ (D.limitTerm hx)) (fun _ => rfl) hq hβ hV
  rw [mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at h2
  rw [injective_green hβ (hf.trans h1.symm)]
  exact (congrArg (· f') (greenOperator_neg_sub (D.green β) β (D.limitTerm hx))).trans h2

include hθ hM in
/-- Estimates for test fields give estimates for paths. -/
private theorem norm_compLpL_green_le {c : ℝ} (h : ∀ V, IsTestField univ V →
    pathMean D.frame (fun t y => θ y • V t y) ≤ c * (pathMean D.frame (fun t y =>
      θ y • pathHessian D.isLocalFrameOn D.field 1 (fun _ y => imQ (x.1 y)) (fun _ => x.2) V t y) +
        pathMean D.frame V)) (f : SquarePaths (Completion (SmoothSection D.pairs))) :
    ‖(D.fieldTerm M).compLpL 2 volume (D.green β f)‖ ≤ c * (‖(D.fieldTerm M).compLpL 2 volume
      (greenOperator (-D.green β) (.const ℝ (β - D.limitTerm hx)) f)‖ + ‖D.green β f‖) := by
  refine norm_compLpL_le_of_dense (dense_green hβ) ?_ f
  rintro f ⟨V, hV, hf⟩
  have hL := IsTestField.pathHessian (he := D.isLocalFrameOn) D.contMDiff_field D.field_ne_zero
    (A := fun _ y => imQ (x.1 y)) (φ := fun _ => x.2)
    ((imQCLM.contMDiff.comp hx.1).comp contMDiff_snd) (hx.2.comp contMDiff_snd) hV 1
  exact norm_compLpL_le_of_eq hf (greenOperator_neg_green ha hβ hx hV hf)
    (norm_compLpL_squarePath hθ hM hV) (norm_compLpL_squarePath hθ hM hL) (norm_squarePath hV)
      (h V hV)

end SliceDatum

/-- **The values where the spinor is large.** -/
theorem DataPath.exists_norm_functionTerm_green_le {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] (P : DataPath Y) (hP : ∀ y, P.direction y ⬝ᵥ P.direction y = 1) {S : Set ℝ}
    (hS : IsCompact S) {θ : C(Y, ℝ)} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C ρ₀ : ℝ, ∀ ρ ≥ ρ₀, ∀ s ∈ S, ∀ {β : (P.datum s).ZeroTerm},
      ((P.datum s).line (.const ℝ β)).IsInvertible →
      ∀ {x : MonopoleFloer.Field Y} (hx : IsSmoothField x), (∀ y ∈ tsupport θ, ‖x.2 y‖ ≤ K * ρ ∧
        c * ρ ^ 2 + ∑ k, ‖spinorDeriv (P.isLocalFrameOn s) (P.datum s).field
          (fun _ y => imQ (x.1 y)) (fun _ => x.2) 0 y (unit k)‖ ≤ ‖x.2 y‖ ^ 2) →
      ∀ f, ‖(P.functionTerm θ s).compLpL 2 volume ((P.datum s).green β f)‖ ≤ C / ρ *
        (‖(P.functionTerm θ s).compLpL 2 volume (greenOperator (-(P.datum s).green β)
          (.const ℝ (β - (P.datum s).limitTerm hx)) f)‖ + ‖(P.datum s).green β f‖) := by
  borelize Y
  have hE : IsFrameFamily P.frame := ⟨_, P.isLocalFrameOn 0, P.contMDiff_frame⟩
  have H := exists_pathMean_smul_le hE P.isLocalFrameOn P.contMDiff_direction hP hS hθ K hc
  refine H.imp fun C H => H.imp fun ρ₀ H ρ hρ s hs β hβ x hx h => ?_
  have ha : (P.datum s).perturbation = fun _ => (P.form s, 0) := rfl
  exact SliceDatum.norm_compLpL_green_le (D := P.datum s) hθ (ContinuousMap.smul_one_apply θ) ha hβ
    hx (H ρ hρ s hs (fun y => imQ (x.1 y)) x.2 (imQCLM.contMDiff.comp hx.1) hx.2 h)

end MonopoleKnot

end FurtherProofs
