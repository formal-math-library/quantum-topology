/-
Solutions of linearised equations along curves from solutions up to a set of errors.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLinear
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveNorm
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.NearlySolvable

/-!
# Solvable equations from nearly solvable ones

The linearised equation of a holomorphic curve can be solved up to a small error if this is so up to
a set of conormal spinors, and for these spinors.

## Main result

* `SeibergWitten.VortexSurface.IsNearlySolvable.isSolvable`
-/

open Set SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ],
    ‖h‖ ≤ C * (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))

include hn hn1 hv hvl hv1 hσ hd hc

/-- **Solutions** from solutions up to a set of errors. -/
theorem IsNearlySolvable.isSolvable {Z Z' : Set (ℝ × Y)} (hZ : IsClosed Z ∧ Z ⊆ interior Ω)
    (hZ' : IsClosed Z' ∧ Z' ⊆ interior Ω) {K K' δ δ' : ℝ} (hK : 0 ≤ K ∧ 0 ≤ K' ∧ 0 ≤ δ ∧ 0 ≤ δ')
    {S : Set (ℝ → Y → ℍ[ℝ])} (h : IsNearlySolvable he u v σ P B d foot (curveRegion σ d foot Z)
      (curveRegion σ d foot Z') K δ S)
    (hS : ∀ s ∈ S, IsTestField univ s ∧ (∀ t y, σ t y = 0 → s t y ≠ 0 → (t, y) ∈ Z') ∧
      ∃ η w : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧
        IsTestField (curveRegion σ d foot Z') (spread σ d foot η) ∧
        (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) ∧ IsTestField univ w ∧
        (∀ t y, σ t y = 0 →
          w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) ∧
        curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) ≤ K' ^ 2 ∧
        curveIntegral e σ foot (fun t y => ‖w t y - s t y‖ ^ 2) ≤ δ' ^ 2) :
    IsSolvable he u v σ P B d foot (curveRegion σ d foot Z) (curveRegion σ d foot Z') (K + K')
      (δ + δ') := by
  intro w hw hws hwc
  -- fields on the curve
  let G (f : ℝ → Y → ℍ[ℝ]) : Prop :=
    IsTestField univ f ∧ ∀ t y, σ t y = 0 → f t y ≠ 0 → (t, y) ∈ Z ∪ Z'
  have hGs {f g : ℝ → Y → ℍ[ℝ]} (hf : G f) (hg : G g) : G fun t y => f t y - g t y := by
    refine ⟨hf.1.sub hg.1, fun t y h0 hy => ?_⟩
    by_contra hZ
    refine hy (?_ : f t y - g t y = 0)
    rw [not_imp_comm.1 (hf.2 t y h0) hZ, not_imp_comm.1 (hg.2 t y h0) hZ, sub_zero]
  have hGc {f : ℝ → Y → ℍ[ℝ]} (hf : G f) (c : ℝ) : G fun t y => c • f t y :=
    ⟨hf.1.smul c, fun t y h0 hy => hf.2 t y h0 (right_ne_zero_of_smul hy)⟩
  have hZ₁ : IsClosed (Z ∪ Z') := hZ.1.union hZ'.1
  have hZ₂ : Z ∪ Z' ⊆ Ω := (union_subset hZ.2 hZ'.2).trans interior_subset
  set I := curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2 with hI
  have hZs {f : ℝ → Y → ℍ[ℝ]} {Z : Set (ℝ × Y)}
      (hf : IsTestField (curveRegion σ d foot Z) (spread σ d foot f)) (t : ℝ) (y : Y)
      (h0 : σ t y = 0) (hy : f t y ≠ 0) : (t, y) ∈ Z := by
    refine mem_of_tsupport_spread hd hf.2.2 h0 (subset_tsupport _ ?_)
    show spread σ d foot f t y ≠ 0
    rwa [spread_of_eq_zero hd h0]
  have hwG : G w := ⟨hw, fun t y h0 hy => .inl (hZs hws t y h0 hy)⟩
  have hI0 : 0 ≤ I := hw.isCompactPath.curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hZ₁
    hZ₂ hwG.2
  have hIc : √I ^ 2 = I := Real.sq_sqrt hI0
  set c := √I with hc'
  have hb {f g : ℝ → Y → ℍ[ℝ]} (hf : G f) (hg : G g) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hfa : curveIntegral e σ foot (fun t y => ‖f t y‖ ^ 2) ≤ a ^ 2)
      (hgb : curveIntegral e σ foot (fun t y => ‖g t y‖ ^ 2) ≤ b ^ 2) :
      curveIntegral e σ foot (fun t y => ‖c • (f t y - g t y)‖ ^ 2) ≤ (a + b) ^ 2 * I := by
    have h1 := sqrt_curveIntegral_le_add hn hn1 hv hvl hv1 hσ hd hc hZ₁ hZ₂ hf.1.isCompactPath
      hg.1.isCompactPath (hGs hf hg).1.isCompactPath hf.2 hg.2 fun t y _ => norm_sub_le _ _
    have h2 := h1.trans (add_le_add (Real.sqrt_le_iff.2 ⟨ha, hfa⟩) (Real.sqrt_le_iff.2 ⟨hb, hgb⟩))
    rw [curveIntegral_norm_smul_sq hn hn1 hv hvl hv1 hσ hd hc hZ₁ hZ₂ (hGs hf hg).1.isCompactPath
      (hGs hf hg).2, hIc, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.1 h2).2 hI0
  -- the solution up to an element of `S`
  have hsm (c : ℝ) (f : ℝ → Y → ℍ[ℝ]) : spread σ d foot (fun t y => c • f t y) =
      fun t y => c • spread σ d foot f t y := funext fun t => funext fun y => smul_comm _ _ _
  have hss (f g : ℝ → Y → ℍ[ℝ]) : spread σ d foot (fun t y => f t y - g t y) =
      fun t y => spread σ d foot f t y - spread σ d foot g t y :=
    funext fun t => funext fun y => smul_sub _ _ _
  obtain ⟨s, hs, η, w', h1, h2, h3, h4, h5, h6, h7⟩ := h (fun t y => c⁻¹ • w t y) (hGc hwG _).1
    (hsm _ w ▸ hws.smul _)
    (fun t y h0 a b ha hb => by rw [real_inner_smul_left, hwc t y h0 a b ha hb, mul_zero]) (by
      rw [curveIntegral_norm_smul_sq hn hn1 hv hvl hv1 hσ hd hc hZ₁ hZ₂ hw.isCompactPath hwG.2,
        ← hI, ← hIc, ← mul_pow]
      exact pow_le_one₀ (by positivity) inv_mul_le_one)
  obtain ⟨hs1, hs2, η₁, w₁, h1', h2', h3', h4', h5', h6', h7'⟩ := hS s hs
  have hwZ {η w : ℝ → Y → ℍ[ℝ]} (h2 : IsTestField (curveRegion σ d foot Z') (spread σ d foot η))
      (h5 : ∀ t y, σ t y = 0 →
        w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) (t : ℝ) (y : Y)
      (h0 : σ t y = 0) (hy : w t y ≠ 0) : (t, y) ∈ Z' := by
    by_contra hZ
    refine hy ((h5 t y h0).trans ((curveOperator_congr (η' := fun _ _ => 0) ?_).trans
      curveOperator_zero))
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h =>
      hZ (mem_of_tsupport_spread hd h2.2.2 h0 h)] with p hp
    rw [normalField, hp]
    simp [alphaPart]
  have hηG : G η := ⟨h1, fun t y h0 hy => .inr (hZs h2 t y h0 hy)⟩
  have hηG' : G η₁ := ⟨h1', fun t y h0 hy => .inr (hZs h2' t y h0 hy)⟩
  have hw'G : G w' := ⟨h4, fun t y h0 hy => .inr (hwZ h2 h5 t y h0 hy)⟩
  have hw₁G : G w₁ := ⟨h4', fun t y h0 hy => .inr (hwZ h2' h5' t y h0 hy)⟩
  have hsG : G s := ⟨hs1, fun t y h0 hy => .inr (hs2 t y h0 hy)⟩
  refine ⟨fun t y => c • (η t y - η₁ t y), fun t y => c • (w' t y - w₁ t y),
    (hGc (hGs hηG hηG') c).1, ?_, fun t y => ?_, (hGc (hGs hw'G hw₁G) c).1, fun t y h0 => ?_,
    hb hηG hηG' hK.1 hK.2.1 h6 h6', ?_⟩
  · rw [hsm c fun t y => η t y - η₁ t y, hss]
    exact (h2.sub h2').smul c
  · simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, h3, h3']
  · have h8 : normalField he u v σ d foot (fun t y => c • (η t y - η₁ t y)) = fun t y =>
        c • (normalField he u v σ d foot η t y - normalField he u v σ d foot η₁ t y) :=
      funext fun t => funext fun y =>
        (normalField_smul (η := fun t y => η t y - η₁ t y) c).trans (congrArg _ normalField_sub)
    have h9 := (isTestField_normalField hn hv h2).1.mdifferentiable (by simp) (t, y)
    have h10 := (isTestField_normalField hn hv h2').1.mdifferentiable (by simp) (t, y)
    show c • (w' t y - w₁ t y) = _
    rw [h8, curveOperator_smul (η := fun t y => normalField he u v σ d foot η t y -
      normalField he u v σ d foot η₁ t y) c (h9.sub h10), curveOperator_sub h9 h10, h5 t y h0,
      h5' t y h0]
  · rcases eq_or_ne c 0 with h0 | h0
    · simp only [h0, zero_smul, zero_sub, norm_neg]
      rw [← hI, ← hIc, h0]
      simp
    · have h8 := hb (hGs (hGs hw'G (hGc hwG c⁻¹)) hsG) (hGs hw₁G hsG) hK.2.2.1 hK.2.2.2 h7 h7'
      simp only [sub_sub_sub_cancel_right] at h8
      refine le_of_eq_of_le (congrArg _ (funext fun t => funext fun y => ?_)) h8
      rw [sub_right_comm, smul_sub c _ (c⁻¹ • w t y), smul_inv_smul₀ h0]

end SeibergWitten.VortexSurface
