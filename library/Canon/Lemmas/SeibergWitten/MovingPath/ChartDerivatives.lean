/-
Derivatives in coordinates with bounded derivatives.
-/
import Canon.Lemmas.Analysis.FieldParts
import Canon.Lemmas.SeibergWitten.MovingPath.Barrier
import Canon.Lemmas.SeibergWitten.MovingPath.DerivSize

/-!
# Derivatives in coordinates

In coordinates with bounded derivatives the vectors of the frame have bounded derivatives, and those
of a function are bounded by its derivatives along the time and the frame. The bounds do not depend
on the coordinates.

## Main results

* `SeibergWitten.MovingPath.exists_norm_iteratedFDeriv_boxFrame_le`: the vectors of the frame.
* `SeibergWitten.MovingPath.exists_norm_iteratedFDeriv_chart_le`: functions.
-/

open EmbeddedContact Manifold Metric Set Topology
open SeibergWitten.LargeField FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ} {K : ℝ}
  {V : Set (ℂ × ℂ)} {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}

theorem IsFieldChart.contDiffOn_boxQuaternion (h : IsFieldChart he v K V Φ J) (hV : IsOpen V) :
    ContDiffOn ℝ ∞ (boxQuaternion he Φ) V :=
  ContDiffOn.sum fun i _ => (contDiffOn_boxComponent he hV h.contMDiffOn i).smulRight
    contDiffOn_const

variable (he)

/-- The vectors of the frame have bounded derivatives. -/
theorem exists_norm_iteratedFDeriv_boxFrame_le (K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ v V Φ J, IsOpen V →
    IsFieldChart he v K V Φ J → ∀ p ∈ V, ∀ n ≤ 2, ∀ i,
      ‖iteratedFDeriv ℝ n (boxFrame he Φ i) p‖ ≤ C := by
  have : ProperSpace (ℂ × ℂ →L[ℝ] ℍ[ℝ]) := FiniteDimensional.proper ℝ (ℂ × ℂ →L[ℝ] ℍ[ℝ])
  set S : Set (ℂ × ℂ →L[ℝ] ℍ[ℝ]) := {T | ‖T‖ ≤ K ∧ ∀ x, ‖x‖ ≤ K * ‖T x‖}
  have hS : IsCompact S := by
    refine isCompact_of_isClosed_isBounded ((isClosed_le continuous_norm continuous_const).and ?_)
      (isBounded_iff_forall_norm_le.2 ⟨K, fun T hT => hT.1⟩)
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop)
  have hSi : S ⊆ {T | T.IsInvertible} := fun T hT => by
    have h1 : Function.Injective T := (injective_iff_map_eq_zero _).2 fun x hx =>
      norm_le_zero_iff.1 (by simpa [hx] using hT.2 x)
    have h2 : Function.Surjective T := by
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 h1
      simp [Module.finrank_prod, Quaternion.finrank_eq_four]
    exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.2 h1)
      (LinearMap.range_eq_top.2 h2), rfl⟩
  have hO : IsOpen {T : ℂ × ℂ →L[ℝ] ℍ[ℝ] | T.IsInvertible} := ContinuousLinearEquiv.isOpen
  have hG (i : Option (Fin 3)) : ContDiffOn ℝ ∞
      (fun T : ℂ × ℂ →L[ℝ] ℍ[ℝ] => T.inverse (pathUnit i)) {T | T.IsInvertible} :=
    fun T hT => (hT.contDiffAt_map_inverse.contDiffWithinAt).clm_apply contDiffWithinAt_const
  choose C hC h1 using fun i => FieldParts.exists_norm_iteratedFDeriv_comp_le (D := ℂ × ℂ) hO (hG i)
    hS hSi 2 K
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, fun v V Φ J hV h p hp n hn i => ?_⟩
  refine (h1 i hV (h.contDiffOn_boxQuaternion hV) p hp ⟨?_, h.norm_le p hp⟩
    (h.norm_iteratedFDeriv_le p hp) n hn).trans
      (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ i))
  simpa using h.norm_iteratedFDeriv_le p hp 0 zero_le_two

/-- The derivatives of a function in coordinates. -/
theorem exists_norm_iteratedFDeriv_chart_le (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (K : ℝ) (n : ℕ) (hn : n ≤ 3) : ∃ C, 0 ≤ C ∧ ∀ v V Φ J, IsOpen V → IsFieldChart he v K V Φ J →
      ∀ f : ℝ → Y → W, IsSmoothFunctionFamily f → ∀ p ∈ V, ∀ j ≤ n,
        ‖iteratedFDeriv ℝ j (fun q => f (Φ q).1 (Φ q).2) p‖ ≤
          C * derivSize e n f (Φ p).1 (Φ p).2 := by
  induction n with
  | zero =>
    refine ⟨1, zero_le_one, fun v V Φ J hV h f hf p hp j hj => ?_⟩
    obtain rfl := Nat.le_zero.1 hj
    rw [norm_iteratedFDeriv_zero, one_mul]
    exact norm_le_derivSize _ _ _ _
  | succ n ih =>
    obtain ⟨C, hC, h1⟩ := ih (n.le_succ.trans hn)
    let B (i : Option (Fin 3)) : (ℂ × ℂ →L[ℝ] ℍ[ℝ]) →L[ℝ] W →L[ℝ] ℂ × ℂ →L[ℝ] W :=
      (ContinuousLinearMap.smulRightL ℝ (ℂ × ℂ) W).comp
        (ContinuousLinearMap.compL ℝ (ℂ × ℂ) ℍ[ℝ] ℝ (innerSL ℝ (pathUnit i)))
    refine ⟨max C (∑ i, ‖B i‖ * (2 ^ n * (|K| * C))), le_max_of_le_left hC,
      fun v V Φ J hV h f hf p hp j hj => ?_⟩
    have h0 := derivSize_nonneg (e := e) (n + 1) f (Φ p).1 (Φ p).2
    rcases hj.lt_or_eq with hj | rfl
    · exact (h1 v V Φ J hV h f hf p hp j (Nat.lt_succ_iff.1 hj)).trans (mul_le_mul
        (le_max_left _ _) (derivSize_mono n.le_succ _ _ _) (derivSize_nonneg _ _ _ _)
          (le_max_of_le_left hC))
    have h2 : EqOn (fderiv ℝ fun q => f (Φ q).1 (Φ q).2)
        (fun q => ∑ i, B i (boxQuaternion he Φ q) (pathDeriv e i f (Φ q).1 (Φ q).2)) V := by
      intro q hq
      rw [(hasFDerivAt_comp_box he hf
        ((h.contMDiffOn.contMDiffAt (hV.mem_nhds hq)).mdifferentiableAt (by simp))).fderiv]
      refine Finset.sum_congr rfl fun i _ => ContinuousLinearMap.ext fun x => ?_
      simp [B, ← inner_boxQuaternion, real_inner_comm]
    have hg (i : Option (Fin 3)) := hf.pathDeriv he i
    have hd (i : Option (Fin 3)) : ContDiffOn ℝ ∞
        (fun q => B i (boxQuaternion he Φ q) (pathDeriv e i f (Φ q).1 (Φ q).2)) V :=
      ((B i).contDiff.comp_contDiffOn (h.contDiffOn_boxQuaternion hV)).clm_apply
        (contDiffOn_comp_box (hg i) h.contMDiffOn)
    rw [← norm_iteratedFDeriv_fderiv, ← iteratedFDerivWithin_of_isOpen n hV hp,
      iteratedFDerivWithin_congr h2 hp, iteratedFDerivWithin_fun_sum_apply hV.uniqueDiffOn hp
        fun i _ => ((hd i).of_le (mod_cast le_top)) p hp]
    refine (norm_sum_le _ _).trans (.trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) h0))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine ((B i).norm_iteratedFDerivWithin_le_of_bilinear (h.contDiffOn_boxQuaternion hV)
      (contDiffOn_comp_box (hg i) h.contMDiffOn) hV.uniqueDiffOn hp (mod_cast le_top)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h3 : (2 : ℝ) ^ n = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) := by
      exact_mod_cast (Nat.sum_range_choose n).symm
    rw [h3, mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [iteratedFDerivWithin_of_isOpen j hV hp, iteratedFDerivWithin_of_isOpen (n - j) hV hp,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [mul_assoc]
    exact mul_le_mul ((h.norm_iteratedFDeriv_le p hp j (by omega)).trans (le_abs_self K))
      ((h1 v V Φ J hV h _ (hg i) p hp _ (Nat.sub_le n j)).trans (mul_le_mul_of_nonneg_left
        (derivSize_pathDeriv_le n f i _ _) hC)) (norm_nonneg _) (abs_nonneg K)

end SeibergWitten.MovingPath
