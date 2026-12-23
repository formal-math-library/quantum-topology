/-
The gradient of a function of the norm of the spinor is bounded in Sobolev norms, with its
derivatives.
-/
import Canon.Lemmas.MonopoleFloer.Push.RadialDerivative
import Canon.Lemmas.MonopoleFloer.Push.TimeFactor
import Mathlib.Analysis.Distribution.TemperateGrowth

/-!
# Sobolev norms of radial terms

Let `κ` be a smooth function that vanishes far out.  On bounded sets of paths the gradient
`(0, κ (‖Φ‖²) Φ)` is bounded in every Sobolev norm of positive order on the cylinder, and so are its
derivatives, where one of the directions and the value may be measured in a lower order.

## Main results

* `MonopoleFloer.exists_pathSize_radialTerm_le`: the term.
* `MonopoleFloer.exists_pathSize_slicewiseDerivative_radialTerm_le`: its derivatives.
-/

open scoped Manifold ContDiff Quaternion NNReal
open MeasureTheory Set Manifold FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

namespace MonopoleFloer

variable {κ : ℝ → ℝ} {R : ℝ}

/-- A smooth function of the norm which vanishes far out has bounded derivatives. -/
theorem exists_nnnorm_iteratedFDeriv_comp_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hκ : ContDiff ℝ ∞ κ) (hR : ∀ x, R ≤ x → κ x = 0) (m : ℕ) :
    ∃ C, ∀ v : E, ‖iteratedFDeriv ℝ m (fun v : E => κ (‖v‖ ^ 2)) v‖₊ ≤ C := by
  have hN : (fun v : E => ‖v‖ ^ 2).HasTemperateGrowth := Function.hasTemperateGrowth_norm_sq E
  obtain ⟨k, D, hD, h1⟩ := hN.norm_iteratedFDeriv_le_uniform m
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ i ≤ m, ∀ x ∈ Icc 0 R, ‖iteratedFDeriv ℝ i κ x‖ ≤ C := by
    choose C hC using fun i : ℕ => (isCompact_Icc (a := 0) (b := R)).exists_bound_of_continuousOn
      (hκ.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn
    exact ⟨∑ i ∈ Finset.range (m + 1), |C i|, fun i hi x hx => (hC i x hx).trans
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|)
        (fun i _ => abs_nonneg (C i)) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))⟩
  set M := max 1 (D * (1 + √R) ^ k)
  have h2 (v : E) (hv : ‖v‖ ^ 2 ≤ R) :
      ‖iteratedFDeriv ℝ m (fun v : E => κ (‖v‖ ^ 2)) v‖ ≤ m.factorial * C * M ^ m := by
    refine norm_iteratedFDeriv_comp_le hκ hN.1 (by exact_mod_cast le_top) v
      (fun i hi => hC i hi _ ⟨sq_nonneg _, hv⟩) fun i hi him => ?_
    refine (h1 i him v).trans (le_trans ?_ (le_self_pow₀ (le_max_left _ _) (by lia)))
    refine le_trans ?_ (le_max_right _ _)
    gcongr
    exact Real.le_sqrt_of_sq_le hv
  refine ⟨(m.factorial * C * M ^ m).toNNReal, fun v => ?_⟩
  rcases le_or_gt (‖v‖ ^ 2) R with hv | hv
  · exact NNReal.coe_le_coe.1 ((h2 v hv).trans (Real.le_coe_toNNReal _))
  · have h3 : (fun v : E => κ (‖v‖ ^ 2)) =ᶠ[nhds v] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_norm.pow 2)).mem_nhds hv] with w hw
      exact hR _ (le_of_lt hw)
    rw [(h3.iteratedFDeriv ℝ m).self_of_nhds]
    simp

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {j k : ℕ}
include he

/-- The spinor of a path of fields, as a path of fields. -/
theorem exists_pathSize_spinor_le (k : ℕ) : ∃ A : ℝ≥0, ∀ z : smoothPaths Y,
    IsSmoothFunctionFamily (fun t y => ((0, (z.1 t).2 y) : FieldValue)) ∧
      pathSize e (cylinderMeasure e) Finset.univ k (fun t y => ((0, (z.1 t).2 y) : FieldValue)) ≤
        A * pathSize e (cylinderMeasure e) Finset.univ k fun t => fieldFunction (z.1 t) := by
  let L : FieldValue →L[ℝ] FieldValue := .inr ℝ _ _ ∘L .snd ℝ _ _
  obtain ⟨A, hA⟩ := exists_pathSize_clm_le (ρ := cylinderMeasure e) (D := Finset.univ) he
    (isCompact_singleton (x := (0 : ℝ))) k (B := fun _ _ => L) contMDiff_const
  exact ⟨A, fun z => ⟨(isSmoothFamily_iff.1 z.2).clm_comp L,
    hA 0 rfl _ (isSmoothFamily_iff.1 z.2)⟩⟩

/-- **The term is bounded** on bounded sets of paths. -/
theorem exists_pathSize_radialTerm_le (hκ : ContDiff ℝ ∞ κ) (hR : ∀ x, R ≤ x → κ x = 0)
    (hk : 1 ≤ k) (B : ℝ≥0) : ∃ C : ℝ≥0, ∀ z : smoothPaths Y,
      pathSize e (cylinderMeasure e) Finset.univ k (fun t => fieldFunction (z.1 t)) ≤ B →
      pathSize e (cylinderMeasure e) Finset.univ k
        (fun t => fieldFunction (radialTerm e κ (z.1 t))) ≤ C := by
  obtain ⟨A, hA⟩ := exists_pathSize_spinor_le he k
  obtain ⟨C₁, h₁⟩ := exists_pathSize_time_smul_le (V := FieldValue) he (le_refl k) (le_refl k)
    (by lia)
  obtain ⟨C₂, h₂⟩ := exists_curveSize_iteratedFDeriv_le (V := FrameFields he ℍ[ℝ])
    (hκ.comp (contDiff_norm_sq ℝ)) (exists_nnnorm_iteratedFDeriv_comp_norm_sq_le hκ hR)
    (le_refl k) B (m := 0) Fin.elim0 (fun i => i.elim0) fun i => i.elim0
  refine ⟨C₁ * (C₂ * (A * B)), fun z hz => ?_⟩
  obtain ⟨h3, h4⟩ := hA z
  have h5 := h₂ (fun t => spinorAt he t z) Fin.elim0 (contDiff_spinorAt he z) (fun i => i.elim0)
    ((curveSize_spinorAt_le he z k).trans hz)
  have h6 := h₁ (fun t => κ (‖spinorAt he t z‖ ^ 2)) _
    (hκ.comp ((contDiff_spinorAt he z).norm_sq ℝ)) h3
  have h7 : (fun t => fieldFunction (radialTerm e κ (z.1 t))) = fun t y =>
      κ (‖spinorAt he t z‖ ^ 2) • ((0, (z.1 t).2 y) : FieldValue) := by
    funext t y
    rw [radialTerm_eq he]
    exact Prod.ext (smul_zero _).symm rfl
  simp only [iteratedFDeriv_zero_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h5
  rw [h7]
  refine h6.trans ?_
  push_cast
  exact mul_le_mul' le_rfl (mul_le_mul' h5 (h4.trans (mul_le_mul' le_rfl hz)))

/-- **The derivatives of the term are bounded** on bounded sets of paths. -/
theorem exists_pathSize_slicewiseDerivative_radialTerm_le (hκ : ContDiff ℝ ∞ κ)
    (hR : ∀ x, R ≤ x → κ x = 0) (hjk : j ≤ k) (hk : 1 ≤ k) (B : ℝ≥0) {m : ℕ} (i₀ : Fin (m + 1)) :
    ∃ C : ℝ≥0, ∀ (z : smoothPaths Y) (h : Fin (m + 1) → smoothPaths Y),
      pathSize e (cylinderMeasure e) Finset.univ k (fun t => fieldFunction (z.1 t)) ≤ B →
      pathSize e (cylinderMeasure e) Finset.univ j (fun t => fieldFunction
        (slicewiseDerivative (radialTerm e κ) (fun i => (h i).1) z.1 t)) ≤
        C * ∏ i, pathSize e (cylinderMeasure e) Finset.univ (if i = i₀ then j else k)
          fun t => fieldFunction ((h i).1 t) := by
  have hG : ContDiff ℝ ∞ fun v : FrameFields he ℍ[ℝ] => κ (‖v‖ ^ 2) :=
    hκ.comp (contDiff_norm_sq ℝ)
  have hb := exists_nnnorm_iteratedFDeriv_comp_norm_sq_le (E := FrameFields he ℍ[ℝ]) hκ hR
  set D := pathSize e (cylinderMeasure e) Finset.univ (V := FieldValue)
  -- the order of a direction and that of its factor
  let o (i : Fin (m + 1)) : ℕ := if i = i₀ then j else k
  let o' (i : Fin (m + 1)) : ℕ := if i = i₀ then k else j
  choose A hA using exists_pathSize_spinor_le he
  choose C₁ h₁ using fun i => exists_pathSize_time_smul_le (V := FieldValue) he (j := j)
    (p := o' i) (q := o i) (by dsimp only [o']; split_ifs <;> lia)
    (by dsimp only [o]; split_ifs <;> lia) (by dsimp only [o, o']; split_ifs <;> lia)
  have ho (i : Fin (m + 1)) (hi : o i = 0) : i = i₀ := by
    by_contra h
    simp only [o, h, if_false] at hi
    lia
  choose C₂ h₂ using fun i => exists_curveSize_iteratedFDeriv_le (j := o' i) (k := k) hG hb
    (by dsimp only [o']; split_ifs <;> lia) B (fun l => o (i.succAbove l))
    (fun l => by
      rcases eq_or_ne i i₀ with rfl | hi
      · simp only [o, o', if_true, Fin.succAbove_ne, if_false, le_refl]
      · simp only [o, o', hi, if_false]
        split_ifs <;> lia)
    fun l l' hl hl' => Fin.succAbove_right_injective ((ho _ hl).trans (ho _ hl').symm)
  obtain ⟨C₃, h₃⟩ := exists_pathSize_time_smul_le (V := FieldValue) he (j := j) (p := j) (q := k)
    le_rfl hjk (by lia)
  obtain ⟨C₄, h₄⟩ := exists_curveSize_iteratedFDeriv_le (j := j) (k := k) hG hb hjk B o
    (fun i => by dsimp only [o]; split_ifs <;> lia) fun i l hi hl => (ho i hi).trans (ho l hl).symm
  refine ⟨2 * (2 ^ (m + 1) * ∑ i, C₁ i * (C₂ i * A (o i)) + C₃ * (C₄ * (A k * B))),
    fun z h hz => ?_⟩
  set S : Fin (m + 1) → ENNReal := fun i => D (o i) fun t => fieldFunction ((h i).1 t)
  have hc := contDiff_spinorAt he
  have hz' := (curveSize_spinorAt_le he z k).trans hz
  have hS (i : Fin (m + 1)) : curveSize (o i) (fun t => spinorAt he t (h i)) ≤ S i :=
    curveSize_spinorAt_le he (h i) (o i)
  -- the products with the directions
  have h5 (i : Fin (m + 1)) : D j (fun t y => (iteratedFDeriv ℝ m (fun v => κ (‖v‖ ^ 2))
      (spinorAt he t z) fun l => spinorAt he t (h (i.succAbove l))) •
        ((0, ((h i).1 t).2 y) : FieldValue)) ≤ C₁ i * (C₂ i * A (o i)) * ∏ i, S i := by
    refine (h₁ i _ _ (contDiff_iteratedFDeriv_curve hG (hc z) fun l => hc _)
      (hA (o i) (h i)).1).trans ?_
    rw [Fin.prod_univ_succAbove S i]
    refine (mul_le_mul' le_rfl (mul_le_mul' ((h₂ i _ _ (hc z) (fun l => hc _) hz').trans
      (mul_le_mul' le_rfl (Finset.prod_le_prod' fun l _ => hS _))) (hA (o i) (h i)).2)).trans_eq ?_
    ring
  -- the product with the spinor
  have h6 : D j (fun t y => (iteratedFDeriv ℝ (m + 1) (fun v => κ (‖v‖ ^ 2))
      (spinorAt he t z) fun i => spinorAt he t (h i)) • ((0, (z.1 t).2 y) : FieldValue)) ≤
        C₃ * (C₄ * (A k * B)) * ∏ i, S i := by
    refine (h₃ _ _ (contDiff_iteratedFDeriv_curve hG (hc z) fun l => hc _) (hA k z).1).trans ?_
    refine (mul_le_mul' le_rfl (mul_le_mul' ((h₄ _ _ (hc z) (fun l => hc _) hz').trans
      (mul_le_mul' le_rfl (Finset.prod_le_prod' fun l _ => hS _)))
        ((hA k z).2.trans (mul_le_mul' le_rfl hz)))).trans_eq ?_
    ring
  have h7 : (fun t => fieldFunction
      (slicewiseDerivative (radialTerm e κ) (fun i => (h i).1) z.1 t)) = fun t y =>
        (∑ i, (iteratedFDeriv ℝ m (fun v => κ (‖v‖ ^ 2)) (spinorAt he t z) fun l =>
          spinorAt he t (h (i.succAbove l))) • ((0, ((h i).1 t).2 y) : FieldValue)) +
            (iteratedFDeriv ℝ (m + 1) (fun v => κ (‖v‖ ^ 2)) (spinorAt he t z) fun i =>
              spinorAt he t (h i)) • ((0, (z.1 t).2 y) : FieldValue) := by
    funext t y
    rw [slicewiseDerivative, fieldDerivative_radialTerm he hκ]
    exact Prod.ext (by simp [fieldFunction, Prod.fst_sum])
      (by simp [fieldFunction, Prod.snd_sum, Finset.sum_apply])
  have hs {n : ℕ} (a : Fin n → smoothPaths Y) (w : smoothPaths Y) :
      IsSmoothFunctionFamily fun t y => (iteratedFDeriv ℝ n (fun v => κ (‖v‖ ^ 2))
        (spinorAt he t z) fun l => spinorAt he t (a l)) • ((0, (w.1 t).2 y) : FieldValue) :=
    IsSmoothFunctionFamily.smul ((contDiff_iteratedFDeriv_curve hG (hc z) fun l =>
      hc (a l)).contMDiff.comp contMDiff_fst) (hA 0 w).1
  have hs' (i : Fin (m + 1)) := hs (fun l => h (i.succAbove l)) (h i)
  rw [h7]
  refine (pathSize_add_le he j (.sum hs') (hs h z)).trans ?_
  push_cast
  rw [mul_assoc, add_mul]
  refine mul_le_mul' le_rfl (add_le_add ((pathSize_sum_le he _ j hs').trans ?_) h6)
  rw [Finset.card_univ, Fintype.card_fin, mul_assoc, Finset.sum_mul]
  exact mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => h5 i)

end MonopoleFloer
