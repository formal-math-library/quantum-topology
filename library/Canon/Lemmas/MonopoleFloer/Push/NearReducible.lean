/-
Near a reducible pair the spinor part of the monopole gradient is close to the Dirac operator.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Dirac
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldDistance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Displacement
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Expansion
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair

/-!
# The gradient near a reducible pair

A tame perturbation is strictly differentiable in the Sobolev norms.  As the spinor part of the
gradient vanishes at all reducible pairs, near one of them it is the perturbed Dirac operator there,
up to a small multiple of the spinor.

## Main results

* `MonopoleFloer.exists_fieldNorm_add_sub_le`: tame perturbations are strictly differentiable.
* `MonopoleFloer.exists_fieldNorm_sub_reducibleDirac_le`: the gradient near a reducible pair.
-/

open scoped Manifold ContDiff
open Set FurtherProofs.MonopoleKnot
open SeibergWitten (direction contMDiff_direction imQ)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {x : Field Y} {k : ℕ}

/-- **A tame perturbation is strictly differentiable** in the Sobolev norms. -/
theorem exists_fieldNorm_add_sub_le (hq : IsTame he u q) (hx : IsSmoothField x) (hk : 2 ≤ k)
    {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∀ y h, IsSmoothField y → IsSmoothField h →
      fieldNorm e k (y - x) ≤ ε → fieldNorm e k h ≤ ε →
        fieldNorm e k (q (y + h) - q y - fieldDerivative q ![h] x) ≤ η * fieldNorm e k h := by
  obtain ⟨ε, hε, H⟩ := exists_near_of_extendsContinuously he
    (hq.derivative_sobolev k hk k le_rfl 0) hx hη
  refine ⟨ε / 2, half_pos hε, fun y h hy hh hyx hhε => ?_⟩
  set D := fieldDerivative q ![h] x
  have hD : IsSmoothField D := isSmoothField_fieldDerivative hq.isSmoothMap hx hh
  set z : ℝ → Field Y := fun s => q (y + s • h)
  set w : ℝ → Field Y := fun s => s • D
  have hz : IsSmoothFamily z := hq.isSmoothMap.isSmoothFamily (isSmoothFamily_add_smul hy hh)
  have hw : IsSmoothFamily w := isSmoothFamily_smul (isSmoothFamily_const hD) contDiff_id
  have h1 (s : ℝ) : timeDeriv 1 (z + (-1 : ℝ) • w) s =
      fieldDerivative q ![h] (y + s • h) - D := by
    have h2 : timeDeriv 1 z s = fieldDerivative q ![h] (y + s • h) := by
      have h3 := timeDeriv_shift z s 0
      rw [zero_add, timeDeriv_one] at h3
      rw [← h3]
      simp only [z, add_smul, ← add_assoc, add_right_comm y]
      rfl
    have h3 : timeDeriv 1 w s = D := by
      rw [timeDeriv_one]
      exact Prod.ext
        (funext fun p => ((hasDerivAt_id s).smul_const (D.1 p)).deriv.trans (one_smul _ _))
        (funext fun p => ((hasDerivAt_id s).smul_const (D.2 p)).deriv.trans (one_smul _ _))
    rw [timeDeriv_add_smul 1 hz hw, h2, h3, neg_one_smul, sub_eq_add_neg]
  have h2 := fieldNorm_sub_le_integral_timeDeriv he k (z := z + (-1 : ℝ) • w)
    (isSmoothFamily_add hz (isSmoothFamily_smul hw (contDiff_const (c := (-1 : ℝ))))) zero_le_one
  have h3 : (z + (-1 : ℝ) • w) 1 - (z + (-1 : ℝ) • w) 0 = q (y + h) - q y - D := by
    simp only [z, w, Pi.add_apply, Pi.smul_apply, one_smul, zero_smul, add_zero]
    module
  rw [h3] at h2
  have h4 (s : ℝ) (hs : s ∈ uIoc (0 : ℝ) 1) :
      ‖fieldNorm e k (timeDeriv 1 (z + (-1 : ℝ) • w) s)‖ ≤ η * fieldNorm e k h := by
    rw [uIoc_of_le zero_le_one] at hs
    have h5 := H (y + s • h) (isSmoothField_add_smul hy hh s) ?_ ![h] (Fin.forall_fin_one.2 hh)
    · rw [h1, Real.norm_of_nonneg (show 0 ≤ fieldNorm e k _ from Real.sqrt_nonneg _)]
      rw [pathNormNat_const] at h5
      refine h5.trans_eq ?_
      simp [pathNormNat_const]
    · rw [add_sub_right_comm]
      refine (fieldNorm_add_le he k ⟨hy.1.sub hx.1, hy.2.sub hx.2⟩
        (isSmoothField_smul hh s)).trans ?_
      rw [fieldNorm_smul he k hh, abs_of_pos hs.1]
      nlinarith [hs.2, show 0 ≤ fieldNorm e k h from Real.sqrt_nonneg _]
  refine h2.trans ((le_abs_self _).trans ?_)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const h4

omit [T2Space Y] in
/-- The norm of the spinor is at most that of the pair. -/
theorem fieldNorm_snd_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hx : IsSmoothField x) : fieldNorm e k (0, x.2) ≤ fieldNorm e k x := by
  simpa using fieldNorm_scale_le he 1 hx le_rfl

/-- A small change of the connection changes the Dirac operator by a small multiple of the
spinor. -/
private theorem exists_fieldNorm_quadraticPart_snd_le [ConnectedSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hk : 2 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ h : Field Y, IsSmoothField h → fieldNorm e k h ≤ ε →
      fieldNorm e k (0, (quadraticPart he u h).2) ≤ η * fieldNorm e k (0, h.2) := by
  obtain ⟨C, hC0, hC⟩ := exists_fieldNorm_quadraticPart_le (he := he) hn hk
  refine ⟨η / (4 * (C + 1)), by positivity, fun h hh hhε => ?_⟩
  set ε := η / (4 * (C + 1)) with hε
  have hφ : IsSmoothField ((0, h.2) : Field Y) := ⟨contMDiff_const, hh.2⟩
  set B := fieldNorm e k (0, h.2)
  have hBε : B ≤ ε := (fieldNorm_snd_le he hh).trans hhε
  obtain hB | hB := (show 0 ≤ B from Real.sqrt_nonneg _).eq_or_lt
  · have h1 : ((0, h.2) : Field Y) = 0 := eq_of_fieldNorm_sub_le_zero he hφ
      ⟨contMDiff_const, contMDiff_const⟩ (k := k) (by rw [sub_zero]; exact hB.ge)
    have h2 : ((0, (quadraticPart he u h).2) : Field Y) = (0, h.2) := by
      have h3 : h.2 = 0 := congrArg Prod.snd h1
      simp [quadraticPart, h3]
      rfl
    rw [h2, ← hB, mul_zero]
    exact hB.ge
  · have h1 : ((0, (quadraticPart he u (h + (ε / B - 1) • (0, h.2))).2) : Field Y) =
        (ε / B) • (0, (quadraticPart he u h).2) := by
      refine Prod.ext (by simp) (funext fun y => ?_)
      simp only [quadraticPart, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_zero, add_zero, add_mul, mul_add,
        smul_mul_assoc, mul_smul_comm, Fin.sum_univ_three]
      module
    have hh' : IsSmoothField (h + (ε / B - 1) • (0, h.2)) :=
      ⟨hh.1.add (isSmoothField_smul hφ _).1, hh.2.add (isSmoothField_smul hφ _).2⟩
    obtain ⟨h2, h3⟩ := hC _ hh'
    have h4 := (fieldNorm_snd_le he h2).trans h3
    rw [h1, fieldNorm_smul he k (x := (0, (quadraticPart he u h).2))
      ⟨contMDiff_const, (hC _ hh).1.2⟩, abs_of_pos (by positivity)] at h4
    have h5 := fieldNorm_add_le he k hh (isSmoothField_smul hφ (ε / B - 1))
    have h6 : (ε / B - 1) * B = ε - B := by field_simp
    rw [fieldNorm_smul he k hφ, abs_of_nonneg (sub_nonneg.2 ((one_le_div hB).2 hBε)), h6] at h5
    have h7 : C * fieldNorm e k (h + (ε / B - 1) • (0, h.2)) ^ 2 ≤ C * (2 * ε) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (show 0 ≤ fieldNorm e k _ from Real.sqrt_nonneg _) (by linarith) 2) hC0
    have h8 := h4.trans h7
    rw [div_mul_eq_mul_div, div_le_iff₀ hB] at h8
    have h9 : 4 * (C + 1) * ε = η := by simp only [hε]; field_simp
    refine le_of_mul_le_mul_left (h8.trans ?_) (hB.trans_le hBε)
    rw [← h9]
    nlinarith [mul_nonneg (sq_nonneg ε) hB.le]

/-- **Near a reducible pair** the spinor part of the gradient is the Dirac operator at the pair, up
to a small multiple of the spinor. -/
theorem exists_fieldNorm_sub_reducibleDirac_le [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hk : 2 ≤ k) {η : ℝ}
    (hη : 0 < η) : ∃ ε > 0, ∀ x, IsSmoothField x → fieldNorm e k (x - (a, 0)) ≤ ε →
      fieldNorm e k (0, (gradient he u q x).2 - reducibleDirac he u q a x.2) ≤
        η * fieldNorm e k (0, x.2) := by
  have hn := contMDiff_direction he u hu hu0
  have ha' : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  obtain ⟨ε₁, hε₁, h1⟩ := exists_fieldNorm_quadraticPart_snd_le (he := he) hn hk (half_pos hη)
  obtain ⟨ε₂, hε₂, h2⟩ := exists_fieldNorm_add_sub_le hq ha' hk (half_pos hη)
  refine ⟨min ε₁ (ε₂ / 2), lt_min hε₁ (half_pos hε₂), fun x hx hxε => ?_⟩
  have hxa : IsSmoothField (x - (a, 0)) := ⟨hx.1.sub ha'.1, hx.2.sub ha'.2⟩
  have hb : IsSmoothField ((x.1, 0) : Field Y) := ⟨hx.1, contMDiff_const⟩
  have hφ : IsSmoothField ((0, x.2) : Field Y) := ⟨contMDiff_const, hx.2⟩
  have h3 := h1 _ hxa (hxε.trans (min_le_left _ _))
  have h4 : fieldNorm e k (0, x.2) ≤ ε₂ / 2 := by
    simpa using (fieldNorm_snd_le he hxa).trans (hxε.trans (min_le_right _ _))
  have h5 := h2 (x.1, 0) (0, x.2) hb hφ (by
    have h6 := fieldNorm_add_le he k hxa (isSmoothField_smul hφ (-1))
    rw [fieldNorm_smul he k hφ, abs_neg, abs_one, one_mul] at h6
    refine (le_of_eq ?_).trans (h6.trans (show _ ≤ ε₂ by
      linarith [hxε.trans (min_le_right _ _)]))
    exact congrArg (fieldNorm e k) (Prod.ext (by simp) (by simp))) (h4.trans (by linarith))
  set R := q ((x.1, 0) + (0, x.2)) - q (x.1, 0) - fieldDerivative q ![((0, x.2) : Field Y)] (a, 0)
    with hR
  have h6 : (gradient he u q x).2 - reducibleDirac he u q a x.2 =
      (quadraticPart he u (x - (a, 0))).2 + R.2 := by
    funext y
    have h7 : (q (x.1, 0)).2 y = 0 := congrFun (apply_snd_eq_zero hq hu0 hn hx.1) y
    have h8 : diracOperator he u x.1 x.2 y - diracOperator he u a x.2 y =
        (quadraticPart he u (x - (a, 0))).2 y := by
      simp only [diracOperator, SeibergWitten.dirac, SeibergWitten.clifford,
        SeibergWitten.spinorDeriv, quadraticPart, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
        Pi.zero_apply, Fin.sum_univ_three, sub_zero, mul_sub, mul_smul_comm]
      module
    have h9 : (fieldDerivative q ![((0, x.2) : Field Y)] (a, 0)).2 y =
        deriv (fun s : ℝ => (q (a, s • x.2)).2 y) 0 := by
      have h10 (s : ℝ) : ((a, 0) : Field Y) + s • (0, x.2) = (a, s • x.2) := by simp
      simp only [← h10]
      rfl
    have h10 : ((x.1, 0) + (0, x.2) : Field Y) = x := Prod.ext (add_zero _) (zero_add _)
    simp only [gradient, reducibleDirac, hR, Pi.sub_apply, Pi.add_apply, Prod.snd_sub, h7, h9, h10,
      ← h8]
    abel
  have h7 : IsSmoothField R := by
    have h8 := isSmoothField_apply hq.smooth (x := (x.1, 0) + (0, x.2))
      ⟨hb.1.add hφ.1, hb.2.add hφ.2⟩
    have h9 := isSmoothField_apply hq.smooth hb
    have h10 := isSmoothField_fieldDerivative hq.isSmoothMap ha' hφ
    exact ⟨(h8.1.sub h9.1).sub h10.1, (h8.2.sub h9.2).sub h10.2⟩
  have h8 := fieldNorm_add_le he k (x := (0, (quadraticPart he u (x - (a, 0))).2)) (y := (0, R.2))
    ⟨contMDiff_const, (isSmoothField_quadraticPart he u hu hu0 hxa).2⟩ ⟨contMDiff_const, h7.2⟩
  rw [Prod.mk_add_mk, add_zero, ← h6] at h8
  have h9 := fieldNorm_snd_le (k := k) he h7
  simp only [Prod.snd_sub, sub_zero] at h3
  linarith

end MonopoleFloer
