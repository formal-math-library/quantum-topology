/-
Flows across a sheet and along its rim.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FunctionChart
import Canon.KnotFloer.Proofs.Fibred.SlabFlows

/-!
# Flows at a sheet

Let `φ` cut out a sheet of a piece, and let `k` be a function that is positive near it.  A flow
raises `im φ * k` at unit speed near the sheet and keeps the edge, and there the sutures.  Another
flow keeps the rim of the sheet near the sutures and crosses them at unit speed.

## Main results

* `Links5.SuturedCut.exists_crossFlow`
* `Links5.SuturedCut.exists_rimFlow`
-/

open scoped Manifold ContDiff
open Set Function Filter Topology Canon Canon.Sutured

noncomputable section

namespace Links5.SuturedCut

/-- On a compact set a continuous function is small only near the points where it is not
positive. -/
theorem exists_pos_forall_mem {X : Type*} [TopologicalSpace X] {C O : Set X} (hC : IsCompact C)
    (hO : IsOpen O) {f : X → ℝ} (hf : Continuous f) (h : ∀ x ∈ C, f x ≤ 0 → x ∈ O) :
    ∃ κ > 0, ∀ x ∈ C, f x ≤ κ → x ∈ O := by
  obtain ⟨a, ha, hle⟩ := (hC.diff hO).exists_forall_le' hf.continuousOn (a := 0)
    fun x hx => not_le.1 fun h0 => hx.2 (h x hx.1 h0)
  exact ⟨a / 2, half_pos ha, fun x hx hfx => by_contra fun hxO => by linarith [hle x ⟨hx, hxO⟩]⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- The set where the differential of a smooth map is onto is open. -/
theorem isOpen_surjective_mfderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {G : N → V} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G) :
    IsOpen {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x)} :=
  isOpen_iff_eventually.2 fun _ hx => eventually_surjective_mfderiv hG hx

omit [IsManifold (𝓡 3) ∞ N] in
/-- The differential of a product at a zero of the first factor. -/
theorem mfderiv_mul_apply_of_eq_zero {v k : N → ℝ} {x : N}
    (hv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) v x) (hk : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x)
    (hv0 : v x = 0) (w : TangentSpace (𝓡 3) x) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => v y * k y) x w) =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x w) * k x := by
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x
  refine (DFunLike.congr_fun (hv.hasMFDerivAt.mul hk.hasMFDerivAt).mfderiv w).trans ?_
  show (v x • B + k x • A) w = A w * k x
  rw [hv0, zero_smul, zero_add]
  exact mul_comm (k x) (A w)

variable [T2Space N] [SigmaCompactSpace N]

/-- A flow whose field near the sheet raises the product of the imaginary part with a function at
unit speed and keeps the height where that is small, and the suture function where both are. -/
theorem exists_crossField (hφ : P.IsSheet φ) {k : N → ℝ} (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hk0 : ∀ x ∈ P.sheet φ, k x ≠ 0) :
    ∃ (Φ : ℝ → N → N) (X : N → EuclideanSpace ℝ (Fin 3)) (κ : ℝ) (V : Set N), IsFlowOf Φ X ∧
      0 < κ ∧ IsOpen V ∧ P.sheet φ ⊆ V ∧ ∀ y ∈ V,
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im * k z) y (X y) = (1 : ℝ) ∧
          (|P.height y| < κ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y (X y) = (0 : ℝ) ∧
            (|P.sign y| < κ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign y (X y) = (0 : ℝ))) := by
  have hh := P.isCompactSide.contMDiff
  have hσ := P.contMDiff_sign
  have hv := hφ.contMDiff_im
  set u : N → ℝ := fun z => (φ z).im * k z
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := hv.mul hk
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y := fun hf y => (hf y).mdifferentiableAt (by simp)
  have hS : IsCompact (P.sheet φ) :=
    P.isCompactSide.isCompact.inter_right (isClosed_eq hφ.contMDiff.continuous continuous_const)
  have hdu : ∀ x ∈ P.sheet φ, ∀ w, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x w) =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) x w) * k x := fun x hx w =>
    mfderiv_mul_apply_of_eq_zero (hd hv x) (hd hk x) (by simp [hx.2]) w
  obtain ⟨κ₁, hκ₁, hA⟩ := exists_pos_forall_mem hS (isOpen_surjective_mfderiv (hh.prodMk_space hu))
    hh.continuous fun x hx h0 => by
      intro z
      obtain ⟨a, b⟩ := (z : ℝ × ℝ)
      obtain ⟨w, hw⟩ := hφ.transverse x (le_antisymm h0 hx.1) hx.2 (a, b / k x)
      have hw' := Prod.ext_iff.1 ((mfderiv_pair_apply (hd hh x) (hd hv x) w).symm.trans hw)
      refine ⟨w, (mfderiv_pair_apply (hd hh x) (hd hu x) w).trans (Prod.ext hw'.1 ?_)⟩
      exact (hdu x hx w).trans ((congrArg (· * k x) hw'.2).trans (div_mul_cancel₀ b (hk0 x hx)))
  obtain ⟨κ₂, hκ₂, hB⟩ := exists_pos_forall_mem hS
    (isOpen_surjective_mfderiv (hh.prodMk_space (hσ.prodMk_space hu)))
    (hh.continuous.max hσ.continuous.abs) fun x hx h0 => by
      intro z
      obtain ⟨a, b, c⟩ := (z : ℝ × ℝ × ℝ)
      obtain ⟨w, hw⟩ := hφ.transverse_sutures x (le_antisymm ((le_max_left _ _).trans h0) hx.1)
        (abs_nonpos_iff.1 ((le_max_right _ _).trans h0)) hx.2 (a, b, c / k x)
      have hw' := Prod.ext_iff.1 ((mfderiv_pair_apply (hd hh x)
        ((hσ.prodMk_space hv x).mdifferentiableAt (by simp)) w).symm.trans hw)
      have hw'' := Prod.ext_iff.1 ((mfderiv_pair_apply (hd hσ x) (hd hv x) w).symm.trans hw'.2)
      refine ⟨w, (mfderiv_pair_apply (hd hh x)
        ((hσ.prodMk_space hu x).mdifferentiableAt (by simp)) w).trans (Prod.ext hw'.1
          ((mfderiv_pair_apply (hd hσ x) (hd hu x) w).trans (Prod.ext hw''.1 ?_)))⟩
      exact (hdu x hx w).trans ((congrArg (· * k x) hw''.2).trans (div_mul_cancel₀ c (hk0 x hx)))
  set κ := min κ₁ κ₂
  let Q : (y : N) → Set (TangentSpace (𝓡 3) y) := fun y =>
    {w | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y w = (1 : ℝ) ∧
      (|P.height y| < κ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y w = (0 : ℝ) ∧
        (|P.sign y| < κ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign y w = (0 : ℝ)))}
  have hQ : ∀ y, Convex ℝ (Q y) := by
    intro y v hv w hw s t _ _ hst
    have key : ∀ {f : N → ℝ} {e : ℝ}, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y v = e →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y w = e →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (s • v + t • w) = e := fun {f e} h1 h2 => by
      rw [map_add, map_smul, map_smul, h1, h2]
      exact (add_smul s t e).symm.trans (by rw [hst, one_smul])
    exact ⟨key hv.1 hw.1, fun h => ⟨key (hv.2 h).1 (hw.2 h).1,
      fun h' => key ((hv.2 h).2 h') ((hw.2 h).2 h')⟩⟩
  obtain ⟨Φ, X, V, hΦ, hV, hSV, hX⟩ := exists_flow_mem_of_local hS Q hQ fun x hx => by
    by_cases hxh : P.height x ≤ κ
    swap
    · have hreg : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x) :=
        LinearMap.surjective (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x).toLinearMap) fun h => hφ.regular x hx.1 hx.2 <|
            ContinuousLinearMap.ext fun w => (mul_eq_zero.1
              ((hdu x hx w).symm.trans (LinearMap.congr_fun h w))).resolve_right (hk0 x hx)
      obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        hu.contMDiffOn (mem_univ x) hreg (1 : ℝ)
      exact ⟨U ∩ {y | κ < P.height y}, Y, hU.inter (isOpen_lt continuous_const hh.continuous),
        ⟨hxU, not_le.1 hxh⟩, hY.mono inter_subset_left, fun y hy =>
          ⟨hYv y hy.1, fun h => absurd (hy.2.trans_le (le_abs_self _)) h.not_gt⟩⟩
    by_cases hxs : |P.sign x| ≤ κ
    · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        (hh.prodMk_space (hσ.prodMk_space hu)).contMDiffOn (mem_univ x)
        (hB x hx (max_le (hxh.trans (min_le_right _ _)) (hxs.trans (min_le_right _ _))))
        ((0 : ℝ), (0 : ℝ), (1 : ℝ))
      refine ⟨U, Y, hU, hxU, hY, fun y hy => ?_⟩
      have h := Prod.ext_iff.1 ((mfderiv_pair_apply (hd hh y)
        ((hσ.prodMk_space hu y).mdifferentiableAt (by simp)) (Y y)).symm.trans (hYv y hy))
      have h' := Prod.ext_iff.1 ((mfderiv_pair_apply (hd hσ y) (hd hu y) (Y y)).symm.trans h.2)
      exact ⟨h'.2, fun _ => ⟨h.1, fun _ => h'.1⟩⟩
    · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        (hh.prodMk_space hu).contMDiffOn (mem_univ x) (hA x hx (hxh.trans (min_le_left _ _)))
        ((0 : ℝ), (1 : ℝ))
      refine ⟨U ∩ {y | κ < |P.sign y|}, Y,
        hU.inter (isOpen_lt continuous_const hσ.continuous.abs), ⟨hxU, not_le.1 hxs⟩,
        hY.mono inter_subset_left, fun y hy => ?_⟩
      have h := Prod.ext_iff.1 ((mfderiv_pair_apply (hd hh y) (hd hu y) (Y y)).symm.trans
        (hYv y hy.1))
      exact ⟨h.2, fun _ => ⟨h.1, fun h' => absurd hy.2 h'.not_gt⟩⟩
  exact ⟨Φ, X, κ, V, hΦ, lt_min hκ₁ hκ₂, hV, hSV, hX⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The part of the piece where the value is near one is compact. -/
theorem isCompact_nearSheet (hφ : P.IsSheet φ) :
    IsCompact {x | 0 ≤ P.height x ∧ 0 < (φ x).re ∧ |(φ x).im| ≤ 1 / 2} := by
  have hre : Continuous fun z => (φ z).re := Complex.continuous_re.comp hφ.contMDiff.continuous
  have h : {x | 0 ≤ P.height x ∧ 0 < (φ x).re ∧ |(φ x).im| ≤ 1 / 2} =
      P.side ∩ {x | 0 ≤ (φ x).re ∧ |(φ x).im| ≤ 1 / 2} := by
    refine Set.ext fun x => ⟨fun h => ⟨h.1, h.2.1.le, h.2.2⟩, fun h => ⟨h.1, ?_, h.2.2⟩⟩
    refine h.2.1.lt_of_ne fun h0 => ?_
    have h2 : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one x h.1, one_pow]
    rw [← h0] at h2
    nlinarith [h.2.2, abs_mul_abs_self (φ x).im, abs_nonneg (φ x).im]
  rw [h]
  exact P.isCompactSide.isCompact.inter_right ((isClosed_le continuous_const hre).inter
    (isClosed_le hφ.contMDiff_im.continuous.abs continuous_const))

/-- **A flow across the sheet.**  For short times it raises the product of the imaginary part with
a positive function at unit speed, keeps the edge and the piece, and on the edge it keeps small
values of the suture function. -/
theorem exists_crossFlow (hφ : P.IsSheet φ) {k : N → ℝ} (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hk0 : ∀ x, 0 ≤ P.height x → 0 < (φ x).re → |(φ x).im| ≤ 1 / 2 → 0 < k x) :
    ∃ (Φ : ℝ → N → N) (X : N → EuclideanSpace ℝ (Fin 3)) (κ r : ℝ), IsFlowOf Φ X ∧ 0 < κ ∧
      0 < r ∧ ∀ z, 0 ≤ P.height z → 0 < (φ z).re → |(φ z).im| ≤ 1 / 2 → |(φ z).im * k z| ≤ r →
        ∀ τ, |τ| ≤ r →
          (φ (Φ τ z)).im * k (Φ τ z) = (φ z).im * k z + τ ∧ 0 < (φ (Φ τ z)).re ∧
          |(φ (Φ τ z)).im| < 1 / 2 ∧ 0 ≤ P.height (Φ τ z) ∧
          (P.height (Φ τ z) = 0 ↔ P.height z = 0) ∧
          (P.height z = 0 → ∀ δ ∈ Ioo (-κ) κ, (δ ≤ P.sign (Φ τ z) ↔ δ ≤ P.sign z) ∧
            (P.sign (Φ τ z) ≤ δ ↔ P.sign z ≤ δ)) := by
  have hh := P.isCompactSide.contMDiff
  have hσ := P.contMDiff_sign
  have hv := hφ.contMDiff_im
  have hre : Continuous fun z => (φ z).re := Complex.continuous_re.comp hφ.contMDiff.continuous
  set u : N → ℝ := fun z => (φ z).im * k z
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := hv.mul hk
  obtain ⟨Φ, X, κ, V, hΦ, hκ, hV, hSV, hX⟩ := exists_crossField hφ hk fun x hx =>
    (hk0 x hx.1 (by simp [hx.2]) (by simp [hx.2])).ne'
  set K : Set N := {x | 0 ≤ P.height x ∧ 0 < (φ x).re ∧ |(φ x).im| ≤ 1 / 2}
  have hK : IsCompact K := isCompact_nearSheet hφ
  set O : Set N := V ∩ ({x | 0 < (φ x).re} ∩ {x | |(φ x).im| < 1 / 2})
  have hO : IsOpen O := hV.inter ((isOpen_lt continuous_const hre).inter
    (isOpen_lt hv.continuous.abs continuous_const))
  obtain ⟨c, hc, hcO⟩ := exists_pos_forall_mem hK hO hu.continuous.abs fun x hx h0 => by
    have hi : (φ x).im = 0 := (mul_eq_zero.1 (abs_nonpos_iff.1 h0)).resolve_right
      (hk0 x hx.1 hx.2.1 hx.2.2).ne'
    exact ⟨hSV ⟨hx.1, hφ.eq_one_of_im_eq_zero hx.1 hi hx.2.1.le⟩, hx.2.1, by simp [hi]⟩
  set C : Set N := K ∩ {x | |u x| ≤ c}
  have hC : IsCompact C := hK.inter_right (isClosed_le hu.continuous.abs continuous_const)
  obtain ⟨r, hr, hrP⟩ := exists_pos_forall_abs_le
    ((eventually_forall_mem_flow hΦ hC hO fun x hx => hcO x hx.1 hx.2).and
      ((eventually_forall_abs_sub_lt hΦ hC hh.continuous (show 0 < κ / 4 by positivity)).and
        (eventually_forall_abs_sub_lt hΦ hC hσ.continuous (show 0 < κ / 4 by positivity))))
  refine ⟨Φ, X, κ / 2, min c r, hΦ, half_pos hκ, lt_min hc hr, fun z hz hzr hzi hzu τ hτ => ?_⟩
  have hzC : z ∈ C := ⟨⟨hz, hzr, hzi⟩, hzu.trans (min_le_left _ _)⟩
  have hP := fun q (hq : q ∈ uIcc 0 τ) =>
    hrP q ((abs_le_abs_of_mem_uIcc_zero hq).trans (hτ.trans (min_le_right _ _)))
  have hPτ := hP τ right_mem_uIcc
  have hu' : u (Φ τ z) = u z + τ := by
    rw [hΦ.apply_eq_add_mul hu (c := 1) fun q hq => (hX _ ((hP q hq).1 z hzC).1).1, one_mul]
  -- the height rests where it is small
  have hlow : P.height z < κ / 2 → ∀ q ∈ uIcc 0 τ, P.height (Φ q z) = P.height z := by
    intro hlt q hq
    rw [hΦ.apply_eq_add_mul hh (c := 0) fun q' hq' => ?_, zero_mul, add_zero]
    have hq'' : q' ∈ uIcc 0 τ := uIcc_subset_uIcc_left hq hq'
    refine ((hX _ ((hP q' hq'').1 z hzC).1).2 ?_).1
    have h1 := abs_lt.1 ((hP q' hq'').2.1 z hzC)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hh0 : 0 ≤ P.height (Φ τ z) ∧ (P.height (Φ τ z) = 0 ↔ P.height z = 0) := by
    rcases lt_or_ge (P.height z) (κ / 2) with hlt | hge
    · rw [hlow hlt τ right_mem_uIcc]
      exact ⟨hz, Iff.rfl⟩
    · have h1 := abs_lt.1 (hPτ.2.1 z hzC)
      exact ⟨by linarith, fun h => by linarith, fun h => by linarith⟩
  refine ⟨hu', (hPτ.1 z hzC).2.1, (hPτ.1 z hzC).2.2, hh0.1, hh0.2, fun h0 δ hδ => ?_⟩
  rcases lt_or_ge |P.sign z| (3 * κ / 4) with hlt | hge
  · suffices h : P.sign (Φ τ z) = P.sign z by rw [h]; exact ⟨Iff.rfl, Iff.rfl⟩
    rw [hΦ.apply_eq_add_mul hσ (c := 0) fun q hq => ?_, zero_mul, add_zero]
    refine ((hX _ ((hP q hq).1 z hzC).1).2 ?_).2 ?_
    · rw [hlow (by linarith) q hq, h0, abs_zero]
      exact hκ
    · have h1 := abs_lt.1 ((hP q hq).2.2 z hzC)
      have h2 := abs_lt.1 hlt
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  · have h1 := abs_lt.1 (hPτ.2.2 z hzC)
    rcases le_abs.1 hge with h2 | h2
    · exact ⟨iff_of_true (by linarith [hδ.2]) (by linarith [hδ.2]),
        iff_of_false (by linarith [hδ.2]) (by linarith [hδ.2])⟩
    · exact ⟨iff_of_false (by linarith [hδ.1]) (by linarith [hδ.1]),
        iff_of_true (by linarith [hδ.1]) (by linarith [hδ.1])⟩

/-- **A flow along the rim.**  Near the sutures it keeps the rim of the sheet and raises the suture
function at unit speed. -/
theorem exists_rimFlow (hφ : P.IsSheet φ) :
    ∃ (Ψ : ℝ → N → N) (Y : N → EuclideanSpace ℝ (Fin 3)) (δ : ℝ), IsFlowOf Ψ Y ∧ 0 < δ ∧
      ∀ x ∈ P.rim φ, |P.sign x| ≤ δ → ∀ τ, |τ| ≤ 2 * δ →
        Ψ τ x ∈ P.rim φ ∧ P.sign (Ψ τ x) = P.sign x + τ := by
  have hh := P.isCompactSide.contMDiff
  have hσ := P.contMDiff_sign
  have hv := hφ.contMDiff_im
  have hre : Continuous fun z => (φ z).re := Complex.continuous_re.comp hφ.contMDiff.continuous
  obtain ⟨δ, hδ, hδ1, hind⟩ := hφ.exists_pos_independent
  set C : Set N := P.rim φ ∩ {x | |P.sign x| ≤ δ / 2}
  have hCE : C ⊆ P.edge := fun x hx => hx.1.1
  have hC : IsCompact C := P.isCompact_edge.of_isClosed_subset
    (((isClosed_eq hh.continuous continuous_const).inter
      (isClosed_eq hφ.contMDiff.continuous continuous_const)).inter
        (isClosed_le hσ.continuous.abs continuous_const)) hCE
  obtain ⟨Ψ, Y, V, hΨ, hV, hCV, hY⟩ := hφ.exists_adapted_flow hδ1
    (contMDiff_const (c := (0 : ℝ))) (r := 2)
    (fun x _ h => absurd h (by norm_num; linarith)) hind hC hCE 0 0 1
  set O : Set N := V ∩ ({x | |(φ x).im| < δ ∧ 0 < (φ x).re} ∩ {x | |P.sign x| < δ})
  have hO : IsOpen O := hV.inter (((isOpen_lt hv.continuous.abs continuous_const).inter
    (isOpen_lt continuous_const hre)).inter (isOpen_lt hσ.continuous.abs continuous_const))
  obtain ⟨r, hr, hrP⟩ := exists_pos_forall_abs_le (eventually_forall_mem_flow hΨ hC hO
    fun x hx => ⟨hCV hx, ⟨by simp [hx.1.2, hδ], by simp [hx.1.2]⟩,
      (show |P.sign x| ≤ δ / 2 from hx.2).trans_lt (half_lt_self hδ)⟩)
  refine ⟨Ψ, Y, min (δ / 2) (r / 2), hΨ, lt_min (half_pos hδ) (half_pos hr),
    fun x hx hxs τ hτ => ?_⟩
  have hP := fun q (hq : q ∈ uIcc 0 τ) => hrP q ((abs_le_abs_of_mem_uIcc_zero hq).trans
    (by linarith [min_le_right (δ / 2) (r / 2)])) x ⟨hx, hxs.trans (min_le_left _ _)⟩
  have hH : P.height (Ψ τ x) = 0 := by
    rw [hΨ.apply_eq_add_mul hh (c := 0) fun q hq => (hY _ (hP q hq).1).1, hx.1]
    simp
  have hI : (φ (Ψ τ x)).im = 0 := by
    refine (hΨ.apply_eq_add_mul hv (c := 0) fun q hq =>
      (hY _ (hP q hq).1).2.1 (hP q hq).2.1.1 (hP q hq).2.1.2).trans ?_
    simp [hx.2]
  refine ⟨⟨hH, hφ.eq_one_of_im_eq_zero hH.ge hI (hP τ right_mem_uIcc).2.1.2.le⟩, ?_⟩
  rw [hΨ.apply_eq_add_mul hσ (c := 1) fun q hq => (hY _ (hP q hq).1).2.2.1 (hP q hq).2.2, one_mul]

end Links5.SuturedCut

end
