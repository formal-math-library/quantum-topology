import Canon.Other.Proofs.Lemmas.Manifold.RisingField
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Slab

/-!
# A monotone slab of the children

A sheet along which some vector climbs at unit speed, and at the edge also with the sign of the
slab, leaves the slab monotone in the children of small width. Off the sheet the height of the
piece decides; near the sheet a multiple of a vector that crosses the sheet in the level is added.

## Main results

* `Canon.Sutured.exists_vectors_continuousAt`: a vector goes on continuously to the points nearby.
* `Canon.Sutured.Piece.IsSheet.exists_isMonotoneSlab_cutHeight`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A vector extends to vectors at the points nearby along which every smooth function has a
derivative continuous at the base point. -/
theorem exists_vectors_continuousAt (x₀ : N) (w₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ W : (y : N) → TangentSpace (𝓡 3) y, W x₀ = w₀ ∧ ∀ f : N → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ContinuousAt (fun y => mvfderiv (𝓡 3) f y (W y)) x₀ := by
  set e := extChartAt (𝓡 3) x₀
  have hx₀ : x₀ ∈ e.source := mem_extChartAt_source x₀
  have hself : (tangentCoordChange (𝓡 3) x₀ x₀ x₀) w₀ = w₀ := tangentCoordChange_self hx₀
  refine ⟨fun y => tangentCoordChange (𝓡 3) x₀ y y w₀, hself,
    fun f hf => ?_⟩
  have hsm : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
  have hc : ContinuousAt (fun y => fderiv ℝ (f ∘ e.symm) (e y) w₀) x₀ :=
    ((hsm.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target x₀) (by simp)).continuousAt
      ((isOpen_extChartAt_target x₀).mem_nhds (e.map_source hx₀))).comp
      (continuousAt_extChartAt x₀) |>.clm_apply continuousAt_const
  refine hc.congr ?_
  filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx₀] with y hy
  symm
  refine (mfderiv_eq_fderiv_chart hy ((hf y).mdifferentiableAt (by simp))
    (tangentCoordChange (𝓡 3) x₀ y y w₀)).trans ?_
  rw [tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source y⟩, hy⟩, tangentCoordChange_self hy]

namespace Piece

variable {P : Piece N} {φ : N → ℂ} {z : N → ℝ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- The differential of the height of a cut. -/
theorem IsSheet.mvfderiv_cutHeight (hφ : P.IsSheet φ) (ε : ℝ) (y : N) (v : TangentSpace (𝓡 3) y) :
    mvfderiv (𝓡 3) (P.cutHeight φ ε) y v = cutGauge φ y * mvfderiv (𝓡 3) P.height y v +
      P.height y * mvfderiv (𝓡 3) (cutGauge φ) y v := by
  have hG := ((contMDiff_cutGauge hφ.contMDiff) y).mdifferentiableAt (by simp : ∞ ≠ 0)
  have hh := (P.isCompactSide.contMDiff y).mdifferentiableAt (by simp : ∞ ≠ 0)
  rw [show P.cutHeight φ ε = fun x => (cutGauge φ * P.height) x - ε from rfl,
    mvfderiv_fun_sub (hG.mul hh) mdifferentiableAt_const, mvfderiv_const, sub_zero,
    mvfderiv_mul hG hh]
  simp

omit [IsManifold (𝓡 3) ∞ N] in
/-- Inside the piece, off the points where the real part vanishes, the gauge changes as a multiple
of the imaginary part. -/
theorem IsSheet.mvfderiv_cutGauge (hφ : P.IsSheet φ) {y : N} (hy : 0 < P.height y)
    (hU : (φ y).re ≠ 0) (v : TangentSpace (𝓡 3) y) :
    mvfderiv (𝓡 3) (cutGauge φ) y v =
      2 * (φ y).im / (φ y).re * mvfderiv (𝓡 3) (fun p => (φ p).im) y v := by
  set U := fun p => (φ p).re
  set q := fun p => (φ p).im
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) U y ∧ MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q y :=
    ⟨((Complex.reCLM.contDiff.contMDiff.comp hφ.contMDiff) y).mdifferentiableAt (by simp),
      ((Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff) y).mdifferentiableAt (by simp)⟩
  have hn : ∀ᶠ p in 𝓝 y, U p * U p + q p * q p = 1 := by
    filter_upwards [P.continuous_height.continuousAt.eventually (lt_mem_nhds hy)] with p hp
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one p hp.le, one_pow]
  have hev : cutGauge φ =ᶠ[𝓝 y] fun p => 2 - 2 * U p := by
    filter_upwards [hn] with p hp
    simp only [cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero]
    linear_combination hp
  have h1 : mvfderiv (𝓡 3) (fun p => U p * U p + q p * q p) y v = 0 := by
    rw [show mvfderiv (𝓡 3) (fun p => U p * U p + q p * q p) y =
      mvfderiv (𝓡 3) (fun _ => (1 : ℝ)) y by
        simp only [mvfderiv, Filter.EventuallyEq.mfderiv_eq hn]; rfl]
    simp [mvfderiv_const]
  have h2 : mvfderiv (𝓡 3) (cutGauge φ) y v = -(2 * mvfderiv (𝓡 3) U y v) := by
    rw [show mvfderiv (𝓡 3) (cutGauge φ) y = mvfderiv (𝓡 3) (fun p => 2 - 2 * U p) y by
      simp only [mvfderiv, hev.mfderiv_eq]; rfl]
    have h2U : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun p => 2 * U p) y :=
      mdifferentiableAt_const.mul hd.1
    rw [mvfderiv_fun_sub (g := fun _ : N => (2 : ℝ)) mdifferentiableAt_const h2U,
      mvfderiv_const, zero_sub, mvfderiv_fun_mul (f := fun _ : N => (2 : ℝ)) mdifferentiableAt_const
        hd.1, mvfderiv_const]
    simp
  have hUU : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun p => U p * U p) y := hd.1.mul hd.1
  have hqq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun p => q p * q p) y := hd.2.mul hd.2
  rw [mvfderiv_fun_add hUU hqq, mvfderiv_fun_mul hd.1 hd.1, mvfderiv_fun_mul hd.2 hd.2] at h1
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul] at h1
  rw [h2, div_mul_eq_mul_div, eq_div_iff hU]
  linear_combination -h1

/-- The combination of two vectors on which a functional has a given value. -/
private theorem mul_apply_combination {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (L : F →L[ℝ] ℝ) (r s : F) {σ : ℝ} (hσ : σ ≠ 0) (hs : L s ≠ 0) :
    σ * L (r + ((σ⁻¹ - L r) / L s) • s) = 1 := by
  rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hs, add_sub_cancel, mul_inv_cancel₀ hσ]

/-- Near a point of the edge or the sheet in the slab every cut has a climbing vector with the
sign. -/
theorem eventually_exists_vector (hφ : P.IsSheet φ) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    {σ : ℝ} (hσ : σ ≠ 0) {x : N} (hx : 0 ≤ P.height x) (h0 : P.height x = 0 ∨ φ x = 1)
    (hh : P.height x = 0 →
      ∃ w, mvfderiv (𝓡 3) z x w = 1 ∧ 0 < σ * mvfderiv (𝓡 3) P.height x w)
    (hs : φ x = 1 → ∃ w, mvfderiv (𝓡 3) z x w = 1 ∧
      mvfderiv (𝓡 3) (fun p => (φ p).im) x w = 0 ∧
        (P.height x = 0 → 0 < σ * mvfderiv (𝓡 3) P.height x w)) :
    ∀ᶠ y in 𝓝 x, 0 < P.height y → 0 < cutGauge φ y → ∀ ε, ∃ w,
      mvfderiv (𝓡 3) z y w = 1 ∧ 0 < σ * mvfderiv (𝓡 3) (P.cutHeight φ ε) y w := by
  set q := fun p => (φ p).im
  set U := fun p => (φ p).re
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q := Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hH := P.isCompactSide.contMDiff
  have cU : ContinuousAt U x := (Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt
  have cq : ContinuousAt q x := hq.continuous.continuousAt
  by_cases h1 : φ x = 1
  swap
  · obtain ⟨w₀, hw₀, hw₀h⟩ := hh (h0.resolve_right h1)
    obtain ⟨W, rfl, hW⟩ := exists_vectors_continuousAt x w₀
    have hG : 0 < cutGauge φ x := Complex.normSq_pos.2 (sub_ne_zero.2 h1)
    have hC := contMDiff_cutHeight (P := P) hφ.contMDiff 0
    have hpos : 0 < σ * mvfderiv (𝓡 3) (P.cutHeight φ 0) x (W x) := by
      rw [hφ.mvfderiv_cutHeight, h0.resolve_right h1, zero_mul, add_zero, mul_left_comm]
      exact mul_pos hG hw₀h
    filter_upwards [(hW z hz).eventually (lt_mem_nhds (one_pos.trans_eq hw₀.symm)),
      ((continuousAt_const.mul (hW _ hC))).eventually (lt_mem_nhds hpos)] with y hy hyC _ _ ε
    refine ⟨(mvfderiv (𝓡 3) z y (W y))⁻¹ • W y, by rw [map_smul, smul_eq_mul,
      inv_mul_cancel₀ hy.ne'],
      ?_⟩
    rw [map_smul, smul_eq_mul, mul_left_comm, show mvfderiv (𝓡 3) (P.cutHeight φ ε) y (W y) =
      mvfderiv (𝓡 3) (P.cutHeight φ 0) y (W y) by simp only [hφ.mvfderiv_cutHeight]]
    exact mul_pos (inv_pos.2 hy) hyC
  obtain ⟨w₀, hw₀, hw₀q, hw₀h⟩ := hs h1
  obtain ⟨p, hp⟩ : ∃ p, mvfderiv (𝓡 3) q x p ≠ 0 := by
    by_contra! hall
    exact hφ.regular x hx h1 (ContinuousLinearMap.ext hall)
  set u₀ := (mvfderiv (𝓡 3) q x p)⁻¹ • (p - mvfderiv (𝓡 3) z x p • w₀)
  obtain ⟨hu₀, hu₀q⟩ : mvfderiv (𝓡 3) z x u₀ = 0 ∧ mvfderiv (𝓡 3) q x u₀ = 1 := by
    simp only [u₀, map_smul, map_sub, smul_eq_mul, hw₀, hw₀q, mul_one, mul_zero, sub_zero,
      sub_self, true_and]
    exact inv_mul_cancel₀ hp
  obtain ⟨W, rfl, hW⟩ := exists_vectors_continuousAt x w₀
  obtain ⟨V, hVx, hV⟩ := exists_vectors_continuousAt x u₀
  set A := fun y => mvfderiv (𝓡 3) z y (W y) with hA
  set B := fun y => mvfderiv (𝓡 3) z y (V y) with hB
  set C := fun y => mvfderiv (𝓡 3) q y (W y) with hC
  set D := fun y => mvfderiv (𝓡 3) q y (V y) with hD
  set Δ := fun y => A y * D y - B y * C y with hΔ
  have cΔ : ContinuousAt Δ x := ((hW z hz).mul (hV q hq)).sub ((hV z hz).mul (hW q hq))
  have hΔx : Δ x = 1 := by simp [hΔ, hA, hB, hC, hD, hVx, hw₀, hw₀q, hu₀, hu₀q]
  -- the frame: `R` climbs in the sheet and `S` crosses it in the level
  set R := fun y => (Δ y)⁻¹ • (D y • W y - C y • V y)
  set S := fun y => (Δ y)⁻¹ • (A y • V y - B y • W y)
  have hframe : ∀ f : N → ℝ, ∀ y,
      mvfderiv (𝓡 3) f y (R y) = (Δ y)⁻¹ * (D y * mvfderiv (𝓡 3) f y (W y) -
        C y * mvfderiv (𝓡 3) f y (V y)) ∧
      mvfderiv (𝓡 3) f y (S y) = (Δ y)⁻¹ * (A y * mvfderiv (𝓡 3) f y (V y) -
        B y * mvfderiv (𝓡 3) f y (W y)) := fun f y => by
    simp [R, S, map_smul, map_sub]
  have hfs : ∀ᶠ y in 𝓝 x, mvfderiv (𝓡 3) z y (R y) = 1 ∧ mvfderiv (𝓡 3) q y (R y) = 0 ∧
      mvfderiv (𝓡 3) z y (S y) = 0 ∧ mvfderiv (𝓡 3) q y (S y) = 1 := by
    filter_upwards [cΔ.eventually_ne (hΔx.trans_ne one_ne_zero)] with y hy
    simp only [(hframe _ y).1, (hframe _ y).2]
    have e : A y * D y - B y * C y = Δ y := rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> linear_combination e
  have cS : ∀ f : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      ContinuousAt (fun y => mvfderiv (𝓡 3) f y (R y)) x ∧
        ContinuousAt (fun y => mvfderiv (𝓡 3) f y (S y)) x := fun f hf => by
    simp only [(hframe f _).1, (hframe f _).2]
    exact ⟨(cΔ.inv₀ (hΔx.trans_ne one_ne_zero)).mul
        (((hV q hq).mul (hW f hf)).sub ((hW q hq).mul (hV f hf))),
      (cΔ.inv₀ (hΔx.trans_ne one_ne_zero)).mul
        (((hW z hz).mul (hV f hf)).sub ((hV z hz).mul (hW f hf)))⟩
  have hUx : U x = 1 := by simp [U, h1]
  have hUpos : ∀ᶠ y in 𝓝 x, 0 < U y := cU.eventually (lt_mem_nhds (by rw [hUx]; exact one_pos))
  -- where the height is positive
  have hcut : ∀ᶠ y in 𝓝 x, 0 < P.height y → 0 < cutGauge φ y → q y ≠ 0 ∧
      cutGauge φ y * (1 + U y) = 2 * q y * q y ∧ ∀ ε, mvfderiv (𝓡 3) (P.cutHeight φ ε) y (R y) =
        cutGauge φ y * mvfderiv (𝓡 3) P.height y (R y) ∧
        mvfderiv (𝓡 3) (P.cutHeight φ ε) y (S y) = cutGauge φ y * mvfderiv (𝓡 3) P.height y (S y) +
          P.height y * (2 * q y / U y) := by
    filter_upwards [hUpos, hfs] with y hu hy hpos hg
    have hn : U y * U y + q y * q y = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one y hpos.le, one_pow]
    have hG : cutGauge φ y = 2 - 2 * U y := by
      simp only [cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, sub_zero]
      linear_combination hn
    refine ⟨fun h => ?_, by rw [hG]; linear_combination -2 * hn, fun ε => ?_⟩
    · rw [hG] at hg
      nlinarith
    simp only [hφ.mvfderiv_cutHeight, hφ.mvfderiv_cutGauge hpos hu.ne', hy.2.1, hy.2.2.2, q, U,
      mul_zero, add_zero, mul_one, and_self]
  by_cases hh0 : P.height x = 0
  · have hR : R x = W x := by simp [R, hΔx, hC, hD, hVx, hw₀q, hu₀q]
    have hpos : 0 < σ * mvfderiv (𝓡 3) P.height x (R x) := by rw [hR]; exact hw₀h hh0
    filter_upwards [hcut, hfs, (continuousAt_const.mul (cS _ hH).1).eventually (lt_mem_nhds hpos)]
      with y hy hf hyh hpos hg ε
    refine ⟨R y, hf.1, ?_⟩
    rw [((hy hpos hg).2.2 ε).1, mul_left_comm]
    exact mul_pos hg hyh
  -- inside, a multiple of the crossing vector decides
  set T := fun y => 2 * q y / (1 + U y) * mvfderiv (𝓡 3) P.height y (S y) + 2 * P.height y / U y
  have cT : ContinuousAt T x :=
    (((continuousAt_const.mul cq).div (continuousAt_const.add cU) (by norm_num [hUx])).mul
      (cS _ hH).2).add
      ((continuousAt_const.mul P.continuous_height.continuousAt).div cU (by norm_num [hUx]))
  have hTx : T x ≠ 0 := by simp [T, q, h1, hUx, hh0]
  filter_upwards [hcut, hfs, hUpos, cT.eventually_ne hTx] with y hy hf hu hyT hpos hg ε
  obtain ⟨hqy, hGU, hd⟩ := hy hpos hg
  obtain ⟨hR, hS⟩ := hd ε
  have hne : mvfderiv (𝓡 3) (P.cutHeight φ ε) y (S y) ≠ 0 := by
    rw [hS, show cutGauge φ y * mvfderiv (𝓡 3) P.height y (S y) +
      P.height y * (2 * q y / U y) = q y * T y by
        simp only [T]
        field_simp
        linear_combination U y * mvfderiv (𝓡 3) P.height y (S y) * hGU]
    exact mul_ne_zero hqy hyT
  refine ⟨R y + ((σ⁻¹ - mvfderiv (𝓡 3) (P.cutHeight φ ε) y (R y)) /
    mvfderiv (𝓡 3) (P.cutHeight φ ε) y (S y)) • S y, ?_, ?_⟩
  · simp [hf.1, hf.2.2.1]
  · exact one_pos.trans_eq (mul_apply_combination (mvfderiv (𝓡 3) (P.cutHeight φ ε) y)
      _ _ hσ hne).symm

/-- If the slab is monotone for the piece and the sheet has at each of its points in the slab a
climbing vector tangent to it, with the sign at the edge, then the slab is monotone for all cuts
of small width. -/
theorem IsSheet.exists_isMonotoneSlab_cutHeight (hφ : P.IsSheet φ)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {σ a b : ℝ} (hσ : σ ≠ 0)
    (hslab : IsMonotoneSlab z P.height σ a b)
    (hsheet : ∀ x ∈ P.sheet φ, z x ∈ Icc a b → ∃ w, mvfderiv (𝓡 3) z x w = 1 ∧
      mvfderiv (𝓡 3) (fun p => (φ p).im) x w = 0 ∧
        (P.height x = 0 → 0 < σ * mvfderiv (𝓡 3) P.height x w)) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, IsMonotoneSlab z (P.cutHeight φ ε) σ a b := by
  set W := interior {y | 0 < P.height y → 0 < cutGauge φ y → ∀ ε, ∃ w,
    mvfderiv (𝓡 3) z y w = 1 ∧ 0 < σ * mvfderiv (𝓡 3) (P.cutHeight φ ε) y w}
  set S := (P.side ∩ z ⁻¹' Icc a b) \ W
  have hS : IsCompact S :=
    (P.isCompact_side.inter_right (isClosed_Icc.preimage hz.continuous)).diff isOpen_interior
  have hpos : ∀ x ∈ S, 0 < cutGauge φ x * P.height x := fun x hx => by
    refine (mul_nonneg (Complex.normSq_nonneg _) hx.1.1).lt_of_ne' fun h0 => hx.2 ?_
    refine mem_interior_iff_mem_nhds.2 (eventually_exists_vector hφ hz hσ hx.1.1 ?_
      (fun h => hslab x h hx.1.2) fun h => hsheet x ⟨hx.1.1, h⟩ hx.1.2)
    rcases mul_eq_zero.1 h0 with h | h
    exacts [.inr (sub_eq_zero.1 (Complex.normSq_eq_zero.1 h)), .inl h]
  obtain ⟨m, hm, hmin⟩ : ∃ m > (0 : ℝ), ∀ x ∈ S, m ≤ cutGauge φ x * P.height x := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => absurd (he ▸ hx) (notMem_empty x)⟩
    obtain ⟨x, hx, hle⟩ := hS.exists_isMinOn hne
      ((contMDiff_cutGauge hφ.contMDiff).continuous.mul P.continuous_height).continuousOn
    exact ⟨_, hpos x hx, fun y hy => hle hy⟩
  refine ⟨m / 2, half_pos hm, fun ε hε x hx hzx => ?_⟩
  have he : cutGauge φ x * P.height x = ε := sub_eq_zero.1 hx
  have hh : 0 < P.height x :=
    (P.cutHeight_nonneg_subset hε.1 (show 0 ≤ P.cutHeight φ ε x from hx.ge)).1
  have hxW : x ∈ W := by_contra fun h => by linarith [hmin x ⟨⟨hh.le, hzx⟩, h⟩, hε.2]
  exact interior_subset hxW hh (pos_of_mul_pos_left (he ▸ hε.1) hh.le) ε

end Piece

end Canon.Sutured

end
