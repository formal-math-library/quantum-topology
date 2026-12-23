import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.MorseLevel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The tilt of a Morse level against a sheet

Near a sheet a Morse level has vectors that cross the sheet map at unit speed and move the height
little against the distance from the sheet. Where the level crosses the sheet they are bounded. At
a non-degenerate critical point they grow as the inverse of the distance from that point, to
which the distance from the sheet is small of higher order along the level.

## Main results

* `Canon.Sutured.Piece.IsMorseLevel.exists_tilt`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Where a level crosses the zeros of `V` it has vectors that cross them at unit speed and are
bounded. -/
private theorem eventually_tilt_of_crossing {Z V H : E → ℝ} {p₀ : E} (hZ : ContDiffAt ℝ 1 Z p₀)
    (hV : ContDiffAt ℝ 1 V p₀) (hH : ContDiffAt ℝ 1 H p₀) (hV0 : V p₀ = 0) {u w : E}
    (hw : fderiv ℝ V p₀ w * fderiv ℝ Z p₀ u - fderiv ℝ Z p₀ w * fderiv ℝ V p₀ u ≠ 0) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ p in 𝓝 p₀, ∃ v, fderiv ℝ Z p v = 0 ∧ fderiv ℝ V p v = 1 ∧
      |V p * fderiv ℝ H p v| ≤ η := by
  have hc : ∀ {f : E → ℝ}, ContDiffAt ℝ 1 f p₀ → ∀ a, ContinuousAt (fun p => fderiv ℝ f p a) p₀ :=
    fun hf a => (hf.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  set D : E → ℝ := fun p => fderiv ℝ V p w * fderiv ℝ Z p u - fderiv ℝ Z p w * fderiv ℝ V p u
  have hD : ContinuousAt D p₀ := ((hc hV w).mul (hc hZ u)).sub ((hc hZ w).mul (hc hV u))
  set F : E → ℝ := fun p =>
    |V p * ((fderiv ℝ Z p u * fderiv ℝ H p w - fderiv ℝ Z p w * fderiv ℝ H p u) / D p)|
  have hF : ContinuousAt F p₀ :=
    (hV.continuousAt.mul ((((hc hZ u).mul (hc hH w)).sub ((hc hZ w).mul (hc hH u))).div hD
      hw)).abs
  have hF0 : F p₀ < η := by simpa [F, hV0] using hη
  filter_upwards [hD.eventually_ne hw, hF.eventually_lt_const hF0] with p hp hFp
  refine ⟨(D p)⁻¹ • (fderiv ℝ Z p u • w - fderiv ℝ Z p w • u), ?_, ?_, ?_⟩
  · simp only [map_smul, map_sub, smul_eq_mul]
    ring
  · simp only [map_smul, map_sub, smul_eq_mul]
    calc (D p)⁻¹ * (fderiv ℝ Z p u * fderiv ℝ V p w - fderiv ℝ Z p w * fderiv ℝ V p u)
        = (D p)⁻¹ * D p := by simp only [D]; ring
      _ = 1 := inv_mul_cancel₀ hp
  · refine (le_of_eq ?_).trans hFp.le
    simp only [F, map_smul, map_sub, smul_eq_mul, div_eq_inv_mul]

/-- Along a level through a non-degenerate critical point of its restriction to `t = 0`, vectors
of the level with unit speed in `t` grow slower than `t` falls. -/
private theorem eventually_tilt_of_nondegenerate [FiniteDimensional ℝ E] {Z H : E × ℝ → ℝ}
    (hZ : ContDiffAt ℝ 2 Z 0) (hH : ContDiffAt ℝ 1 H 0)
    (hcrit : ∀ u : E, fderiv ℝ Z 0 (u, 0) = 0) (hc : fderiv ℝ Z 0 ((0 : E), 1) ≠ 0)
    (hnd : ∀ u, (∀ v, fderiv ℝ (fderiv ℝ fun y => Z (y, 0)) 0 u v = 0) → u = 0) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ p in 𝓝 (0 : E × ℝ), Z p = Z 0 → p.2 ≠ 0 →
      ∃ a : E, fderiv ℝ Z p (a, 1) = 0 ∧ |p.2 * fderiv ℝ H p (a, 1)| ≤ η := by
  set j : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
  set Φ : E × ℝ → E →L[ℝ] ℝ := fun p => (fderiv ℝ Z p).comp j
  have hΦ : HasFDerivAt Φ (fderiv ℝ Φ 0) 0 :=
    (((hZ.fderiv_right (m := 1) le_rfl).clm_comp contDiffAt_const).differentiableAt
      one_ne_zero).hasFDerivAt
  set L := fderiv ℝ Φ 0
  have hΦ0 : Φ 0 = 0 := ContinuousLinearMap.ext hcrit
  -- the Hessian is the differential of `Φ` along `t = 0`
  have hB : fderiv ℝ (fderiv ℝ fun y => Z (y, 0)) 0 = L.comp j := by
    refine HasFDerivAt.fderiv (HasFDerivAt.congr_of_eventuallyEq
      ((show HasFDerivAt Φ L (j 0) by rwa [map_zero]).comp 0 j.hasFDerivAt) ?_)
    filter_upwards [(j.continuous.tendsto' 0 0 (map_zero j)).eventually
      (hZ.eventually (by simp))] with y hy
    exact ((hy.differentiableAt two_ne_zero).hasFDerivAt.comp y j.hasFDerivAt).fderiv
  obtain ⟨K, hK0, hK⟩ := (L.comp j).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot'.2 fun u hu => hnd u fun v => by
      rw [hB]; exact DFunLike.congr_fun hu v)
  have hlow : ∀ u, ‖u‖ ≤ K * ‖L (j u)‖ := (L.comp j).bound_of_antilipschitz hK
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK0
  set c := fderiv ℝ Z 0 ((0 : E), 1)
  set M : ℝ := ‖L ((0 : E), 1)‖
  set S : ℝ := |c| + 1
  set G : ℝ := ‖fderiv ℝ H 0‖ + 1
  have hS : 0 < S := by positivity
  have hG : 0 < G := by positivity
  have hM : 0 ≤ M := norm_nonneg _
  obtain ⟨τ, hτ, hτ1, hτM, hτη⟩ :
      ∃ τ > 0, τ < 1 ∧ M * τ ≤ 1 / (4 * (K : ℝ)) ∧ G * τ * (4 * K * S + 1) ≤ η := by
    refine ⟨min (1 / 2) (min (1 / (4 * K * (M + 1))) (η / (G * (4 * K * S + 1)))),
      by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_, ?_⟩
    · calc M * _ ≤ (M + 1) * (1 / (4 * K * (M + 1))) := by
            gcongr
            · linarith
            · exact (min_le_right _ _).trans (min_le_left _ _)
        _ = 1 / (4 * (K : ℝ)) := by field_simp
    · calc G * _ * (4 * K * S + 1) ≤ G * (η / (G * (4 * K * S + 1))) * (4 * K * S + 1) := by
            gcongr
            exact (min_le_right _ _).trans (min_le_right _ _)
        _ = η := by field_simp
  have hZ' := (hZ.differentiableAt two_ne_zero).hasFDerivAt.isLittleO
  have hcpos : 0 < |c| := abs_pos.2 hc
  filter_upwards [Metric.ball_mem_nhds (0 : E × ℝ) one_pos,
    (Asymptotics.isLittleO_iff.1 hZ') (mul_pos hτ hcpos),
    (Asymptotics.isLittleO_iff.1 hΦ.isLittleO) (show 0 < 1 / (4 * (K : ℝ)) by positivity),
    ((hZ.continuousAt_fderiv two_ne_zero).clm_apply (continuousAt_const
      (y := ((0 : E), (1 : ℝ))))).abs.eventually_lt_const (show |c| < S by simp [S]),
    (hH.continuousAt_fderiv one_ne_zero).norm.eventually_lt_const
      (show ‖fderiv ℝ H 0‖ < G by simp [G])] with p hball h1 h2 h3 h4 hlev ht
  obtain ⟨y, t⟩ := p
  simp only at ht ⊢
  rw [hlev, sub_self, zero_sub, norm_neg, sub_zero, Real.norm_eq_abs] at h1
  rw [hΦ0, sub_zero, sub_zero] at h2
  have hsplit : ((y, t) : E × ℝ) = j y + t • ((0 : E), (1 : ℝ)) := by simp [j]
  have hy0 : fderiv ℝ Z 0 (j y) = 0 := hcrit y
  have hZy : fderiv ℝ Z 0 (y, t) = t * c := by
    rw [hsplit, map_add, map_smul, hy0, zero_add, smul_eq_mul]
  rw [hZy, abs_mul, Prod.norm_def, Real.norm_eq_abs] at h1
  have hty : |t| ≤ τ * ‖y‖ := by
    have h : |t| ≤ τ * max ‖y‖ |t| := le_of_mul_le_mul_right (by linarith) hcpos
    rcases le_total ‖y‖ |t| with hyt | hyt
    · rw [max_eq_right hyt] at h
      nlinarith [abs_pos.2 ht]
    · rwa [max_eq_left hyt] at h
  have hty' : |t| ≤ ‖y‖ := hty.trans (mul_le_of_le_one_left (norm_nonneg y) hτ1.le)
  have hy : 0 < ‖y‖ := (abs_pos.2 ht).trans_le hty'
  have hy1 : ‖y‖ < 1 := (le_max_left _ _).trans_lt (by simpa [Prod.norm_def] using hball)
  rw [Prod.norm_def, Real.norm_eq_abs, max_eq_left hty'] at h2
  set A := Φ (y, t)
  set m : ℝ := ‖y‖ / (4 * K)
  have hm : 0 < m := by positivity
  obtain ⟨u, hu⟩ : ∃ u, m * ‖u‖ < |A u| := by
    by_contra! hle
    have hA : ‖A‖ ≤ m :=
      A.opNorm_le_bound hm.le fun u => by rw [Real.norm_eq_abs]; exact hle u
    have hLy : L (j y) = A - t • L ((0 : E), (1 : ℝ)) - (A - L (y, t)) := by
      rw [hsplit, map_add, map_smul]
      abel
    have h5 : ‖L (j y)‖ ≤ ‖A‖ + |t| * M + ‖A - L (y, t)‖ := by
      rw [hLy]
      refine (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans (le_of_eq ?_)) _)
      rw [norm_smul, Real.norm_eq_abs]
    have h6 : |t| * M ≤ ‖y‖ / (4 * K) :=
      calc |t| * M ≤ τ * ‖y‖ * M := mul_le_mul_of_nonneg_right hty hM
        _ = M * τ * ‖y‖ := by ring
        _ ≤ 1 / (4 * K) * ‖y‖ := mul_le_mul_of_nonneg_right hτM hy.le
        _ = ‖y‖ / (4 * K) := by ring
    have h7 : K * ‖L (j y)‖ ≤ 3 / 4 * ‖y‖ := by
      calc (K : ℝ) * ‖L (j y)‖ ≤ K * (m + ‖y‖ / (4 * K) + 1 / (4 * K) * ‖y‖) := by
            gcongr
            linarith
        _ = 3 / 4 * ‖y‖ := by simp only [m]; field_simp; ring
    linarith [hlow y]
  have hAu : A u ≠ 0 := fun h => by
    rw [h, abs_zero] at hu
    nlinarith [norm_nonneg u]
  set s := fderiv ℝ Z (y, t) ((0 : E), (1 : ℝ))
  set a : E := (-s / A u) • u
  have ha : ‖a‖ ≤ |s| / m := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, div_mul_eq_mul_div,
      div_le_div_iff₀ (abs_pos.2 hAu) hm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
  refine ⟨a, ?_, ?_⟩
  · rw [show ((a, 1) : E × ℝ) = j a + ((0 : E), 1) by simp [j], map_add]
    show A a + s = 0
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hAu, neg_add_cancel]
  have hnorm : ‖((a, 1) : E × ℝ)‖ ≤ ‖a‖ + 1 := by
    rw [Prod.norm_def, norm_one]
    exact max_le (by linarith) (by linarith [norm_nonneg a])
  calc |t * fderiv ℝ H (y, t) (a, 1)|
      ≤ |t| * (G * (‖a‖ + 1)) := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
    _ ≤ τ * ‖y‖ * (G * (S / m + 1)) := by
        gcongr
        exact ha.trans (by gcongr)
    _ = G * τ * (4 * K * S + ‖y‖) := by simp only [m]; field_simp
    _ ≤ G * τ * (4 * K * S + 1) := by gcongr
    _ ≤ η := hτη

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {P : Piece N} {φ : N → ℂ} {z : N → ℝ} {r : ℝ}

/-- A tilt in a parameter is one on the piece. -/
private theorem eventually_tilt_comp (hφ : P.IsSheet φ)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {e : OpenPartialHomeomorph E N}
    (he : ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ e e.source) {p₀ : E} (hp₀ : p₀ ∈ e.source) {η : ℝ}
    (h : ∀ᶠ p in 𝓝 p₀, z (e p) = r → (φ (e p)).im ≠ 0 →
      ∃ v, fderiv ℝ (z ∘ e) p v = 0 ∧ fderiv ℝ (fun q => (φ (e q)).im) p v = 1 ∧
        |(φ (e p)).im * fderiv ℝ (P.height ∘ e) p v| ≤ η) :
    ∀ᶠ x in 𝓝 (e p₀), z x = r → (φ x).im ≠ 0 →
      ∃ w : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) z x w = 0 ∧
        mvfderiv (𝓡 3) (fun y => (φ y).im) x w = 1 ∧
        |(φ x).im * mvfderiv (𝓡 3) P.height x w| ≤ η := by
  rw [← e.map_nhds_eq hp₀, eventually_map]
  filter_upwards [h, e.open_source.mem_nhds hp₀] with p hp hps h1 h2
  obtain ⟨v, hv1, hv2, hv3⟩ := hp h1 h2
  have hd : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) e p :=
    (he.contMDiffAt (e.open_source.mem_nhds hps)).mdifferentiableAt (by simp)
  have key : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      mvfderiv (𝓡 3) f (e p) (mfderiv 𝓘(ℝ, E) (𝓡 3) e p v) = fderiv ℝ (f ∘ e) p v :=
    fun {f} hf => by
      rw [← mfderiv_eq_fderiv, mfderiv_comp p ((hf _).mdifferentiableAt (by simp)) hd]
      rfl
  refine ⟨mfderiv 𝓘(ℝ, E) (𝓡 3) e p v, (key hz).trans hv1, (key hφ.contMDiff_im).trans hv2, ?_⟩
  rwa [key P.isCompactSide.contMDiff]

variable [IsManifold (𝓡 3) ∞ N]

/-- **A Morse level is tilted against the sheet.** -/
theorem IsMorseLevel.exists_tilt (hm : P.IsMorseLevel φ z r) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hφ : P.IsSheet φ) (hl : P.IsRegularLevel z r) :
    ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x, 0 ≤ P.height x → z x = r →
      (φ x).im ≠ 0 → |(φ x).im| < δ → 0 < (φ x).re →
        ∃ w : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) z x w = 0 ∧
          mvfderiv (𝓡 3) (fun y => (φ y).im) x w = 1 ∧
          |(φ x).im * mvfderiv (𝓡 3) P.height x w| ≤ η := by
  intro η hη
  set Good : N → Prop := fun x => z x = r → (φ x).im ≠ 0 →
    ∃ w : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) z x w = 0 ∧
      mvfderiv (𝓡 3) (fun y => (φ y).im) x w = 1 ∧
      |(φ x).im * mvfderiv (𝓡 3) P.height x w| ≤ η
  have hh := P.isCompactSide.contMDiff
  have hv := hφ.contMDiff_im
  have hd : ∀ {f : N → ℝ} {x}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf => (hf _).mdifferentiableAt (by simp)
  -- the smoothness of a function read in a parameter
  have hcd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {e : OpenPartialHomeomorph F N}, ContMDiffOn 𝓘(ℝ, F) (𝓡 3) ∞ e e.source →
      ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ p ∈ e.source, ContDiffAt ℝ ∞ (f ∘ e) p :=
    fun {F} _ _ {e} he {f} hf p hp =>
      (hf.contMDiffAt.comp p (he.contMDiffAt (e.open_source.mem_nhds hp))).contDiffAt
  have hloc : ∀ x₀ ∈ P.sheet φ, z x₀ = r → ∀ᶠ x in 𝓝 x₀, Good x := by
    intro x₀ hx₀ hzx
    by_cases hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, z y)) x₀)
    · set e := (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).symm
      have hmem := IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) (n := ∞) x₀
      set p₀ := chartAt (EuclideanSpace ℝ (Fin 3)) x₀ x₀
      have hp₀ : p₀ ∈ e.source := (chartAt _ x₀).map_source (mem_chart_source _ x₀)
      have hep : e p₀ = x₀ := (chartAt _ x₀).left_inv (mem_chart_source _ x₀)
      have he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source := contMDiffOn_symm_of_mem_maximalAtlas hmem
      have hed : MDifferentiableAt (𝓡 3) (𝓡 3) e p₀ :=
        (he.contMDiffAt (e.open_source.mem_nhds hp₀)).mdifferentiableAt (by simp)
      have hes : Surjective (mfderiv (𝓡 3) (𝓡 3) e p₀) :=
        (mdifferentiable_chart (I := 𝓡 3) x₀).symm.mfderiv_surjective hp₀
      have key : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
          ∀ v : EuclideanSpace ℝ (Fin 3),
            fderiv ℝ (f ∘ e) p₀ v = mvfderiv (𝓡 3) f x₀ (mfderiv (𝓡 3) (𝓡 3) e p₀ v) :=
        fun {f} hf v => by
          rw [← mfderiv_eq_fderiv, mfderiv_comp p₀ (hd hf) hed]
          rw [hep]
          rfl
      have hpair : ∀ q : ℝ × ℝ, ∃ v, fderiv ℝ (fun p => (φ (e p)).im) p₀ v = q.1 ∧
          fderiv ℝ (z ∘ e) p₀ v = q.2 := fun q => by
        obtain ⟨ξ, hξ⟩ := hs q
        obtain ⟨v, hv'⟩ := hes (show TangentSpace (𝓡 3) (e p₀) from ξ)
        refine ⟨v, ?_, ?_⟩
        · rw [show fderiv ℝ (fun p => (φ (e p)).im) p₀ v = _ from key hv v, hv']
          have h := mfderiv_pair_apply (hd (x := x₀) hv) (hd hz) ξ
          exact (congrArg Prod.fst (h.symm.trans hξ) :)
        · rw [key hz v, hv']
          have h := mfderiv_pair_apply (hd (x := x₀) hv) (hd hz) ξ
          exact (congrArg Prod.snd (h.symm.trans hξ) :)
      obtain ⟨w, hw1, hw2⟩ := hpair (1, 0)
      obtain ⟨u, hu1, hu2⟩ := hpair (0, 1)
      have h1 : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ContDiffAt ℝ 1 (f ∘ e) p₀ :=
        fun hf => (hcd he hf p₀ hp₀).of_le (by exact_mod_cast le_top)
      rw [← hep]
      refine eventually_tilt_comp hφ hz he hp₀ ?_
      filter_upwards [eventually_tilt_of_crossing (h1 hz) (h1 hv) (h1 hh)
        (show (φ (e p₀)).im = 0 by rw [hep, hx₀.2]; rfl) (u := u) (w := w)
        (by
          rw [show fderiv ℝ ((fun y => (φ y).im) ∘ e) p₀ w = 1 from hw1, hw2, hu2,
            show fderiv ℝ ((fun y => (φ y).im) ∘ e) p₀ u = 0 from hu1]
          norm_num) hη] with p hp _ _
      exact hp
    obtain ⟨e, he0, hex, he, he', hev, hnd⟩ := (hm x₀ hx₀ hzx).resolve_left hs
    have hed : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 3) e (0, 0) :=
      (he.contMDiffAt (e.open_source.mem_nhds he0)).mdifferentiableAt (by simp)
    set Z := z ∘ e
    have hV : ∀ p ∈ e.source, fderiv ℝ (fun q => (φ (e q)).im) p =
        ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ := fun p hp => by
      rw [Filter.EventuallyEq.fderiv_eq (f := Prod.snd)
        (eventually_of_mem (e.open_source.mem_nhds hp) hev)]
      exact fderiv_snd
    have key : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
        ∀ v, fderiv ℝ (f ∘ e) (0, 0) v =
          mvfderiv (𝓡 3) f x₀ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 3) e (0, 0) v) :=
      fun {f} hf v => by
        rw [← mfderiv_eq_fderiv, mfderiv_comp _ (hd hf) hed, hex]
        rfl
    have hcrit : ∀ u, fderiv ℝ Z (0, 0) (u, 0) = 0 := by
      intro u
      by_contra hne
      refine hs fun q => ?_
      set d := fderiv ℝ Z (0, 0)
      let v : EuclideanSpace ℝ (Fin 2) × ℝ :=
        ((q.2 - q.1 * d (0, 1)) / d (u, 0)) • (u, 0) + q.1 • ((0 : EuclideanSpace ℝ (Fin 2)), 1)
      refine ⟨mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 3) e (0, 0) v,
        (mfderiv_pair_apply (hd hv) (hd hz) _).trans (Prod.ext ?_ ?_)⟩
      · refine (key hv v).symm.trans ?_
        rw [show fderiv ℝ ((fun y => (φ y).im) ∘ e) (0, 0) = _ from hV _ he0]
        simp [v]
      · refine (key hz v).symm.trans ?_
        show d v = q.2
        simp only [v, map_add, map_smul, smul_eq_mul]
        rw [div_mul_cancel₀ _ hne]
        ring
    have hne : fderiv ℝ Z (0, 0) ((0 : EuclideanSpace ℝ (Fin 2)), 1) ≠ 0 := by
      intro h0
      have hZ0 : fderiv ℝ Z (0, 0) = 0 := ContinuousLinearMap.ext fun v => by
        rw [show v = (v.1, (0 : ℝ)) + v.2 • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) by simp,
          map_add, map_smul, hcrit, h0]
        simp
      have hxt : x₀ ∈ e.target := hex ▸ e.map_source he0
      have hsx : e.symm x₀ = (0, 0) := hex ▸ e.left_inv he0
      have hZd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, ℝ) Z (e.symm x₀) := by
        rw [hsx]
        exact ((hcd he hz _ he0).differentiableAt (by simp)).mdifferentiableAt
      refine hl.regular x₀ hzx ?_
      rw [Filter.EventuallyEq.mfderiv_eq (f := Z ∘ e.symm) (eventually_of_mem
          (e.open_target.mem_nhds hxt) fun y hy => congrArg z (e.right_inv hy).symm),
        mfderiv_comp x₀ hZd
          ((he'.contMDiffAt (e.open_target.mem_nhds hxt)).mdifferentiableAt (by simp)),
        mfderiv_eq_fderiv, hsx, hZ0]
      exact ContinuousLinearMap.zero_comp _
    rw [← hex]
    refine eventually_tilt_comp hφ hz he he0 ?_
    have hZ2 : ContDiffAt ℝ 2 Z 0 := (hcd he hz _ he0).of_le (WithTop.coe_le_coe.2 le_top)
    have hH1 : ContDiffAt ℝ 1 (P.height ∘ e) 0 :=
      (hcd he hh _ he0).of_le (by exact_mod_cast le_top)
    filter_upwards [eventually_tilt_of_nondegenerate hZ2 hH1 hcrit hne hnd hη,
      e.open_source.mem_nhds he0] with p hp hps h1 h2
    obtain ⟨a, ha1, ha2⟩ := hp (h1.trans (show r = Z 0 from (hzx.symm.trans (by rw [← hex]; rfl))))
      (hev p hps ▸ h2)
    refine ⟨(a, 1), ha1, by rw [hV p hps]; rfl, ?_⟩
    rw [hev p hps]
    exact ha2
  -- away from those points the sheet map is off one
  set A : Set N := ((P.side ∩ z ⁻¹' {r}) ∩ {x | 0 ≤ (φ x).re}) \ interior {x | Good x}
  have hA : IsCompact A := (((P.isCompact_side.inter_right
    (isClosed_singleton.preimage hz.continuous)).inter_right (isClosed_le continuous_const
      (Complex.continuous_re.comp hφ.contMDiff.continuous)))).diff isOpen_interior
  have hpos : ∀ x ∈ A, 0 < |(φ x).im| := fun x hx => abs_pos.2 fun h0 =>
    hx.2 (mem_interior_iff_mem_nhds.2
      (hloc x ⟨hx.1.1.1, hφ.eq_one_of_im_eq_zero hx.1.1.1 h0 hx.1.2⟩ hx.1.1.2))
  obtain ⟨δ, hδ, hδA⟩ := hA.exists_forall_le' (f := fun x => |(φ x).im|)
    (Complex.continuous_im.comp hφ.contMDiff.continuous).abs.continuousOn hpos
  refine ⟨δ, hδ, fun x hx hzx' him hlt hre => ?_⟩
  by_cases hxi : x ∈ interior {x | Good x}
  · exact interior_subset hxi hzx' him
  · exact absurd (hδA x ⟨⟨⟨hx, hzx'⟩, hre.le⟩, hxi⟩) (not_le.2 hlt)

end Piece

end Canon.Sutured

end
