/-
Solutions of the Seiberg-Witten equations of a three-manifold with vortices along closed orbits.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.ApproximateOperator
import Canon.Lemmas.SeibergWitten.VortexLine.ApproximateSolution
import Canon.Lemmas.SeibergWitten.VortexLine.NearbySolution

/-!
# The solutions on the three-manifold

Let the perturbation be a large multiple of the unit field of a stable Hamiltonian structure. For a
finite set of nondegenerate closed orbits and a vacuum that is singular along them there is a
solution of the Seiberg-Witten equations close to vortices along the orbits and to the vacuum
elsewhere, and the extended Hessian there has an inverse.

## Main results

* `SeibergWitten.VortexLine.IsApproximate.add`: small variations of approximate solutions.
* `SeibergWitten.VortexLine.exists_gradient_eq_zero`: the solutions.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex SeibergWitten.LargeField FarTopology.InstantonClosed
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {κ ρ : ℝ} {ι : Type*} {T : ι → LinearTube e}
  {q α : ι → ℂ → ℂ}

/-- A small smooth variation of an approximate solution. -/
theorem IsApproximate.add {x w h : MonopoleFloer.Field Y}
    {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {C δ : ℝ} (hw : IsApproximate T κ q α x η C ρ w)
    (hκ : 0 < κ) (hρ : 1 ≤ ρ) (hh : IsSmoothField h) (h₁ : ∀ y, ‖extendedSection (0, h) y‖ ≤ δ)
    (h₂ : ∀ k y, ‖frameDeriv e k h.2 y‖ ≤ δ) (hδ : 2 * δ * ρ ≤ 1) (hδ' : δ ≤ √(2 * κ)) :
    IsApproximate T κ q α x η (C + 1) ρ (w + h) := by
  have hi (y : Y) : ‖extendedSection (0, h) y‖ ^ 2 = ‖h.2 y‖ ^ 2 + 1 / 4 * ∑ k, h.1 y k ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_extendedSection, real_inner_self_eq_norm_sq]
    simp [sq]
  have h0 (y : Y) : 0 ≤ δ := (norm_nonneg _).trans (h₁ y)
  have h₃ (y : Y) : ‖h.2 y‖ ≤ δ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_ |>.trans (h₁ y)
    rw [hi]
    exact le_add_of_nonneg_right (by positivity)
  have h₄ (y : Y) : ‖h.1 y‖ ≤ 2 * δ := by
    refine (pi_norm_le_iff_of_nonneg (by linarith [h0 y])).2 fun k => ?_
    refine (abs_le_of_sq_le_sq (b := 2 * ‖extendedSection (0, h) y‖) ?_ (by positivity)).trans
      (mul_le_mul_of_nonneg_left (h₁ y) zero_le_two)
    have := Finset.single_le_sum (f := fun k => h.1 y k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ k)
    rw [mul_pow, hi]
    nlinarith [sq_nonneg ‖h.2 y‖]
  have hρ' : 0 < ρ := one_pos.trans_le hρ
  refine ⟨⟨hw.smooth.1.add hh.1, hw.smooth.2.add hh.2⟩, fun i p hp => ?_, fun y hy => ?_,
    fun R hR y hy => ?_⟩
  · have h₅ : extendedSection (0, w + h) = extendedSection (0, w) + extendedSection (0, h) := by
      rw [← map_add]
      simp
    have h₆ := hw.norm_sub_le i p hp
    set X := vortexSection κ (q i) (α i) ρ
        ((T i).rotation p.1) ((T i).shear p.1) p.2
    set Z := √(2 * κ) • pairValue 0 (η i p.1 (ρ * p.2))
    rw [h₅, Pi.add_apply, add_sub_right_comm, add_sub_right_comm]
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hρ'.le).trans ?_
    rw [add_mul]
    refine add_le_add h₆ ((mul_le_mul_of_nonneg_right (h₁ _) hρ'.le).trans ?_)
    nlinarith [h0 (T i p)]
  · obtain ⟨h₆, h₇⟩ := hw.norm_vacuum_le y hy
    have := h0 y
    constructor
    · rw [Prod.fst_add, Pi.add_apply, add_sub_right_comm]
      refine (norm_add_le _ _).trans (add_le_add h₆ ((h₄ y).trans ?_))
      nlinarith
    · rw [Prod.snd_add, Pi.add_apply, add_sub_right_comm]
      refine (norm_add_le _ _).trans (add_le_add h₇ ((h₃ y).trans ?_))
      nlinarith
  · obtain ⟨h₆, h₇, h₈⟩ := hw.le_norm R hR y hy
    have := h0 y
    have hR' : 0 ≤ ρ / R := by positivity
    refine ⟨?_, ?_, fun k => ?_⟩
    · have h₉ := norm_sub_norm_le (w.2 y) (-h.2 y)
      rw [sub_neg_eq_add, norm_neg] at h₉
      have h₁₀ : ρ * √(2 * κ) * (1 - (C + 1) / R - (C + 1) / ρ) =
          ρ * √(2 * κ) * (1 - C / R - C / ρ) - √(2 * κ) * (ρ / R) - √(2 * κ) := by
        field_simp
        ring
      rw [h₁₀]
      have h₁₁ : 0 ≤ √(2 * κ) * (ρ / R) := by positivity
      exact le_trans (by linarith [h₃ y]) h₉
    · rw [Prod.fst_add, Pi.add_apply, add_mul]
      refine (norm_add_le _ _).trans (add_le_add h₇ ((h₄ y).trans ?_))
      nlinarith
    · have h₉ : frameDeriv e k (w + h).2 y = frameDeriv e k w.2 y + frameDeriv e k h.2 y :=
        frameDeriv_fun_add e k (hw.smooth.2.mdifferentiableAt (by simp))
          (hh.2.mdifferentiableAt (by simp))
      rw [h₉, add_mul, add_mul]
      refine (norm_add_le _ _).trans (add_le_add (h₈ k) ((h₂ k y).trans ?_))
      nlinarith

variable [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

/-- **Interpolation** between the square mean and the fourth order. -/
theorem exists_jetNorm_three_pow_le {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : Y → P, ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ f →
        jetNorm e 3 f ^ 8 ≤ C * (meanNorm e f * jetNorm e 4 f ^ 7) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_jetNorm_sq_le (W := P) he 0
  obtain ⟨C₁, hC₁, h₁⟩ := exists_jetNorm_sq_le (W := P) he 1
  obtain ⟨C₂, hC₂, h₂⟩ := exists_jetNorm_sq_le (W := P) he 2
  refine ⟨C₂ ^ 4 * C₁ ^ 2 * C₀, by positivity, fun f hf => ?_⟩
  set X := jetNorm e 4 f
  have hX : 0 ≤ X := jetNorm_nonneg _ _
  have h (j : ℕ) : 0 ≤ jetNorm e j f := jetNorm_nonneg _ _
  have h₀' : jetNorm e 1 f ^ 2 ≤ C₀ * (meanNorm e f * X) := (h₀ f hf).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (jetNorm_mono (by norm_num) f) (h 0)) hC₀)
  have h₁' : jetNorm e 2 f ^ 2 ≤ C₁ * (jetNorm e 1 f * X) := (h₁ f hf).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (jetNorm_mono (by norm_num) f) (h 1)) hC₁)
  calc jetNorm e 3 f ^ 8 = (jetNorm e 3 f ^ 2) ^ 4 := by ring
    _ ≤ (C₂ * (jetNorm e 2 f * X)) ^ 4 := pow_le_pow_left₀ (sq_nonneg _) (h₂ f hf) 4
    _ = C₂ ^ 4 * X ^ 4 * (jetNorm e 2 f ^ 2) ^ 2 := by ring
    _ ≤ C₂ ^ 4 * X ^ 4 * (C₁ * (jetNorm e 1 f * X)) ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) h₁' 2) (by positivity)
    _ = C₂ ^ 4 * C₁ ^ 2 * X ^ 6 * jetNorm e 1 f ^ 2 := by ring
    _ ≤ C₂ ^ 4 * C₁ ^ 2 * X ^ 6 * (C₀ * (meanNorm e f * X)) :=
      mul_le_mul_of_nonneg_left h₀' (by positivity)
    _ = _ := by ring

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} [Fintype ι] {d : ι → ℕ}

/-- **The solutions on the three-manifold.** -/
theorem exists_gradient_eq_zero [PreconnectedSpace Y] (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (h : ∀ i, IsFramed κ (d i) (q i) (α i))
    {X Z : ι → ℕ → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hXZ : ∀ i, IsFormalSolution κ (q i) (α i)
      (T i).period (T i).rotation (T i).shear (X i) (Z i))
    {n : ι → ℕ} (m : ∀ i, Module.Basis (Fin (n i)) ℂ (zeroModes κ (q i) (α i)))
    (hm : ∀ i j, IsDecaying fun _ => m i j)
    (hA : ∀ i, ∃ A N, IsModeFlow (T i) κ (q i) (α i) (Z i 1) (m i) A N)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : IsStableField he v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hb0 : ∀ y, FrameHodge.codifferential he (fun k x => b x k) y = 0) {x : MonopoleFloer.Field Y}
    (hx : IsVacuum he u v (⋃ i, T i '' {p | p.2 = 0}) x)
    (hx' : ∀ i, ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < (T i).radius → x.2 (T i p) =
      ⟨0, 0, ((p.2 / ‖p.2‖) ^ d i).re, -((p.2 / ‖p.2‖) ^ d i).im⟩) :
    ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ (w : MonopoleFloer.Field Y)
      (hw : IsApproximate T κ q α x (fun i => Z i 1) C ρ w),
        gradient he u (perturbation v b (2 * κ * ρ ^ 2)) w = 0 ∧
          Function.Bijective (sliceOperator (he := he) hn isSmoothMap_zero hw.smooth) := by
  obtain ⟨hη, a, h₁⟩ := exists_isApproximate hT hd hκ h hXZ hu hu0 hv hb hb0 hx hx'
  rcases isEmpty_or_nonempty Y with hY | hY
  · obtain ⟨C, ρ₀, h₂⟩ := h₁ 0
    refine ⟨C 0, ρ₀, fun ρ hρ => ?_⟩
    obtain ⟨w, hw, -, -⟩ := h₂ ρ hρ
    refine ⟨w, hw, Prod.ext (funext fun y => isEmptyElim y) (funext fun y => isEmptyElim y),
      fun V W _ => FrameFields.ext' (funext fun y => isEmptyElim y),
      fun V => ⟨0, FrameFields.ext' (funext fun y => isEmptyElim y)⟩⟩
  have : ConnectedSpace Y := ⟨hY⟩
  obtain ⟨A, p, hA₀, h₂⟩ := exists_gradient_add_eq_zero (he := he) (v := v) (b := b) hu hu0 hn
    hv.smooth hv.codifferential_eq_zero hb hb0
  obtain ⟨B, hB, h₃⟩ := exists_jetNorm_gradient_le (he := he) hu hu0 hv.smooth hb (k := 4)
    (by norm_num)
  obtain ⟨I, hI, h₄⟩ := exists_jetNorm_three_pow_le (P := SpinorPair) he
  obtain ⟨S, hS, h₅⟩ := exists_norm_le_jetNorm (V := SpinorPair) he finrank_euclideanSpace_fin
  -- the order of the approximate solutions
  set M := 2 * a 5 + 2 with hM
  set N := 8 * (p * a 6 + 2) + 7 * M + 1 with hN'
  obtain ⟨C, ρ₁, h₆⟩ := h₁ N
  obtain ⟨c, ρ₂, hc, h₇⟩ := exists_norm_le_sliceOperator_of_isModeFlow hT hd hκ h hη m hm hA hn
    hu0 x (C 0)
  obtain ⟨c', ρ₃, hc', h₈⟩ := exists_norm_le_sliceOperator_of_isModeFlow hT hd hκ h hη m hm hA hn
    hu0 x (C 0 + 1)
  set B' := B * (1 + 2 * κ + C 5 ^ 2) with hB'
  have hB0 : 0 ≤ B' := by positivity
  set K₀ := 1 + |C 6| + c⁻¹ with hK₀
  have hK0 : 1 ≤ K₀ := by
    have : 0 ≤ c⁻¹ := by positivity
    linarith [abs_nonneg (C 6)]
  set Q := (A * K₀ ^ p) ^ 8 * I * B' ^ 7 * |C 0| with hQ
  refine ⟨C 0 + 1, max 1 (max ρ₁ (max ρ₂ (max ρ₃ (max Q (max (2 * S) (S / √(2 * κ))))))),
    fun ρ hρ => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ, hρ₁, hρ₂, hρ₃, hρQ, hρS, hρS'⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨w, hw, hwC, hwN⟩ := h₆ ρ hρ₁
  set r := 2 * κ * ρ ^ 2 with hr
  have hg := contMDiff_extendedSection (w := (0, gradient he u (perturbation v b r) w))
    ⟨contMDiff_const, isSmoothField_gradient_perturbation hn hv.smooth hb r hw.smooth⟩
  set j₀ := meanNorm e (extendedSection (0, gradient he u (perturbation v b r) w)) with hj₀
  set j₃ := jetNorm e 3 (extendedSection (0, gradient he u (perturbation v b r) w)) with hj₃
  have hj0 : 0 ≤ j₀ := ENNReal.toReal_nonneg
  have hj3 : 0 ≤ j₃ := jetNorm_nonneg _ _
  have hpow (i : ℕ) : 1 ≤ ρ ^ i := one_le_pow₀ hρ
  have h₉ :
      jetNorm e 4 (extendedSection (0, gradient he u (perturbation v b r) w)) ≤ B' * ρ ^ M := by
    refine (h₃ r w hw.smooth).trans ?_
    rw [hB', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hB
    have e₁ : jetNorm e (4 + 1) (extendedSection (0, w)) ^ 2 ≤ C 5 ^ 2 * ρ ^ M := by
      refine (pow_le_pow_left₀ (jetNorm_nonneg _ _) (hwC 5) 2).trans ?_
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ (by omega)) (sq_nonneg _)
    have e₂ : |r| ≤ 2 * κ * ρ ^ M := by
      rw [hr, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ (by omega)) (by positivity)
    have := hpow M
    linarith
  have h₁₀ : (A * (K₀ * ρ ^ a 6) ^ p * j₃ * ρ ^ 2) ^ 8 ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ hρ0
    rw [one_mul]
    calc (A * (K₀ * ρ ^ a 6) ^ p * j₃ * ρ ^ 2) ^ 8 * ρ =
          (A * K₀ ^ p) ^ 8 * ρ ^ (8 * (p * a 6 + 2) + 1) * j₃ ^ 8 := by
          rw [mul_pow K₀, ← pow_mul, mul_comm (a 6)]
          ring
      _ ≤ (A * K₀ ^ p) ^ 8 * ρ ^ (8 * (p * a 6 + 2) + 1) * (I * (j₀ * (B' * ρ ^ M) ^ 7)) :=
        mul_le_mul_of_nonneg_left ((h₄ _ hg).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (jetNorm_nonneg _ _) h₉ 7) hj0) hI))
          (by positivity)
      _ = (A * K₀ ^ p) ^ 8 * I * B' ^ 7 * (j₀ * ρ ^ N) := by
        rw [hN']
        ring
      _ ≤ Q := mul_le_mul_of_nonneg_left (hwN.trans (le_abs_self _)) (by positivity)
      _ ≤ ρ := hρQ
  have h₁₁ : A * (K₀ * ρ ^ a 6) ^ p * j₃ * ρ ^ 2 ≤ 1 :=
    (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 h₁₀
  have h₁₂ : A * (K₀ * ρ ^ a 6) ^ p * j₃ ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) (hpow 2)).trans h₁₁
  obtain ⟨g, hh, hh₁, hh₂⟩ := h₂ (K₀ * ρ ^ a 6) r w hw.smooth
    (one_le_mul_of_one_le_of_one_le hK0 (hpow _))
    ((hwC 6).trans (mul_le_mul_of_nonneg_right (by
      have : 0 ≤ c⁻¹ := by positivity
      linarith [le_abs_self (C 6)]) (by positivity)))
    (fun V => by
      have e₁ := h₇ ρ hρ₂ w hw V
      have e₂ : ‖V‖ ≤ c⁻¹ * ‖sliceOperator hn isSmoothMap_zero hw.smooth V‖ := by
        rwa [le_inv_mul_iff₀ hc]
      refine e₂.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact le_trans (by linarith [abs_nonneg (C 6)])
        (le_mul_of_one_le_right (by positivity) (hpow _)))
    h₁₂
  have hV := contMDiff_extendedSection (w := (0, g)) ⟨contMDiff_const, hh⟩
  set δ := S * jetNorm e 3 (extendedSection (0, g)) with hδ
  have hδ0 : 0 ≤ δ := mul_nonneg hS (jetNorm_nonneg _ _)
  have hδρ : δ * ρ ^ 2 ≤ S := by
    rw [hδ, mul_assoc]
    exact mul_le_of_le_one_right hS
      ((mul_le_mul_of_nonneg_right hh₁ (by positivity)).trans h₁₁)
  have hw' : IsApproximate T κ q α x (fun i => Z i 1) (C 0 + 1) ρ (w + g) := by
    refine hw.add hκ hρ hh (δ := δ) (fun y => ?_) (fun k y => ?_) ?_ ?_
    · exact (h₅ _ hV y).trans (mul_le_mul_of_nonneg_left (jetNorm_mono (by norm_num) _) hS)
    · have e₁ : frameDeriv e k g.2 y = (frameDeriv e k (extendedSection (0, g)) y).snd :=
        frameDeriv_clm_apply e k (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]) (hV.mdifferentiableAt (by simp))
      rw [e₁]
      refine (WithLp.norm_snd_le _ _).trans ((h₅ _ (contMDiff_frameDeriv' he k hV) y).trans
        (mul_le_mul_of_nonneg_left (jetNorm_frameDeriv_le 2 _ k) hS))
    · refine le_of_mul_le_mul_right ?_ hρ0
      linarith
    · have e₁ := (div_le_iff₀ (Real.sqrt_pos.2 (by positivity))).1 hρS'
      refine le_of_mul_le_mul_left (le_trans ?_ e₁) hρ0
      nlinarith
  refine ⟨w + g, hw', hh₂, ?_⟩
  have hinj : ∀ V, sliceOperator (he := he) hn isSmoothMap_zero hw'.smooth V = 0 → V = 0 :=
    fun V hV => by
      have e₁ := h₈ ρ hρ₃ _ hw' V
      rw [hV, norm_zero] at e₁
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right e₁ hc')
  exact ⟨(injective_iff_map_eq_zero _).2 hinj, surjective_sliceOperator hu hu0 hn hw'.smooth hinj⟩

end SeibergWitten.VortexLine
