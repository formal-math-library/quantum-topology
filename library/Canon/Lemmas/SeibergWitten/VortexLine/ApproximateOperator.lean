/-
The extended Hessian at approximate solutions near closed orbits.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Approximate
import Canon.Lemmas.SeibergWitten.VortexLine.Framed
import Canon.Lemmas.SeibergWitten.VortexLine.GlobalEstimate
import Canon.Lemmas.SeibergWitten.VortexLine.ModeField

/-!
# The linearised equations at approximate solutions

The extended Hessian of a connection and a spinor that look like vortices of width `ρ⁻¹` along
closed orbits has small values only on the zero modes of the vortices. On these it is a linear
equation along the orbits, up to a small error. If this equation has no periodic solution but zero,
then the extended Hessian is bounded below by one constant for all large `ρ`.

## Main results

* `SeibergWitten.VortexLine.IsApproximate.exists_forall`: approximate solutions satisfy the
  conditions of the linear estimate.
* `SeibergWitten.VortexLine.exists_norm_le_sliceOperator_of_isModeFlow`: the lower bound.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex
open FarTopology.InstantonClosed (FrameFields meanNorm jetNorm jetNorm_nonneg)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {κ : ℝ}
  {ι : Type*} [Fintype ι] {T : ι → LinearTube e} {q α : ι → ℂ → ℂ}

/-- Approximate solutions satisfy the conditions of the linear estimate. -/
theorem IsApproximate.exists_forall {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hη : ∀ i, IsDecaying (η i)) (x : MonopoleFloer.Field Y) (C R₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ρ₀, R₀ ≤ R ∧ 0 < ρ₀ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w, IsApproximate T κ q α x η C ρ w →
      (∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < 2 * R / ρ → ‖extendedSection (0, w) (T i p) -
        vortexSection κ (q i) (α i) ρ ((T i).rotation p.1) ((T i).shear p.1) p.2‖ ≤ ε * ρ) ∧
      ∀ y, (∀ i, y ∉ (T i).image (R / ρ)) → ρ * √(2 * κ) / 2 ≤ ‖w.2 y‖ ∧ ‖w.1 y‖ ≤ ε * ρ ∧
        ∀ k, ‖frameDeriv e k w.2 y‖ ≤ ε * ρ ^ 2 := by
  have hb (i : ι) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t z, ‖η i t z‖ ≤ B := by
    obtain ⟨c, hc, h⟩ := isDecaying_iff.1 (hη i)
    obtain ⟨B, hB, h'⟩ := h.exists_nonneg 0
    refine ⟨B, hB, fun t z => ?_⟩
    have h1 := h' (t, z)
    rw [norm_iteratedFDeriv_zero] at h1
    refine h1.trans (mul_le_of_le_one_right hB (Real.exp_le_one_iff.2 ?_))
    simpa using mul_nonneg hc.le (norm_nonneg z)
  choose B hB0 hB using hb
  have hr (i : ι) := (T i).radius_pos
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = |R₀| + 1 + 4 * |C| + 2 * |C| / ε := ⟨_, rfl⟩
  have hC := abs_nonneg C
  have hCε : 0 ≤ 2 * |C| / ε := by positivity
  have hR0 : 0 < R := by linarith [abs_nonneg R₀]
  have hs0 : 0 ≤ ∑ i, 6 * R / (T i).radius := Finset.sum_nonneg fun i _ => by
    have := hr i
    positivity
  have hs1 : 0 ≤ (|C| + √(2 * κ) * ∑ i, B i) / ε := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hB0 i
    positivity
  refine ⟨R, 1 + 4 * |C| + 2 * |C| / ε + ∑ i, 6 * R / (T i).radius +
    (|C| + √(2 * κ) * ∑ i, B i) / ε, by linarith [le_abs_self R₀], by linarith,
    fun ρ hρ w hw => ⟨fun i p hp => ?_, fun y hy => ?_⟩⟩
  · have hρ1 : 1 ≤ ρ := by linarith
    have h1 : 6 * R / (T i).radius ≤ ρ := by
      have := Finset.single_le_sum (f := fun i => 6 * R / (T i).radius)
        (fun j _ => by have := hr j; positivity) (Finset.mem_univ i)
      linarith
    rw [div_le_iff₀ (hr i)] at h1
    have h2 : 2 * R / ρ ≤ (T i).radius / 3 := by
      rw [div_le_div_iff₀ (by linarith) three_pos]
      linarith
    have h3 := hw.norm_sub_le i p (hp.trans_le h2)
    have h4 : (|C| + √(2 * κ) * ∑ i, B i) / ε ≤ ρ := by linarith
    rw [div_le_iff₀ hε] at h4
    have h5 : ‖√(2 * κ) • pairValue 0 (η i p.1 (ρ * p.2))‖ ≤ √(2 * κ) * ∑ i, B i := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
      have h6 := norm_pairValue_sq 0 (η i p.1 (ρ * p.2))
      rw [norm_zero, zero_pow two_ne_zero, zero_add] at h6
      rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h6]
      exact (hB i _ _).trans (Finset.single_le_sum (fun i _ => hB0 i) (Finset.mem_univ i))
    have h7 := norm_le_norm_add_norm_sub' (extendedSection (0, w) (T i p) -
      vortexSection κ (q i) (α i) ρ ((T i).rotation p.1) ((T i).shear p.1) p.2)
      (√(2 * κ) • pairValue 0 (η i p.1 (ρ * p.2)))
    have h8 := (le_mul_of_one_le_right (norm_nonneg _) hρ1).trans (h3.trans (le_abs_self C))
    linarith
  · have hρ0 : 0 < ρ := by linarith
    obtain ⟨h1, h2, h3⟩ := hw.le_norm R hR0 y hy
    have h4 : |C| / R ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hR0 four_pos]
      linarith [abs_nonneg R₀]
    have h5 : |C| / ρ ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hρ0 four_pos]
      linarith
    have h6 : |C| / R ≤ ε / 2 := by
      have h7 : 2 * |C| / ε ≤ R := by linarith [abs_nonneg R₀]
      rw [div_le_iff₀ hε] at h7
      rw [div_le_iff₀ hR0]
      linarith
    have h7 : 2 * |C| / ε ≤ ρ := by linarith
    rw [div_le_iff₀ hε] at h7
    have h8 : C * (1 + ρ / R) ≤ ε * ρ := by
      calc _ ≤ |C| * (1 + ρ / R) := by gcongr; exact le_abs_self C
        _ = |C| + |C| / R * ρ := by ring
        _ ≤ ε * ρ / 2 + ε / 2 * ρ := by gcongr; linarith
        _ = _ := by ring
    refine ⟨le_trans ?_ h1, h2.trans h8, fun k => (h3 k).trans ?_⟩
    · have h9 : C / R ≤ |C| / R := by gcongr; exact le_abs_self C
      have h10 : C / ρ ≤ |C| / ρ := by gcongr; exact le_abs_self C
      rw [div_eq_mul_inv]
      gcongr
      linarith
    · calc _ = ρ * (C * (1 + ρ / R)) := by ring
        _ ≤ ρ * (ε * ρ) := by gcongr
        _ = _ := by ring

variable [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {d : ι → ℕ}
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The extended Hessian at approximate solutions** is bounded below. -/
theorem exists_norm_le_sliceOperator_of_isModeFlow (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (h : ∀ i, IsFramed κ (d i) (q i) (α i))
    {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hη : ∀ i, IsCorrection (T i) κ (q i) (α i) (η i))
    {n : ι → ℕ} (m : ∀ i, Module.Basis (Fin (n i)) ℂ (zeroModes κ (q i) (α i)))
    (hm : ∀ i j, IsDecaying fun _ => m i j)
    (hA : ∀ i, ∃ A N, IsModeFlow (T i) κ (q i) (α i) (η i) (m i) A N)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ y, u y ≠ 0)
    (x : MonopoleFloer.Field Y) (C : ℝ) :
    ∃ c ρ₀, 0 < c ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w (hw : IsApproximate T κ q α x η C ρ w)
      (V : FrameFields he SpinorPair),
      c * ‖V‖ ≤ ‖sliceOperator hn isSmoothMap_zero hw.smooth V‖ := by
  have hq (i : ι) : ∃ C, ∀ z, ‖q i z‖ ≤ C := by
    obtain ⟨K, hK⟩ := (h i).exists_connection_le 0
    exact ⟨K, fun z => by simpa using (hK z).1⟩
  obtain ⟨ε, R₀, hε, h1⟩ := exists_le_sliceOperator_add_mode hT hd hκ (fun i => (h i).isVortex) hq m
    hn hu0
  obtain ⟨R, ρ₁, hR, hρ₁, h2⟩ := IsApproximate.exists_forall (T := T) (κ := κ) (q := q) (α := α)
    (fun i => (hη i).isDecaying) x C R₀ hε
  obtain ⟨c, ρ₂, hc, h3⟩ := h1 R hR
  choose A N hA using hA
  choose K ρ₃ hK hρ₃ h4 using fun i => (hT i).exists_modeField hκ hn (hm i) (hA i) (hq i)
    (hη i).isDecaying C
  have hK' : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => hK i
  set k := √c with hk
  have hk0 : 0 < k := Real.sqrt_pos.2 hc
  refine ⟨k / (2 * (1 + ∑ i, K i)), max (max ρ₁ ρ₂) (max (1 + ∑ i, ρ₃ i) (2 * (∑ i, K i) / k)),
    by positivity, fun ρ hρ w hw V => ?_⟩
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := max_le_iff.1 hρ |>.imp max_le_iff.1 max_le_iff.1
  have hρ₃' (i : ι) : ρ₃ i ≤ ρ := by
    have h5 := Finset.single_le_sum (f := ρ₃) (fun j _ => zero_le_one.trans (hρ₃ j))
      (Finset.mem_univ i)
    linarith
  have hρ1 : 1 ≤ ρ := le_trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => zero_le_one.trans (hρ₃ i))) k3
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  choose V' P σ hσ hσl hP hV' ho h5 h6 using fun i => h4 i ρ (hρ₃' i) w hw.smooth
    (hw.norm_sub_le i) V
  obtain ⟨h7, h8⟩ := h2 ρ k1 w hw
  have hsum (V : ι → FrameFields he SpinorPair) (y : Y) : (∑ i, V i) y = ∑ i, V i y :=
    map_sum (⟨⟨fun V => V y, rfl⟩, fun _ _ => rfl⟩ : FrameFields he SpinorPair →+ SpinorPair) _ _
  have h9 := h3 ρ k2 w hw.smooth (V - ∑ i, V' i) σ h7 h8 (fun i => ⟨hσ i, hσl i⟩) fun i t j => by
    refine Eq.trans (setIntegral_congr_fun measurableSet_ball fun z hz => ?_) (ho i t j)
    have h10 : (∑ i, V' i) (T i (t, z)) = V' i (T i (t, z)) := by
      rw [hsum]
      exact Finset.sum_eq_single i (fun j _ hj => hV' j _ fun h => Set.disjoint_left.1 (hd hj) h
        ⟨(t, z), by simpa using hz, rfl⟩) fun h => (h (Finset.mem_univ i)).elim
    simp only [FrameFields.coe_sub, Pi.sub_apply, h10]
  set L := sliceOperator hn isSmoothMap_zero hw.smooth with hL
  have h10 : (fun y => L (V - ∑ i, V' i) y + ∑ i, (T i).extend ((T i).firstField ρ
      fun t => ∑ j, σ i t j • (m i j : ℂ → EuclideanSpace ℂ (Fin 2))) y) =
      ⇑(L V - ∑ i, (L (V' i) - P i)) := by
    funext y
    simp only [map_sub, map_sum, FrameFields.coe_sub, Pi.sub_apply, hsum, hP,
      Finset.sum_sub_distrib]
    abel
  rw [h10, ← FrameFields.norm_eq] at h9
  set J : ι → ℝ := fun i => ∫ t in 0..(T i).period, ‖σ i t‖ ^ 2 with hJ
  have hJ0 (i : ι) : 0 ≤ J i :=
    intervalIntegral.integral_nonneg (T i).period_pos.le fun t _ => sq_nonneg _
  set S := √(∑ i, J i) with hS
  have hS2 : S ^ 2 = ∑ i, J i := Real.sq_sqrt (Finset.sum_nonneg fun i _ => hJ0 i)
  have hJS (i : ι) : √(J i) ≤ S :=
    Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ => hJ0 i) (Finset.mem_univ i))
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hE : ρ * ‖∑ i, (L (V' i) - P i)‖ ≤ (∑ i, K i) * S := by
    calc _ ≤ ρ * ∑ i, ‖L (V' i) - P i‖ := by gcongr; exact norm_sum_le _ _
      _ = ∑ i, ρ * ‖L (V' i) - P i‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ i, K i * S := Finset.sum_le_sum fun i _ => (h5 i).trans (by
          gcongr
          · exact hK i
          · exact hJS i)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hV : ‖∑ i, V' i‖ ≤ (∑ i, K i) * S := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (h6 i).trans ?_)
    gcongr
    · exact hK i
    · exact hJS i
  set X := ‖L V - ∑ i, (L (V' i) - P i)‖ with hX
  have hX1 : X ≤ ‖L V‖ + k / 2 * S := by
    refine (norm_sub_le _ _).trans ((add_le_add_iff_left _).2 ?_)
    rw [div_le_iff₀ hk0] at k4
    refine le_of_mul_le_mul_left (hE.trans ?_) hρ0
    calc _ ≤ ρ * k / 2 * S := by gcongr; linarith
      _ = _ := by ring
  have hk2 : k ^ 2 = c := Real.sq_sqrt hc.le
  have hX2 : k * S ≤ X := by
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 (le_trans ?_ h9)
    rw [mul_pow, hk2, hS2]
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  have hX3 : k * (ρ * ‖V - ∑ i, V' i‖) ≤ X := by
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 (le_trans ?_ h9)
    rw [mul_pow, hk2, mul_pow, ← hS2]
    gcongr
    rw [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have hX4 : k * S ≤ 2 * ‖L V‖ := by linarith
  have hV1 : ‖V‖ ≤ ‖V - ∑ i, V' i‖ + ‖∑ i, V' i‖ := by
    simpa using norm_add_le (V - ∑ i, V' i) (∑ i, V' i)
  have hV2 : ‖V - ∑ i, V' i‖ ≤ ρ * ‖V - ∑ i, V' i‖ := le_mul_of_one_le_left (norm_nonneg _) hρ1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc k * ‖V‖ ≤ k * (ρ * ‖V - ∑ i, V' i‖ + (∑ i, K i) * S) := by
        gcongr
        linarith
    _ = k * (ρ * ‖V - ∑ i, V' i‖) + (∑ i, K i) * (k * S) := by ring
    _ ≤ 2 * ‖L V‖ + (∑ i, K i) * (2 * ‖L V‖) := add_le_add (by linarith) (by gcongr)
    _ = _ := by ring

end SeibergWitten.VortexLine
