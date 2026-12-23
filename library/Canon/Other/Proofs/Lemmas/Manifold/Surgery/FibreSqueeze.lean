import Canon.Other.Proofs.Lemmas.Manifold.BorromeanTubes
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Squeezing a solid torus round a core and one disc

An open set of the solid torus that holds the core and the disc of radius `r` at angle one holds
the image of a squeeze of the whole solid torus fibre by fibre, which fixes the core, keeps real
points real and carries the unit circle at angle one onto the circle of radius `r`.

## Main results

* `Canon.SlamDunk.exists_fibreSqueeze`
-/

noncomputable section

open Set Topology Function Metric
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.SlamDunk

open BorromeanTubes (squeeze norm_squeeze_lt injective_squeeze isLocalDiffeomorph_squeeze)

/-- The fibrewise scaling of the disc by a smooth positive function. -/
def fibreScale (κ : Circle → ℝ) (hκ : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ κ) (h0 : ∀ z, κ z ≠ 0) :
    (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun p := (p.1, κ p.1 • p.2)
  invFun p := (p.1, (κ p.1)⁻¹ • p.2)
  left_inv p := by simp [h0]
  right_inv p := by simp [h0]
  contMDiff_toFun := contMDiff_fst.prodMk
    ((contDiff_fst.smul contDiff_snd).contMDiff.comp
      ((hκ.comp contMDiff_fst).prodMk_space contMDiff_snd))
  contMDiff_invFun := contMDiff_fst.prodMk
    ((contDiff_fst.smul contDiff_snd).contMDiff.comp
      (((hκ.inv₀ h0).comp contMDiff_fst).prodMk_space contMDiff_snd))

/-- A fibrewise squeeze of the solid torus into an open set about the core and one disc. -/
theorem exists_fibreSqueeze {W : Set (Circle × ℂ)} (hW : IsOpen W) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hW0 : ∀ z : Circle, (z, (0 : ℂ)) ∈ W)
    (hW1 : ∀ w : ℂ, ‖w‖ ≤ r₀ → ((1 : Circle), w) ∈ W) :
    ∃ S : Circle × ℂ → Circle × ℂ,
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ S ∧ Injective S ∧
      (∀ q, S q ∈ W) ∧ (∀ z, S (z, 0) = (z, 0)) ∧ (∀ q, (S q).1 = q.1) ∧
      (∀ q, q.2.im = 0 → (S q).2.im = 0) ∧ ∀ u : Circle, S (1, (u : ℂ)) = (1, r₀ • (u : ℂ)) := by
  -- the thickness near angle one
  obtain ⟨u, v, hu, hv, hu1, hvs, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : Circle))) (isCompact_closedBall (0 : ℂ) r₀) hW
    fun q hq => by
      rw [← Prod.mk.eta (p := q), show q.1 = 1 from hq.1]
      exact hW1 _ (mem_closedBall_zero_iff.1 hq.2)
  obtain ⟨d, hd, hdv⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_cthickening_subset_open
    hv hvs
  rw [cthickening_closedBall hd.le hr₀.le] at hdv
  set δ : ℝ := d + r₀ with hδdef
  have hδ0 : 0 < δ := by positivity
  -- the thickness elsewhere
  obtain ⟨u', v', -, hv', hu', hv'0, huv'⟩ := generalized_tube_lemma
    (isCompact_univ (X := Circle)) (isCompact_singleton (x := (0 : ℂ))) hW
    fun q hq => by
      rw [← Prod.mk.eta (p := q), show q.2 = 0 from hq.2]
      exact hW0 _
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv' 0 (hv'0 rfl)
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.1 hu 1 (hu1 rfl)
  let f : ContDiffBump (1 : ℂ) := ⟨r / 2, r, by linarith, by linarith⟩
  set m : ℝ := min (1 / 2) (ε / δ) with hm
  have hm0 : 0 < m := lt_min (by norm_num) (div_pos hε hδ0)
  have hm1 : m ≤ 1 / 2 := min_le_left _ _
  let κ : Circle → ℝ := fun z => m + (1 - m) * f (z : ℂ)
  have hκ : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ κ :=
    (contDiff_const.add (contDiff_const.mul f.contDiff)).contMDiff.comp
      (contMDiff_coe_sphere (n := 1))
  have hκb : ∀ z, 0 < κ z ∧ κ z ≤ 1 := fun z => by
    have := f.nonneg (x := (z : ℂ))
    have := f.le_one (x := (z : ℂ))
    constructor <;> simp only [κ] <;> nlinarith
  have hκ1 : κ 1 = 1 := by
    simp [κ, f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)]
  have hfit : ∀ (z : Circle) (w : ℂ), ‖w‖ < δ → (z, κ z • w) ∈ W := by
    intro z w hw
    have hn : ‖κ z • w‖ = κ z * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg (hκb z).1.le]
    by_cases hz : z ∈ u
    · refine huv ⟨hz, hdv (mem_closedBall_zero_iff.2 ?_)⟩
      rw [hn]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hκb z).2).trans hw.le
    · refine huv' ⟨hu' (mem_univ _), hεv (mem_ball_zero_iff.2 ?_)⟩
      have h0 : f (z : ℂ) = 0 := f.zero_of_le_dist
        (le_of_not_gt fun h => hz (hru (show dist (z : ℂ) ((1 : Circle) : ℂ) < r by
          rwa [Circle.coe_one])))
      rw [hn, show κ z = m by simp [κ, h0]]
      calc m * ‖w‖ ≤ ε / δ * ‖w‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ hδ0]; exact mul_lt_mul_of_pos_left hw hε
  -- the coordinates of the disc
  have hgap : 0 < δ ^ 2 - (r₀) ^ 2 := by nlinarith
  set a : ℝ := r₀ / √(δ ^ 2 - (r₀) ^ 2) with hadef
  have ha : 0 < a := by positivity
  have hsq : ∀ w : ℂ, ‖w‖ = 1 → squeeze δ (a • w) = r₀ • w := fun w hw => by
    rw [squeeze, OpenPartialHomeomorph.univUnitBall_apply, smul_smul, smul_smul]
    congr 1
    rw [norm_smul, hw, mul_one, Real.norm_of_nonneg ha.le,
      show √(1 + a ^ 2) = δ / √(δ ^ 2 - (r₀) ^ 2) by
        rw [show 1 + a ^ 2 = δ ^ 2 / (δ ^ 2 - (r₀) ^ 2) by
          rw [hadef, div_pow _ √_, Real.sq_sqrt hgap.le, eq_div_iff hgap.ne', add_mul,
            div_mul_cancel₀ _ hgap.ne']
          ring,
          Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ0.le], hadef]
    have hR0 := (Real.sqrt_pos.2 hgap).ne'
    generalize √(δ ^ 2 - (r₀) ^ 2) = R at hR0 ⊢
    field_simp
  let S : Circle × ℂ → Circle × ℂ := fun q => (q.1, κ q.1 • squeeze δ (a • q.2))
  have hS : ∀ q, S q ∈ W := fun q => hfit _ _ (norm_squeeze_lt hδ0 _)
  have hSld : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ S := fun q => by
    have h1 := (fibreScale (fun _ => a) contMDiff_const fun _ => ha.ne').isLocalDiffeomorph q
    have h2 : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
        (Prod.map id (squeeze δ)) (q.1, a • q.2) :=
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph q.1).prodMap
        (isLocalDiffeomorph_squeeze hδ0.ne' _)
    exact (h1.comp _ _ h2).comp _ _
      ((fibreScale κ hκ fun z => (hκb z).1.ne').isLocalDiffeomorph _)
  have hSinj : Injective S := fun p q e => by
    have e1 : p.1 = q.1 := (congrArg Prod.fst e :)
    have e2 : κ p.1 • squeeze δ (a • p.2) = κ q.1 • squeeze δ (a • q.2) := (congrArg Prod.snd e :)
    rw [e1] at e2
    exact Prod.ext e1 (smul_right_injective ℂ ha.ne' (injective_squeeze hδ0.ne'
      (smul_right_injective ℂ (hκb q.1).1.ne' e2)))
  refine ⟨S, hSld, hSinj, hS, fun z => ?_, fun q => rfl, fun q hq => ?_, fun u => ?_⟩
  · simp [S, BorromeanTubes.squeeze_zero]
  · simp [S, squeeze, OpenPartialHomeomorph.univUnitBall_apply, hq]
  · simp only [S, hκ1, one_smul, hsq _ (Circle.norm_coe u)]

end Canon.SlamDunk
