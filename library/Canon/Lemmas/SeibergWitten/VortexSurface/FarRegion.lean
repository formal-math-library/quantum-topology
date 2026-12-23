/-
Away from a holomorphic curve the vortex along it changes slowly along every field of planes.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PlaneDerivative
import Canon.Lemmas.SeibergWitten.VortexSurface.Sobolev
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexMass

/-!
# The vortex away from the curve

Away from the zeros of a section the vortex of width `ρ⁻¹` along them has a bounded connection, and
its spinor is of size `ρ`, with derivatives of this size. So every field of planes is one of slow
directions there, and the weight can be constant.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.of_le_norm`: away from its zeros every section is
  normal.
* `SeibergWitten.VortexSurface.exists_isSlowRegion_of_le`: the slow regions away from the curve.
-/

open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]}

/-- Away from its zeros a bounded section satisfies the conditions on normal sections. -/
theorem IsNormalSection.of_le_norm (hσ : IsNormalSection he u v Ω σ P B)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C) {c : ℝ} (hc : 0 < c) :
    IsNormalSection he u v {p | c ≤ ‖σ p.1 p.2‖} σ P B := by
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have h1 {C : ℝ} (hC : 0 ≤ C) {t : ℝ} {y : Y} (hp : c ≤ ‖σ t y‖) :
      C ≤ C * (c ^ 2)⁻¹ * ‖σ t y‖ ^ 2 := by
    rw [mul_assoc]
    refine le_mul_of_one_le_right hC ?_
    rw [inv_mul_eq_div, one_le_div (by positivity)]
    exact pow_le_pow_left₀ hc.le hp 2
  have h2 (t : ℝ) (y : Y) (h : ℍ[ℝ]) (hh : ‖h‖ = 1) : ‖spinorDeriv he u P σ t y h‖ ≤
      K + 1 / 2 * K * K := by
    refine norm_sub_le_of_le ((hK.norm_deriv_le t y h).trans_eq (by rw [hh, mul_one])) ?_
    rw [norm_smul, norm_mul, norm_mul, norm_imQ (hn1 y), mul_one, Real.norm_of_nonneg (by norm_num)]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (by norm_num))
      (hK.norm_le t y) (norm_nonneg _) (by positivity)
    rw [hh, mul_one]
    exact hK.norm_form_le t y
  refine ⟨hσ.contMDiff, hσ.contMDiff_form, hσ.contMDiff_spinor, hσ.exists_norm_le, hσ.imQ_mul,
    hσ.imQ_mul_spinor, ⟨(4 * (K + 1 / 2 * K * K) + K * K + 4 * K * K * K) * (c ^ 2)⁻¹,
      fun t y hp => ?_⟩, ⟨((4 * K) ^ 2 + 1) * (c ^ 2)⁻¹, fun t y hp w _ => ?_⟩⟩
  · refine le_trans (norm_sub_le_of_le ((hK.norm_pathDirac_le fun k => h2 t y _ (norm_unit k)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hK.norm_le t y) hK0) _)) ?_)
        (h1 (by positivity) hp)
    rw [pathGradient_norm_sq (hσ.contMDiff.mdifferentiableAt (by simp)), norm_smul, norm_mul,
      norm_star, norm_smul, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
    have h3 := mul_le_mul ((hK.norm_normalVector_le t y (σ t y)).trans
      (mul_le_mul_of_nonneg_left (hK.norm_le t y) (by positivity))) (hK.norm_spinor_le t y)
      (norm_nonneg _) (by positivity)
    linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (h1 (by positivity) hp) (sq_nonneg ‖w‖))
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hK.norm_normalVector_le t y w) 2
    rw [mul_pow] at h3
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖normalVector e σ t y w‖]

variable [MeasurableSpace Y] [BorelSpace Y] {m : ℝ → Y → Fin 3 → ℝ}

/-- The derivatives along planes are not larger than all derivatives. -/
theorem pathMean_planeDeriv_le_sum
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hm1 : ∀ t y, m t y ⬝ᵥ m t y = 1) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {V : ℝ → Y → W} (hV : IsTestField Ω V) (k : Fin 4) :
    pathMean e (planeDeriv e v m V k) ≤
      ∑ i, pathMean e fun t y => pathDeriv e V t y (unit i) := by
  have h1 (i : Fin 4) : IsCompactPath fun t y => ‖pathDeriv e V t y (unit i)‖ :=
    (hV.pathDeriv he (unit i)).isCompactPath.of_eq_zero (hV.pathDeriv he (unit i)).1.continuous.norm
      fun t y h => by rw [h, norm_zero]
  have h2 (t : ℝ) (y : Y) : ‖planeDeriv e v m V k t y‖ ≤
      1 * ‖∑ i, ‖pathDeriv e V t y (unit i)‖‖ := by
    rw [one_mul, Real.norm_of_nonneg (by positivity), planeDeriv, pathDeriv_eq_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ((norm_inner_le_norm _ _).trans ?_)
    rw [norm_unit, one_mul]
    exact (norm_betaPart_le (hv1 t y) (hm1 t y) _).trans_eq (norm_unit k)
  refine ((IsCompactPath.sum Finset.univ fun i _ => h1 i).pathMean_le_mul he zero_le_one
    h2).trans ?_
  rw [one_mul]
  refine (IsCompactPath.pathMean_sum_le he Finset.univ fun i _ => h1 i).trans_eq ?_
  simp only [pathMean, norm_norm]

/-- **Away from the curve every field of planes is slow.** -/
theorem exists_isSlowRegion_of_le [T2Space Y] {κ : ℝ} {g : ℂ → ℝ}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B) (hg : IsProfile κ g)
    (hκ : 0 < κ)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
    (hml : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e m l t y‖ ≤ C)
    (hm1 : ∀ t y, m t y ⬝ᵥ m t y = 1) {c : ℝ} (hc : 0 < c) :
    ∃ K ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → IsSlowRegion he u v m {p | c ≤ ‖σ p.1 p.2‖} K ρ
      (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) fun _ _ => 1 := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hσ' := hσ.of_le_norm hn hn1 hv hvl hc
  obtain ⟨L, hL⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  have hL0 : 0 ≤ L := zero_le_one.trans hL.one_le
  obtain ⟨K₁, h1⟩ := hσ'.exists_forall_isSlowAlong (d := L + 1) hg hκ hn hn1 hv hvl hv1 hml
    (fun t y _ _ => hm1 t y) ⟨8 * L / c, fun t y hp _ w _ => by
      have h2 := hL.norm_normalVector_le t y w
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_imQ (hm1 t y), norm_imQ (hv1 t y), mul_one, one_mul]
      have h3 : 8 * L ≤ 8 * L / c * ‖σ t y‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        exact mul_le_mul_of_nonneg_left hp (by positivity)
      linarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg w)]⟩
  have hΩ : {p : ℝ × Y | c ≤ ‖σ p.1 p.2‖} ∩ {p | ‖σ p.1 p.2‖ < L + 1} = {p | c ≤ ‖σ p.1 p.2‖} :=
    Set.inter_eq_left.2 fun p _ => (hL.norm_le p.1 p.2).trans_lt (lt_add_one L)
  rw [hΩ] at h1
  obtain ⟨K₂, ρ₂, h2⟩ := hσ'.exists_hasMass hu hu0 hv hvl hv1 hg hκ
  obtain ⟨K₃, h3⟩ := hσ'.exists_le_norm_vortexSpinor hu hu0 hv hvl hv1 hg hκ 2
  obtain ⟨K₄, h4⟩ := exists_pathFour_le he SpinorPair
  obtain ⟨K, hK⟩ : ∃ K, ∀ x ∈ ({1, K₁, K₂, K₃, K₄ ^ 2} : Finset ℝ), x ≤ K := Finset.exists_le _
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀, ∀ x ∈ ({1, ρ₂, K₃, K₃ / c} : Finset ℝ), x ≤ ρ₀ := Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hK hρ₀
  obtain ⟨a0, a1, a2, a3, a4⟩ := hK
  obtain ⟨b0, b2, b3, b4⟩ := hρ₀
  refine ⟨K, ρ₀, fun ρ hρ => ?_⟩
  have hρ1 := b0.trans hρ
  obtain ⟨hA, hφ⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg (zero_lt_one.trans_le hρ1) hn hn1
    hv hv1 hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  have hS (V : ℝ → Y → SpinorPair) : 0 ≤ ∑ i, pathMean e fun t y => pathDeriv e V t y (unit i) :=
    Finset.sum_nonneg fun _ _ => pathMean_nonneg _
  refine ⟨hm, hA, hφ, contMDiff_const, h1 K a1 ρ hρ1, fun f hf => (h2 ρ (b2.trans hρ) f hf).trans
    (mul_le_mul_of_nonneg_right a2 (by positivity)), ⟨fun t y i _ => ⟨?_, ?_⟩, fun t y hp _ => ?_⟩,
      fun V k hV _ => ?_, fun V hV _ => ?_⟩
  · simpa using a0
  · rw [pathDeriv_const, abs_zero]
    exact zero_le_one.trans a0
  · refine (h3 ρ (b3.trans hρ) t y ?_).imp_left fun h => h.trans
      (mul_le_mul_of_nonneg_right a3 (norm_nonneg _))
    have h5 := (div_le_iff₀ hc).1 (b4.trans hρ)
    exact h5.trans (mul_le_mul_of_nonneg_left hp (zero_le_one.trans hρ1))
  · simp only [one_smul]
    refine (pathMean_planeDeriv_le_sum he hv1 hm1 hV k).trans (le_trans ?_ (le_mul_of_one_le_left
      (add_nonneg (add_nonneg (pathMean_nonneg _) (hS V)) (pathMean_nonneg V)) a0))
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (pathMean_nonneg _)) (pathMean_nonneg V)
  · simp only [one_smul]
    have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h4 V ⟨hV.1, hV.2.1, Set.subset_univ _⟩) 2
    have h6 := pathMeanOne_nonneg (e := e) V
    refine h5.trans ?_
    rw [mul_pow, sq (pathMeanOne e V), ← mul_assoc]
    refine mul_le_mul (mul_le_mul a4 ?_ h6 (zero_le_one.trans a0))
      (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hρ1) (pathMean_nonneg V))) h6
      (mul_nonneg (zero_le_one.trans a0) (add_nonneg (add_nonneg (pathMean_nonneg _) (hS V))
        (pathMean_nonneg V)))
    rw [pathMeanOne, add_comm]
    exact add_le_add_left (le_add_of_nonneg_left (pathMean_nonneg _)) _

end SeibergWitten.VortexSurface
