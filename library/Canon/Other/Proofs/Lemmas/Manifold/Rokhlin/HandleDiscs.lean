import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.HandleBox
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TurnDisc

/-!
# The discs of a middle handle

In the box of a middle handle the first coordinate of the chart points like the conjugate of the
last pair of coordinates, turned by a right angle, and the second like the first pair. Beside the
core there is a triangle in the box going once round the cocore whose boundary is the image of a
pushed-off attaching circle, and the cocore contains one going once round the core with boundary
at the upper level.

## Main results

* `Canon.Bordism.MiddleHandles.exists_coreTriangle`
* `Canon.Bordism.MiddleHandles.exists_cocoreTriangle`
-/

noncomputable section

open Set Filter Topology
open scoped ComplexConjugate

namespace Canon

open BoxCochain

section saddleBox

variable {δ R₁ R₂ : ℝ} (hδ : 0 < δ) (h₁ : 0 < R₁) (h₂ : 0 < R₂)
include hδ h₁ h₂

/-- The directions of the coordinates of a point of the box. -/
theorem exists_pos_saddleBox_eq (w : Fin 4 → ℝ) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ (saddleBox δ R₁ R₂ w).1 = r • (Complex.I * conj (offCocorePair w)) ∧
      (saddleBox δ R₁ R₂ w).2 = s • offCorePair w := by
  have hk : 0 < (√(1 + ‖Complex.I * conj (squeeze R₁ (offCocorePair w))‖ *
      ‖squeeze R₂ (offCorePair w)‖ / δ))⁻¹ := inv_pos.2 (zero_lt_one.trans_le
    (one_le_shrinkFactor hδ (Complex.I * conj (squeeze R₁ (offCocorePair w)),
      squeeze R₂ (offCorePair w))))
  refine ⟨_ * (R₁ * (√(1 + ‖offCocorePair w‖ ^ 2))⁻¹),
    _ * (R₂ * (√(1 + ‖offCorePair w‖ ^ 2))⁻¹), mul_pos hk (by positivity),
    mul_pos hk (by positivity), ?_, ?_⟩
  · simp only [saddleBox, shrinkPair, Prod.smul_fst]
    rw [mul_smul]
    congr 1
    rw [squeeze_eq h₁, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
    ring
  · simp only [saddleBox, shrinkPair, Prod.smul_snd]
    rw [mul_smul, squeeze_eq h₂]

/-- The pairs with small product of the norms are in the box when grown they are inside the
radii. -/
theorem exists_saddleBox_eq_of_growPair {p : ℂ × ℂ} (hp : ‖p.1‖ * ‖p.2‖ < δ)
    (hg₁ : ‖(growPair δ p).1‖ < R₁) (hg₂ : ‖(growPair δ p).2‖ < R₂) :
    ∃ w, saddleBox δ R₁ R₂ w = p := by
  obtain ⟨u, hu⟩ := exists_squeeze_eq h₁ (z := conj (-Complex.I * (growPair δ p).1))
    (by simpa using hg₁)
  obtain ⟨v, hv⟩ := exists_squeeze_eq h₂ hg₂
  refine ⟨![v.re + 1 / 2, v.im + 1 / 2, u.re + 1 / 2, u.im + 1 / 2], ?_⟩
  have e1 : offCocorePair ![v.re + 1 / 2, v.im + 1 / 2, u.re + 1 / 2, u.im + 1 / 2] = u := by
    apply Complex.ext <;> simp [centredPair]
  have e2 : offCorePair ![v.re + 1 / 2, v.im + 1 / 2, u.re + 1 / 2, u.im + 1 / 2] = v := by
    apply Complex.ext <;> simp [centredPair]
  rw [saddleBox, e1, e2, hu, hv, Complex.conj_conj, ← mul_assoc, mul_neg, Complex.I_mul_I,
    neg_neg, one_mul]
  exact shrinkPair_growPair hδ hp

end saddleBox

namespace Bordism.MiddleHandles

variable {M : ClosedOrientedManifold 3} {W : Bordism M (ClosedOrientedManifold.empty 3)}
  {N N' : ClosedOrientedManifold 3} {f : W.carrier → ℝ} {a b : ℝ} {ι : N.carrier → W.carrier}
  {ι' : N'.carrier → W.carrier} {H : W.MiddleHandles f a b ι ι'} {l h : ℝ}

/-- A family of points of the chart inside the box is carried to the box. -/
theorem exists_lift_of_growPair (hl : H.IsWindow l h) (j : Fin H.count)
    (P : C(ℂ, ℂ × ℂ)) (hP : ∀ z, ‖(P z).1‖ * ‖(P z).2‖ < H.width)
    (hP₁ : ∀ z, ‖(growPair H.width (P z)).1‖ < (H.boxRadii l h j).1)
    (hP₂ : ∀ z, ‖(growPair H.width (P z)).2‖ < (H.boxRadii l h j).2) :
    ∃ τ : SingularSimplex (Fin 4 → ℝ) 2, ∀ t,
      saddleBox H.width (H.boxRadii l h j).1 (H.boxRadii l h j).2 (τ t) = P (originTriangle t) := by
  obtain ⟨hp1, hp2⟩ := hl.radii_pos j
  obtain ⟨τ, hτ⟩ := exists_comp_eq
    (β := ⟨_, (isOpenEmbedding_saddleBox (R₁ := (H.boxRadii l h j).1)
      (R₂ := (H.boxRadii l h j).2) H.width_pos).continuous⟩)
    (isOpenEmbedding_saddleBox H.width_pos).isEmbedding (σ := P.comp originTriangle) (by
      rintro _ ⟨t, rfl⟩
      exact exists_saddleBox_eq_of_growPair H.width_pos hp1 hp2 (hP _) (hP₁ _) (hP₂ _))
  exact ⟨τ, DFunLike.congr_fun hτ⟩

/-- Beside the core a triangle of the box turns once round the cocore, and its boundary runs
clockwise round the attaching circle pushed off to a small positive `w₀`. -/
theorem exists_coreTriangle (hl : H.IsWindow l h) (j : Fin H.count) :
    ∃ (τ : SingularSimplex (Fin 4 → ℝ) 2) (w₀ : ℝ), 0 < w₀ ∧ planeCocycle offCocorePair τ = 1 ∧
      (∀ t, offCorePair (τ t) ≠ 0) ∧
      ∀ (i : Fin 3) (t : stdSimplex ℝ (Fin 2)), ∃ (z : Circle) (r : ℝ), 0 < r ∧
        (z : ℂ) = r • (Complex.I * conj (originTriangle.face i t)) ∧
        handleBox hl j (τ.face i t) = ι (H.tube j (z, (w₀ : ℂ))) := by
  obtain ⟨hp1, hp2⟩ := hl.radii_pos j
  have hw := H.width_pos
  set s := H.value j - a
  have hs : 0 < s := sub_pos.2 (H.value_mem j).1
  have hm : Continuous fun w : ℝ => ‖squeeze H.width (w : ℂ)‖ :=
    ((isOpenEmbedding_squeeze H.width).continuous.comp Complex.continuous_ofReal).norm
  let ra : ℝ → ℝ := fun w => saddleRadius ‖squeeze H.width (w : ℂ)‖ s
  have hra : Continuous ra := by unfold ra saddleRadius; fun_prop
  have hra0 : ∀ w, 0 < ra w := fun w => saddleRadius_pos (.inr hs)
  let k : ℝ → ℝ := fun w => √(1 - ‖squeeze H.width (w : ℂ)‖ / H.width)
  have hk : Continuous k := by unfold k; fun_prop
  have hk0 : k 0 = 1 := by simp [k, squeeze_zero]
  have e0 : ra 0 = √s := by
    simp only [ra, saddleRadius, Complex.ofReal_zero, squeeze_zero, norm_zero]
    congr 1
    simp [Real.sqrt_sq hs.le]
  have hev : ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < w ∧ ra w < (H.boxRadii l h j).1 * k w ∧
      ‖squeeze H.width (w : ℂ)‖ < (H.boxRadii l h j).2 * (k w * ra w) := by
    refine eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds ?_)
    refine (hra.continuousAt.eventually_lt (g := fun w => (H.boxRadii l h j).1 * k w)
      (by fun_prop) ?_).and (hm.continuousAt.eventually_lt
        (g := fun w => (H.boxRadii l h j).2 * (k w * ra w)) (by fun_prop) ?_)
    · rw [hk0, mul_one, e0]
      exact Real.sqrt_lt_sqrt hs.le (by linarith [hl.lt_a])
    · simp only [hk0, one_mul, Complex.ofReal_zero, squeeze_zero, norm_zero]
      exact mul_pos hp2 (hra0 0)
  obtain ⟨w₀, hw0, h1, h2⟩ := hev.exists
  set m := ‖squeeze H.width (w₀ : ℂ)‖
  have hmδ : m < H.width := norm_squeeze_lt hw _
  set r := ra w₀
  have hr : 0 < r := hra0 w₀
  set y : ℂ := r⁻¹ • squeeze H.width (w₀ : ℂ)
  have hy : ‖y‖ = m / r := by
    rw [show ‖y‖ = ‖r⁻¹‖ * m from norm_smul _ _, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
      inv_mul_eq_div]
  let P : C(ℂ, ℂ × ℂ) :=
    ⟨fun z => (Complex.I * conj (discClamp r z), y), by fun_prop⟩
  have hx : ∀ z, ‖(P z).1‖ = ‖discClamp r z‖ := fun z => by simp [P]
  have hprod : ∀ z, ‖(P z).1‖ * ‖(P z).2‖ ≤ m := fun z => by
    rw [hx, show ‖(P z).2‖ = m / r from hy]
    exact (mul_le_mul_of_nonneg_right (norm_discClamp_le hr.le z) (by positivity)).trans
      (mul_div_cancel₀ m hr.ne').le
  have hgrow : ∀ z, √(1 - ‖(P z).1‖ * ‖(P z).2‖ / H.width) ≥ k w₀ ∧ 0 < k w₀ := fun z =>
    ⟨Real.sqrt_le_sqrt (by gcongr; exact hprod z),
      Real.sqrt_pos.2 (sub_pos.2 ((div_lt_one hw).2 hmδ))⟩
  have hnorm : ∀ z, ‖(growPair H.width (P z)).1‖ ≤ r / k w₀ ∧
      ‖(growPair H.width (P z)).2‖ ≤ (m / r) / k w₀ := fun z => by
    obtain ⟨hge, hkp⟩ := hgrow z
    simp only [growPair, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_mul_eq_div]
    refine ⟨?_, ?_⟩
    · rw [hx] at hge ⊢
      exact div_le_div₀ hr.le (norm_discClamp_le hr.le z) hkp hge
    · exact div_le_div₀ (by positivity) hy.le hkp hge
  obtain ⟨τ, hτ⟩ := exists_lift_of_growPair hl j P (fun z => (hprod z).trans_lt hmδ)
    (fun z => (hnorm z).1.trans_lt ((div_lt_iff₀ (hgrow z).2).2 h1))
    fun z => (hnorm z).2.trans_lt (by
      rw [div_div, div_lt_iff₀ (mul_pos hr (hgrow z).2)]
      linarith)
  have hξ : ∀ t, ∃ q : ℝ, 0 < q ∧ offCocorePair (τ t) = q • originTriangle t := fun t => by
    obtain ⟨u, -, hu, -, e, -⟩ := exists_pos_saddleBox_eq hw hp1 hp2 (τ t)
    obtain ⟨q, hq, hqe⟩ := exists_pos_discClamp_eq hr (originTriangle t)
    rw [hτ] at e
    refine ⟨u⁻¹ * q, mul_pos (inv_pos.2 hu) hq, ?_⟩
    have e' : conj (discClamp r (originTriangle t)) = u • conj (offCocorePair (τ t)) :=
      mul_left_cancel₀ Complex.I_ne_zero ((show Complex.I * conj (discClamp r (originTriangle t)) =
        u • (Complex.I * conj (offCocorePair (τ t))) from e).trans (mul_smul_comm _ _ _).symm)
    have e'' := congrArg conj e'
    simp only [Complex.real_smul, map_mul, Complex.conj_conj, Complex.conj_ofReal] at e''
    rw [mul_smul, ← hqe, e'', ← Complex.real_smul, inv_smul_smul₀ hu.ne']
  refine ⟨τ, w₀, hw0, ?_, fun t h0 => ?_, fun i t => ?_⟩
  · rw [← planeCocycle_originTriangle, planeCocycle, planeCocycle]
    have hf : ∀ i, planeTurns offCocorePair (τ.face i) =
        planeTurns (ContinuousMap.id ℂ) (originTriangle.face i) := fun i =>
      planeTurns_congr (fun t h0 => by
        have hd : originTriangle.face i t = 0 := h0
        have := half_le_norm_originTriangle_face i t
        rw [hd, norm_zero] at this
        norm_num at this) fun t => hξ _
    rw [hf, hf, hf]
  · have e : (saddleBox H.width (H.boxRadii l h j).1 (H.boxRadii l h j).2 (τ t)).2 = y :=
      congrArg Prod.snd (hτ t)
    rw [(saddleBox_snd_eq_zero_iff hw).2 h0] at e
    exact smul_ne_zero (inv_ne_zero hr.ne')
      (fun e0 => hw0.ne' (Complex.ofReal_eq_zero.1 (squeeze_eq_zero_iff.1 e0))) e.symm
  · set ζ := originTriangle.face i t
    have hζ : 1 / 2 ≤ ‖ζ‖ := half_le_norm_originTriangle_face i t
    have hζ0 : 0 < ‖ζ‖ := by linarith
    refine ⟨⟨‖ζ‖⁻¹ • (Complex.I * conj ζ), by
      simp [Submonoid.unitSphere, hζ0.ne']⟩, _, inv_pos.2 hζ0, rfl, ?_⟩
    refine Eq.trans ?_ (H.tube_eq j _ _).symm
    refine congrArg (H.chart j) ((hτ _).trans (Prod.ext ?_ rfl))
    show Complex.I * conj (discClamp r ζ) = r • (‖ζ‖⁻¹ • (Complex.I * conj ζ))
    rw [show discClamp r ζ = (r / ‖ζ‖) • ζ from congrArg (fun q => (r / q) • ζ) (max_eq_left hζ),
      smul_smul, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
    push_cast
    ring

/-- The cocore contains a triangle of the box which turns once round the core and whose boundary
is at the upper level. -/
theorem exists_cocoreTriangle (hl : H.IsWindow l h) (j : Fin H.count) :
    ∃ τ : SingularSimplex (Fin 4 → ℝ) 2, planeCocycle offCorePair τ = 1 ∧
      ∀ (i : Fin 3) (t : stdSimplex ℝ (Fin 2)), f (handleBox hl j (τ.face i t)) = b := by
  obtain ⟨hp1, hp2⟩ := hl.radii_pos j
  have hw := H.width_pos
  set r := √(b - H.value j)
  have hr : 0 < r := Real.sqrt_pos.2 (sub_pos.2 (H.value_mem j).2)
  have hrR : r < (H.boxRadii l h j).2 := Real.sqrt_lt_sqrt (sub_pos.2 (H.value_mem j).2).le
    (by linarith [hl.b_lt])
  let P : C(ℂ, ℂ × ℂ) := ⟨fun z => (0, discClamp r z), by fun_prop⟩
  obtain ⟨τ, hτ⟩ := exists_lift_of_growPair hl j P (fun z => by simp [P, hw])
    (fun z => by simp [P, growPair, hp1]) fun z => by
      simpa [P, growPair] using (norm_discClamp_le hr.le z).trans_lt hrR
  have hη : ∀ t, ∃ q : ℝ, 0 < q ∧ offCorePair (τ t) = q • originTriangle t := fun t => by
    obtain ⟨-, u, -, hu, -, e⟩ := exists_pos_saddleBox_eq hw hp1 hp2 (τ t)
    obtain ⟨q, hq, hqe⟩ := exists_pos_discClamp_eq hr (originTriangle t)
    rw [hτ] at e
    refine ⟨u⁻¹ * q, mul_pos (inv_pos.2 hu) hq, ?_⟩
    rw [mul_smul, ← hqe, show discClamp r (originTriangle t) = u • offCorePair (τ t) from e,
      inv_smul_smul₀ hu.ne']
  refine ⟨τ, ?_, fun i t => ?_⟩
  · rw [← planeCocycle_originTriangle, planeCocycle, planeCocycle]
    have hf : ∀ i, planeTurns offCorePair (τ.face i) =
        planeTurns (ContinuousMap.id ℂ) (originTriangle.face i) := fun i =>
      planeTurns_congr (fun t h0 => by
        have hd : originTriangle.face i t = 0 := h0
        have := half_le_norm_originTriangle_face i t
        rw [hd, norm_zero] at this
        norm_num at this) fun t => hη _
    rw [hf, hf, hf]
  · show f (H.chart j (saddleBox _ _ _ (τ.face i t))) = b
    rw [H.chart_height j _ (hl.saddleBox_spec j _).1]
    have e : saddleBox H.width (H.boxRadii l h j).1 (H.boxRadii l h j).2 (τ.face i t) =
        P (originTriangle.face i t) := hτ _
    rw [e]
    show H.value j - ‖(0 : ℂ)‖ ^ 2 + ‖discClamp r (originTriangle.face i t)‖ ^ 2 = b
    rw [norm_discClamp_eq hr.le (half_le_norm_originTriangle_face i t), norm_zero,
      Real.sq_sqrt (sub_pos.2 (H.value_mem j).2).le]
    ring

end Bordism.MiddleHandles

end Canon

end
