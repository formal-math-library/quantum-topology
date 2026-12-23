/-
The scaled model knot solution on the hemisphere of directions.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Unique

/-!
# The scaled model solution on the closed hemisphere

Above the boundary `y A` and `y Φ` depend only on the direction `ω` of `(x¹, x², y)`.  Near the
boundary off the knot `y ∂Q` tends to `t₀` along `y` and to zero across it, and `y (Φ₁ - i Φ₂)` to
`∑ (ζ / r)ᵐ e`, so both extend continuously to the closed hemisphere.

## Main results

* `KapustinWitten.exists_scaled_modelKnotSolution`: the extension.
-/

open Matrix Set Filter
open scoped Matrix.Norms.Frobenius Topology ContDiff

universe u

noncomputable section

namespace KapustinWitten

variable {n : Type u} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ} {ι : Type u} [Fintype ι] {e : ι → Matrix n n ℂ}
  {Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ} {m : ι → ℕ} {h : ι → Matrix n n ℂ}

omit [DecidableEq n] in
/-- A translation along the knot and a scaling by `c` divide the derivatives of the potential
by `c`. -/
theorem fderiv_knotPotential_move (v : Matrix n n ℂ) {p : ℝ → Matrix n n ℂ}
    (hp : ContDiffOn ℝ ∞ p (Ico 0 1)) {z : Coord} (hz : 0 < z 3) {c : ℝ} (hc : 0 < c) (a : ℝ)
    (μ : Fin 4) :
    knotPotential v p (c • z + a • (Pi.single 0 1 : Coord)) =
        knotPotential v p z + Real.log c • v ∧
      fderiv ℝ (knotPotential v p) (c • z + a • (Pi.single 0 1 : Coord)) (Pi.single μ 1) =
        c⁻¹ • fderiv ℝ (knotPotential v p) z (Pi.single μ 1) := by
  have hmove : ∀ w : Coord, 0 < w 3 → knotPotential v p (c • w + a • (Pi.single 0 1 : Coord)) =
      knotPotential v p w + Real.log c • v := by
    intro w hw
    have hd : axisDist (c • w + a • (Pi.single 0 1 : Coord)) = c * axisDist w := by
      simp only [axisDist, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne,
        ne_eq, Fin.reduceEq, not_false_eq_true, mul_zero, add_zero, mul_pow, ← mul_add]
      rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    simp only [knotPotential, hd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne,
      ne_eq, Fin.reduceEq, not_false_eq_true, mul_zero, add_zero, ← mul_add, mul_pow]
    rw [Real.log_mul hc.ne' (add_pos hw (axisDist_pos hw)).ne',
      mul_div_mul_left _ _ (by positivity), add_smul]
    abel
  refine ⟨hmove z hz, ?_⟩
  have hd : ∀ w : Coord, 0 < w 3 → DifferentiableAt ℝ (knotPotential v p) w := fun w hw =>
    ((contDiffOn_knotPotential v hp).contDiffAt (isOpen_upper.mem_nhds hw)).differentiableAt
      (by simp)
  refine fderiv_eq_of_hasDerivAt_coordLine (hd _ (by simpa using mul_pos hc hz)) ?_
  have hin : HasDerivAt (fun s : ℝ => s * c⁻¹) c⁻¹ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const c⁻¹
  have h1 : HasDerivAt (fun s : ℝ => knotPotential v p (z + (s * c⁻¹) • (Pi.single μ 1 : Coord)) +
      Real.log c • v) (c⁻¹ • fderiv ℝ (knotPotential v p) z (Pi.single μ 1)) 0 :=
    (HasDerivAt.scomp (0 : ℝ) (by rw [zero_mul]; exact hasDerivAt_comp_coordLine (hd z hz) μ)
      hin).add_const _
  refine h1.congr_of_eventuallyEq ?_
  have hpos : ∀ᶠ s : ℝ in 𝓝 0, 0 < (z + (s * c⁻¹) • (Pi.single μ 1 : Coord)) 3 :=
    ((Continuous.tendsto' (by fun_prop) 0 z (by simp) :
      Tendsto (fun s : ℝ => z + (s * c⁻¹) • (Pi.single μ 1 : Coord)) (𝓝 0) (𝓝 z))).eventually_mem
        (isOpen_upper.mem_nhds hz)
  filter_upwards [hpos] with s hs
  rw [← hmove _ hs]
  congr 1
  rw [smul_add, smul_smul, ← mul_assoc, mul_comm c s, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
  abel

/-- The fields of the potential have degree `-1` and do not vary along the knot. -/
theorem knotFields_move (D : RootData G t H e Λ m h) {p : ℝ → Matrix n n ℂ}
    (hp : ContDiffOn ℝ ∞ p (Ico 0 1)) {z : Coord} (hz : 0 < z 3) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    knotConnection (knotPotential (t 0 + H) p) (c • z + a • (Pi.single 0 1 : Coord)) =
        c⁻¹ • knotConnection (knotPotential (t 0 + H) p) z ∧
      knotHiggs e Λ m (knotPotential (t 0 + H) p) (c • z + a • (Pi.single 0 1 : Coord)) =
        c⁻¹ • knotHiggs e Λ m (knotPotential (t 0 + H) p) z := by
  have hd := fun μ => (fderiv_knotPotential_move (t 0 + H) hp hz hc a μ).2
  have hQ := (fderiv_knotPotential_move (t 0 + H) hp hz hc a 0).1
  have hW : rootField e Λ m (knotPotential (t 0 + H) p) (c • z + a • (Pi.single 0 1 : Coord)) =
      c⁻¹ • rootField e Λ m (knotPotential (t 0 + H) p) z := by
    simp only [rootField, Finset.smul_sum, ← Complex.coe_smul, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have he : Real.exp (-Λ i (knotPotential (t 0 + H) p (c • z + a • (Pi.single 0 1 : Coord)))) =
        (c ^ (m i + 1))⁻¹ * Real.exp (-Λ i (knotPotential (t 0 + H) p z)) := by
      rw [hQ, map_add, map_smul, map_add, D.degree, D.weight, smul_eq_mul,
        ← Real.exp_log (pow_pos hc (m i + 1)), ← Real.exp_neg, ← Real.exp_add, Real.log_pow]
      push_cast
      ring_nf
    rw [he]
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, mul_zero, add_zero, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_pow]
    rw [show (c : ℂ) * z 1 + (c : ℂ) * z 2 * Complex.I = c * (z 1 + z 2 * Complex.I) by ring,
      mul_pow, pow_succ]
    field_simp
  constructor <;> funext μ <;> fin_cases μ <;>
    simp [knotConnection, knotHiggs, hd, hW]

/-- **The edge.**  Near a boundary point off the knot the scaled fields of a profile tend to the
pole, turned by the label. -/
theorem tendsto_scaled_knotFields (D : RootData G t H e Λ m h) {p : ℝ → Matrix n n ℂ}
    (hp : ContDiffOn ℝ ∞ p (Ico 0 1))
    (hlog : Tendsto (fun s => profileOf (t 0 + H) p s - Real.log s • t 0) (𝓝[>] 0) (𝓝 0))
    (hslope : Tendsto (fun s => s • deriv (profileOf (t 0 + H) p) s) (𝓝[>] 0) (𝓝 (t 0)))
    {z : Coord} (hz : z 3 = 0) (hr : z 1 ^ 2 + z 2 ^ 2 = 1) :
    Tendsto (fun w => w 3 • knotConnection (knotPotential (t 0 + H) p) w)
        (𝓝[{w | 0 < w 3}] z) (𝓝 0) ∧
      Tendsto (fun w => w 3 • knotHiggs e Λ m (knotPotential (t 0 + H) p) w)
        (𝓝[{w | 0 < w 3}] z)
        (𝓝 ![t 0, skewPart n (∑ a, ((z 1 : ℂ) + z 2 * Complex.I) ^ m a • e a),
          crossPart n (∑ a, ((z 1 : ℂ) + z 2 * Complex.I) ^ m a • e a), 0]) := by
  set v := t 0 + H with hv
  set Q := knotPotential v p
  set q := profileOf v p
  set l := 𝓝[{w : Coord | 0 < w 3}] z
  have hev : ∀ᶠ w in l, 0 < w 3 ∧ w 1 ^ 2 + w 2 ^ 2 ≠ 0 :=
    eventually_mem_nhdsWithin.and (((isOpen_ne_fun (f := fun w : Coord => w 1 ^ 2 + w 2 ^ 2)
      (g := fun _ => 0) (by fun_prop) continuous_const).eventually_mem
        (by simp [hr])).filter_mono nhdsWithin_le_nhds)
  have hR : axisDist z = 1 := by
    rw [axisDist, hz, zero_pow two_ne_zero, add_zero, hr, Real.sqrt_one]
  have hσ : Tendsto knotAngle l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun w hw => knotAngle_pos hw.1 hw.2⟩
    have hc : ContinuousAt knotAngle z := by
      unfold knotAngle axisDist
      refine ((continuousAt_apply 3 z).add (by fun_prop)).log ?_ |>.sub
        (((by fun_prop : ContinuousAt (fun w : Coord => w 1 ^ 2 + w 2 ^ 2) z).log
          (by simp [hr])).div_const 2)
      simp [hz, hr]
    have h0 : knotAngle z = 0 := by rw [knotAngle, hR, hz, zero_add, hr]; simp
    simpa [h0] using hc.tendsto.mono_left (nhdsWithin_le_nhds : l ≤ 𝓝 z)
  -- `y / σ → r`
  have hyσ : Tendsto (fun w => w 3 / knotAngle w) l (𝓝 1) := by
    have h1 := (Real.continuous_exp.tendsto 0).comp (tendsto_log_sinh_div.comp hσ)
    have h2 : Tendsto (fun w : Coord => Real.sqrt (w 1 ^ 2 + w 2 ^ 2)) l (𝓝 1) := by
      have h : Continuous fun w : Coord => Real.sqrt (w 1 ^ 2 + w 2 ^ 2) := by fun_prop
      simpa [hr, l] using (h.tendsto z).mono_left nhdsWithin_le_nhds
    have h3 := h2.mul h1
    rw [Real.exp_zero, one_mul] at h3
    refine h3.congr' (hev.mono fun w hw => ?_)
    have hσw := knotAngle_pos hw.1 hw.2
    simp only [Function.comp_apply]
    rw [Real.exp_log (div_pos (Real.sinh_pos_iff.2 hσw) hσw), sinh_knotAngle hw.1 hw.2]
    have : Real.sqrt (w 1 ^ 2 + w 2 ^ 2) ≠ 0 :=
      (Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hw.2))).ne'
    field_simp
  have hqd : ∀ s, 0 < s → HasDerivAt q (deriv q s) s := fun s hs => by
    have hx : Real.exp (-2 * s) ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
    exact ((differentiableAt_id.smul_const v).add
      (((hp.contDiffAt (Ico_mem_nhds hx.1 hx.2)).differentiableAt (by simp)).comp s
        (by fun_prop : DifferentiableAt ℝ (fun s => Real.exp (-2 * s)) s))).hasDerivAt
  have hcL : ∀ μ, ContinuousAt (fun w => logRadiusDeriv w μ) z := fun μ => by
    fin_cases μ <;> simp [logRadiusDeriv] <;>
      fun_prop (disch := first | assumption | simp [hr])
  have hcS : ∀ μ, ContinuousAt (fun w => knotAngleDeriv w μ) z ∧
      knotAngleDeriv z μ = if μ = 3 then 1 else 0 := fun μ => by
    have hd : ContinuousAt axisDist z := by unfold axisDist; fun_prop
    refine ⟨?_, by fin_cases μ <;> simp [knotAngleDeriv, hR, hz, hr]⟩
    have hne : axisDist z * (z 3 + axisDist z) ≠ 0 := by simp [hR, hz]
    have hk : ∀ k, ContinuousAt (fun w : Coord => w k / (axisDist w * (w 3 + axisDist w)) -
        w k / (w 1 ^ 2 + w 2 ^ 2)) z := fun k =>
      ((continuousAt_apply k z).div (hd.mul ((continuousAt_apply 3 z).add hd)) hne).sub
        ((continuousAt_apply k z).div (by fun_prop) (by simp [hr]))
    fin_cases μ <;> simp [knotAngleDeriv]
    exacts [continuousAt_const, hk 1, hk 2, hd.inv₀ (by simp [hR])]
  have hdQ : ∀ μ, Tendsto (fun w => w 3 • fderiv ℝ Q w (Pi.single μ 1)) l
      (𝓝 (if μ = 3 then t 0 else 0)) := by
    intro μ
    have hy : Tendsto (fun w : Coord => w 3) l (𝓝 0) := by
      simpa [hz, l] using ((continuous_apply 3).tendsto z).mono_left
        (nhdsWithin_le_nhds (s := {w : Coord | 0 < w 3}))
    have h1 := ((hy.mul ((hcL μ).tendsto.mono_left nhdsWithin_le_nhds)).smul_const v).add
      ((((hcS μ).1.tendsto.mono_left (nhdsWithin_le_nhds : l ≤ 𝓝 z)).mul hyσ).smul
        (hslope.comp hσ))
    rw [zero_mul, zero_smul, zero_add, mul_one, (hcS μ).2, ite_smul, one_smul, zero_smul] at h1
    refine h1.congr' (hev.mono fun w hw => ?_)
    have he : Q =ᶠ[𝓝 w] profilePotential v q := eventually_of_mem
      (isOpen_offPlane.mem_nhds hw) fun u hu => knotPotential_eq v p hu.1 hu.2
    have hσw := (knotAngle_pos hw.1 hw.2).ne'
    simp only [Function.comp_apply]
    rw [he.fderiv_eq]
    erw [fderiv_profilePotential (v := v) hqd hw.1 hw.2 μ]
    simp only [hv]
    match_scalars <;> field_simp
  have hW : Tendsto (fun w => w 3 • rootField e Λ m Q w) l
      (𝓝 (∑ a, ((z 1 : ℂ) + z 2 * Complex.I) ^ m a • e a)) := by
    have hcoef : ∀ a, Tendsto (fun w => ((w 3 * Real.exp (-Λ a (Q w)) : ℝ) : ℂ) *
        ((w 1 : ℂ) + w 2 * Complex.I) ^ m a) l (𝓝 (((z 1 : ℂ) + z 2 * Complex.I) ^ m a)) := by
      intro a
      have hΛ := ((LinearMap.toContinuousLinearMap (Λ a)).continuous.tendsto 0).comp (hlog.comp hσ)
      rw [map_zero] at hΛ
      have hrad : Tendsto (fun w : Coord => (Real.sqrt (w 1 ^ 2 + w 2 ^ 2) ^ (m a + 1))⁻¹) l
          (𝓝 1) := by
        have h : ContinuousAt
            (fun w : Coord => (Real.sqrt (w 1 ^ 2 + w 2 ^ 2) ^ (m a + 1))⁻¹) z := by
          fun_prop (disch := simp [hr])
        simpa [hr, l] using h.tendsto.mono_left nhdsWithin_le_nhds
      have h1 := (hrad.mul hyσ).mul ((Real.continuous_exp.tendsto 0).comp (by
        simpa using hΛ.neg))
      rw [Real.exp_zero, mul_one, mul_one] at h1
      have hζ : Continuous fun w : Coord => ((w 1 : ℂ) + w 2 * Complex.I) ^ m a := by fun_prop
      have h2 := ((Complex.continuous_ofReal.tendsto 1).comp h1).mul
        ((hζ.tendsto z).mono_left (nhdsWithin_le_nhds : l ≤ 𝓝 z))
      rw [Complex.ofReal_one, one_mul] at h2
      refine h2.congr' (hev.mono fun w hw => ?_)
      have hs' : 0 < w 1 ^ 2 + w 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hw.2)
      have hσw := knotAngle_pos hw.1 hw.2
      simp only [Function.comp_apply]
      congr 2
      rw [show Q w = profilePotential v q w from knotPotential_eq v p hw.1 hw.2, profilePotential,
        map_add, map_smul, hv, map_add, D.degree, D.weight, smul_eq_mul, mul_one, Real.exp_sub,
        Real.exp_log hσw, neg_add,
        Real.exp_add, ← Real.log_sqrt hs'.le,
        ← Real.exp_log (pow_pos (Real.sqrt_pos.2 hs') (m a + 1)),
        ← Real.exp_neg, Real.log_pow, Real.exp_neg (Λ a (q (knotAngle w)))]
      push_cast
      field_simp
      rw [mul_comm (w 3)]
      congr 2
      ring
    refine (tendsto_finsetSum _ fun a _ => (hcoef a).smul_const (e a)).congr fun w => ?_
    simp only [rootField, Finset.smul_sum, ← Complex.coe_smul, smul_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    push_cast
    ring
  constructor <;> refine tendsto_pi_nhds.2 fun μ => ?_
  · fin_cases μ <;> simp [knotConnection]
    · exact tendsto_const_nhds
    · simpa using hdQ 2
    · simpa using (hdQ 1).neg
    · exact tendsto_const_nhds
  · fin_cases μ <;> simp [knotHiggs]
    · simpa using hdQ 3
    · simpa [Function.comp_def] using ((skewPart n).continuous.tendsto _).comp hW
    · simpa [Function.comp_def] using ((crossPart n).continuous.tendsto _).comp hW
    · exact tendsto_const_nhds

/-- **The scaled model solution on the closed hemisphere.**  For every model solution of a label
`y A` and `y Φ` are continuous functions of the direction of `(x¹, x², y)`, edge included. -/
theorem exists_scaled_modelKnotSolution (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H)
    {A Φ : Coord → Fin 4 → Matrix n n ℂ} (hmod : IsModelKnotSolution G t H A Φ) :
    ∃ a f : (Fin 3 → ℝ) → Fin 4 → Matrix n n ℂ,
      ContinuousOn a {w | ∑ c, w c ^ 2 = 1 ∧ 0 ≤ w 2} ∧
      ContinuousOn f {w | ∑ c, w c ^ 2 = 1 ∧ 0 ≤ w 2} ∧
      ∀ z : Coord, 0 < z 3 → z 3 • A z = a ((axisDist z)⁻¹ • Fin.tail z) ∧
        z 3 • Φ z = f ((axisDist z)⁻¹ • Fin.tail z) := by
  obtain ⟨ι, _, e, Λ, m, h, D⟩ := exists_rootData hG ht hH
  obtain ⟨p, hp, hlog, hslope, hcan⟩ := exists_canonical_modelKnotSolution hG ht hH D
  set Q := knotPotential (t 0 + H) p
  let lift : (Fin 3 → ℝ) → Coord := fun w => Fin.cons 0 w
  have hlift : Continuous lift := continuous_pi fun μ => by
    refine Fin.cases ?_ (fun c => ?_) μ <;> simp [lift] <;> fun_prop
  let edge : (Fin 3 → ℝ) → Fin 4 → Matrix n n ℂ := fun w =>
    ![t 0, skewPart n (∑ i, ((w 0 : ℂ) + w 1 * Complex.I) ^ m i • e i),
      crossPart n (∑ i, ((w 0 : ℂ) + w 1 * Complex.I) ^ m i • e i), 0]
  have hedge : Continuous edge := continuous_pi fun μ => by
    fin_cases μ <;> simp [edge] <;> fun_prop
  -- a field scaled on the open part and given on the edge is continuous
  have key : ∀ (F : Coord → Fin 4 → Matrix n n ℂ) (E : (Fin 3 → ℝ) → Fin 4 → Matrix n n ℂ),
      ContinuousOn F {z | 0 < z 3} → Continuous E →
      (∀ w : Fin 3 → ℝ, w 0 ^ 2 + w 1 ^ 2 = 1 → w 2 = 0 →
        Tendsto (fun z : Coord => z 3 • F z) (𝓝[{z | 0 < z 3}] lift w) (𝓝 (E w))) →
      ContinuousOn (fun w => if 0 < w 2 then w 2 • F (lift w) else E w)
        {w | ∑ c, w c ^ 2 = 1 ∧ 0 ≤ w 2} := by
    intro F E hF hE hlim w hw
    rcases hw.2.lt_or_eq with h2 | h2
    · have h3 : 0 < lift w 3 := h2
      refine ((ContinuousAt.congr ?_ (eventually_of_mem ((isOpen_lt continuous_const
        (continuous_apply 2)).mem_nhds h2) fun u (hu : 0 < u 2) =>
          (if_pos hu).symm))).continuousWithinAt
      exact (continuousAt_apply 2 w).smul
        ((hF.continuousAt (isOpen_upper.mem_nhds h3)).comp hlift.continuousAt)
    · have hsub : {u : Fin 3 → ℝ | ∑ c, u c ^ 2 = 1 ∧ 0 ≤ u 2} ⊆
          {u | 0 < u 2} ∪ {u | ∑ c, u c ^ 2 = 1 ∧ u 2 = 0} := fun u hu =>
        hu.2.lt_or_eq.imp id fun h => ⟨hu.1, h.symm⟩
      refine ContinuousWithinAt.mono (ContinuousWithinAt.union ?_ ?_) hsub
      · have hr : w 0 ^ 2 + w 1 ^ 2 = 1 := by
          have := hw.1
          simp [Fin.sum_univ_three, ← h2] at this
          exact this
        have hl : Tendsto lift (𝓝[{u | 0 < u 2}] w) (𝓝[{z : Coord | 0 < z 3}] lift w) :=
          hlift.continuousAt.continuousWithinAt.tendsto_nhdsWithin fun u hu => hu
        have h := (hlim w hr h2.symm).comp hl
        simp only [ContinuousWithinAt, if_neg (not_lt.2 h2.symm.le)]
        exact h.congr' (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u 2) => (if_pos hu).symm)
      · refine hE.continuousAt.continuousWithinAt.congr_of_eventuallyEq
          (eventually_mem_nhdsWithin.mono fun u hu => if_neg (not_lt.2 hu.2.le))
          (if_neg (not_lt.2 h2.symm.le))
  have hcont := fun w hr h2 => tendsto_scaled_knotFields D hp hlog hslope (z := lift w)
    (show lift w 3 = 0 from h2) (show lift w 1 ^ 2 + lift w 2 ^ 2 = 1 from hr)
  refine ⟨fun w => if 0 < w 2 then w 2 • knotConnection Q (lift w) else 0,
    fun w => if 0 < w 2 then w 2 • knotHiggs e Λ m Q (lift w) else edge w,
    key _ _ hcan.2.1.continuousOn continuous_const fun w hr h2 => (hcont w hr h2).1,
    key _ _ hcan.2.2.1.continuousOn hedge fun w hr h2 => (hcont w hr h2).2, fun z hz => ?_⟩
  have hd := axisDist_pos hz
  set w := (axisDist z)⁻¹ • Fin.tail z with hw
  have hw2 : 0 < w 2 := mul_pos (inv_pos.2 hd) hz
  have e1 : axisDist z • lift w + z 0 • (Pi.single 0 1 : Coord) = z := by
    funext μ
    refine Fin.cases ?_ (fun c => ?_) μ
    · simp [lift]
    · simp [lift, w, Fin.tail, hd.ne']
  obtain ⟨mA, mΦ⟩ := knotFields_move D hp (z := lift w) hw2 hd (z 0)
  rw [e1] at mA mΦ
  obtain ⟨cA, cΦ⟩ := eq_of_isModelKnotSolution hG ht hH hcan hmod hz
  have : z 3 * (axisDist z)⁻¹ = w 2 := mul_comm _ _
  simp only [if_pos hw2, cA, cΦ]
  constructor
  · rw [mA, smul_smul, this]
  · rw [mΦ, smul_smul, this]

end KapustinWitten

end
