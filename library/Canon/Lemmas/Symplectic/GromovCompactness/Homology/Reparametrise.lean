/-
The class of a disc does not depend on its parametrisation.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.DiscClass
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.DiscAutomorphism
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The class of a reparametrised disc

An automorphism of the closed disc is `z ↦ e^{iθ} (z + β) / (1 + β̄ z)` with `‖β‖ < 1`.  Letting
`θ` and `β` tend to zero joins it to the identity through maps of the disc that keep the circle, so
a disc composed with an automorphism has the class of the disc.

## Main definitions

* `JHolomorphic.discMobius`: the map `z ↦ e^{iθ} (z + β) / (1 + β̄ z)`.

## Main results

* `JHolomorphic.exists_eqOn_discMobius`: the form of an automorphism of the closed disc.
* `JHolomorphic.continuousOn_reparametrise`, `JHolomorphic.mapsTo_reparametrise_sphere`: a disc
  with boundary in `L` stays one when it is reparametrised.
* `JHolomorphic.discClass_reparametrise`: it keeps its class.
-/

open Set Metric Filter Topology OnePoint Complex ComplexConjugate Symplectic.GromovCompactness

noncomputable section

universe u

namespace JHolomorphic

/-- The map `z ↦ e^{iθ} (z + β) / (1 + β̄ z)`, to be used on the closed disc for `‖β‖ < 1`. -/
def discMobius (θ : ℝ) (β z : ℂ) : ℂ := exp (θ * I) * (z + β) / (1 + conj β * z)

/-- The difference between the squares of denominator and numerator. -/
theorem normSq_one_add_conj_mul_sub (β z : ℂ) :
    normSq (1 + conj β * z) - normSq (z + β) = (1 - normSq z) * (1 - normSq β) := by
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im]
  ring

/-- The denominator does not vanish on the closed disc. -/
theorem one_add_conj_mul_ne_zero {β z : ℂ} (hβ : ‖β‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 + conj β * z ≠ 0 := by
  refine fun h => (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hβ hz).ne ?_
  have h' : conj β * z = -1 := eq_neg_of_add_eq_zero_right h
  simpa using congrArg norm h'

/-- The map keeps the closed disc. -/
theorem norm_discMobius_le {θ : ℝ} {β z : ℂ} (hβ : ‖β‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖discMobius θ β z‖ ≤ 1 := by
  rw [discMobius, norm_div, norm_mul, norm_exp_ofReal_mul_I, one_mul,
    div_le_one (norm_pos_iff.2 (one_add_conj_mul_ne_zero hβ hz)),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  have hβ' : normSq β ≤ 1 := by
    rw [← Complex.sq_norm]; exact pow_le_one₀ (norm_nonneg _) hβ.le
  have hz' : normSq z ≤ 1 := by rw [← Complex.sq_norm]; exact pow_le_one₀ (norm_nonneg _) hz
  nlinarith [normSq_one_add_conj_mul_sub β z]

/-- The map keeps the circle. -/
theorem norm_discMobius_eq_one {θ : ℝ} {β z : ℂ} (hβ : ‖β‖ < 1) (hz : ‖z‖ = 1) :
    ‖discMobius θ β z‖ = 1 := by
  rw [discMobius, norm_div, norm_mul, norm_exp_ofReal_mul_I, one_mul,
    div_eq_one_iff_eq (norm_ne_zero_iff.2 (one_add_conj_mul_ne_zero hβ hz.le)),
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  have h := normSq_one_add_conj_mul_sub β z
  rw [← Complex.sq_norm z, hz] at h
  linarith

/-- At `θ = 0` and `β = 0` the map is the identity. -/
@[simp] theorem discMobius_zero (z : ℂ) : discMobius 0 0 z = z := by
  simp [discMobius]

variable {g : GL (Fin 2) ℂ}

/-- A point is in the closed disc when the numerator of an automorphism is no larger there than
its denominator. -/
theorem IsDiscAutomorphism.norm_le_norm_iff (hg : IsDiscAutomorphism g) (z : ℂ) :
    ‖g 0 0 * z + g 0 1‖ ≤ ‖g 1 0 * z + g 1 1‖ ↔ ‖z‖ ≤ 1 := by
  rw [← coe_mem_closedDisc, ← isDiscAutomorphism_iff.1 hg, smul_some_eq_ite]
  split_ifs with h
  · refine iff_of_false (fun hle => ?_) infty_notMem_closedDisc
    rw [h, norm_zero, norm_le_zero_iff] at hle
    refine Matrix.GeneralLinearGroup.det_ne_zero g ?_
    rw [Matrix.det_fin_two]
    linear_combination g 1 0 * (-1 : ℂ) * hle + g 0 0 * h
  · rw [coe_mem_closedDisc, norm_div, div_le_one (norm_pos_iff.2 h)]

/-- On the circle numerator and denominator of an automorphism have equal norms. -/
theorem IsDiscAutomorphism.norm_eq_norm (hg : IsDiscAutomorphism g) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖g 0 0 * z + g 0 1‖ = ‖g 1 0 * z + g 1 1‖ := by
  refine le_antisymm ((hg.norm_le_norm_iff z).2 hz.le) ?_
  have hlim : ∀ a b : ℂ, Tendsto (fun t : ℝ => ‖a * (t * z) + b‖) (𝓝[>] 1) (𝓝 ‖a * z + b‖) :=
    fun a b => tendsto_nhdsWithin_of_tendsto_nhds
      ((show Continuous fun t : ℝ => ‖a * (t * z) + b‖ by fun_prop).tendsto' _ _ (by simp))
  refine le_of_tendsto_of_tendsto (hlim _ _) (hlim _ _) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
  refine (not_le.1 fun h => ?_).le
  have := (hg.norm_le_norm_iff _).1 h
  rw [norm_mul, hz, mul_one, norm_real, Real.norm_of_nonneg (zero_le_one.trans ht.le)] at this
  linarith

/-- **The automorphisms of the closed disc** are the maps `z ↦ e^{iθ} (z + β) / (1 + β̄ z)`. -/
theorem exists_eqOn_discMobius (hg : IsDiscAutomorphism g) :
    ∃ (θ : ℝ) (β : ℂ), ‖β‖ < 1 ∧
      EqOn (fun z : ℂ => (g • (z : OnePoint ℂ)).elim 0 id) (discMobius θ β) (closedBall 0 1) := by
  set a := g 0 0
  set b := g 0 1
  set c := g 1 0
  set d := g 1 1
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → normSq (a * z + b) = normSq (c * z + d) := fun z hz => by
    rw [← Complex.sq_norm, ← Complex.sq_norm, hg.norm_eq_norm hz]
  have h1 := hcirc 1 norm_one
  have h2 := hcirc (-1) (by simp)
  have h3 := hcirc I norm_I
  have h4 := hcirc (-I) (by simp)
  have hout : normSq (c * 2 + d) < normSq (a * 2 + b) := by
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    refine pow_lt_pow_left₀ (not_le.1 fun h => ?_) (norm_nonneg _) two_ne_zero
    have := (hg.norm_le_norm_iff 2).1 h
    norm_num at this
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, neg_re, neg_im, one_re, one_im, I_re,
    I_im, re_ofNat, im_ofNat] at h1 h2 h3 h4 hout
  have hK : normSq a - normSq c = normSq d - normSq b := by
    simp only [normSq_apply]; linarith
  have hpos : normSq b < normSq d := by
    simp only [normSq_apply]; nlinarith
  have hab : a * conj b = c * conj d := by
    refine Complex.ext ?_ ?_ <;> simp only [mul_re, mul_im, conj_re, conj_im] <;> linarith
  have habs : normSq a = normSq d := by
    have h := congrArg normSq hab
    rw [map_mul, map_mul, normSq_conj, normSq_conj] at h
    have h' : (normSq a - normSq d) * (normSq d - normSq b) = 0 := by
      linear_combination -h + normSq d * hK
    exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right (sub_pos.2 hpos).ne')
  have hd : d ≠ 0 := normSq_pos.1 ((normSq_nonneg b).trans_lt hpos)
  have ha : a ≠ 0 := normSq_pos.1 (habs ▸ normSq_pos.2 hd)
  refine ⟨arg (a / d), b / a, ?_, fun z hz => ?_⟩
  · rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, map_div₀, div_lt_one (normSq_pos.2 ha),
      habs]
    exact hpos
  have hexp : exp (arg (a / d) * I) = a / d := by
    have hn : ‖a / d‖ = 1 := by
      rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hd), norm_def, norm_def, habs]
    have h := norm_mul_exp_arg_mul_I (a / d)
    rwa [hn, ofReal_one, one_mul] at h
  have hden : c * z + d ≠ 0 := by
    intro h
    have hle := (hg.norm_le_norm_iff z).2 (mem_closedBall_zero_iff.1 hz)
    rw [h, norm_zero, norm_le_zero_iff] at hle
    refine Matrix.GeneralLinearGroup.det_ne_zero g ?_
    rw [Matrix.det_fin_two]
    linear_combination (-c) * hle + a * h
  have hc : conj (b / a) = c / d := by
    rw [map_div₀, div_eq_div_iff (by simpa using ha) hd]
    refine mul_left_cancel₀ ha ?_
    have e : a * conj a = d * conj d := by rw [mul_conj, mul_conj, habs]
    linear_combination d * hab - c * e
  rw [discMobius, hexp, hc]
  change (g • (z : OnePoint ℂ)).elim 0 id = _
  rw [smul_some_eq_ite, if_neg hden]
  simp only [OnePoint.elim_some, id]
  field_simp
  ring

variable {M : Type u} [TopologicalSpace M] {L : Set M} {u : ℂ → M}

/-- The maps depend continuously on the parameters and the point. -/
theorem continuousOn_discMobius :
    ContinuousOn (fun p : (ℝ × ℂ) × ℂ => discMobius p.1.1 p.1.2 p.2)
      ((univ ×ˢ ball 0 1) ×ˢ closedBall 0 1) :=
  (show Continuous fun p : (ℝ × ℂ) × ℂ => exp (p.1.1 * I) * (p.2 + p.1.2) by
    fun_prop).continuousOn.div
    (show Continuous fun p : (ℝ × ℂ) × ℂ => 1 + conj p.1.2 * p.2 by fun_prop).continuousOn
    fun _ hp => one_add_conj_mul_ne_zero (mem_ball_zero_iff.1 hp.1.2)
      (mem_closedBall_zero_iff.1 hp.2)

/-- A continuous disc stays continuous when it is reparametrised. -/
theorem continuousOn_reparametrise (hg : IsDiscAutomorphism g)
    (hu : ContinuousOn u (closedBall 0 1)) :
    ContinuousOn (fun z : ℂ => reparametrise u g z) (closedBall 0 1) := by
  obtain ⟨θ, β, hβ, h⟩ := exists_eqOn_discMobius hg
  refine ((hu.comp (continuousOn_discMobius.comp (f := fun z : ℂ => ((θ, β), z))
    (by fun_prop) fun z hz => ⟨⟨mem_univ _, mem_ball_zero_iff.2 hβ⟩, hz⟩)
    fun z hz => mem_closedBall_zero_iff.2
      (norm_discMobius_le (θ := θ) hβ (mem_closedBall_zero_iff.1 hz)))).congr fun z hz => ?_
  exact congrArg u (h hz)

omit [TopologicalSpace M] in
/-- A reparametrised disc still sends the circle into `L`. -/
theorem mapsTo_reparametrise_sphere (hg : IsDiscAutomorphism g) (hub : MapsTo u (sphere 0 1) L) :
    MapsTo (fun z : ℂ => reparametrise u g z) (sphere 0 1) L := by
  obtain ⟨θ, β, hβ, h⟩ := exists_eqOn_discMobius hg
  intro z hz
  change u _ ∈ L
  rw [show (g • (z : OnePoint ℂ)).elim 0 id = discMobius θ β z from
    h (sphere_subset_closedBall hz)]
  exact hub (mem_sphere_zero_iff_norm.2 (norm_discMobius_eq_one hβ (mem_sphere_zero_iff_norm.1 hz)))

/-- **A disc composed with an automorphism of the closed disc has the class of the disc.** -/
theorem discClass_reparametrise (hg : IsDiscAutomorphism g) (hu : ContinuousOn u (closedBall 0 1))
    (hub : MapsTo u (sphere 0 1) L) :
    discClass L (fun z : ℂ => reparametrise u g z) = discClass L u := by
  obtain ⟨θ, β, hβ, h⟩ := exists_eqOn_discMobius hg
  have hball : ∀ s : unitInterval, ‖((s : ℝ) : ℂ) * β‖ < 1 := fun s => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg s.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans_lt hβ
  refine (discClass_eq_of_homotopy
    (H := fun (s : unitInterval) z => u (discMobius ((s : ℝ) * θ) ((s : ℝ) * β) z)) ?_
    (fun s z hz => hub (mem_sphere_zero_iff_norm.2
      (norm_discMobius_eq_one (hball s) (mem_sphere_zero_iff_norm.1 hz))))
    (fun z _ => by simp) fun z hz => ?_).symm
  · exact hu.comp (continuousOn_discMobius.comp
      (f := fun p : unitInterval × ℂ => (((p.1 : ℝ) * θ, ((p.1 : ℝ) : ℂ) * β), p.2)) (by fun_prop)
      fun p hp => ⟨⟨mem_univ _, mem_ball_zero_iff.2 (hball p.1)⟩, hp.2⟩)
      fun p hp => mem_closedBall_zero_iff.2
        (norm_discMobius_le (hball p.1) (mem_closedBall_zero_iff.1 hp.2))
  · simp only [Icc.coe_one, ofReal_one, one_mul]
    exact (congrArg u (h hz)).symm

end JHolomorphic
