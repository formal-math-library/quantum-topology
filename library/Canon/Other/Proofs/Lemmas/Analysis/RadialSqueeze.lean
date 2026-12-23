import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Squeezing a space radially towards a point

With a weight `β` between `0` and `1` that decreases with the distance from `q`, a point `p` is
moved towards `q` from its place, for weight `0`, to a place in the ball of radius `δ` about `q`,
for weight `1`. The map is injective and its differential has positive quadratic form.
-/

noncomputable section

open Set
open scoped ContDiff InnerProductSpace

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The factor by which the squeeze with weight `β` multiplies an offset of squared length `s`. -/
def squeezeFactor (δ : ℝ) (β : ℝ → ℝ) (s : ℝ) : ℝ := 1 - β s + β s * (δ / √(1 + s))

/-- The radial squeeze towards `q` with weight `β` and radius `δ`. -/
def radialSqueeze (δ : ℝ) (β : ℝ → ℝ) (q p : V) : V :=
  q + squeezeFactor δ β (‖p - q‖ ^ 2) • (p - q)

/-- A weight for the squeeze: smooth, decreasing, with values in the unit interval. -/
structure IsSqueezeWeight (β : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ β
  antitone : Antitone β
  nonneg : ∀ s, 0 ≤ β s
  le_one : ∀ s, β s ≤ 1

/-- A multiple by a number in the unit interval of the smooth step down after `C` is a weight. -/
lemma isSqueezeWeight_step {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (C : ℝ) :
    IsSqueezeWeight fun s => b * Real.smoothTransition (C + 1 - s) where
  contDiff := contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub contDiff_id))
  antitone := fun s t h => mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (by linarith)) hb.1
  nonneg := fun s => mul_nonneg hb.1 (Real.smoothTransition.nonneg _)
  le_one := fun s => mul_le_one₀ hb.2 (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The constant weight one. -/
lemma isSqueezeWeight_one : IsSqueezeWeight fun _ => (1 : ℝ) :=
  ⟨contDiff_const, antitone_const, fun _ => zero_le_one, fun _ => le_rfl⟩

variable {δ : ℝ} {β : ℝ → ℝ}

lemma squeezeFactor_pos (hδ : 0 < δ) (hβ : IsSqueezeWeight β) {s : ℝ} (hs : 0 ≤ s) :
    0 < squeezeFactor δ β s := by
  have h : 0 < δ / √(1 + s) := div_pos hδ (Real.sqrt_pos.2 (by linarith))
  rcases (hβ.nonneg s).eq_or_lt with h0 | h0
  · simp [squeezeFactor, ← h0]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 (hβ.le_one s)) (mul_pos h0 h)

lemma strictMonoOn_squeezeFactor (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hβ : IsSqueezeWeight β) :
    StrictMonoOn (fun t => squeezeFactor δ β (t ^ 2) * t) (Ici 0) := by
  intro t ht t' ht' h
  rw [mem_Ici] at ht ht'
  have hsq : t ^ 2 < t' ^ 2 := by nlinarith
  have hS : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hS' : 0 < √(1 + t' ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  -- the fully squeezed radius increases and stays below the radius
  have hf : δ * t / √(1 + t ^ 2) < δ * t' / √(1 + t' ^ 2) := by
    rw [div_lt_div_iff₀ hS hS']
    refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (mul_nonneg hδ.le ht') hS.le) ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by nlinarith),
      Real.sq_sqrt (by nlinarith)]
    nlinarith [mul_pos hδ hδ]
  have hle : δ * t / √(1 + t ^ 2) ≤ t := by
    rw [div_le_iff₀ hS]
    have : (1 : ℝ) ≤ √(1 + t ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left (hδ₁.trans this) ht]
  have hb : β (t' ^ 2) ≤ β (t ^ 2) := hβ.antitone hsq.le
  have h1 := hβ.le_one (t' ^ 2)
  have h0 := hβ.nonneg (t' ^ 2)
  have e : ∀ r, squeezeFactor δ β (r ^ 2) * r =
      (1 - β (r ^ 2)) * r + β (r ^ 2) * (δ * r / √(1 + r ^ 2)) := fun r => by
    rw [squeezeFactor]; ring
  simp only [e]
  calc (1 - β (t ^ 2)) * t + β (t ^ 2) * (δ * t / √(1 + t ^ 2))
      ≤ (1 - β (t' ^ 2)) * t + β (t' ^ 2) * (δ * t / √(1 + t ^ 2)) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hle)]
    _ < (1 - β (t' ^ 2)) * t' + β (t' ^ 2) * (δ * t' / √(1 + t' ^ 2)) := by
        rcases h0.eq_or_lt with h2 | h2
        · rw [← h2]; linarith
        · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 h1))
            (mul_lt_mul_of_pos_left hf h2)

/-- A radial squeeze is injective. -/
theorem injective_radialSqueeze (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hβ : IsSqueezeWeight β) (q : V) :
    Function.Injective (radialSqueeze δ β q) := by
  intro x y h
  have e := add_left_cancel h
  have hn : ∀ z : V, ‖squeezeFactor δ β (‖z - q‖ ^ 2) • (z - q)‖ =
      squeezeFactor δ β (‖z - q‖ ^ 2) * ‖z - q‖ := fun z => by
    rw [norm_smul, Real.norm_of_nonneg (squeezeFactor_pos hδ hβ (sq_nonneg _)).le]
  have hr : ‖x - q‖ = ‖y - q‖ := (strictMonoOn_squeezeFactor hδ hδ₁ hβ).injOn
    (norm_nonneg (x - q)) (norm_nonneg (y - q))
    ((hn x).symm.trans ((congrArg norm e).trans (hn y)))
  rw [hr] at e
  exact sub_left_inj.1 (smul_right_injective V (squeezeFactor_pos hδ hβ (sq_nonneg _)).ne' e)

/-- A radial squeeze of weight one lands in the ball of radius `δ`. -/
lemma norm_radialSqueeze_sub_lt (hδ : 0 < δ) (q p : V) :
    ‖radialSqueeze δ (fun _ => (1 : ℝ)) q p - q‖ < δ := by
  have hS : 0 < √(1 + ‖p - q‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have e : radialSqueeze δ (fun _ => (1 : ℝ)) q p - q = (δ / √(1 + ‖p - q‖ ^ 2)) • (p - q) := by
    simp [radialSqueeze, squeezeFactor]
  rw [e, norm_smul, Real.norm_of_nonneg (div_pos hδ hS).le, div_mul_eq_mul_div, div_lt_iff₀ hS]
  refine mul_lt_mul_of_pos_left ?_ hδ
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (p - q))]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

/-- The squeeze is smooth in the point and in a parameter of the weight. -/
theorem contDiff_radialSqueeze {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {γ : P → ℝ → ℝ} (hγ : ContDiff ℝ ∞ fun z : P × ℝ => γ z.1 z.2) (δ : ℝ) (q : V) :
    ContDiff ℝ ∞ fun z : P × V => radialSqueeze δ (γ z.1) q z.2 := by
  have hd : ContDiff ℝ ∞ fun z : P × V => z.2 - q := contDiff_snd.sub contDiff_const
  have hs : ContDiff ℝ ∞ fun z : P × V => ‖z.2 - q‖ ^ 2 := hd.norm_sq ℝ
  have hg : ContDiff ℝ ∞ fun z : P × V => γ z.1 (‖z.2 - q‖ ^ 2) :=
    hγ.comp (contDiff_fst.prodMk hs)
  exact contDiff_const.add (((contDiff_const.sub hg).add (hg.mul (contDiff_const.div
    ((contDiff_const.add hs).sqrt fun z => by positivity)
    fun z => (Real.sqrt_pos.2 (by positivity)).ne'))).smul hd)

/-- The differential of a radial squeeze has a positive quadratic form. -/
theorem inner_fderiv_radialSqueeze_pos (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hβ : IsSqueezeWeight β)
    (q p : V) {v : V} (hv : v ≠ 0) : 0 < ⟪fderiv ℝ (radialSqueeze δ β q) p v, v⟫_ℝ := by
  set w := p - q
  set s := ‖w‖ ^ 2 with hsdef
  have hs : 0 ≤ s := sq_nonneg _
  set S := √(1 + s) with hSdef
  have hS : 0 < S := Real.sqrt_pos.2 (by linarith)
  set β' := deriv β s
  have hβ' : β' ≤ 0 := hβ.antitone.deriv_nonpos
  have hdβ : HasDerivAt β β' s := ((hβ.contDiff.differentiable (by simp)) s).hasDerivAt
  set c := δ * (-(1 / (2 * S)) / S ^ 2)
  have hdS : HasDerivAt (fun r => δ / √(1 + r)) c s :=
    ((((hasDerivAt_id' s).const_add 1).sqrt (by linarith)).fun_inv hS.ne').const_mul δ
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => (div_eq_mul_inv δ _))
  set f' := -β' + (β' * (δ / S) + β s * c)
  have hdf : HasDerivAt (squeezeFactor δ β) f' s :=
    (hdβ.const_sub 1).add (hdβ.mul hdS)
  have hdw : HasFDerivAt (fun z : V => z - q) (ContinuousLinearMap.id ℝ V) p :=
    (hasFDerivAt_id p).sub_const q
  have hfd := (hdf.comp_hasFDerivAt p hdw.norm_sq).smul hdw |>.const_add q
  have e : fderiv ℝ (radialSqueeze δ β q) p v =
      squeezeFactor δ β s • v + (f' * (2 * ⟪w, v⟫_ℝ)) • w := by
    have hfd' : HasFDerivAt (radialSqueeze δ β q) _ p := hfd
    rw [hfd'.fderiv]
    simp [w, hsdef, inner_sub_left]
  rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hcs : ⟪w, v⟫_ℝ ^ 2 ≤ s * ‖v‖ ^ 2 := by
    rw [hsdef, ← mul_pow]
    exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm w v))
      (real_inner_le_norm w v)
  have hS2 : S ^ 2 = 1 + s := Real.sq_sqrt (by linarith)
  have hδS : δ / S ≤ 1 := by
    rw [div_le_one hS]
    exact hδ₁.trans (Real.one_le_sqrt.2 (by linarith))
  have hsplit : squeezeFactor δ β s * ‖v‖ ^ 2 + f' * (2 * ⟪w, v⟫_ℝ) * ⟪w, v⟫_ℝ =
      (1 - β s) * ‖v‖ ^ 2 + 2 * (-β') * (1 - δ / S) * ⟪w, v⟫_ℝ ^ 2 +
        β s * (δ / (S * (1 + s))) * ((1 + s) * ‖v‖ ^ 2 - ⟪w, v⟫_ℝ ^ 2) := by
    simp only [squeezeFactor, f', c, hS2, ← hSdef]
    field_simp
    ring
  rw [hsplit]
  have hv2 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  have h2 : 0 ≤ 2 * (-β') * (1 - δ / S) * ⟪w, v⟫_ℝ ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.2 hδS)) (sq_nonneg _)
  rcases (hβ.nonneg s).eq_or_lt with h0 | h0
  · rw [← h0]; linarith
  · have : 0 < β s * (δ / (S * (1 + s))) * ((1 + s) * ‖v‖ ^ 2 - ⟪w, v⟫_ℝ ^ 2) :=
      mul_pos (mul_pos h0 (div_pos hδ (mul_pos hS (by linarith)))) (by linarith)
    nlinarith [hβ.le_one s]

/-- The inverse of the squeeze of weight one on the ball of radius `δ`. -/
def radialUnsqueeze (δ : ℝ) (q y : V) : V := q + (1 / √(δ ^ 2 - ‖y - q‖ ^ 2)) • (y - q)

/-- Unsqueezing undoes the squeeze of weight one. -/
lemma radialUnsqueeze_radialSqueeze (hδ : 0 < δ) (q p : V) :
    radialUnsqueeze δ q (radialSqueeze δ (fun _ => (1 : ℝ)) q p) = p := by
  set S := √(1 + ‖p - q‖ ^ 2)
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity)
  have e : radialSqueeze δ (fun _ => (1 : ℝ)) q p - q = (δ / S) • (p - q) := by
    simp [radialSqueeze, squeezeFactor, S]
  have h2 : δ ^ 2 - ‖(δ / S) • (p - q)‖ ^ 2 = (δ / S) ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [radialUnsqueeze, e, h2, Real.sqrt_sq (div_pos hδ hS).le, smul_smul,
    one_div_mul_cancel (div_pos hδ hS).ne', one_smul, add_sub_cancel]

/-- The squeeze of weight one is onto the ball. -/
lemma radialSqueeze_radialUnsqueeze (hδ : 0 < δ) {q y : V} (hy : ‖y - q‖ < δ) :
    radialSqueeze δ (fun _ => (1 : ℝ)) q (radialUnsqueeze δ q y) = y := by
  set T := √(δ ^ 2 - ‖y - q‖ ^ 2)
  have hd : 0 < δ ^ 2 - ‖y - q‖ ^ 2 := by nlinarith [norm_nonneg (y - q)]
  have hT : 0 < T := Real.sqrt_pos.2 hd
  have hn : 1 + ‖(1 / T) • (y - q)‖ ^ 2 = (δ / T) ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, div_pow, Real.sq_sqrt hd.le]
    field_simp
    ring
  simp only [radialSqueeze, radialUnsqueeze, squeezeFactor, add_sub_cancel_left, sub_self,
    zero_add, one_mul]
  rw [hn, Real.sqrt_sq (div_pos hδ hT).le, div_div_cancel₀ hδ.ne', smul_smul,
    mul_one_div_cancel hT.ne',
    one_smul, add_sub_cancel]

/-- Unsqueezing is continuous on the ball. -/
lemma continuousOn_radialUnsqueeze (q : V) :
    ContinuousOn (radialUnsqueeze δ q) {y | ‖y - q‖ < δ} := by
  refine continuousOn_const.add (ContinuousOn.smul (continuousOn_const.div
    ((continuous_const.sub ((continuous_id.sub continuous_const).norm.pow 2)).sqrt).continuousOn
    fun y hy => (Real.sqrt_pos.2 ?_).ne') (continuous_id.sub continuous_const).continuousOn)
  have hy' : ‖y - q‖ < δ := hy
  show 0 < δ ^ 2 - ‖y - q‖ ^ 2
  nlinarith [norm_nonneg (y - q)]

/-- A radial squeeze whose weight vanishes far from `q` is onto. -/
theorem surjective_radialSqueeze (hβ : IsSqueezeWeight β) {S : ℝ} (hS : 0 ≤ S)
    (h0 : ∀ s, S ≤ s → β s = 0) (q : V) : Function.Surjective (radialSqueeze δ β q) := by
  intro y
  by_cases hy : y = q
  · exact ⟨q, by simp [hy, radialSqueeze]⟩
  set n := ‖y - q‖
  have hn : 0 < n := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have hB : S ≤ (n + √S) ^ 2 := by
    nlinarith [Real.sqrt_nonneg S, Real.sq_sqrt hS]
  have hf : ContinuousOn (fun t : ℝ => squeezeFactor δ β (t ^ 2) * t) (Icc 0 (n + √S)) := by
    refine (((continuous_const.sub (hβ.contDiff.continuous.comp (continuous_pow 2))).add
      ((hβ.contDiff.continuous.comp (continuous_pow 2)).mul (continuous_const.div
        (continuous_const.add (continuous_pow 2)).sqrt fun t => ?_))).mul
      continuous_id).continuousOn
    exact (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + t ^ 2 by nlinarith)).ne'
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by positivity) hf
    (show n ∈ Icc _ _ from ⟨by simpa using hn.le, by simp [squeezeFactor, h0 _ hB]⟩)
  refine ⟨q + (t / n) • (y - q), ?_⟩
  have e : q + (t / n) • (y - q) - q = (t / n) • (y - q) := add_sub_cancel_left _ _
  rw [radialSqueeze, e, norm_smul, Real.norm_of_nonneg (div_nonneg ht.1 hn.le),
    div_mul_cancel₀ t hn.ne', smul_smul, ← mul_div_assoc]
  rw [show squeezeFactor δ β (t ^ 2) * t = n from he, div_self hn.ne', one_smul, add_sub_cancel]

/-- The differential of a radial squeeze of a finite dimensional space is bijective. -/
theorem bijective_fderiv_radialSqueeze [FiniteDimensional ℝ V] (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hβ : IsSqueezeWeight β) (q p : V) :
    Function.Bijective (fderiv ℝ (radialSqueeze δ β q) p) := by
  have hinj : Function.Injective (fderiv ℝ (radialSqueeze δ β q) p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    by_contra hne
    have := inner_fderiv_radialSqueeze_pos hδ hδ₁ hβ q p hne
    simp [hv] at this
  generalize fderiv ℝ (radialSqueeze δ β q) p = L at hinj ⊢
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩

/-- The squeeze of weight one is smooth. -/
lemma contDiff_radialSqueeze_one (δ : ℝ) (q : V) :
    ContDiff ℝ ∞ (radialSqueeze δ (fun _ => (1 : ℝ)) q) := by
  have h := contDiff_radialSqueeze (P := ℝ) (γ := fun _ _ => (1 : ℝ)) contDiff_const δ q
  have h' := h.comp ((contDiff_const (c := (0 : ℝ))).prodMk (contDiff_id (E := V)))
  simpa only [Function.comp_def, id_eq] using h'

/-- The squeeze of weight one is an open embedding. -/
theorem isOpenEmbedding_radialSqueeze (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (q : V) :
    Topology.IsOpenEmbedding (radialSqueeze δ (fun _ => (1 : ℝ)) q) := by
  have hs := contDiff_radialSqueeze_one δ q
  refine .of_continuous_injective_isOpenMap hs.continuous
    (injective_radialSqueeze hδ hδ₁ isSqueezeWeight_one q) fun O hO => ?_
  rw [show radialSqueeze δ (fun _ => (1 : ℝ)) q '' O =
      {y | ‖y - q‖ < δ} ∩ radialUnsqueeze δ q ⁻¹' O by
    refine Subset.antisymm ?_ fun y hy => ⟨_, hy.2, radialSqueeze_radialUnsqueeze hδ hy.1⟩
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨norm_radialSqueeze_sub_lt hδ q p,
      by rwa [mem_preimage, radialUnsqueeze_radialSqueeze hδ]⟩]
  exact (continuousOn_radialUnsqueeze q).isOpen_inter_preimage
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const) hO

end Canon

end
