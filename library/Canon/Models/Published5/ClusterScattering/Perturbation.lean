import Canon.Models.Published5.ClusterScattering.GenericPath
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# Small perturbations of paths are generic

Almost every translate of a differentiable curve in `M_ℝ` runs through general points and is
transversal to all rational hyperplanes, because the critical values of a function and the image of
a plane curve are null sets.  So every smooth immersion between points that lie on no rational
hyperplane becomes generic for all rational hyperplanes by an arbitrarily small push that fixes its
end points.
-/

open Filter Topology Cluster MeasureTheory
open scoped ContDiff

namespace Published5.Scattering

variable {ι : Type*} [Fintype ι]

/-- A surjective linear map pulls null sets back to null sets. -/
theorem ae_notMem_of_surjective {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] (ν : Measure F) [ν.IsAddHaarMeasure]
    (L : (ι → ℝ) →ₗ[ℝ] F) (hL : Function.Surjective L) {s : Set F} (hs : ν s = 0) :
    ∀ᵐ x, L x ∉ s := by
  have h := (ae_comp_linearMap_mem_iff L volume ν hL
    (measurableSet_toMeasurable ν s).compl).2 (by
      rw [← measure_toMeasurable] at hs
      exact measure_eq_zero_iff_ae_notMem.1 hs)
  exact h.mono fun x hx hxs => hx (subset_toMeasurable ν s hxs)

/-- The critical values of a differentiable real function form a null set. -/
theorem volume_image_critical {g g' : ℝ → ℝ} {U : Set ℝ}
    (hg : ∀ t ∈ U, HasDerivWithinAt g (g' t) U t) :
    volume (g '' {t ∈ U | g' t = 0}) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (g' t))
    (fun t ht => ((hg t ht.1).mono fun s hs => hs.1).hasFDerivWithinAt) fun t ht => ?_
  rw [ht.2]
  simp

/-- The image of a differentiable curve in the plane is a null set. -/
theorem volume_image_curve {g : ℝ → ℝ × ℝ} {U : Set ℝ} (hg : DifferentiableOn ℝ g U) :
    (volume.prod volume) (g '' U) = 0 := by
  have h : g '' U = (fun p : ℝ × ℝ => g p.1) '' (U ×ˢ {0}) := by
    ext x
    simp
  rw [h]
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (volume.prod volume)
    (hg.comp differentiableOn_fst fun p hp => hp.1) ?_
  rw [Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- **Genericity of translates.**  Almost every translate of a differentiable curve runs through
general points and is transversal to all rational hyperplanes. -/
theorem ae_isGeneral_add {h h' : ℝ → ι → ℝ} {U : Set ℝ}
    (hh : ∀ t ∈ U, HasDerivWithinAt h (h' t) U t) :
    ∀ᵐ c : ι → ℝ, ∀ t ∈ U, IsGeneral (h t + c) ∧
      ∀ n : ι → ℤ, n ≠ 0 → intPairing n (h t + c) = 0 → intPairing n (h' t) ≠ 0 := by
  have hd : ∀ n : ι → ℤ, ∀ t ∈ U,
      HasDerivWithinAt (fun s => -intPairing n (h s)) (-intPairing n (h' t)) U t := by
    intro n t ht
    have h1 : HasDerivWithinAt (fun s => intPairing n (h s)) (intPairing n (h' t)) U t :=
      (LinearMap.toContinuousLinearMap (pairingMap n)).hasFDerivAt.comp_hasDerivWithinAt t
        (hh t ht)
    exact HasDerivWithinAt.fun_neg h1
  have h1 : ∀ᵐ c : ι → ℝ, ∀ n : ι → ℤ, n ≠ 0 → ∀ t ∈ U, intPairing n (h t + c) = 0 →
      intPairing n (h' t) ≠ 0 := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun hn => ?_
    filter_upwards [ae_notMem_of_surjective volume (pairingMap n) (pairingMap_surjective hn)
      (volume_image_critical (hd n))] with c hc t ht h0 h0'
    refine hc ⟨t, ⟨ht, by rw [h0', neg_zero]⟩, ?_⟩
    rw [intPairing_add_right] at h0
    rw [pairingMap_apply]
    linarith
  have h2 : ∀ᵐ c : ι → ℝ, ∀ n n' : ι → ℤ, n ≠ 0 → n' ≠ 0 → ∀ t ∈ U, intPairing n (h t + c) = 0 →
      intPairing n' (h t + c) = 0 →
        {y : ι → ℝ | intPairing n y = 0} = {y | intPairing n' y = 0} := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun n' =>
      ae_all_iff.2 fun hn => ae_all_iff.2 fun hn' => ?_
    by_cases he : {y : ι → ℝ | intPairing n y = 0} = {y | intPairing n' y = 0}
    · exact Eventually.of_forall fun _ _ _ _ _ => he
    · filter_upwards [ae_notMem_of_surjective (volume.prod volume) _
        (pairingMap_prod_surjective hn hn' he)
        (volume_image_curve fun t ht =>
          ((hd n t ht).prodMk (hd n' t ht)).differentiableWithinAt)] with c hc t ht h0 h0'
      refine absurd ⟨t, ht, ?_⟩ hc
      rw [intPairing_add_right] at h0 h0'
      refine Prod.ext ?_ ?_
      · change -intPairing n (h t) = intPairing n c
        linarith
      · change -intPairing n' (h t) = intPairing n' c
        linarith
  filter_upwards [h1, h2] with c hc1 hc2 t ht
  exact ⟨isGeneral_iff.2 fun n n' hn hn' h0 h0' => hc2 n n' hn hn' t ht h0 h0',
    fun n hn h0 => hc1 n hn t ht h0⟩

/-- A multiple of a general point is general. -/
theorem IsGeneral.smul {x : ι → ℝ} (hx : IsGeneral x) {r : ℝ} (hr : r ≠ 0) : IsGeneral (r • x) := by
  refine isGeneral_iff.2 fun n n' hn hn' h h' => ?_
  rw [intPairing_smul_right] at h h'
  exact isGeneral_iff.1 hx n n' hn hn' ((mul_eq_zero.1 h).resolve_left hr)
    ((mul_eq_zero.1 h').resolve_left hr)

/-- A point on no rational hyperplane is general. -/
theorem isGeneral_of_notMem {x : ι → ℝ} (hx : ∀ n : ι → ℤ, n ≠ 0 → intPairing n x ≠ 0) :
    IsGeneral x :=
  isGeneral_iff.2 fun n _ hn _ h => absurd h (hx n hn)

/-- A path `γ` that is pushed by `t * (1 - t) * c` at the time `t`. -/
def push (γ : ℝ → ι → ℝ) (c : ι → ℝ) (t : ℝ) : ι → ℝ :=
  γ t + (t * (1 - t)) • c

omit [Fintype ι] in
/-- A push fixes the initial point. -/
theorem push_zero (γ : ℝ → ι → ℝ) (c : ι → ℝ) : push γ c 0 = γ 0 := by
  simp [push]

omit [Fintype ι] in
/-- A push fixes the final point. -/
theorem push_one (γ : ℝ → ι → ℝ) (c : ι → ℝ) : push γ c 1 = γ 1 := by
  simp [push]

/-- The derivative of `s * (1 - s)`. -/
theorem hasDerivAt_mul_one_sub (t : ℝ) :
    HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * t) t := by
  have h := (hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).const_sub 1)
  refine h.congr_deriv ?_
  ring

/-- The derivative of a path after a push. -/
theorem hasDerivAt_push {γ : ℝ → ι → ℝ} (c : ι → ℝ) {v : ι → ℝ} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (push γ c) (v + (1 - 2 * t) • c) t :=
  h.add ((hasDerivAt_mul_one_sub t).smul_const c)

/-- **Genericity of small pushes.**  A smooth immersion whose end points lie on no rational
hyperplane becomes generic for all rational hyperplanes by almost every small push that fixes its
end points. -/
theorem exists_ae_isGenericPath_push {γ : ℝ → ι → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (himm : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv γ t ≠ 0)
    (h0 : ∀ n : ι → ℤ, n ≠ 0 → intPairing n (γ 0) ≠ 0)
    (h1 : ∀ n : ι → ℤ, n ≠ 0 → intPairing n (γ 1) ≠ 0) :
    ∃ r > 0, ∀ᵐ c : ι → ℝ, ‖c‖ < r → IsGenericPath (rationalHyperplanes ι) (push γ c) := by
  have hd : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
    (hγ.differentiable (by simp) t).hasDerivAt
  -- the speed of `γ` is bounded below
  obtain ⟨δ, hδ, hδγ⟩ : ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, δ ≤ ‖deriv γ t‖ := by
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one)
      (hγ.continuous_deriv (by simp)).norm.continuousOn
    exact ⟨_, norm_pos_iff.2 (himm t₀ ht₀), fun t ht => hmin ht⟩
  have hu : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t * (1 - t) ≠ 0 := fun t ht =>
    (mul_pos ht.1 (sub_pos.2 ht.2)).ne'
  have hh : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt (fun s => (s * (1 - s))⁻¹ • γ s)
      ((t * (1 - t))⁻¹ • deriv γ t + (-(1 - 2 * t) / (t * (1 - t)) ^ 2) • γ t)
      (Set.Ioo 0 1) t := fun t ht =>
    (((hasDerivAt_mul_one_sub t).fun_inv (hu t ht)).fun_smul (hd t)).hasDerivWithinAt
  have hpush : ∀ c, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      push γ c t = (t * (1 - t)) • ((t * (1 - t))⁻¹ • γ t + c) := fun c t ht => by
    rw [smul_add, smul_inv_smul₀ (hu t ht), push]
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [ae_isGeneral_add hh] with c hc hcδ
  refine isGenericPath_rationalHyperplanes_iff.2 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold push
    fun_prop
  · intro t ht h
    rw [(hasDerivAt_push c (hd t)).deriv] at h
    have h2 : ‖deriv γ t‖ ≤ ‖c‖ := by
      rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_smul]
      refine mul_le_of_le_one_left (norm_nonneg c) ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    linarith [hδγ t ht]
  · rwa [push_zero]
  · rwa [push_one]
  · intro t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · exact isGeneral_of_notMem (by rwa [push_zero])
    rcases eq_or_ne t 1 with rfl | ht1
    · exact isGeneral_of_notMem (by rwa [push_one])
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1.lt_of_ne' ht0, ht.2.lt_of_ne ht1⟩
    rw [hpush c t ht']
    exact (hc t ht').1.smul (hu t ht')
  · intro t ht n hn hnt
    rcases eq_or_ne t 0 with rfl | ht0
    · exact absurd hnt (by rw [push_zero]; exact h0 n hn)
    rcases eq_or_ne t 1 with rfl | ht1
    · exact absurd hnt (by rw [push_one]; exact h1 n hn)
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1.lt_of_ne' ht0, ht.2.lt_of_ne ht1⟩
    have hut := hu t ht'
    have h3 := (hc t ht').2 n hn (by
      rw [hpush c t ht', intPairing_smul_right] at hnt
      exact (mul_eq_zero.1 hnt).resolve_left hut)
    rw [(hasDerivAt_push c (hd t)).deriv]
    contrapose! h3
    rw [push, intPairing_add_right, intPairing_smul_right] at hnt
    rw [intPairing_add_right, intPairing_smul_right] at h3 ⊢
    rw [intPairing_smul_right]
    field_simp
    linear_combination (t * (1 - t)) * h3 - (1 - 2 * t) * hnt

/-- A smooth immersion whose end points lie on no rational hyperplane becomes generic for all
rational hyperplanes by an arbitrarily small push that fixes its end points. -/
theorem exists_isGenericPath_push {γ : ℝ → ι → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (himm : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv γ t ≠ 0)
    (h0 : ∀ n : ι → ℤ, n ≠ 0 → intPairing n (γ 0) ≠ 0)
    (h1 : ∀ n : ι → ℤ, n ≠ 0 → intPairing n (γ 1) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ι → ℝ, ‖c‖ < ε ∧ IsGenericPath (rationalHyperplanes ι) (push γ c) := by
  obtain ⟨r, hr, h⟩ := exists_ae_isGenericPath_push hγ himm h0 h1
  obtain ⟨c, hc, hcε⟩ := (Measure.dense_of_ae h).exists_dist_lt 0 (lt_min hε hr)
  rw [dist_zero_left, lt_min_iff] at hcε
  exact ⟨c, hcε.1, hc hcε.2⟩

/-- The value of a covector along a differentiable path is differentiable. -/
theorem hasDerivAt_intPairing (n : ι → ℤ) {γ : ℝ → ι → ℝ} {v : ι → ℝ} {t : ℝ}
    (h : HasDerivAt γ v t) : HasDerivAt (fun s => intPairing n (γ s)) (intPairing n v) t :=
  (LinearMap.toContinuousLinearMap (pairingMap n)).hasFDerivAt.comp_hasDerivAt t h

/-- A path that is generic for all rational hyperplanes meets each of them finitely often. -/
theorem IsGenericPath.finite_setOf {γ : ℝ → ι → ℝ} (hγ : IsGenericPath (rationalHyperplanes ι) γ)
    {n : ι → ℤ} (hn : n ≠ 0) : {t ∈ Set.Icc (0 : ℝ) 1 | intPairing n (γ t) = 0}.Finite := by
  by_contra h
  obtain ⟨t, ht, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h isCompact_Icc
    (Set.sep_subset _ _)
  have hd := hasDerivAt_intPairing n (hγ.contDiff.differentiable (by simp) t).hasDerivAt
  have hfreq := accPt_iff_frequently.1 hacc
  have h0 : intPairing n (γ t) = 0 := by
    have hcl : IsClosed {s | intPairing n (γ s) = 0} :=
      isClosed_eq ((continuous_intPairing n).comp hγ.contDiff.continuous) continuous_const
    exact hcl.mem_of_frequently_of_tendsto (hfreq.mono fun s hs => hs.2.2) tendsto_id
  have hne := hd.eventually_ne (c := 0) (hγ.intPairing_deriv_ne_zero t ht n hn h0)
  rw [eventually_nhdsWithin_iff] at hne
  obtain ⟨s, hs, hs'⟩ := (hfreq.and_eventually hne).exists
  exact hs' hs.1 hs.2.2

end Published5.Scattering
