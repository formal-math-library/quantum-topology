/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Base.Arithmetic
import Canon.Lemmas.TopologicalFour.InfiniteRank.Base.CircleEval
import Canon.TopManifold.RhoInvariant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The `L²`-signature of the form of a base knot

The base knot with parameter `m` has the form `!![z, 1 + m z; 1 + m z, m² z]`,
`z = g + g⁻¹ - 2`, over an element `g`: the hyperbolic form plus `z v vᵀ` for `v = (1, m)`, of
determinant `-1 - 2 m z`. If `g` has infinite order its spectral measure is that of the two
eigenvalues on the circle, the lower of which is negative and the upper positive exactly for
`|t| < θ`, `cos θ = 1 - 1/(4m)`; so its signature is `2θ/π - 2`.
-/

open MeasureTheory Set GroupRing
open scoped Real

noncomputable section

namespace TopologicalFour.InfiniteRank

variable {Γ : Type*} [Group Γ]

/-- The intersection form `!![z, 1 + m z; 1 + m z, m² z]`, `z = g + g⁻¹ - 2`, of the base knot with
parameter `m` over the element `g`, the image of the meridian. -/
def baseForm (m : ℕ) (g : Γ) : Matrix (Fin 2) (Fin 2) (MonoidAlgebra ℂ Γ) :=
  !![.single g 1 + .single g⁻¹ 1 - 2,
      1 + (m : MonoidAlgebra ℂ Γ) * (.single g 1 + .single g⁻¹ 1 - 2);
    1 + (m : MonoidAlgebra ℂ Γ) * (.single g 1 + .single g⁻¹ 1 - 2),
      (m : MonoidAlgebra ℂ Γ) ^ 2 * (.single g 1 + .single g⁻¹ 1 - 2)]

/-- Over the trivial element the form is hyperbolic. -/
theorem baseForm_one (m : ℕ) : baseForm m (1 : Γ) = !![0, 1; 1, 0] := by
  simp [baseForm, MonoidAlgebra.one_def.symm, one_add_one_eq_two]

/-- The form over `g` is the image of the one over the generator of the infinite cyclic group. -/
theorem baseForm_eq_map (m : ℕ) (g : Γ) :
    baseForm m g = (MonoidAlgebra.mapDomainRingHom ℂ (zpowersHom Γ g)).mapMatrix
      (baseForm m (Multiplicative.ofAdd (1 : ℤ))) := by
  have hs : ∀ (k : Multiplicative ℤ) (c : ℂ), MonoidAlgebra.mapDomainRingHom ℂ (zpowersHom Γ g)
      (.single k c) = .single (g ^ k.toAdd) c := fun _ _ => MonoidAlgebra.mapDomain_single
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [baseForm, -MonoidAlgebra.mapDomainRingHom_apply, map_ofNat, hs]

/-- The trace of a power of a matrix of size two with eigenvalues `e`, `e'` is `eⁿ + e'ⁿ`. -/
theorem sum_pow_apply_self {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) {e e' : R}
    (h₁ : e + e' = A 0 0 + A 1 1) (h₂ : e * e' = A 0 0 * A 1 1 - A 0 1 * A 1 0) (n : ℕ) :
    ∑ i, (A ^ n) i i = e ^ n + e' ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [one_add_one_eq_two]
  | one => simp [h₁]
  | more n ih ih' =>
    have hA : A * A = (e + e') • A - (e * e') • 1 := by
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, h₁, h₂, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    have : A ^ (n + 2) = (e + e') • A ^ (n + 1) - (e * e') • A ^ n := by
      rw [pow_add, pow_two A, hA, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ]
    simp only [this, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ih, ih']
    ring

/-- The mass on a set of the distribution of a function on the circle. -/
theorem map_apply_eq {f : ℝ → ℝ} (hf : Continuous f) {s : Set ℝ} (hs : MeasurableSet s) :
    ((ENNReal.ofReal (1 / (2 * π)) • (volume.restrict (Ioc (-π) π)).map f) s).toReal =
      (volume (f ⁻¹' s ∩ Ioc (-π) π)).toReal / (2 * π) := by
  rw [Measure.smul_apply, Measure.map_apply hf.measurable hs,
    Measure.restrict_apply (hf.measurable hs), smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The signs of the eigenvalues `(T ± S)/2`, `S² = (a - b)² + 4 c²`, of a symmetric matrix with
`a, b ≤ 0` and not all of `a + b`, `S` zero. -/
theorem half_sub_lt_zero_and_half_add_sign {a b c S : ℝ} (hS : 0 ≤ S)
    (hSS : S ^ 2 = (a - b) ^ 2 + 4 * c ^ 2) (hT : a + b < 0 ∨ (a + b ≤ 0 ∧ 0 < S)) :
    (a + b - S) / 2 < 0 ∧ (0 < (a + b + S) / 2 ↔ a * b - c ^ 2 < 0) ∧
      ((a + b + S) / 2 < 0 ↔ 0 < a * b - c ^ 2) := by
  have hT' : a + b ≤ 0 := hT.elim le_of_lt (·.1)
  have hD : (a + b + S) * (a + b - S) = 4 * (a * b - c ^ 2) := by linear_combination -hSS
  have hlt : a + b - S < 0 := by rcases hT with h | ⟨h, h'⟩ <;> linarith
  refine ⟨by linarith, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · nlinarith [mul_neg_of_pos_of_neg (show 0 < a + b + S by linarith) hlt]
  · by_contra h'
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show a + b + S ≤ 0 by linarith) hlt.le]
  · nlinarith [mul_pos_of_neg_of_neg (show a + b + S < 0 by linarith) hlt]
  · by_contra h'
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a + b + S by linarith) hlt.le]

variable {m : ℕ} {g : Γ}

/-- **The signature of a base knot's form over an element of infinite order.** -/
theorem isL2Signature_baseForm (hm : 1 ≤ m) (hg : Function.Injective (zpowersHom Γ g)) :
    IsL2Signature (baseForm m g) (2 * Real.arccos (1 - 1 / (4 * (m : ℝ))) / π - 2) := by
  set θ := Real.arccos (1 - 1 / (4 * (m : ℝ))) with hθ
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hfrac : 0 < 1 / (4 * (m : ℝ)) ∧ 1 / (4 * (m : ℝ)) ≤ 1 := by
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hcos : Real.cos θ = 1 - 1 / (4 * (m : ℝ)) :=
    Real.cos_arccos (by linarith) (by linarith)
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ π := Real.arccos_le_pi _
  -- the eigenvalues on the circle
  let u : ℝ → ℝ := fun t => 2 * Real.cos t - 2
  let S : ℝ → ℝ := fun t =>
    √((u t - (m : ℝ) ^ 2 * u t) ^ 2 + 4 * (1 + m * u t) ^ 2)
  let f : ℝ → ℝ → ℝ := fun e t => (u t + (m : ℝ) ^ 2 * u t + e * S t) / 2
  have hfc : ∀ e, Continuous (f e) := fun e => by simp only [f, S, u]; fun_prop
  have hu : ∀ t, u t ≤ 0 := fun t => by simp only [u]; linarith [Real.cos_le_one t]
  have hS2 : ∀ t, S t ^ 2 = (u t - (m : ℝ) ^ 2 * u t) ^ 2 + 4 * (1 + m * u t) ^ 2 := fun t =>
    Real.sq_sqrt (by positivity)
  have hsign : ∀ t, f (-1) t < 0 ∧ (0 < f 1 t ↔ -(1 / (2 * (m : ℝ))) < u t) ∧
      (f 1 t < 0 ↔ u t < -(1 / (2 * (m : ℝ)))) := fun t => by
    have e : u t * ((m : ℝ) ^ 2 * u t) - (1 + m * u t) ^ 2 = -(1 + 2 * m * u t) := by ring
    have h := half_sub_lt_zero_and_half_add_sign (c := 1 + (m : ℝ) * u t) (Real.sqrt_nonneg _)
      (hS2 t) (by
        rcases (hu t).lt_or_eq with h | h
        · exact .inl (by nlinarith [sq_nonneg (m : ℝ)])
        · exact .inr ⟨by simp [h], by simp [h]⟩)
    rw [e] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    have h2m : (2 * (m : ℝ)) * (1 / (2 * (m : ℝ))) = 1 := by field_simp
    refine ⟨by simpa [f, S, sub_eq_add_neg] using h₁, ?_, ?_⟩
    · rw [show f 1 t = (u t + (m : ℝ) ^ 2 * u t + S t) / 2 by simp [f], h₂]
      constructor <;> intro h <;> nlinarith
    · rw [show f 1 t = (u t + (m : ℝ) ^ 2 * u t + S t) / 2 by simp [f], h₃]
      constructor <;> intro h <;> nlinarith
  have hcut : -(1 / (2 * (m : ℝ))) = 2 * Real.cos θ - 2 := by rw [hcos]; field_simp; ring
  have hpos : ∀ t, 0 ≤ t → t ≤ π → (0 < f 1 t ↔ t < θ) ∧ (f 1 t < 0 ↔ θ < t) := by
    intro t h₁ h₂
    rw [(hsign t).2.1, (hsign t).2.2, hcut,
      ← Real.strictAntiOn_cos.lt_iff_gt ⟨hθ0, hθπ⟩ ⟨h₁, h₂⟩,
      ← Real.strictAntiOn_cos.lt_iff_gt ⟨h₁, h₂⟩ ⟨hθ0, hθπ⟩]
    simp only [u]
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
      ⟨fun h => by linarith, fun h => by linarith⟩⟩
  have habs : ∀ t, f 1 |t| = f 1 t := fun t => by simp [f, S, u, Real.cos_abs]
  let μ : ℝ → Measure ℝ := fun e =>
    ENNReal.ofReal (1 / (2 * π)) • (volume.restrict (Ioc (-π) π)).map (f e)
  have hfin : ∀ e, IsFiniteMeasure (μ e) := fun e => by
    have : IsFiniteMeasure (volume.restrict (Ioc (-π) π)) := ⟨by simp⟩
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hμ := hfin 1
  have hμ' := hfin (-1)
  have hint : ∀ e n, Integrable (fun x : ℝ => x ^ n) (μ e) := fun e n => by
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [integrable_map_measure (by fun_prop) (hfc e).aemeasurable]
    exact (((hfc e).pow n).intervalIntegrable (-π) π).1
  refine ⟨fun i j => ?_, μ 1 + μ (-1), inferInstance, ?_, fun n => ?_, ?_⟩
  · have hadd : ∀ u v : MonoidAlgebra ℂ Γ, adjointElement (u + v) =
        adjointElement u + adjointElement v := fun u v =>
      Finsupp.sum_add_index' (fun _ => by simp) fun _ a b => by simp
    have hn : ∀ u : MonoidAlgebra ℂ Γ, adjointElement (-u) = -adjointElement u :=
      map_neg (AddMonoidHom.mk' adjointElement hadd)
    have hsingle : ∀ (h : Γ) (c : ℂ),
        adjointElement (MonoidAlgebra.single h c) = .single h⁻¹ (starRingEnd ℂ c) := fun h c => by
      simp [adjointElement]
    have ha : ∀ k : ℕ, (k : MonoidAlgebra ℂ Γ) * (.single g 1 + .single g⁻¹ 1 - 2) =
        .single g (k : ℂ) + (.single g⁻¹ (k : ℂ) + .single 1 (-2 * k : ℂ)) := fun k => by
      rw [show (k : MonoidAlgebra ℂ Γ) = .single 1 (k : ℂ) from MonoidAlgebra.natCast_def k,
        show (2 : MonoidAlgebra ℂ Γ) = .single 1 (2 : ℂ) from MonoidAlgebra.natCast_def 2]
      simp [mul_add, mul_comm (k : ℂ), sub_eq_add_neg, add_assoc]
    have ha₁ := ha 1
    rw [Nat.cast_one, one_mul] at ha₁
    rw [baseForm, ← Nat.cast_pow, ha, ha, ha₁]
    fin_cases i <;> fin_cases j <;>
      simp [hadd, hn, hsingle, MonoidAlgebra.one_def,
        add_left_comm, Complex.conj_ofNat]
  · obtain ⟨R, hR⟩ := (isCompact_Icc (a := -π) (b := π)).bddAbove_image
      (f := fun t => max |f 1 t| |f (-1) t|)
      ((hfc 1).abs.max (hfc (-1)).abs).continuousOn
    refine ⟨R, ?_⟩
    have h0 : ∀ e, (e = 1 ∨ e = -1) → μ e (Icc (-R) R)ᶜ = 0 := by
      intro e he
      rw [Measure.smul_apply, Measure.map_apply (hfc e).measurable measurableSet_Icc.compl,
        Measure.restrict_apply ((hfc e).measurable measurableSet_Icc.compl),
        show f e ⁻¹' (Icc (-R) R)ᶜ ∩ Ioc (-π) π = ∅ from eq_empty_of_forall_notMem
          fun t ht => ht.1 (mem_Icc.2 (abs_le.1 ?_))]
      · simp
      · refine le_trans ?_ (hR ⟨t, Ioc_subset_Icc_self ht.2, rfl⟩)
        rcases he with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
    rw [Measure.add_apply, h0 1 (.inl rfl), h0 (-1) (.inr rfl), add_zero]
  · have hψ : ∀ x : MonoidAlgebra ℂ (Multiplicative ℤ),
        (MonoidAlgebra.mapDomainRingHom ℂ (zpowersHom Γ g) x).coeff 1 = x.coeff 1 := fun x => by
      have := Finsupp.mapDomain_apply hg x.coeff 1
      simpa using this
    set t₀ : Multiplicative ℤ := .ofAdd 1 with ht₀
    set A := baseForm m t₀ with hA
    have heval : ∀ s, circleEval s (∑ i, (A ^ n) i i) =
        ((f 1 s ^ n + f (-1) s ^ n : ℝ) : ℂ) := fun s => by
      have hB : (circleEval s).toRingHom.mapMatrix A = !![(u s : ℂ), 1 + m * u s;
          1 + m * u s, (m : ℂ) ^ 2 * u s] := by
        have hu' : Complex.exp ((s : ℂ) * Complex.I) + Complex.exp (-((s : ℂ) * Complex.I)) - 2 =
            (u s : ℂ) := by
          simp only [u]; push_cast; rw [Complex.two_cos, neg_mul]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [hA, baseForm, t₀, circleEval_single, map_ofNat, hu']
      rw [map_sum, show ∑ i, circleEval s ((A ^ n) i i) =
          ∑ i, (((circleEval s).toRingHom.mapMatrix A) ^ n) i i by rw [← map_pow]; rfl, hB,
        sum_pow_apply_self _ (e := ((f 1 s : ℝ) : ℂ)) (e' := ((f (-1) s : ℝ) : ℂ))]
      · push_cast; rfl
      · simp [f]; ring
      · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
          Matrix.empty_val', Matrix.cons_val_fin_one]
        have h := congrArg ((↑) : ℝ → ℂ) (hS2 s)
        push_cast at h
        simp [f]
        linear_combination (-1 / 4 : ℂ) * h
    have htr : powerTrace (baseForm m g) n = (∑ i, (A ^ n) i i).coeff 1 := by
      rw [powerTrace, baseForm_eq_map, ← map_pow]
      simp [hψ, hA, t₀, -MonoidAlgebra.mapDomainRingHom_apply]
    have h := integral_circleEval (∑ i, (A ^ n) i i)
    simp only [heval] at h
    rw [intervalIntegral.integral_ofReal,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at h
    rw [integral_add_measure (hint _ _) (hint _ _), htr, integral_smul_measure,
      integral_smul_measure, integral_map (hfc 1).aemeasurable (by fun_prop),
      integral_map (hfc (-1)).aemeasurable (by fun_prop),
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, smul_eq_mul, ← mul_add,
      ← integral_add ?_ ?_, Complex.ofReal_mul, h]
    · push_cast; field_simp
    all_goals exact (((hfc _).pow n).intervalIntegrable (-π) π).1
  · have e₁ : f 1 ⁻¹' Ioi 0 ∩ Ioc (-π) π = Ioo (-θ) θ ∩ Ioc (-π) π := Set.ext fun t =>
      and_congr_left fun ht => by
        rw [mem_preimage, mem_Ioi, ← habs, (hpos |t| (abs_nonneg t) (abs_le.2 ⟨ht.1.le, ht.2⟩)).1,
          abs_lt, mem_Ioo]
    have e₂ : f 1 ⁻¹' Iio 0 ∩ Ioc (-π) π = Ioo (-π) (-θ) ∪ Ioc θ π := Set.ext fun t => by
      simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_union, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨h, ht⟩
        rw [← habs, (hpos |t| (abs_nonneg t) (abs_le.2 ⟨ht.1.le, ht.2⟩)).2, lt_abs] at h
        rcases h with h | h
        · exact .inr ⟨h, ht.2⟩
        · exact .inl ⟨ht.1, by linarith⟩
      · intro h
        have ht : -π < t ∧ t ≤ π := by rcases h with h | h <;> constructor <;> linarith
        rw [← habs, (hpos |t| (abs_nonneg t) (abs_le.2 ⟨ht.1.le, ht.2⟩)).2, lt_abs]
        exact ⟨h.elim (fun h => .inr (by linarith)) fun h => .inl h.1, ht⟩
    have e₃ : f (-1) ⁻¹' Ioi 0 = ∅ := eq_empty_of_forall_notMem fun t ht =>
      (hsign t).1.not_gt (mem_Ioi.1 ht)
    have e₄ : f (-1) ⁻¹' Iio 0 = univ := eq_univ_of_forall fun t => (hsign t).1
    have hθ' : θ < π := by
      rcases hθπ.lt_or_eq with h | h
      · exact h
      · rw [h, Real.cos_pi] at hcos; linarith
    have v₁ : (volume (Ioo (-θ) θ ∩ Ioc (-π) π)).toReal = 2 * θ := by
      rw [inter_eq_left.2 fun t (ht : t ∈ Ioo (-θ) θ) =>
        show t ∈ Ioc (-π) π from ⟨by linarith [ht.1], by linarith [ht.2]⟩, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    have v₂ : (volume (Ioo (-π) (-θ) ∪ Ioc θ π)).toReal = 2 * π - 2 * θ := by
      rw [measure_union (Set.disjoint_left.2 fun t h h' => by linarith [h.2, h'.1])
        measurableSet_Ioc, Real.volume_Ioo, Real.volume_Ioc, ← ENNReal.ofReal_add (by linarith)
        (by linarith), ENNReal.toReal_ofReal (by linarith)]
      ring
    have v₃ : (volume (Ioc (-π) π)).toReal = 2 * π := by
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
    rw [Measure.add_apply, Measure.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      map_apply_eq (hfc 1) measurableSet_Ioi, map_apply_eq (hfc (-1)) measurableSet_Ioi,
      map_apply_eq (hfc 1) measurableSet_Iio, map_apply_eq (hfc (-1)) measurableSet_Iio,
      e₁, e₂, e₃, e₄, v₁, v₂, empty_inter, univ_inter, v₃, measure_empty, ENNReal.toReal_zero]
    field_simp
    ring

/-- **The numbers of the base knots are independent**: if each `mᵢ` has a factor `pᵢ ≥ 2` prime to
every `2 mⱼ`, `j ≠ i`, no nontrivial integer combination of the signatures `2θᵢ/π - 2`,
`cos θᵢ = 1 - 1/(4mᵢ)`, is zero. -/
theorem eq_zero_of_sum_mul_signature_eq_zero {ι : Type*} [Fintype ι] {m p : ι → ℕ}
    (hm : ∀ i, m i ≠ 0) (hp : ∀ i, 2 ≤ p i) (hpm : ∀ i, p i ∣ m i)
    (hco : ∀ i j, i ≠ j → (p i).Coprime (2 * m j)) {n : ι → ℤ}
    (h : ∑ i, (n i : ℝ) * (2 * Real.arccos (1 - 1 / (4 * (m i : ℝ))) / π - 2) = 0) : n = 0 := by
  refine eq_zero_of_sum_mul_angle_eq (m := fun i => 2 * m i) (p := p) (fun i => by simp [hm i])
    hp (fun i => (hpm i).trans (dvd_mul_left _ _)) hco
    (θ := fun i => Real.arccos (1 - 1 / (4 * (m i : ℝ)))) (fun i => ?_)
    (q := ((∑ i, n i : ℤ) : ℚ)) ?_
  · have : (1 : ℝ) ≤ m i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hm i)
    have : 1 / (4 * (m i : ℝ)) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have : 0 ≤ 1 / (4 * (m i : ℝ)) := by positivity
    rw [Real.cos_arccos (by linarith) (by linarith)]
    push_cast; ring
  · simp only [mul_sub, mul_div_assoc', ← Finset.sum_div, Finset.sum_sub_distrib, sub_eq_zero,
      div_eq_iff Real.pi_ne_zero] at h
    simp only [mul_left_comm _ (2 : ℝ), ← Finset.mul_sum, mul_comm _ (2 : ℝ)] at h
    push_cast
    linarith

end TopologicalFour.InfiniteRank
