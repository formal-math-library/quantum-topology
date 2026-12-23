import Canon.Lemmas.Analysis.DampedIntegral
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Basic

/-!
# Damped limits of partition functions

Along face variables that vanish on the boundary and do not change the arguments of the
dilogarithms the integrand of a partition function only changes its phase.  If these phases are
paired non-degenerately with the other variables, the damped integrals converge, whatever squares
of the face variables damp them.

## Main definitions

* `OrderedTriangulation.phaseForm`: the pairing of the phases.
* `OrderedTriangulation.IsNondegenerate`: the condition on the triangulation.

## Main results

* `OrderedTriangulation.IsNondegenerate.exists_bound_and_limit`
-/

noncomputable section

open MeasureTheory Filter Topology Complex Finset
open scoped Real SchwartzMap

namespace QuantumTeichmuller

variable {b : ℂ} {Q : ℝ}

/-- A translation of the variable `x₀` multiplies the weight by a phase. -/
theorem extWeight_add_right (ε : ℤˣ) (a₁ a₃ u x₀ y : ℝ) :
    extWeight b Q ε a₁ a₃ u ((x₀ + y : ℝ) : ℂ) =
      extWeight b Q ε a₁ a₃ u x₀ * exp ((2 * π * (((ε : ℤ) : ℝ) * (y * u)) : ℝ) * I) := by
  have key : posWeight b Q a₁ a₃ u ((x₀ + y : ℝ) : ℂ) =
      posWeight b Q a₁ a₃ u x₀ * exp ((2 * π * (y * u) : ℝ) * I) := by
    rw [posWeight, posWeight, div_mul_eq_mul_div, ← exp_add]
    congr 2
    push_cast
    ring
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa [extWeight] using key
  · simp only [extWeight, show ((-1 : ℤˣ) ≠ 1) by decide, if_false, conj_ofReal, key, map_mul,
      ← exp_conj, conj_I]
    congr 2
    simp

namespace OrderedTriangulation

variable (X : OrderedTriangulation)

/-- The phase gained by the integrand at the face variables `v` from a translation by face
variables `n` that do not change the arguments of the dilogarithms. -/
def phaseForm : (X.Face → ℝ) →ₗ[ℝ] (X.Face → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun n v => 2 * π * ∑ t, ((X.sign t : ℤ) : ℝ) * (n (X.face t 0) * X.shearVar v t))
    (fun n n' v => by simp only [Pi.add_apply, add_mul, mul_add, sum_add_distrib])
    (fun r n v => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun t _ => by ring)
    (fun n v v' => by
      simp only [shearVar, Pi.add_apply, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun t _ => by ring)
    (fun r n v => by
      simp only [shearVar, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun t _ => by ring)

theorem phaseForm_apply (n v : X.Face → ℝ) : X.phaseForm n v =
    2 * π * ∑ t, ((X.sign t : ℤ) : ℝ) * (n (X.face t 0) * X.shearVar v t) :=
  rfl

/-- The forms of the delta factors are independent, and face variables along which the integrand
has constant modulus and that vanish on the boundary are zero if they give no phase. -/
def IsNondegenerate : Prop :=
  Function.Surjective X.faceForms ∧
    ∀ n, X.faceForms n = 0 → X.boundaryValues n = 0 → X.shearVar n = 0 →
      (∀ v, X.faceForms v = 0 → X.phaseForm n v = 0) → n = 0

/-- The variables in which the integrand times a test function decays: the arguments of the
dilogarithms and the boundary values. -/
def decayForm : (X.Face → ℝ) →L[ℝ] (X.Tet → ℝ) × (X.BoundaryFace → ℝ) :=
  (ContinuousLinearMap.pi fun t => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ)
    (X.face t 3) - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (X.face t 2)).prod
    (ContinuousLinearMap.pi fun s => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ)
      (X.face s.1.1 s.1.2))

theorem decayForm_apply (x : X.Face → ℝ) : X.decayForm x = (X.shearVar x, X.boundaryValues x) :=
  rfl

variable {X}

/-- The phase of a translation. -/
theorem Shape.integrand_add (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (α : X.Shape)
    {n : X.Face → ℝ} (hn : X.shearVar n = 0) (x : X.Face → ℝ) :
    α.integrand b (x + n) = α.integrand b x * exp ((X.phaseForm n x : ℝ) * I) := by
  rw [α.integrand_eq_prod hQ hb, α.integrand_eq_prod hQ hb, phaseForm_apply, mul_sum, ofReal_sum,
    sum_mul, exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun t _ => ?_
  have h1 : (x + n) (X.face t 3) - (x + n) (X.face t 2) = x (X.face t 3) - x (X.face t 2) := by
    have := congrFun hn t
    simp only [shearVar, Pi.zero_apply] at this
    simp only [Pi.add_apply]
    linarith
  rw [h1, Pi.add_apply, extWeight_add_right]
  rfl

/-- The integrand decays like any power in the arguments of the dilogarithms. -/
theorem Shape.exists_norm_integrand_le_rpow (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (α : X.Shape)
    (r : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x,
      ‖α.integrand b x‖ ≤ K * (1 + ‖X.shearVar x‖) ^ (-(r : ℝ)) := by
  obtain ⟨C, hC⟩ := α.exists_norm_integrand_bounds hQ hb
  have hrate : ∀ t, ∃ δ : ℝ, 0 < δ ∧ ∀ u,
      weightRate Q (α.angle t 0 / π) (α.angle t 2 / π) u ≤ -(δ * |u|) := fun t => by
    have h := α.sum_angle t
    rw [Fin.sum_univ_three] at h
    have h2 : 0 < α.angle t 2 / π := div_pos (α.angle_pos t 2) Real.pi_pos
    have h02 : α.angle t 0 / π + α.angle t 2 / π < 1 := by
      rw [← add_div, div_lt_one Real.pi_pos]
      linarith [α.angle_pos t 1]
    have hπ : 0 < π * Q := by positivity
    set m := min (α.angle t 2 / π) (1 - α.angle t 0 / π - α.angle t 2 / π)
    have hm : 0 < m := lt_min h2 (by linarith)
    have hm1 : m ≤ α.angle t 2 / π := min_le_left _ _
    have hm2 : m ≤ 1 - α.angle t 0 / π - α.angle t 2 / π := min_le_right _ _
    refine ⟨π * Q * m, by positivity, fun u => ?_⟩
    have e : -(π * Q * m * |u|) = π * Q * -(m * |u|) := by ring
    rw [weightRate, e]
    refine mul_le_mul_of_nonneg_left ?_ hπ.le
    rcases le_total u 0 with hu | hu
    · rw [max_eq_right hu, abs_of_nonpos hu]
      nlinarith
    · rw [max_eq_left hu, abs_of_nonneg hu]
      nlinarith
  choose δ hδ0 hδ using hrate
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ, 0 < d ∧ ∀ t, d ≤ δ t := by
    rcases isEmpty_or_nonempty X.Tet with hE | hN
    · exact ⟨1, one_pos, fun t => isEmptyElim t⟩
    · obtain ⟨t₀, ht₀⟩ := Finite.exists_min δ
      exact ⟨δ t₀, hδ0 t₀, ht₀⟩
  have htot : ∀ x, α.totalRate Q x ≤ -(d * ‖X.shearVar x‖) := fun x => by
    have h1 : ‖X.shearVar x‖ ≤ ∑ t, |X.shearVar x t| :=
      (pi_norm_le_iff_of_nonneg (sum_nonneg fun t _ => abs_nonneg _)).2 fun t =>
        single_le_sum (f := fun t => |X.shearVar x t|) (fun t _ => abs_nonneg _) (mem_univ t)
    calc α.totalRate Q x ≤ ∑ t, -(d * |X.shearVar x t|) := sum_le_sum fun t _ =>
          (hδ t _).trans (neg_le_neg (mul_le_mul_of_nonneg_right (hd t) (abs_nonneg _)))
      _ = -(d * ∑ t, |X.shearVar x t|) := by rw [sum_neg_distrib, mul_sum]
      _ ≤ _ := neg_le_neg (mul_le_mul_of_nonneg_left h1 hd0.le)
  refine ⟨Real.exp (C + d) * r.factorial / d ^ r, by positivity, fun x => (hC x).2.trans ?_⟩
  set s := ‖X.shearVar x‖
  have hs : 0 ≤ s := norm_nonneg _
  have h := Real.pow_div_factorial_le_exp (d * (1 + s)) (by positivity) r
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, div_div,
    le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  calc Real.exp (α.totalRate Q x + C) * (d ^ r * (1 + s) ^ r)
      ≤ Real.exp (-(d * s) + C) * (Real.exp (d * (1 + s)) * r.factorial) :=
        mul_le_mul (Real.exp_le_exp.2 (by linarith [htot x])) h (by positivity)
          (Real.exp_pos _).le
    _ = _ := by
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf

/-- A test function decays like any power. -/
theorem norm_schwartz_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : 𝓢(E, ℂ))
    (r : ℕ) (z : E) : ‖φ z‖ ≤ 2 ^ r *
      (Finset.Iic (r, 0)).sup (schwartzSeminormFamily ℂ E ℂ) φ * (1 + ‖z‖) ^ (-(r : ℝ)) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), mul_comm]
  simpa using! SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (r, 0))
    (k := r) (n := 0) le_rfl le_rfl φ z

/-- Decay in the arguments of the dilogarithms and in the boundary values. -/
theorem rpow_mul_rpow_le (x : X.Face → ℝ) (r : ℕ) :
    (1 + ‖X.shearVar x‖) ^ (-(r : ℝ)) * (1 + ‖X.boundaryValues x‖) ^ (-(r : ℝ)) ≤
      (1 + ‖X.decayForm x‖) ^ (-(r : ℝ)) := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by simp)
  rw [decayForm_apply, Prod.norm_def]
  have h1 := norm_nonneg (X.shearVar x)
  have h2 := norm_nonneg (X.boundaryValues x)
  rcases max_choice ‖X.shearVar x‖ ‖X.boundaryValues x‖ with h | h <;> rw [h] <;> nlinarith

/-- The integrand times a test function decays like any power in the decay variables. -/
theorem Shape.exists_norm_integrand_mul_le (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (α : X.Shape)
    (r : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) (x : X.Face → ℝ),
      ‖α.integrand b x * φ (X.boundaryValues x)‖ ≤
        K * (Finset.Iic (r, 0)).sup (schwartzSeminormFamily ℂ (X.BoundaryFace → ℝ) ℂ) φ *
          (1 + ‖X.decayForm x‖) ^ (-(r : ℝ)) := by
  obtain ⟨K, hK0, hK⟩ := α.exists_norm_integrand_le_rpow hQ hb r
  refine ⟨K * 2 ^ r, by positivity, fun φ x => ?_⟩
  set S := (Finset.Iic (r, 0)).sup (schwartzSeminormFamily ℂ (X.BoundaryFace → ℝ) ℂ) φ
  have hS : 0 ≤ S := apply_nonneg _ _
  rw [norm_mul]
  calc _ ≤ (K * (1 + ‖X.shearVar x‖) ^ (-(r : ℝ))) *
        (2 ^ r * S * (1 + ‖X.boundaryValues x‖) ^ (-(r : ℝ))) :=
        mul_le_mul (hK x) (norm_schwartz_le φ r _) (norm_nonneg _) (by positivity)
    _ = K * 2 ^ r * S *
        ((1 + ‖X.shearVar x‖) ^ (-(r : ℝ)) * (1 + ‖X.boundaryValues x‖) ^ (-(r : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_mul_rpow_le x r) (by positivity)

variable (X) in
/-- The exponent of the decay that is asked of the functions. -/
def decayExponent : ℕ :=
  Fintype.card X.Face + 1

variable (X) in
/-- Face variables along which the integrand times a test function has constant modulus. -/
def silentSpace : Submodule ℝ (X.Face → ℝ) :=
  LinearMap.ker X.faceForms ⊓ LinearMap.ker X.decayForm.toLinearMap

theorem mem_silentSpace {n : X.Face → ℝ} :
    n ∈ X.silentSpace ↔ X.faceForms n = 0 ∧ X.shearVar n = 0 ∧ X.boundaryValues n = 0 := by
  simp [silentSpace, decayForm_apply]

/-- **Damped integrals over the face variables of a non-degenerate triangulation**: they are
absolutely convergent, bounded by the decay alone, and converge as the damping tends to zero, to a
limit that only depends on that of the functions. -/
theorem IsNondegenerate.exists_bound_and_limit (hX : X.IsNondegenerate) :
    (∃ B : ℝ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (C : (X.Face → ℝ) →ₗ[ℝ] E) (w : E) (η : (X.Face → ℝ) →L[ℝ] ℝ) (F : (X.Face → ℝ) → ℂ) (K : ℝ),
      (∀ n ∈ X.silentSpace, C n = 0 → n = 0) → Continuous F →
      (∀ v, ∀ n ∈ X.silentSpace, F (v + n) = F v * exp ((X.phaseForm n v + η n : ℝ) * I)) →
      (∀ v, ‖F v‖ ≤ K * (1 + ‖X.decayForm v‖) ^ (-(X.decayExponent : ℝ))) →
      Integrable (fun v => F v * (Real.exp (-‖C v + w‖ ^ 2) : ℝ)) X.constraintMeasure ∧
        ‖∫ v, F v * (Real.exp (-‖C v + w‖ ^ 2) : ℝ) ∂X.constraintMeasure‖ ≤ B * K) ∧
    ∀ F₀ : (X.Face → ℝ) → ℂ, ∃ Z : ℂ, ∀ (J E : Type) (l : Filter J) [l.IsCountablyGenerated]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : J → (X.Face → ℝ) →ₗ[ℝ] E) (w : J → E)
      (η : J → (X.Face → ℝ) →L[ℝ] ℝ) (F : J → (X.Face → ℝ) → ℂ) (K : ℝ),
      (∀ᶠ j in l, ∀ n ∈ X.silentSpace, C j n = 0 → n = 0) →
      (∀ v, Tendsto (fun p : J × (X.Face → ℝ) => C p.1 p.2) (l ×ˢ 𝓝 v) (𝓝 0)) →
      Tendsto w l (𝓝 0) → Tendsto η l (𝓝 0) →
      (∀ᶠ j in l, Continuous (F j)) →
      (∀ᶠ j in l, ∀ v, ∀ n ∈ X.silentSpace,
        F j (v + n) = F j v * exp ((X.phaseForm n v + η j n : ℝ) * I)) →
      (∀ᶠ j in l, ∀ v, ‖F j v‖ ≤ K * (1 + ‖X.decayForm v‖) ^ (-(X.decayExponent : ℝ))) →
      (∀ v, Tendsto (fun p : J × (X.Face → ℝ) => F p.1 p.2) (l ×ˢ 𝓝 v) (𝓝 (F₀ v))) →
      Tendsto (fun j => ∫ v, F j v * (Real.exp (-‖C j v + w j‖ ^ 2) : ℝ) ∂X.constraintMeasure) l
        (𝓝 Z) := by
  let V : Submodule ℝ (X.Face → ℝ) := LinearMap.ker X.faceForms
  obtain ⟨ν, hν, hmap⟩ : ∃ ν : Measure V, ν.IsAddHaarMeasure ∧
    ν.map Subtype.val = X.constraintMeasure := exists_map_subtype_eq_constraintMeasure hX.1
  let ι : V →L[ℝ] X.Face → ℝ := V.subtypeL
  let N : Submodule ℝ V := X.silentSpace.comap V.subtype
  let β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := X.phaseForm.domRestrict₁₂ V V
  have hr : (Module.finrank ℝ V : ℝ) < X.decayExponent := by
    have h := V.finrank_le
    rw [Module.finrank_fintype_fun_eq_card] at h
    rw [decayExponent]
    exact_mod_cast Nat.lt_succ_of_le h
  have hint : ∀ F : (X.Face → ℝ) → ℂ, Continuous F →
      ∫ v, F v ∂X.constraintMeasure = ∫ v : V, F v ∂ν := fun F hF => by
    rw [← hmap, integral_map measurable_subtype_coe.aemeasurable hF.aestronglyMeasurable]
  have h0 : ∀ n ∈ N, ∀ n' ∈ N, β n n' = 0 := fun n _ n' hn' => by
    have h := (mem_silentSpace.1 hn').2.1
    change X.phaseForm n n' = 0
    rw [phaseForm_apply, show X.shearVar (n' : X.Face → ℝ) = 0 from h]
    simp
  have hβ : ∀ n ∈ N, β n = 0 → n = 0 := fun n hn h => Subtype.ext <| by
    obtain ⟨h1, h2, h3⟩ := mem_silentSpace.1 hn
    exact hX.2 n h1 h3 h2 fun v hv => LinearMap.congr_fun h ⟨v, hv⟩
  obtain ⟨⟨B, hB⟩, hlim⟩ := DampedIntegral.exists_bound_and_limit ν N β h0 hβ
    (X.decayForm.comp ι) (fun v hv => ⟨v.2, hv⟩) hr
  refine ⟨⟨B, fun E _ _ C w η F K hC hF hFN hFK => ⟨?_, ?_⟩⟩, fun F₀ => ?_⟩
  · have h := DampedIntegral.integrable_damped ν hr (X.decayForm.comp ι) (C ∘ₗ V.subtype)
      (fun v h1 h2 => Subtype.ext (hC v ⟨v.2, h1⟩ h2)) w (hF.comp ι.continuous)
      (fun v => hFK v)
    rw [← hmap, integrable_map_measure (by fun_prop) measurable_subtype_coe.aemeasurable]
    exact h
  · rw [hint _ (by fun_prop)]
    exact hB E (C ∘ₗ V.subtype) w (η.comp ι).toLinearMap (fun v => F v) K
      (fun n hn h => Subtype.ext (hC n hn h)) (hF.comp ι.continuous) (fun v n hn => hFN v n hn)
      fun v => hFK v
  · obtain ⟨Z, hZ⟩ := hlim fun v => F₀ v
    refine ⟨Z, fun J E l _ _ _ C w η F K hC hC0 hw0 hη0 hF hFN hFK hlim' => ?_⟩
    have hsub : ∀ v : V, Tendsto (Prod.map id Subtype.val : J × V → J × (X.Face → ℝ))
        (l ×ˢ 𝓝 v) (l ×ˢ 𝓝 (v : X.Face → ℝ)) := fun v =>
      tendsto_id.prodMap (continuous_subtype_val.tendsto v)
    have hη : Tendsto (fun j => (η j).comp ι) l (𝓝 0) := by
      have h : Continuous fun D : (X.Face → ℝ) →L[ℝ] ℝ => D.comp ι := by fun_prop
      exact (h.tendsto' 0 0 (ContinuousLinearMap.zero_comp ι)).comp hη0
    refine (hZ J E l (fun j => C j ∘ₗ V.subtype) w (fun j => (η j).comp ι) (fun j v => F j v) K
      (hC.mono fun j hj n hn h => Subtype.ext (hj n hn h)) (fun v => (hC0 v).comp (hsub v)) hw0 hη
      (hF.mono fun j hj => hj.comp ι.continuous) (hFN.mono fun j hj v n hn => hj v n hn)
      (hFK.mono fun j hj v => hj v) fun v => ?_).congr' ?_
    · exact (hlim' v).comp (hsub v)
    · filter_upwards [hF] with j hj
      exact (hint (fun v => F j v * (Real.exp (-‖C j v + w j‖ ^ 2) : ℝ)) (by fun_prop)).symm

/-- Linear forms as a linear map to a Euclidean space. -/
def formsMap {V ι : Type*} [AddCommGroup V] [Module ℝ V] (c : ι → V →ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] EuclideanSpace ℝ ι :=
  (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap ∘ₗ LinearMap.pi c

theorem norm_sq_formsMap_add {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (c : ι → V →ₗ[ℝ] ℝ) (w : ι → ℝ) (v : V) :
    ‖formsMap c v + WithLp.toLp 2 w‖ ^ 2 = ∑ i, (c i v + w i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun i _ => by simp [formsMap]

/-- The bound of damped integrals, for dampings by the squares of affine functions. -/
theorem IsNondegenerate.exists_norm_integral_le (hX : X.IsNondegenerate) :
    ∃ B : ℝ, ∀ (ι : Type) [Fintype ι] (c : ι → (X.Face → ℝ) →ₗ[ℝ] ℝ) (w : ι → ℝ)
      (η : (X.Face → ℝ) →L[ℝ] ℝ) (F : (X.Face → ℝ) → ℂ) (K : ℝ),
      (∀ n ∈ X.silentSpace, (∀ i, c i n = 0) → n = 0) → Continuous F →
      (∀ v, ∀ n ∈ X.silentSpace, F (v + n) = F v * exp ((X.phaseForm n v + η n : ℝ) * I)) →
      (∀ v, ‖F v‖ ≤ K * (1 + ‖X.decayForm v‖) ^ (-(X.decayExponent : ℝ))) →
      Integrable (fun v => F v * (Real.exp (-∑ i, (c i v + w i) ^ 2) : ℝ)) X.constraintMeasure ∧
        ‖∫ v, F v * (Real.exp (-∑ i, (c i v + w i) ^ 2) : ℝ) ∂X.constraintMeasure‖ ≤ B * K := by
  obtain ⟨B, hB⟩ := hX.exists_bound_and_limit.1
  refine ⟨B, fun ι _ c w η F K hc hF hFN hFK => ?_⟩
  simpa only [norm_sq_formsMap_add] using hB (EuclideanSpace ℝ ι) (formsMap c) (WithLp.toLp 2 w)
    η F K (fun n hn h0 => hc n hn fun i => congrArg (fun z : EuclideanSpace ℝ ι => z i) h0)
    hF hFN hFK

/-- The linear map whose square damps the partition function. -/
def dampingMap (ε : ℝ) : (X.Face → ℝ) →ₗ[ℝ] EuclideanSpace ℝ X.Face :=
  √ε • (WithLp.linearEquiv 2 ℝ (X.Face → ℝ)).symm.toLinearMap

theorem norm_sq_dampingMap {ε : ℝ} (hε : 0 ≤ ε) (x : X.Face → ℝ) :
    ‖dampingMap ε x‖ ^ 2 = ε * ∑ f, x f ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, mul_sum]
  exact sum_congr rfl fun f _ => by simp [dampingMap, mul_pow, Real.sq_sqrt hε]

/-- The damping of the partition function as a Gaussian of a linear map. -/
theorem gaussianDamping_eq {ε : ℝ} (hε : 0 ≤ ε) (x : X.Face → ℝ) :
    gaussianDamping ε x = Real.exp (-‖dampingMap ε x + 0‖ ^ 2) := by
  rw [gaussianDamping, add_zero, norm_sq_dampingMap hε, neg_mul]

/-- The dampings of the partition function tend to zero. -/
theorem tendsto_dampingMap (v : X.Face → ℝ) :
    Tendsto (fun p : ℝ × (X.Face → ℝ) => dampingMap p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 0) := by
  have h : Continuous fun p : ℝ × (X.Face → ℝ) => dampingMap p.1 p.2 :=
    (PiLp.continuous_toLp 2 _).comp (by fun_prop : Continuous fun p : ℝ × (X.Face → ℝ) =>
      √p.1 • p.2)
  have h1 := h.tendsto' (0, v) 0 (by simp [dampingMap])
  rw [nhds_prod_eq] at h1
  exact h1.mono_left (prod_mono nhdsWithin_le_nhds le_rfl)

/-- The dampings of the partition function see all directions. -/
theorem eq_zero_of_dampingMap {ε : ℝ} (hε : 0 < ε) {n : X.Face → ℝ} (hn : dampingMap ε n = 0) :
    n = 0 := by
  have h1 := norm_sq_dampingMap hε.le n
  rw [hn, norm_zero, zero_pow two_ne_zero] at h1
  have h2 : ∑ f, n f ^ 2 = 0 := by
    simpa [hε.ne'] using h1.symm
  funext f
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((sum_eq_zero_iff_of_nonneg fun f _ => sq_nonneg (n f)).1 h2 f (mem_univ f))

/-- The integrand times a test function gains the phase from a translation in the silent space. -/
theorem Shape.integrand_mul_add (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (α : X.Shape)
    (φ : (X.BoundaryFace → ℝ) → ℂ) (v : X.Face → ℝ) {n : X.Face → ℝ} (hn : n ∈ X.silentSpace) :
    α.integrand b (v + n) * φ (X.boundaryValues (v + n)) =
      α.integrand b v * φ (X.boundaryValues v) * exp ((X.phaseForm n v : ℝ) * I) := by
  obtain ⟨-, h1, h2⟩ := mem_silentSpace.1 hn
  have h3 : X.boundaryValues (v + n) = X.boundaryValues v := funext fun s => by
    have h := congrFun h2 s
    simp only [boundaryValues, Pi.zero_apply] at h
    simp [boundaryValues, h]
  rw [α.integrand_add hQ hb h1, h3]
  ring

variable (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (hX : X.IsNondegenerate) (α : X.Shape)
include hQ hb hX

/-- The damped integrals are absolutely convergent, with a common bound. -/
theorem Shape.exists_norm_integral_gaussianDamping_le : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) (ε : ℝ), 0 < ε →
      Integrable (fun x => α.integrand b x * φ (X.boundaryValues x) * gaussianDamping ε x)
        X.constraintMeasure ∧
      ‖∫ x, α.integrand b x * φ (X.boundaryValues x) * gaussianDamping ε x
        ∂X.constraintMeasure‖ ≤ B * (Finset.Iic (X.decayExponent, 0)).sup
          (schwartzSeminormFamily ℂ (X.BoundaryFace → ℝ) ℂ) φ := by
  obtain ⟨B, hB⟩ := hX.exists_bound_and_limit.1
  obtain ⟨K', hK0, hK'⟩ := α.exists_norm_integrand_mul_le hQ hb X.decayExponent
  refine ⟨|B| * K', by positivity, fun φ ε hε => ?_⟩
  have hc : Continuous fun v => α.integrand b v * φ (X.boundaryValues v) :=
    (α.continuous_integrand hQ hb).mul (φ.continuous.comp continuous_boundaryValues)
  have h := hB (EuclideanSpace ℝ X.Face) (dampingMap ε) 0 0
    (fun v => α.integrand b v * φ (X.boundaryValues v)) _
    (fun n _ hn => eq_zero_of_dampingMap hε hn) hc
    (fun v n hn => by rw [α.integrand_mul_add hQ hb φ v hn]; simp) (hK' φ)
  simp only [← gaussianDamping_eq hε.le] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [mul_assoc |B|]
  exact mul_le_mul_of_nonneg_right (le_abs_self B) (mul_nonneg hK0 (apply_nonneg _ _))

/-- The damped integrals of a non-degenerate triangulation converge, and so do, to the same limit,
all integrals of functions that tend to its integrand times the test function, with changes of the
phases and Gaussian dampings that tend to zero. -/
theorem Shape.exists_damped_limit (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) : ∃ Z : ℂ,
    Tendsto (fun ε : ℝ => ∫ x, α.integrand b x * φ (X.boundaryValues x) * gaussianDamping ε x
      ∂X.constraintMeasure) (𝓝[>] 0) (𝓝 Z) ∧
    ∀ (J E : Type) (l : Filter J) [l.IsCountablyGenerated]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : J → (X.Face → ℝ) →ₗ[ℝ] E) (w : J → E)
      (η : J → (X.Face → ℝ) →L[ℝ] ℝ) (F : J → (X.Face → ℝ) → ℂ) (K : ℝ),
      (∀ᶠ j in l, ∀ n ∈ X.silentSpace, C j n = 0 → n = 0) →
      (∀ v, Tendsto (fun p : J × (X.Face → ℝ) => C p.1 p.2) (l ×ˢ 𝓝 v) (𝓝 0)) →
      Tendsto w l (𝓝 0) → Tendsto η l (𝓝 0) →
      (∀ᶠ j in l, Continuous (F j)) →
      (∀ᶠ j in l, ∀ v, ∀ n ∈ X.silentSpace,
        F j (v + n) = F j v * exp ((X.phaseForm n v + η j n : ℝ) * I)) →
      (∀ᶠ j in l, ∀ v, ‖F j v‖ ≤ K * (1 + ‖X.decayForm v‖) ^ (-(X.decayExponent : ℝ))) →
      (∀ v, Tendsto (fun p : J × (X.Face → ℝ) => F p.1 p.2) (l ×ˢ 𝓝 v)
        (𝓝 (α.integrand b v * φ (X.boundaryValues v)))) →
      Tendsto (fun j => ∫ v, F j v * (Real.exp (-‖C j v + w j‖ ^ 2) : ℝ) ∂X.constraintMeasure) l
        (𝓝 Z) := by
  obtain ⟨Z, hZ⟩ := hX.exists_bound_and_limit.2 fun v => α.integrand b v * φ (X.boundaryValues v)
  have hc : Continuous fun v => α.integrand b v * φ (X.boundaryValues v) :=
    (α.continuous_integrand hQ hb).mul (φ.continuous.comp continuous_boundaryValues)
  obtain ⟨K', -, hK'⟩ := α.exists_norm_integrand_mul_le hQ hb X.decayExponent
  refine ⟨Z, ?_, hZ⟩
  have h2 := hZ ℝ (EuclideanSpace ℝ X.Face) (𝓝[>] 0) dampingMap
    (fun _ => 0) (fun _ => 0) (fun _ v => α.integrand b v * φ (X.boundaryValues v)) _
    (eventually_mem_nhdsWithin.mono fun ε hε n _ hn => eq_zero_of_dampingMap hε hn)
    tendsto_dampingMap
    tendsto_const_nhds tendsto_const_nhds (Eventually.of_forall fun _ => hc)
    (Eventually.of_forall fun _ v n hn => by
      rw [α.integrand_mul_add hQ hb φ v hn]; simp)
    (Eventually.of_forall fun _ => hK' φ)
    fun v => (hc.tendsto v).comp tendsto_snd
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [gaussianDamping_eq (le_of_lt hε)]

/-- The damped integrals of a non-degenerate triangulation tend to its partition function. -/
theorem Shape.tendsto_gaussianDamping (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) :
    Tendsto (fun ε : ℝ => ∫ x, α.integrand b x * φ (X.boundaryValues x) * gaussianDamping ε x
      ∂X.constraintMeasure) (𝓝[>] 0) (𝓝 (α.partitionFunction b φ)) := by
  obtain ⟨Z, hZ, -⟩ := α.exists_damped_limit hQ hb hX φ
  rwa [show α.partitionFunction b φ = Z from hZ.limUnder_eq]

/-- **The partition function of a non-degenerate triangulation** is the limit of all integrals of
functions that tend to its integrand times the test function, with changes of the phases and
Gaussian dampings that tend to zero. -/
theorem Shape.tendsto_integral_damped (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) {J E : Type}
    {l : Filter J} [l.IsCountablyGenerated] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : J → (X.Face → ℝ) →ₗ[ℝ] E} {w : J → E} {η : J → (X.Face → ℝ) →L[ℝ] ℝ}
    {F : J → (X.Face → ℝ) → ℂ} {K : ℝ} (hC : ∀ᶠ j in l, ∀ n ∈ X.silentSpace, C j n = 0 → n = 0)
    (hC0 : ∀ v, Tendsto (fun p : J × (X.Face → ℝ) => C p.1 p.2) (l ×ˢ 𝓝 v) (𝓝 0))
    (hw0 : Tendsto w l (𝓝 0)) (hη0 : Tendsto η l (𝓝 0))
    (hF : ∀ᶠ j in l, Continuous (F j))
    (hFN : ∀ᶠ j in l, ∀ v, ∀ n ∈ X.silentSpace,
      F j (v + n) = F j v * exp ((X.phaseForm n v + η j n : ℝ) * I))
    (hFK : ∀ᶠ j in l, ∀ v, ‖F j v‖ ≤ K * (1 + ‖X.decayForm v‖) ^ (-(X.decayExponent : ℝ)))
    (hlim : ∀ v, Tendsto (fun p : J × (X.Face → ℝ) => F p.1 p.2) (l ×ˢ 𝓝 v)
      (𝓝 (α.integrand b v * φ (X.boundaryValues v)))) :
    Tendsto (fun j => ∫ v, F j v * (Real.exp (-‖C j v + w j‖ ^ 2) : ℝ) ∂X.constraintMeasure) l
      (𝓝 (α.partitionFunction b φ)) := by
  obtain ⟨Z, hZ, h⟩ := α.exists_damped_limit hQ hb hX φ
  rw [show α.partitionFunction b φ = Z from hZ.limUnder_eq]
  exact h J E l C w η F K hC hC0 hw0 hη0 hF hFN hFK hlim

/-- The same for dampings by the squares of affine functions. -/
theorem Shape.tendsto_integral_damped_sum (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) {J ι : Type} [Fintype ι]
    {l : Filter J} [l.IsCountablyGenerated] {c : J → ι → (X.Face → ℝ) →ₗ[ℝ] ℝ} {w : J → ι → ℝ}
    {η : J → (X.Face → ℝ) →L[ℝ] ℝ} {F : J → (X.Face → ℝ) → ℂ} {K : ℝ}
    (hc : ∀ᶠ j in l, ∀ n ∈ X.silentSpace, (∀ i, c j i n = 0) → n = 0)
    (hc0 : ∀ i v, Tendsto (fun p : J × (X.Face → ℝ) => c p.1 i p.2) (l ×ˢ 𝓝 v) (𝓝 0))
    (hw0 : Tendsto w l (𝓝 0)) (hη0 : Tendsto η l (𝓝 0))
    (hF : ∀ᶠ j in l, Continuous (F j))
    (hFN : ∀ᶠ j in l, ∀ v, ∀ n ∈ X.silentSpace,
      F j (v + n) = F j v * exp ((X.phaseForm n v + η j n : ℝ) * I))
    (hFK : ∀ᶠ j in l, ∀ v, ‖F j v‖ ≤ K * (1 + ‖X.decayForm v‖) ^ (-(X.decayExponent : ℝ)))
    (hlim : ∀ v, Tendsto (fun p : J × (X.Face → ℝ) => F p.1 p.2) (l ×ˢ 𝓝 v)
      (𝓝 (α.integrand b v * φ (X.boundaryValues v)))) :
    Tendsto (fun j => ∫ v, F j v * (Real.exp (-∑ i, (c j i v + w j i) ^ 2) : ℝ)
      ∂X.constraintMeasure) l (𝓝 (α.partitionFunction b φ)) := by
  have h := α.tendsto_integral_damped hQ hb hX φ (E := EuclideanSpace ℝ ι)
    (C := fun j => formsMap (c j)) (w := fun j => WithLp.toLp 2 (w j))
    (hc.mono fun j hj n hn h0 => hj n hn fun i => congrArg (fun z : EuclideanSpace ℝ ι => z i) h0)
    (fun v => ((PiLp.continuous_toLp 2 fun _ : ι => ℝ).tendsto' 0 0 rfl).comp
      (tendsto_pi_nhds.2 fun i => hc0 i v))
    (((PiLp.continuous_toLp 2 fun _ : ι => ℝ).tendsto' 0 0 rfl).comp hw0) hη0 hF hFN hFK hlim
  simpa only [norm_sq_formsMap_add] using h

/-- A non-degenerate triangulation converges. -/
theorem Shape.isConvergent_of_isNondegenerate : α.IsConvergent b := by
  obtain ⟨B, -, hB⟩ := α.exists_norm_integral_gaussianDamping_le hQ hb hX
  exact ⟨hX.1, fun φ => ⟨eventually_mem_nhdsWithin.mono fun ε hε => (hB φ ε hε).1, _,
    α.tendsto_gaussianDamping hQ hb hX φ⟩, (AndersenKashaev.parameter_cases hQ hb).1, by simp [hb]⟩

/-- The partition function of a non-degenerate triangulation is a tempered distribution. -/
theorem Shape.exists_clm_of_isNondegenerate : ∃ Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ,
    ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), Z φ = α.partitionFunction b φ := by
  obtain ⟨B, hB0, hB⟩ := α.exists_norm_integral_gaussianDamping_le hQ hb hX
  have ht := α.tendsto_gaussianDamping hQ hb hX
  refine ⟨SchwartzMap.mkCLMtoNormedSpace (fun φ => α.partitionFunction b φ) (fun φ ψ => ?_)
    (fun a φ => ?_) ⟨Finset.Iic (X.decayExponent, 0), B, hB0, fun φ => ?_⟩, fun φ => rfl⟩
  · refine tendsto_nhds_unique (ht (φ + ψ)) (((ht φ).add (ht ψ)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← integral_add (hB φ ε hε).1 (hB ψ ε hε).1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [add_apply]
    ring
  · refine tendsto_nhds_unique (ht (a • φ)) (((ht φ).const_mul a).congr fun ε => ?_)
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_apply, smul_eq_mul]
    ring
  · refine le_of_tendsto (ht φ).norm ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hB φ ε hε).2

end OrderedTriangulation

end QuantumTeichmuller

end
