/-
Regular functionals on fields with disjoint supports as integrals of forms with logarithmic corners.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Renumbering

/-!
# Regular functionals on fields with disjoint supports

On fields with disjoint supports the terms of a regular functional with several fields at one
point vanish, and each other term is, after its points are renumbered by their fields, a constant
times the Koszul sign of the parameters times the integral of a form with logarithmic corners and
the fields.

## Main results

* `QuantisationTheory.BVBFV.exists_logForm_of_injective`
* `QuantisationTheory.BVBFV.exists_logForm_of_term`
* `QuantisationTheory.BVBFV.exists_logForms_of_isLogSum}`
-/

open MeasureTheory Set Function
open scoped Manifold ContDiff
open _root_.BVBFV _root_.FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡 n) ∞ N] in
/-- The degrees of a product with the form in front and of one with the form behind agree. -/
theorem degreeSum_fieldFactors_append {D : ℕ} {q : Fin k → ℕ}
    (β : ∀ a, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (q a)]→L[ℝ] ℝ) (y : Fin k → N)
    (γ : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) :
    degreeSum (fieldFactors β y ++ [⟨D, γ⟩]) = (∑ a, q a) + D := by
  rw [degreeSum_append, fieldFactors, degreeSum_ofFn]
  simp [degreeSum]

/-- **A term with one field at each point** is a constant times the sign of the parameters times the
integral of one form with logarithmic corners and the fields. -/
theorem exists_logForm_of_injective (oN : Manifold.Orientation (𝓡 n) N) (c : Fin k → WordKind ι)
    {t : CornerTerm n N k} (ht : IsLogForm t.kernel) (hinj : Injective t.place) :
    ∃ (D : ℕ) (w : ℂ) (γ : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ),
      IsLogForm γ ∧ ∀ (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
        t.value oN c q β = w * (((formTerm γ).parameterExponent c q).negOnePow : ℤˣ) *
          configurationIntegral (emptyOrientation n) oN
            (fun _ y (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
              ((wedgeValue (⟨D, γ y⟩ :: fieldFactors (fun a => (β a).1) y)
                fun r => (v r).2 : ℝ) : ℂ)) := by
  obtain ⟨W, p, place, hsurj, D, γ⟩ := t
  obtain rfl : k = p := by
    simpa using Fintype.card_of_bijective (⟨hinj, hsurj⟩ : Bijective place)
  set σ : Equiv.Perm (Fin k) := (Equiv.ofBijective place ⟨hinj, hsurj⟩).symm
  have hσ : ∀ a, σ (place a) = a := (Equiv.ofBijective place ⟨hinj, hsurj⟩).symm_apply_apply
  set u : ℂ := (((Equiv.Perm.sign σ ^ n : ℤˣ) : ℤ) : ℂ) with hu
  have hu1 : u * u = 1 := by
    rw [hu, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  refine ⟨D, W * u, pointsPullback σ γ, ht.pointsPullback σ.injective, fun q β => ?_⟩
  set F : (Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ :=
    (⟨W, k, place, hsurj, D, γ⟩ : CornerTerm n N k).integrand
      (fun a => (c a).inDegree (q a)) β with hF
  have halt : ∀ x y (π : Equiv.Perm (Fin (0 * (n + 1) + k * n))) v,
      F x y (v ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * F x y v := fun x y π v => by
    simp only [hF, CornerTerm.integrand]
    refine Eq.trans (congrArg Complex.ofReal (wedgeValue_comp_perm _ π fun r => (v r).2)) ?_
    push_cast
    rfl
  have hperm := configurationIntegral_permute (emptyOrientation n) oN σ F halt
  rw [show (fun x y v => F x (y ∘ σ) (configurationPermute n 0 σ ∘ v)) = fun _ y v =>
        ((wedgeValue (⟨D, pointsPullback σ γ y⟩ :: fieldFactors (fun a => (β a).1) y)
          fun r => (v r).2 : ℝ) : ℂ) from funext fun x => funext fun y => funext fun v =>
      congrArg Complex.ofReal
        (wedgeValue_cons_fieldFactors place σ hσ (fun a => (β a).1) γ y fun r => (v r).2)] at hperm
  show W * _ * configurationIntegral (emptyOrientation n) oN F = _
  rw [hperm, ← hu, mul_right_comm W u, mul_assoc (W * _), ← mul_assoc u, hu1, one_mul]
  rfl

/-- **A term with several fields at one point** vanishes on fields with disjoint supports. -/
theorem value_eq_zero_of_not_injective (oN : Manifold.Orientation (𝓡 n) N) {c : Fin k → WordKind ι}
    {t : CornerTerm n N k} (hinj : ¬ Injective t.place) {q : Fin k → ℕ}
    {β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))}
    (hβ : ∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) : t.value oN c q β = 0 := by
  classical
  refine mul_eq_zero_of_right _ ?_
  unfold configurationIntegral
  refine ite_eq_right_iff.2 fun _ => (finsum_eq_zero_of_forall_eq_zero fun ce =>
    setIntegral_eq_zero_of_forall_eq_zero fun u _ => mul_eq_zero_of_right _ ?_)
  simp only [Injective, not_forall] at hinj
  obtain ⟨a, a', he, hne⟩ := hinj
  refine Complex.ofReal_eq_zero.2 ?_
  set y := fun v => (extChartAt (𝓡 n) (ce.2 v)).symm (u.2 v)
  rcases hβ a a' hne (y (t.place a)) with h | h
  · refine wedgeValue_eq_zero_of_mem (q := q a) (List.mem_cons_of_mem _
      (List.mem_ofFn.2 ⟨a, congrArg (Sigma.mk (q a)) ?_⟩)) _
    exact ContinuousAlternatingMap.ext fun v => by
      show (β a).1 (y (t.place a)) _ = 0
      rw [h]; rfl
  · refine wedgeValue_eq_zero_of_mem (q := q a') (List.mem_cons_of_mem _
      (List.mem_ofFn.2 ⟨a', congrArg (Sigma.mk (q a')) ?_⟩)) _
    exact ContinuousAlternatingMap.ext fun v => by
      show (β a').1 (y (t.place a')) _ = 0
      rw [← he, h]; rfl

/-- **A term on fields with disjoint supports** is a constant times the sign of the parameters
times the integral of the fields followed by one form with logarithmic corners. -/
theorem exists_logForm_of_term (oN : Manifold.Orientation (𝓡 n) N) (c : Fin k → WordKind ι)
    {t : CornerTerm n N k} (hs : t.IsSmooth) (hl : t.HasLogarithmicCorners) :
    ∃ (D : ℕ) (w : ℂ) (γ : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ),
      IsLogForm γ ∧ ∀ (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
        (∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) →
        t.value oN c q β = w * (((formTerm γ).parameterExponent c q).negOnePow : ℤˣ) *
          configurationIntegral (emptyOrientation n) oN
            (fun _ y (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
              ((wedgeValue (fieldFactors (fun a => (β a).1) y ++ [⟨D, γ y⟩])
                fun r => (v r).2 : ℝ) : ℂ)) := by
  by_cases hinj : Injective t.place
  swap
  · exact ⟨0, 0, 0, isLogForm_zero, fun q β hβ => by
      rw [value_eq_zero_of_not_injective oN hinj hβ, zero_mul, zero_mul]⟩
  obtain ⟨D, w, γ, hγ, hv⟩ := exists_logForm_of_injective (aPart := aPart) oN c
    (isLogForm_kernel hs hl) hinj
  refine ⟨D, w * (-1) ^ (D * (k * n - D)), γ, hγ, fun q β _ => ?_⟩
  rw [hv, mul_right_comm w (_ ^ _), mul_assoc (w * _) (_ ^ _)]
  refine congrArg₂ (· * ·) rfl ?_
  have h1 : ((-1 : ℂ) ^ (D * (k * n - D))) * (-1) ^ (D * (k * n - D)) = 1 := by
    rw [← mul_pow]; norm_num
  have hint : ∀ (m : ℕ) (G : (Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ),
      IsConfigurationIntegrable (emptyOrientation n) oN G →
      IsConfigurationIntegrable (emptyOrientation n) oN
        (fun x y v => (-1 : ℂ) ^ m * G x y v) := fun m G hG => by
    refine ⟨?_, fun c e => ?_⟩
    · intro x y hx hy hi
      obtain ⟨Ω, hΩ⟩ := hG.1 x y hx hy hi
      exact ⟨((-1 : ℝ) ^ m) • Ω, fun w => by simp [hΩ]⟩
    · refine IntegrableOn.congr_fun ((hG.2 c e).const_mul ((-1 : ℂ) ^ m)) (fun u _ => ?_)
        measurableSet_target
      simp only [configurationIntegrand]
      ring
  have hmul : ∀ G : (Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ,
      configurationIntegral (emptyOrientation n) oN
        (fun x y v => (-1 : ℂ) ^ (D * (k * n - D)) * G x y v) =
        (-1 : ℂ) ^ (D * (k * n - D)) * configurationIntegral (emptyOrientation n) oN G :=
      fun G => by
    by_cases hG : IsConfigurationIntegrable (emptyOrientation n) oN G
    · have hG' := hint (D * (k * n - D)) G hG
      simp only [configurationIntegral]
      rw [if_pos hG', if_pos hG, mul_finsum]
      refine finsum_congr fun ce => ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_target fun z _ => ?_
      simp only [configurationIntegrand]
      ring
    · have hG' : ¬ IsConfigurationIntegrable (emptyOrientation n) oN
          (fun x y v => (-1 : ℂ) ^ (D * (k * n - D)) * G x y v) := fun h => by
        have he : (fun x y v => (-1 : ℂ) ^ (D * (k * n - D)) *
            ((-1 : ℂ) ^ (D * (k * n - D)) * G x y v)) = G := by
          funext x y v
          rw [← mul_assoc ((-1 : ℂ) ^ _) ((-1 : ℂ) ^ _), h1, one_mul]
        exact hG ((congrArg (IsConfigurationIntegrable (emptyOrientation n) oN) he).mp
          (hint (D * (k * n - D)) _ h))
      simp only [configurationIntegral]
      rw [if_neg hG', if_neg hG, mul_zero]
  rw [← hmul]
  refine congrArg (configurationIntegral (emptyOrientation n) oN)
    (funext fun x => funext fun y => funext fun v => ?_)
  simp only [wedgeValue_kernel_left]
  have hd := degreeSum_fieldFactors_append (fun a => (β a).1) y (γ y)
  by_cases h : (∑ a, q a) + D = k * n
  · rw [show degreeSum (fieldFactors (fun a => (β a).1) y) = k * n - D by
      rw [degreeSum_append] at hd; simp only [degreeSum] at hd; omega]
    push_cast
    rw [← mul_assoc ((-1 : ℂ) ^ _) ((-1 : ℂ) ^ _), h1, one_mul]
  · rw [wedgeValue_of_degreeSum_ne (by
      rw [degreeSum_append] at hd; simp only [degreeSum] at hd ⊢; omega)]
    simp

/-- **A regular functional on fields with disjoint supports** is a combination of integrals of the
fields followed by forms with logarithmic corners, with the signs of the parameters. -/
theorem exists_logForms_of_isLogSum {oN : Manifold.Orientation (𝓡 n) N}
    {c : Fin k → WordKind ι} {Φ : FieldFunction n N aPart c} (hΦ : IsLogSum oN c Φ) :
    ∃ (J : ℕ) (D : Fin J → ℕ) (w : Fin J → ℂ)
      (γ : ∀ j, (Fin k → N) → PowerVector n k [⋀^Fin (D j)]→L[ℝ] ℝ),
      (∀ j, IsLogForm (γ j)) ∧ ∀ (q : Fin k → ℕ)
        (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
        (∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) →
        Φ q β = ∑ j, w j * (((formTerm (γ j)).parameterExponent c q).negOnePow : ℤˣ) *
          configurationIntegral (emptyOrientation n) oN
            (fun _ y (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
              ((wedgeValue (fieldFactors (fun a => (β a).1) y ++ [⟨D j, γ j y⟩])
                fun r => (v r).2 : ℝ) : ℂ)) := by
  obtain ⟨ts, hts, hval⟩ := hΦ
  choose D w γ hγ hv using fun j : Fin ts.length =>
    exists_logForm_of_term (aPart := aPart) oN c (hts _ (List.get_mem ts j)).1
      (hts _ (List.get_mem ts j)).2.1
  refine ⟨ts.length, D, w, γ, hγ, fun q β hβ => ?_⟩
  rw [hval, ← Finset.sum_congr rfl fun j _ => hv j q β hβ, ← List.sum_ofFn]
  exact congrArg List.sum (by
    conv_lhs => rw [← List.ofFn_get ts]
    rw [List.map_ofFn]
    rfl)

end QuantisationTheory.BVBFV

end
