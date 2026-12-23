/-
Exponentials of several points of the plane as arrays of the gauged translations.
-/
import Canon.Lemmas.RefinedNotions.LocalConstancy.GhostBrackets

/-!
# Exponentials on which differentials vanish

A complex function of several points of the plane gives an array of the chiral field.  The brackets
of the gauged translations vanish on it when it is holomorphic in each point, and with them all
differentials of observables; exponentials are enough for us.

## Main definitions

* `RefinedNotions.LocalConstancy.wave`: the exponential of a combination of points.

## Main results

* `RefinedNotions.LocalConstancy.norm_iteratedFDeriv_wave_le`: a bound for its derivatives.
* `RefinedNotions.LocalConstancy.ceDifferential_wave`: differentials vanish on it.
* `RefinedNotions.LocalConstancy.coderivation_partialFamily_wave`: so do infinitesimal translations, if
  it is invariant.
-/

open BVTheory Complex FurtherNotions.PolyDifferential
open FurtherTheory.BVExamples (euclideanBundle)
open scoped ContDiff

noncomputable section

namespace RefinedNotions.LocalConstancy

variable {k : ℕ}

/-- The coefficient by which a complex number enters each component: the chiral field has its real
part in the component `8` and its imaginary part in the component `9`. -/
def chiralPart (a : Fin 24) : ℂ := if a = 8 then 1 else if a = 9 then -I else 0

/-- The array of the chiral field at `k` points with a given complex value. -/
def chiralForm (k : ℕ) : ℂ →L[ℝ] (Fin k → Fin 24) → ℝ :=
  ContinuousLinearMap.pi fun α => reCLM ∘L ContinuousLinearMap.mul ℝ ℂ (∏ i, chiralPart (α i))

theorem chiralForm_apply (z : ℂ) (α : Fin k → Fin 24) :
    chiralForm k z α = ((∏ i, chiralPart (α i)) * z).re := rfl

/-- The complex coordinate of the plane. -/
def coordinate : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := orthonormalBasisOneI.repr.symm

/-- The combination of `k` points of the plane with complex coefficients. -/
def combination (a : Fin k → ℂ) : (Fin k → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℂ :=
  ∑ i, ContinuousLinearMap.mul ℝ ℂ (a i) ∘L (coordinate : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) ∘L
    ContinuousLinearMap.proj i

theorem combination_apply (a : Fin k → ℂ) (x : Fin k → EuclideanSpace ℝ (Fin 2)) :
    combination a x = ∑ i, a i * coordinate (x i) := by
  simp [combination]

/-- The exponential of a combination of points, as an array of the chiral field. -/
def wave (c : ℂ) (a : Fin k → ℂ) : Kernel (euclideanBundle 2 degree) k :=
  fun x => chiralForm k (c * exp (combination a x))

/-- Derivatives of exponentials. -/
theorem hasFDerivAt_wave (c : ℂ) (a : Fin k → ℂ) (x : Fin k → EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (wave c a) (chiralForm k ∘L
      ContinuousLinearMap.mul ℝ ℂ (c * exp (combination a x)) ∘L combination a) x := by
  have h := (chiralForm k).hasFDerivAt.comp x
    (((combination a).hasFDerivAt (x := x)).cexp.const_mul c)
  refine h.congr_fderiv ?_
  ext v
  simp [mul_assoc]

theorem fderiv_wave (c : ℂ) (a : Fin k → ℂ) (x v : Fin k → EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (wave c a) x v = wave (c * combination a v) a x := by
  rw [(hasFDerivAt_wave c a x).fderiv]
  simp [wave, mul_assoc, mul_comm (exp _)]

theorem contDiff_wave (c : ℂ) (a : Fin k → ℂ) : ContDiff ℝ ∞ (wave c a) :=
  (chiralForm k).contDiff.comp (contDiff_const.mul (combination a).contDiff.cexp)

/-- The derivatives of all orders of an exponential. -/
theorem iteratedFDeriv_wave (c : ℂ) (a : Fin k → ℂ) (i : ℕ) (x : Fin k → EuclideanSpace ℝ (Fin 2))
    (m : Fin i → Fin k → EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ i (wave c a) x m = wave (c * ∏ j, combination a (m j)) a x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    have h := (contDiff_wave c a).differentiable_iteratedFDeriv (m := i)
      (by exact_mod_cast ENat.natCast_lt_top i) x
    rw [iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply h,
      show (fun y => iteratedFDeriv ℝ i (wave c a) y (Fin.tail m)) = _ from funext fun y => ih y _,
      fderiv_wave, Fin.prod_univ_succ]
    simp only [Fin.tail, mul_assoc, mul_comm (combination a (m 0))]

/-- A bound for the derivatives of an exponential. -/
theorem norm_iteratedFDeriv_wave_le (c : ℂ) (a : Fin k → ℂ) (i : ℕ)
    (x : Fin k → EuclideanSpace ℝ (Fin 2)) :
    ‖iteratedFDeriv ℝ i (wave c a) x‖ ≤
      ‖chiralForm k‖ * ‖c * exp (combination a x)‖ * ‖combination a‖ ^ i := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have h : ‖∏ j, combination a (m j)‖ ≤ ‖combination a‖ ^ i * ∏ j, ‖m j‖ := by
    rw [norm_prod]
    exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ =>
      (combination a).le_opNorm _).trans_eq (by simp [Finset.prod_mul_distrib])
  rw [iteratedFDeriv_wave, mul_assoc]
  refine ((chiralForm k).le_opNorm _).trans ?_
  rw [mul_right_comm c, norm_mul _ (∏ _, _), ← mul_assoc]
  gcongr

/-- The directions of the coordinates. -/
theorem coordinate_single_zero : coordinate (EuclideanSpace.single 0 1) = 1 := by
  simp [coordinate]

theorem coordinate_single_one : coordinate (EuclideanSpace.single 1 1) = I := by
  simp [coordinate]

theorem combination_single (a : Fin k → ℂ) (j : Fin k) (v : EuclideanSpace ℝ (Fin 2)) :
    combination a (Pi.single j v) = a j * coordinate v := by
  rw [combination_apply, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp),
    Pi.single_eq_same]

/-- The derivative of an exponential in one place. -/
theorem slotDeriv_wave (c : ℂ) (a : Fin k → ℂ) (j : Fin k) (v : EuclideanSpace ℝ (Fin 2)) :
    slotDeriv j v (wave c a) = wave (c * (a j * coordinate v)) a :=
  funext fun x => (fderiv_wave c a x _).trans (by rw [combination_single])

/-- **The linear bracket vanishes on exponentials.** -/
theorem bracket_one_wave (c : ℂ) (a : Fin 1 → ℂ) : gaugedTranslations.bracket 1 (wave c a) = 0 := by
  funext x b
  show ((linearTable b).map fun t => (t.coeff : ℝ) * slotDeriv t.place
    (EuclideanSpace.single t.dir 1) (wave c a) (fun _ => x) t.word).sum = 0
  simp only [slotDeriv_wave, wave, chiralForm_apply, Fin.prod_univ_one]
  have hw : ∀ b, b = 10 ∨ b = 11 ∨ ∀ t ∈ linearTable b, t.word 0 ≠ 8 ∧ t.word 0 ≠ 9 := by decide
  rcases hw b with rfl | rfl | h
  · rw [show linearTable 10 = [⟨-1, ![8], 0, 0⟩, ⟨1, ![9], 0, 1⟩] from rfl]
    simp [chiralPart, coordinate_single_zero, coordinate_single_one]
    ring
  · rw [show linearTable 11 = [⟨-1, ![8], 0, 1⟩, ⟨-1, ![9], 0, 0⟩] from rfl]
    simp [chiralPart, coordinate_single_zero, coordinate_single_one]
    ring
  · refine List.sum_eq_zero fun r hr => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
    simp [chiralPart, h t ht]

/-- **The binary bracket vanishes on exponentials.** -/
theorem bracket_two_wave (c : ℂ) (a : Fin 2 → ℂ) : gaugedTranslations.bracket 2 (wave c a) = 0 := by
  have hw : ∀ b, ∀ t ∈ binaryTable b,
      (t.word 0 ≠ 8 ∧ t.word 0 ≠ 9) ∨ t.word 1 ≠ 8 ∧ t.word 1 ≠ 9 := by
    decide
  funext x b
  show ((binaryTable b).map fun t => (t.coeff : ℝ) * slotDeriv t.place
    (EuclideanSpace.single t.dir 1) (wave c a) (fun _ => x) t.word).sum = 0
  refine List.sum_eq_zero fun r hr => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  rw [slotDeriv_wave, wave, chiralForm_apply, Fin.prod_univ_two]
  rcases hw b t ht with h | h <;> simp [chiralPart, h.1, h.2]

/-- Signs do not matter for the chiral field, whose components have degree zero. -/
theorem mul_chiralForm {α : Fin k → Fin 24} {ε : ℝ} (hε : (∀ i, degree (α i) = 0) → ε = 1) (z : ℂ) :
    ε * chiralForm k z α = chiralForm k z α := by
  by_cases h : ∀ i, degree (α i) = 0
  · rw [hε h, one_mul]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    have hc : ∀ a, (a ≠ 8 ∧ a ≠ 9) ∨ degree a = 0 := by decide
    rw [chiralForm_apply, Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [chiralPart, (hc (α i)).resolve_right hi]), zero_mul, zero_re, mul_zero]

/-- An exponential has even degree. -/
theorem parity_wave (c : ℂ) (a : Fin k → ℂ) : parity (wave c a) = wave c a := by
  funext x α
  exact mul_chiralForm (fun h => by simp [FieldBundle.wordDegree, h]) _

/-- Permuting the points of an exponential. -/
theorem reindex_wave (π : Equiv.Perm (Fin k)) (c : ℂ) (a : Fin k → ℂ) :
    reindex π (wave c a) = wave c (a ∘ π.symm) := by
  funext x α
  have h : combination a (x ∘ π) = combination (a ∘ π.symm) x := by
    rw [combination_apply, combination_apply, ← Equiv.sum_comp π fun i => _ * coordinate (x i)]
    simp
  have hα : chiralForm k (c * exp (combination a (x ∘ π))) (α ∘ π) = wave c (a ∘ π.symm) x α := by
    rw [h, wave, chiralForm_apply, chiralForm_apply,
      ← Equiv.prod_comp π fun i => chiralPart (α i)]
    rfl
  refine (congrArg _ hα).trans (mul_chiralForm (fun h => ?_) _)
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
  split_ifs
  · rw [show (euclideanBundle 2 degree).degree (α (π i)) = 0 from h (π i), zero_mul, zpow_zero]
  · rfl

/-- An exponential with some of its points fixed. -/
theorem firstSlice_wave {l : ℕ} (z : Fin l → EuclideanSpace ℝ (Fin 2)) (δ : Fin l → Fin 24) (c : ℂ)
    (a : Fin (k + l) → ℂ) : firstSlice z δ (wave c a) =
      wave ((∏ i, chiralPart (δ i)) * (c * exp (combination (a ∘ Fin.natAdd k) z)))
        (a ∘ Fin.castAdd l) := by
  funext x α
  simp only [firstSlice, wave, chiralForm_apply, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right, combination_apply, Fin.sum_univ_add, exp_add, Function.comp_apply]
  ring_nf

/-- **The brackets vanish on exponentials.** -/
theorem applyFirst_bracket_wave : ∀ {k l : ℕ} (c : ℂ) (a : Fin (k + l) → ℂ),
    applyFirst (gaugedTranslations.bracket k) (wave c a) = 0
  | 0, _, _, _ | _ + 3, _, _, _ => rfl
  | 1, _, c, a => funext fun _ => funext fun _ => congrFun (congrFun ((congrArg
      (gaugedTranslations.bracket 1) (firstSlice_wave _ _ c a)).trans (bracket_one_wave _ _)) _) _
  | 2, _, c, a => funext fun _ => funext fun _ => congrFun (congrFun ((congrArg
      (gaugedTranslations.bracket 2) (firstSlice_wave _ _ c a)).trans (bracket_two_wave _ _)) _) _

/-- **Differentials vanish on exponentials.** -/
theorem ceDifferential_wave {U : Set (EuclideanSpace ℝ (Fin 2))} {d : ℤ}
    {O : Jet gaugedTranslations.bundle}
    (hO : IsClassicalObservable U d O) (c : ℂ) (a : Fin k → ℂ) :
    gaugedTranslations.ceDifferential O k (wave c a) = 0 := by
  have h : ∀ {i l : ℕ} (h : i + l = k) (π : Equiv.Perm (Fin (i + l))),
      gaugedTranslations.ceArray h π (wave c a) = 0 := by
    rintro i l rfl π
    exact (congrArg (applyFirst (gaugedTranslations.bracket i)) ((congrArg (reindex π)
      (parity_wave c a)).trans (reindex_wave π c a))).trans (applyFirst_bracket_wave _ _)
  rw [gaugedTranslations.ceDifferential_apply O (isSmoothKernel_iff_contDiff.2 (contDiff_wave c a))]
  exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ =>
    (congrArg _ (h _ π)).trans (hO.isDistribution _).map_zero

/-- **Infinitesimal translations vanish on exponentials** that are the same when all points move. -/
theorem coderivation_partialFamily_wave {U : Set (EuclideanSpace ℝ (Fin 2))} {d : ℤ}
    {O : Jet (euclideanBundle 2 degree)}
    (hO : IsClassicalObservable U d O) (v : EuclideanSpace ℝ (Fin 2)) (c : ℂ) {a : Fin k → ℂ}
    (ha : ∑ i, a i = 0) :
    coderivation 0 (partialFamily v) O k (wave c a) = 0 := by
  have h : (fun y => fderiv ℝ (wave c a) y fun _ => v) = 0 := funext fun y => by
    rw [fderiv_wave, combination_apply, ← Finset.sum_mul, ha]
    simp [wave]
  rw [coderivation_partialFamily v hO (isSmoothKernel_iff_contDiff.2 (contDiff_wave c a)), h,
    (hO.isDistribution k).map_zero]

end RefinedNotions.LocalConstancy
