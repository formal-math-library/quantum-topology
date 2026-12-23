/-
The term at the diagonal as the pairing with a form, and its behaviour under the differential.
-/
import Canon.Lemmas.Manifold.ExistsMFDerivEq
import Canon.Lemmas.Manifold.Integral.WedgeNondegenerate
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.DiagonalTerm

/-!
# The term at the diagonal as a pairing

For the degree of a kernel one below the dimension, the term at the diagonal is the pairing of
`β` with the failure of `d h + h d` to be the operator of the smooth kernel, and moving the
differential from one form to the other changes it by a sign.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.diagonalTerm_eq_formPairing_zero`,
  `QuantisationTheory.BVBFV.RegularPrimitive.diagonalTerm_eq_formPairing_succ`: the pairing.
* `QuantisationTheory.BVBFV.RegularPrimitive.diagonalTerm_extDeriv`: the differential passes across.
* `QuantisationTheory.BVBFV.RegularPrimitive.eq_zero_of_forall_differential_wedge`: a form below
  the top degree killed by all differentials of functions is zero.
-/

open Module Set Function Manifold
open scoped Manifold ContDiff
open _root_.BVBFV (PowerVector)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

/-- An alternating map below the top degree killed by all covectors is zero. -/
theorem eq_zero_of_forall_wedgeAt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {q : ℕ} (hq : q < finrank ℝ E) {b : E [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ c : E [⋀^Fin 1]→L[ℝ] ℝ, Manifold.wedgeAt c b = 0) : b = 0 := by
  by_contra hb
  obtain ⟨w, hw⟩ : ∃ w, b w ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (ContinuousAlternatingMap.ext h)
  have hli : LinearIndependent ℝ w := by
    by_contra h
    exact hw (b.toAlternatingMap.map_linearDependent w h)
  set S : Submodule ℝ E := Submodule.span ℝ (range w)
  have hS : S ≠ ⊤ := fun he => by
    have h1 : finrank ℝ S = q := by rw [finrank_span_eq_card hli, Fintype.card_fin]
    rw [he, finrank_top] at h1
    omega
  obtain ⟨u, hu⟩ : ∃ u, u ∉ S := by
    by_contra h
    push Not at h
    exact hS (eq_top_iff.2 fun x _ => h x)
  obtain ⟨f, hfu, hf⟩ := S.exists_dual_map_eq_bot_of_notMem hu inferInstance
  let Φ : ℝ × S →L[ℝ] E := (ContinuousLinearMap.toSpanSingleton ℝ u).coprod S.subtypeL
  let c : E [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) f.toContinuousLinearMap
  let a : ℝ [⋀^Fin 1]→L[ℝ] ℝ := ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
    (f u • ContinuousLinearMap.id ℝ ℝ)
  have hkill : ∀ s : S, f s = 0 := fun s => by
    have := Submodule.mem_map_of_mem (f := f) s.2
    rw [hf] at this
    exact (Submodule.mem_bot ℝ).1 this
  have ha : c.compContinuousLinearMap Φ =
      a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ ℝ S) := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp [c, a, Φ, hkill]
    ring
  let w' : Fin q → S := fun i => ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hnat := WedgeAlgebra.wedgeAt_compContinuousLinearMap c b Φ
  rw [h c, ha] at hnat
  have hval := WedgeAlgebra.wedgeAt_fst a (b.compContinuousLinearMap Φ) (fun _ => (1 : ℝ)) w'
  rw [hnat] at hval
  refine mul_ne_zero hfu hw ?_
  refine Eq.trans ?_ hval.symm
  simp [a, Φ, w', Function.comp_def]

variable {n d p q : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]

omit [CompactSpace N] in
/-- A form below the top degree killed by the differentials of all functions is zero. -/
theorem eq_zero_of_forall_differential_wedge (hq : q < n)
    {θ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ g : N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g →
      Manifold.wedgeForms (differential (𝓡 n) g) θ = 0) : θ = 0 := by
  funext y
  refine eq_zero_of_forall_wedgeAt_one (E := EuclideanSpace ℝ (Fin n))
    (by rwa [finrank_euclideanSpace_fin]) fun c => ?_
  obtain ⟨g, hg⟩ := exists_contMDiffMap_mfderiv_eq (E := EuclideanSpace ℝ (Fin n)) y
    ((ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin n)) ℝ (0 : Fin 1)).symm c)
  have hc : differential (𝓡 n) g y = c := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [show v = ![v 0] from funext fun i => by rw [Subsingleton.elim i 0]; rfl,
      differential_apply (g.contMDiff.mdifferentiable (by simp) y), hg]
    exact congrArg c (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  exact Eq.trans (by rw [← hc]; rfl) (congrFun (h g g.contMDiff) y)

variable (oN : Manifold.Orientation (𝓡 n) N)
  {β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
  {α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}

/-- The pairing is associative. -/
theorem formPairing_wedgeForms_left {r : ℕ}
    (γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ) :
    formPairing oN (Manifold.wedgeForms β γ) α = formPairing oN β (Manifold.wedgeForms γ α) := by
  rw [formPairing, formPairing, LocalCohomology.wedgeForms_assoc,
    LocalCohomology.integral_castForm]

/-- A function passes from one form to the other in the pairing. -/
theorem formPairing_fun_smul_left (g : N → ℝ) :
    formPairing oN (fun y => g y • β y) α = formPairing oN β (fun y => g y • α y) := by
  refine congrArg (Manifold.integral (𝓡 n) oN) (funext fun y => ?_)
  exact (WedgeAlgebra.wedgeAt_smul_left (E := EuclideanSpace ℝ (Fin n)) _ _ _).trans
    (WedgeAlgebra.wedgeAt_smul_right (E := EuclideanSpace ℝ (Fin n)) _ _ _).symm

/-- The pairing is graded symmetric. -/
theorem formPairing_comm :
    formPairing oN β α = (-1 : ℝ) ^ (p * q) * formPairing oN α β := by
  by_cases h : p + q = n
  · rw [formPairing, formPairing, LocalCohomology.wedgeForms_comm,
      LocalCohomology.integral_smul_form _ _ _ (h.trans finrank_euclideanSpace_fin.symm),
      LocalCohomology.integral_castForm]
  · rw [formPairing_of_degree_ne oN h, formPairing_of_degree_ne oN (by omega), mul_zero]

/-- The pairing with the zero form on the right. -/
theorem formPairing_zero_right (hβ : IsSmoothForm (𝓡 n) β) :
    formPairing oN β (0 : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) = 0 := by
  have h := formPairing_add_smul oN (q := q) hβ isSmoothForm_zero isSmoothForm_zero 1
  rw [one_smul, add_zero, one_mul] at h
  linarith

/-- The pairing with a difference. -/
theorem formPairing_sub {α' : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (hβ : IsSmoothForm (𝓡 n) β) (hα : IsSmoothForm (𝓡 n) α) (hα' : IsSmoothForm (𝓡 n) α') :
    formPairing oN β (α - α') = formPairing oN β α - formPairing oN β α' := by
  rw [show α - α' = α + (-1 : ℝ) • α' by rw [neg_one_smul]; exact sub_eq_add_neg α α',
    formPairing_add_smul oN hβ hα hα']
  ring

/-- The pairing with a multiple. -/
theorem formPairing_smul (c : ℝ) (hβ : IsSmoothForm (𝓡 n) β) (hα : IsSmoothForm (𝓡 n) α) :
    formPairing oN β (c • α) = c * formPairing oN β α := by
  have h := formPairing_add_smul oN (q := q) hβ isSmoothForm_zero hα c
  rwa [zero_add, formPairing_zero_right oN hβ, zero_add] at h

variable {γ : (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ}

/-- The operator of a kernel on the zero form. -/
theorem kernelValue_zero_form (hγ : IsLogForm γ) (r : ℕ) :
    kernelValue oN γ r (0 : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) = 0 := by
  have h := kernelValue_add_smul oN (p := q) hγ isSmoothForm_zero isSmoothForm_zero 1 r
  rwa [one_smul, one_smul, add_zero, eq_comm, add_eq_left] at h

/-- The pairing through a kernel in its degree. -/
theorem pairValue_eq_formPairing {r : ℕ} (h : d + q - n = r) :
    pairValue oN γ β α = formPairing oN β (kernelValue oN γ r α) := by
  subst h
  rfl

section Codimension

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) N]
  [IsManifold (𝓡 (d + 1)) ∞ N] [T2Space N] [CompactSpace N]
  (oN : Manifold.Orientation (𝓡 (d + 1)) N)
  {η : (x : N × N) → TangentSpace ((𝓡 (d + 1)).prod (𝓡 (d + 1))) x [⋀^Fin d]→L[ℝ] ℝ}
  {D : (x : N × N) → TangentSpace ((𝓡 (d + 1)).prod (𝓡 (d + 1))) x [⋀^Fin (d + 1)]→L[ℝ] ℝ}
  {β : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin p]→L[ℝ] ℝ}

/-- **The term at the diagonal in degree zero.** -/
theorem diagonalTerm_eq_formPairing_zero (hη : IsLogForm (pairReading η))
    (hD : IsSmoothForm ((𝓡 (d + 1)).prod (𝓡 (d + 1))) D)
    {f : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin 0]→L[ℝ] ℝ}
    (hβ : IsSmoothForm (𝓡 (d + 1)) β) (hf : IsSmoothForm (𝓡 (d + 1)) f) (hp : p = d + 1) :
    diagonalTerm oN η D β f = formPairing oN β
      (-kernelValue oN (pairReading D) 0 f +
        (-1 : ℝ) ^ (d + 1) • kernelValue oN (pairReading η) 0 (extDeriv (𝓡 (d + 1)) f)) := by
  have h1 := isSmoothForm_kernelValue oN (isLogForm_pairReading hD) hf 0
  have h2 := isSmoothForm_kernelValue oN hη hf.extDeriv 0
  rw [formPairing_add_smul oN hβ h1.neg h2,
    show -kernelValue oN (pairReading D) 0 f = (-1 : ℝ) • kernelValue oN (pairReading D) 0 f from
      (neg_one_smul ℝ _).symm, formPairing_smul oN _ hβ h1, diagonalTerm,
    pairValue_eq_formPairing oN (show d + 0 - (d + 1) = 0 by omega),
    pairValue_eq_formPairing oN (show d + 1 + 0 - (d + 1) = 0 by omega),
    pairValue_eq_formPairing oN (show d + (0 + 1) - (d + 1) = 0 by omega)]
  rw [formPairing_of_degree_ne oN (show p + 1 + 0 ≠ d + 1 by omega), pow_succ]
  ring

/-- **The term at the diagonal in positive degree.** -/
theorem diagonalTerm_eq_formPairing_succ (hη : IsLogForm (pairReading η))
    (hD : IsSmoothForm ((𝓡 (d + 1)).prod (𝓡 (d + 1))) D)
    {α : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hβ : IsSmoothForm (𝓡 (d + 1)) β) (hα : IsSmoothForm (𝓡 (d + 1)) α) :
    diagonalTerm oN η D β α = formPairing oN β
      (extDeriv (𝓡 (d + 1)) (kernelValue oN (pairReading η) q α) +
        (-1 : ℝ) ^ (d + 1) • kernelValue oN (pairReading η) (q + 1) (extDeriv (𝓡 (d + 1)) α) -
        kernelValue oN (pairReading D) (q + 1) α) := by
  have h1 := isSmoothForm_kernelValue oN hη hα q
  have h2 := isSmoothForm_kernelValue oN hη hα.extDeriv (q + 1)
  have h3 := isSmoothForm_kernelValue oN (isLogForm_pairReading hD) hα (q + 1)
  rw [formPairing_sub oN hβ (h1.extDeriv.add (h2.const_smul _)) h3,
    formPairing_add_smul oN hβ h1.extDeriv h2, formPairing_extDeriv oN hβ h1, diagonalTerm,
    pairValue_eq_formPairing oN (show d + (q + 1) - (d + 1) = q by omega),
    pairValue_eq_formPairing oN (show d + 1 + (q + 1) - (d + 1) = q + 1 by omega),
    pairValue_eq_formPairing oN (show d + (q + 1 + 1) - (d + 1) = q + 1 by omega), pow_succ]
  ring

/-- In each degree the term at the diagonal is the pairing with a smooth form. -/
theorem exists_diagonalTerm_eq_formPairing (hη : IsLogForm (pairReading η))
    (hD : IsSmoothForm ((𝓡 (d + 1)).prod (𝓡 (d + 1))) D)
    {α : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin q]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 (d + 1)) α) :
    ∃ θ : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin q]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 (d + 1)) θ ∧
      ∀ {p : ℕ} (β : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin p]→L[ℝ] ℝ),
        IsSmoothForm (𝓡 (d + 1)) β → p + q = d + 1 →
          diagonalTerm oN η D β α = formPairing oN β θ := by
  rcases q with _ | q
  · exact ⟨_, (isSmoothForm_kernelValue oN (isLogForm_pairReading hD) hα 0).neg.add
      ((isSmoothForm_kernelValue oN hη hα.extDeriv 0).const_smul _), fun β hβ hp =>
        diagonalTerm_eq_formPairing_zero oN hη hD hβ hα hp⟩
  · exact ⟨_, ((isSmoothForm_kernelValue oN hη hα q).extDeriv.add
      ((isSmoothForm_kernelValue oN hη hα.extDeriv (q + 1)).const_smul _)).sub
        (isSmoothForm_kernelValue oN (isLogForm_pairReading hD) hα (q + 1)), fun β hβ _ =>
        diagonalTerm_eq_formPairing_succ oN hη hD hβ hα⟩

/-- **The differential passes across the term at the diagonal.** -/
theorem diagonalTerm_extDeriv (hη : IsLogForm (pairReading η))
    (hD : IsSmoothForm ((𝓡 (d + 1)).prod (𝓡 (d + 1))) D)
    (hdD : extDeriv ((𝓡 (d + 1)).prod (𝓡 (d + 1))) D = 0)
    {α : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin q]→L[ℝ] ℝ}
    (hβ : IsSmoothForm (𝓡 (d + 1)) β) (hα : IsSmoothForm (𝓡 (d + 1)) α)
    (hdeg : p + q + 1 = d + 1) :
    diagonalTerm oN η D (extDeriv (𝓡 (d + 1)) β) α =
      (-1 : ℝ) ^ (p + d) * diagonalTerm oN η D β (extDeriv (𝓡 (d + 1)) α) := by
  have h := pairValue_pairReading_stokes oN (Nat.succ_ne_zero d) hD hβ hα (by omega)
  have h0 : pairReading (extDeriv ((𝓡 (d + 1)).prod (𝓡 (d + 1))) D) = 0 :=
    funext fun y => ContinuousAlternatingMap.ext fun v => by
      rw [pairReading_apply, hdD]
      rfl
  rw [h0, pairValue_zero_kernel oN hβ hα] at h
  rw [diagonalTerm, diagonalTerm, extDeriv_extDeriv hβ, extDeriv_extDeriv hα,
    show pairValue oN (pairReading η)
      (0 : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin (p + 1 + 1)]→L[ℝ] ℝ) α = 0 from
      formPairing_zero_left oN _,
    show pairValue oN (pairReading η) β
      (0 : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ) = 0 by
      rw [pairValue, kernelValue_zero_form oN hη, formPairing_zero_right oN hβ]]
  have hsp : ((-1 : ℝ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
  simp only [pow_add, pow_one] at h ⊢
  linear_combination (-1 : ℝ) * h + (-1 : ℝ) ^ d *
    pairValue oN (pairReading η) (extDeriv (𝓡 (d + 1)) β) (extDeriv (𝓡 (d + 1)) α) * hsp

end Codimension

end QuantisationTheory.BVBFV.RegularPrimitive

end
