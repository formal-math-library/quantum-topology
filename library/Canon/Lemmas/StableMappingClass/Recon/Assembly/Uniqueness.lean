/-
Uniqueness of the R-matrix of a semisimple theory.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.SmoothGraph
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Translation

/-!
# Uniqueness of the `R`-matrix

If `R(Tω) = R'(T'ω)` and the pairs `(R⁻¹, T/z)`, `(R'⁻¹, T'/z)` first differ at `z^k`, by `(δ, τ)`,
then on the smooth curves with two points the difference in degree `2k` is
`ω(δv₁, v₂)ψ₁^k + ω(v₁, δv₂)ψ₂^k + ω(v₁, v₂, τ)κ_k`, so in large genus `δ = 0`.

## Main results

* `StableMappingClass.Recon.pullback_firstDifference`: the first difference.
* `StableMappingClass.Recon.rMatrix_unique_of_facts`: uniqueness, from the facts.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V}

omit [FiniteDimensional ℂ V] in
/-- An `R`-matrix is given by the coefficients of its inverse. -/
theorem rMatrix_ext_invCoeff {η : LinearMap.BilinForm ℂ V} {R R' : RMatrix η}
    (h : ∀ k, R.invCoeff k = R'.invCoeff k) : R = R' := by
  refine rMatrix_ext ?_
  have hS : PowerSeries.invOfUnit R.series 1 = PowerSeries.invOfUnit R'.series 1 :=
    PowerSeries.ext h
  set S := PowerSeries.invOfUnit R.series 1 with hSdef
  have h1 : R.series * S = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by rw [R.constantCoeff_series, Units.val_one])
  have h2 : R'.series * S = 1 := by
    rw [hS]
    exact PowerSeries.mul_invOfUnit _ 1 (by rw [R'.constantCoeff_series, Units.val_one])
  have h3 : S * PowerSeries.invOfUnit S 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by rw [hSdef, PowerSeries.constantCoeff_invOfUnit]; simp)
  exact (left_inv_eq_right_inv h1 h3).trans (left_inv_eq_right_inv h2 h3).symm

variable (f : Frame F)

/-- The difference of two values at two vectors which differ at one place. -/
theorem tqftValue_two_sub (g : ℕ) {x x' : Fin 2 → V} (h : x' 1 = x 1) :
    f.tqftValue g x - f.tqftValue g x' = f.tqftValue g ![x 0 - x' 0, x 1] := by
  simp only [Frame.tqftValue, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, Pi.sub_apply,
    h]
  ring

/-- The pairing `ω_{g,2}` of a semisimple theory is nondegenerate. -/
theorem eq_zero_of_tqftValue_two (g : ℕ) {u : V} (h : ∀ w, f.tqftValue g ![u, w] = 0) :
    u = 0 := by
  refine f.coord.injective (funext fun a => ?_)
  have h' := h (f.basis a)
  simp only [Frame.tqftValue, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    f.coord_basis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h'
  rw [map_zero, Pi.zero_apply]
  exact (mul_eq_zero.1 h').resolve_left (zpow_ne_zero _ (f.theta_ne_zero a))

/-- **The first difference** of two pairs of an `R`-matrix and a translation that give one theory,
on the smooth curves with two points. -/
theorem pullback_firstDifference (H : IntersectionFacts M) {R R' : RMatrix F.pairing}
    {T T' : ℕ → V} (hT : ∀ j < 2, T j = 0) (hT' : ∀ j < 2, T' j = 0) {Θ Θ' : M.ClassFamily V}
    (hΘ : M.IsTranslation T (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
    (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)))
    (hΘ' : M.IsTranslation T' (fun g n => ⇑(F.degreeZero.omega g n)) Θ')
    (hΩ' : M.IsRMatrixAction F.pairing_nondegenerate R' Θ' (fun g n => ⇑(F.omega g n)))
    {k : ℕ} (hk : 0 < k) (ih : ∀ j < k, R.invCoeff j = R'.invCoeff j)
    (hagree : ∀ j ≤ k, T j = T' j) {G : ℕ} (hst : 2 < 2 * G + 2) (hkG : k ≤ G)
    {κ : ComplexCohomology (M.space G 2)}
    (hκ : IsPushforward (M.forget hst) (M.integral G 3) (M.integral G 2)
      (M.psiClass (Fin.last 2) ^ (k + 1)) κ) (v w : V) :
    ComplexCohomology.pullback (smoothInclusion M G 2)
      (f.tqftValue G ![(R.invCoeff k - R'.invCoeff k) v, w] • M.psiClass (0 : Fin 2) ^ k +
        f.tqftValue G ![(R.invCoeff k - R'.invCoeff k) w, v] • M.psiClass (1 : Fin 2) ^ k +
        f.tqftValue G (Fin.snoc ![v, w] (T (k + 1) - T' (k + 1))) • κ) = 0 := by
  set δ : Module.End ℂ V := R.invCoeff k - R'.invCoeff k with hδ
  -- the difference of the parts of degree `2 k` on the smooth curves
  let u : Fin 2 → V := ![v, w]
  let i₀ : Fin (3 * G + 2 - 2) := ⟨0, by omega⟩
  let iₖ : Fin (3 * G + 2 - 2) := ⟨k, by omega⟩
  let A : Fin 2 → Fin (3 * G + 2 - 2) := ![iₖ, i₀]
  let B : Fin 2 → Fin (3 * G + 2 - 2) := ![i₀, iₖ]
  let O : Fin 2 → Fin (3 * G + 2 - 2) := ![i₀, i₀]
  let term : ∀ S : RMatrix F.pairing, M.ClassFamily V → (Fin 2 → Fin (3 * G + 2 - 2)) →
      ComplexCohomology (M.space G 2) := fun S Ψ c =>
    degreePart (M.space G 2) (2 * k)
      (Ψ G 2 (fun a => S.invCoeff (c a) (u a)) * psiProduct M fun a => (c a : ℕ))
  have hterm : ∀ S Ψ c, term S Ψ c = if (c 0 : ℕ) + c 1 ≤ k then
      degreePart (M.space G 2) (2 * (k - (c 0 + c 1)))
        (Ψ G 2 (fun a => S.invCoeff (c a) (u a))) * psiProduct M fun a => (c a : ℕ) else 0 := by
    intro S Ψ c
    show degreePart _ _ _ = _
    rw [degreePart_mul_of_isPureDegree (isPureDegree_psiProduct M _), ← Finset.sum_mul,
      Fin.sum_univ_two]
    by_cases hle : (c 0 : ℕ) + c 1 ≤ k
    · rw [if_pos hle, if_pos (by omega), show 2 * k - ((c 0 : ℕ) + c 1) * 2 =
        2 * (k - (c 0 + c 1)) by omega]
    · rw [if_neg hle, if_neg (by omega)]
  have hsame : ∀ c, c ∉ ({A, B, O} : Finset _) → term R Θ c = term R' Θ' c := fun c hc => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    have hne : ∀ p q : Fin (3 * G + 2 - 2), c 0 = p → c 1 = q → c = ![p, q] := fun p q h0 h1 =>
      funext fun a => by fin_cases a <;> assumption
    rw [hterm, hterm]
    refine ite_congr rfl (fun hle => ?_) fun _ => rfl
    have hpos : 0 < (c 0 : ℕ) + c 1 := Nat.pos_of_ne_zero fun h0 =>
      hc.2.2 (hne _ _ (Fin.ext (show (c 0 : ℕ) = 0 by omega))
        (Fin.ext (show (c 1 : ℕ) = 0 by omega)))
    have h0 : (c 0 : ℕ) < k := lt_of_le_of_ne (by omega) fun he =>
      hc.1 (hne _ _ (Fin.ext he) (Fin.ext (show (c 1 : ℕ) = 0 by omega)))
    have h1 : (c 1 : ℕ) < k := lt_of_le_of_ne (by omega) fun he =>
      hc.2.1 (hne _ _ (Fin.ext (show (c 0 : ℕ) = 0 by omega)) (Fin.ext he))
    have hx : (fun a => R.invCoeff (c a) (u a)) = fun a => R'.invCoeff (c a) (u a) :=
      funext fun a => by fin_cases a <;> simp [ih _ h0, ih _ h1]
    rw [hx, degreePart_translation_congr H hT hT' hΘ hΘ'
      (show k - ((c 0 : ℕ) + c 1) < k by omega) hagree hst _]
  have hsum := (H.pullback_action hΩ hst u).symm.trans (H.pullback_action hΩ' hst u)
  have hdeg := congrArg (degreePart _ (2 * k)) hsum
  rw [degreePart_pullback, degreePart_pullback, ← sub_eq_zero, ← map_sub,
    map_sum (degreePart (M.space G 2) (2 * k)), map_sum (degreePart (M.space G 2) (2 * k)),
    ← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ ({A, B, O} : Finset _))
      fun c _ hc => sub_eq_zero.2 (hsame c hc)] at hdeg
  have hval : ∀ c, (c 0 : ℕ) + c 1 = k → ∀ (S : RMatrix F.pairing) {U : ℕ → V}
      {Ψ : M.ClassFamily V}, (∀ j < 2, U j = 0) →
      M.IsTranslation U (fun g n => ⇑(F.degreeZero.omega g n)) Ψ →
        term S Ψ c = f.tqftValue G (fun a => S.invCoeff (c a) (u a)) •
          psiProduct M fun a => (c a : ℕ) := fun c hc S U Ψ hU hΨ => by
    rw [hterm, if_pos hc.le, hc, Nat.sub_self, Nat.mul_zero,
      degreePart_translation_zero H f hU hΨ hst, smul_mul_assoc, one_mul]
  have hA : term R Θ A - term R' Θ' A =
      f.tqftValue G ![δ v, w] • M.psiClass (0 : Fin 2) ^ k := by
    rw [hval A (by simp [A, iₖ, i₀]) R hT hΘ, hval A (by simp [A, iₖ, i₀]) R' hT' hΘ', ← sub_smul,
      tqftValue_two_sub f G (by simp [A, i₀, invCoeff_zero])]
    simp [A, iₖ, i₀, u, δ, invCoeff_zero, psiProduct, List.ofFn_succ]
  have hB : term R Θ B - term R' Θ' B =
      f.tqftValue G ![δ w, v] • M.psiClass (1 : Fin 2) ^ k := by
    rw [hval B (by simp [B, iₖ, i₀]) R hT hΘ, hval B (by simp [B, iₖ, i₀]) R' hT' hΘ',
      ← f.tqftValue_comp G (fun a => R.invCoeff (B a) (u a)) (Equiv.swap 0 1),
      ← f.tqftValue_comp G (fun a => R'.invCoeff (B a) (u a)) (Equiv.swap 0 1), ← sub_smul,
      tqftValue_two_sub f G (by simp [B, i₀, invCoeff_zero])]
    simp [B, iₖ, i₀, u, δ, invCoeff_zero, psiProduct, List.ofFn_succ]
  have hO : term R Θ O - term R' Θ' O =
      f.tqftValue G (Fin.snoc u (T (k + 1) - T' (k + 1))) • κ := by
    have hu : ∀ S : RMatrix F.pairing, (fun a => S.invCoeff (O a) (u a)) = u := fun S =>
      funext fun a => by fin_cases a <;> simp [O, i₀, invCoeff_zero]
    have hp : (psiProduct M (g := G) fun a => (O a : ℕ)) = 1 := by
      simp [psiProduct, O, i₀, List.ofFn_succ]
    rw [hterm, hterm, hu, hu, hp, if_pos (by simp [O, i₀]), if_pos (by simp [O, i₀]), mul_one,
      mul_one, show 2 * (k - ((O 0 : ℕ) + O 1)) = 2 * k by simp [O, i₀]]
    exact degreePart_translation_sub H f hT hT' hΘ hΘ' hk hagree hst (by omega) u hκ
  have hAB : A ≠ B := fun he => by
    simpa [A, B, iₖ, i₀, hk.ne'] using congrArg Fin.val (congrFun he 0)
  have hAO : A ≠ O := fun he => by
    simpa [A, O, iₖ, i₀, hk.ne'] using congrArg Fin.val (congrFun he 0)
  have hBO : B ≠ O := fun he => by
    simpa [B, O, iₖ, i₀, hk.ne'] using congrArg Fin.val (congrFun he 1)
  rw [Finset.sum_insert (by simp [hAB, hAO]), Finset.sum_insert (by simp [hBO]),
    Finset.sum_singleton, hA, hB, hO, ← add_assoc] at hdeg
  exact hdeg

/-- **Uniqueness of the `R`-matrix, from the facts.** -/
theorem rMatrix_unique_of_facts (M : ModuliIntersectionData.{1}) (H : IntersectionFacts M)
    (hK : HasIndependentClasses M) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (F : UnitalCohFT M V) (hF : F.IsSemisimple)
    (R R' : RMatrix F.pairing) (Θ Θ' : M.ClassFamily V)
    (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
    (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)))
    (hΘ' : M.IsTranslation (R'.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ')
    (hΩ' : M.IsRMatrixAction F.pairing_nondegenerate R' Θ' (fun g n => ⇑(F.omega g n))) :
    R = R' := by
  obtain ⟨f⟩ := exists_frame H.pathConnectedSpace_zero_three hF
  refine rMatrix_ext_invCoeff fun k => ?_
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [invCoeff_zero, invCoeff_zero]
  obtain ⟨G, hst, hkG, κ, hκ, hind⟩ := hK k hk
  exact sub_eq_zero.1 (LinearMap.ext fun v => eq_zero_of_tqftValue_two f G fun w =>
    hind _ _ _ (pullback_firstDifference f H (fun _ => translationCoeff_of_lt_two R F.unit)
      (fun _ => translationCoeff_of_lt_two R' F.unit) hΘ hΩ hΘ' hΩ' hk ih (fun j hj => by
        rcases j with _ | j
        · rfl
        · simp only [RMatrix.translationCoeff, ih j (by omega)]) hst hkG hκ v w))

end StableMappingClass.Recon
