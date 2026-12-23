import Canon.Lemmas.QuantumGroup.Positivity.Operators.ShuffleCombinatorics

/-!
# Restriction to a refined colouring

For a target layout `p'` and a source layout `q` with the low part first, the operators from `q`
to `p'` are in exactly one way sums over the shuffles `σ` of a fixed operator `ι σ` after an
operator of the refined colouring from `q` to the middle layout of `σ`.

* `QuantumGroup.PositivityRoute.Young.IsInnerOperator`: the operators of the refined colouring.
* `QuantumGroup.PositivityRoute.Young.exists_shuffleBasis`: the decomposition.
-/

open Equiv MvPolynomial MvPolynomial.Schubert

noncomputable section

namespace QuantumGroup.PositivityRoute.Young

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {J : Type*} [LinearOrder J]
  {c : Fin (n + 1) → J} {β : Fin (n + 1) → Bool} (a : J → J → ℕ)

/-- The product of two members of the filtration. -/
theorem mul_mem_below (hc : Monotone c) {k l : ℕ}
    {F G : Module.End R (MvPolynomial (Fin (n + 1)) R)} (hF : F ∈ below R c k)
    (hG : G ∈ below R c l) : F * G ∈ below R c (k + l - 1) := by
  induction hG using Submodule.span_induction generalizing F with
  | mem G hG =>
    obtain ⟨v, ⟨hv, hl⟩, rfl⟩ := hG
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨u, ⟨hu, hk⟩, rfl⟩ := hF
      rw [(leaves R n).mul]
      split_ifs with h
      · exact divDiffOfPerm_mem_below c (hu.mul hv) (by omega)
      · exact zero_mem _
    | zero => simp
    | add F F' _ _ hF hF' => rw [add_mul]; exact add_mem hF hF'
    | smul p F _ hF => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hF
  | zero => simp
  | add G H _ _ hG hH => rw [mul_add]; exact add_mem (hG hF) (hH hF)
  | smul p G _ hG =>
    have e : F * (p • G) = (F * LinearMap.mulLeft R p) * G := rfl
    rw [e]
    exact hG (below_mul_mulLeft_mem hc hF p)

/-- The product of two operators with given leading terms. -/
theorem leading_mul (hc : Monotone c) {σ π : Perm (Fin (n + 1))} (hσ : IsPreserving c σ)
    (hπ : IsPreserving c π)
    (hlen : Perm.coxeterLength n (σ * π) = Perm.coxeterLength n σ + Perm.coxeterLength n π)
    {F G : Module.End R (MvPolynomial (Fin (n + 1)) R)} {S T : MvPolynomial (Fin (n + 1)) R}
    (hF : F - S • divDiffOfPerm R σ ∈ below R c (Perm.coxeterLength n σ))
    (hG : G - T • divDiffOfPerm R π ∈ below R c (Perm.coxeterLength n π)) :
    F * G - (S * rename σ T) • divDiffOfPerm R (σ * π) ∈
      below R c (Perm.coxeterLength n (σ * π)) := by
  have hπ' := divDiffOfPerm_mem_below (R := R) c hπ (Nat.lt_succ_self _)
  have hσ' := divDiffOfPerm_mem_below (R := R) c hσ (Nat.lt_succ_self _)
  have hG' : G ∈ below R c (Perm.coxeterLength n π + 1) := by
    rw [← sub_add_cancel G (T • divDiffOfPerm R π)]
    exact add_mem (below_mono c (Nat.le_succ _) hG) (Submodule.smul_mem _ _ hπ')
  have hmul : divDiffOfPerm R σ * divDiffOfPerm R π = divDiffOfPerm R (σ * π) := by
    rw [(leaves R n).mul, if_pos hlen]
  have e : F * G - (S * rename σ T) • divDiffOfPerm R (σ * π) =
      (F - S • divDiffOfPerm R σ) * G +
        (S • divDiffOfPerm R σ) * (G - T • divDiffOfPerm R π) +
        S • ((divDiffOfPerm R σ * LinearMap.mulLeft R T - rename σ T • divDiffOfPerm R σ) *
          divDiffOfPerm R π) := by
    rw [← hmul]
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
      LinearMap.smul_apply, smul_eq_mul, LinearMap.mulLeft_apply, map_sub]
    ring
  rw [e, hlen]
  refine add_mem (add_mem ?_ ?_) (Submodule.smul_mem _ _ ?_)
  · exact below_mono c (by omega) (mul_mem_below hc hF hG')
  · exact below_mono c (by omega) (mul_mem_below hc (Submodule.smul_mem _ S hσ') hG)
  · exact below_mono c (by omega)
      (mul_mem_below hc (divDiffOfPerm_mul_sub_mem_below c hc hσ T) hπ')

omit [IsDomain R] [LinearOrder J] in
/-- A polynomial symmetric for the colouring is symmetric for the refined colouring. -/
theorem IsColourSymmetric.refine {s : MvPolynomial (Fin (n + 1)) R} (hs : IsColourSymmetric c s) :
    IsColourSymmetric (refine' c β) s := fun π hπ => hs π hπ.of_refine'

omit [LinearOrder J] in
/-- The filtration of the refined colouring is contained in that of the colouring. -/
theorem below_refine_le (k : ℕ) : below R (refine' c β) k ≤ below R c k :=
  Submodule.span_mono (Set.image_mono fun _ h => ⟨h.1.of_refine', h.2⟩)

variable (c β) in
/-- An operator of the refined colouring from `q` to `q'`. -/
def IsInnerOperator (q q' : Perm (Fin (n + 1))) (X : Module.End R (MvPolynomial (Fin (n + 1)) R)) :
    Prop :=
  IsSymmetricLinear (refine' c β) X ∧
    ∀ f, rootProduct c a (entries c q') ∣ X (rootProduct c a (entries c q) * f)

/-- The operators from a layout with the low part first are uniquely sums over the shuffles of
fixed operators after operators of the refined colouring. -/
theorem exists_shuffleBasis (hc : Monotone (refine' c β)) (ha : ∀ i, a i i = 0)
    {p' : Perm (Fin (n + 1))} (hp' : IsLayout c p') :
    ∃ ι : Shuffle c β → Module.End R (MvPolynomial (Fin (n + 1)) R),
      (∀ σ : Shuffle c β, Lifts {s : MvPolynomial (Fin (n + 1)) R | IsColourSymmetric c s}
          (lineProduct c a (entries c (concatLayout β (p' * σ.1))))
          (lineProduct c a (entries c p')) (ι σ) ∧
        ShiftsDegree (ι σ) (crossingShift c a (concatLayout β (p' * σ.1)) p' σ.1)) ∧
      ∀ q : Perm (Fin (n + 1)), IsLayout c q → IsConcat β q →
        (∀ F, IsSymmetricLinear c F →
          (∀ f, rootProduct c a (entries c p') ∣ F (rootProduct c a (entries c q) * f)) →
            ∃ X : Shuffle c β → Module.End R (MvPolynomial (Fin (n + 1)) R),
              (∀ σ, IsInnerOperator c β a q (concatLayout β (p' * σ.1)) (X σ)) ∧
                F = ∑ σ, ι σ * X σ) ∧
        ∀ X : Shuffle c β → Module.End R (MvPolynomial (Fin (n + 1)) R),
          (∀ σ, IsInnerOperator c β a q (concatLayout β (p' * σ.1)) (X σ)) →
            ∑ σ, ι σ * X σ = 0 → X = 0 := by
  classical
  have hc' := monotone_of_monotone_refine' hc
  have hmid : ∀ σ : Shuffle c β, IsLayout c (concatLayout β (p' * σ.1)) := fun σ =>
    isLayout_concatLayout hc hp' σ.2
  choose ι hι hιdeg hιlead using fun σ : Shuffle c β =>
    exists_crossingProduct (R := R) a hc' (hmid σ) hp' σ.2.1
  refine ⟨ι, fun σ => ⟨hι σ, hιdeg σ⟩, fun q hq hqc => ?_⟩
  choose φ hφ hφdeg hφlead using fun (σ : Shuffle c β) (π : Preserving (refine' c β)) =>
    exists_crossingProduct (R := R) (refineMult a) hc hq.refine (hmid σ).refine π.2
  have hφdvd : ∀ σ π f, rootProduct c a (entries c (concatLayout β (p' * σ.1))) ∣
      φ σ π (rootProduct c a (entries c q) * f) := fun σ π f => by
    have h := (hφ σ π).dvd f
    rwa [coeff_zero_lineProduct, coeff_zero_lineProduct, rootProduct_entries_refine a ha,
      rootProduct_entries_refine a ha] at h
  let Φ : ∀ σ : Shuffle c β, Preserving (refine' c β) → MvPolynomial (Fin (n + 1)) R →+
      Module.End R (MvPolynomial (Fin (n + 1)) R) := fun σ π =>
    ((LinearMap.id : MvPolynomial (Fin (n + 1)) R →ₗ[MvPolynomial (Fin (n + 1)) R] _).smulRight
      (φ σ π)).toAddMonoidHom
  have hΦ : ∀ σ π P, Φ σ π P = P • φ σ π := fun _ _ _ => rfl
  let Ψ : Preserving c → MvPolynomial (Fin (n + 1)) R →+
      Module.End R (MvPolynomial (Fin (n + 1)) R) := fun u =>
    ((AddMonoidHom.mulLeft (ι ((factorEquiv hc).symm u).1)).comp
      (Φ ((factorEquiv hc).symm u).1 ((factorEquiv hc).symm u).2)).comp
        (rename (R := R) ⇑((factorEquiv hc).symm u).1.1⁻¹).toRingHom.toAddMonoidHom
  have hΨ : ∀ σ π P, Ψ (factorEquiv hc (σ, π)) P = ι σ * (rename ⇑σ.1⁻¹ P • φ σ π) := by
    intro σ π P
    show ι ((factorEquiv hc).symm (factorEquiv hc (σ, π))).1 * Φ _ _ _ = _
    simp only [Equiv.symm_apply_apply, hΦ]
    rfl
  have hlead : ∀ u P, Ψ u P - (P * rootProduct c a (leadingSet c q p' u.1)) •
      divDiffOfPerm R u.1 ∈ below R c (Perm.coxeterLength n u.1) := by
    intro u P
    obtain ⟨⟨σ, π⟩, rfl⟩ := (factorEquiv hc).surjective u
    rw [hΨ]
    have hlen := coxeterLength_shuffle_mul hc σ.2 π.2
    have h2 : rename ⇑σ.1⁻¹ P • φ σ π -
        (rename ⇑σ.1⁻¹ P * rootProduct c a (leadingSet c q (concatLayout β (p' * σ.1)) π.1)) •
          divDiffOfPerm R π.1 ∈ below R c (Perm.coxeterLength n π.1) := by
      have h := Submodule.smul_mem _ (rename ⇑σ.1⁻¹ P) (below_refine_le _ (hφlead σ π))
      rwa [smul_sub, smul_smul, rootProduct_leadingSet_refine a ha] at h
    have h := leading_mul hc' σ.2.1 π.2.of_refine' hlen (hιlead σ) h2
    have hσP : rename ⇑σ.1 (rename ⇑σ.1⁻¹ P) = P := by
      rw [rename_rename, ← Perm.coe_mul, mul_inv_cancel, Perm.coe_one, rename_id_apply]
    have hT := rootProduct_leadingSet_mul (R := R) a q (concatLayout β (p' * σ.1)) p' σ.1 π.1
      σ.2.1 π.2 hqc (isConcat_concatLayout _) fun x y e => by
        rw [concatLayout_lt_iff_of_part_eq _ e]; rfl
    rw [map_mul, hσP, mul_left_comm, ← hT] at h
    exact h
  refine ⟨fun F hF hFdvd => ?_, fun X hX hsum => ?_⟩
  · have hlin : ∀ u P, IsSymmetricLinear c (Ψ u P) := fun u P s hs f => by
      obtain ⟨⟨σ, π⟩, rfl⟩ := (factorEquiv hc).surjective u
      simp only [hΨ, Module.End.mul_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [(hφ σ π).linear (IsColourSymmetric.refine hs), mul_left_comm, (hι σ).linear hs]
    have hdvd : ∀ u P f,
        rootProduct c a (entries c p') ∣ Ψ u P (rootProduct c a (entries c q) * f) :=
          fun u P f => by
      obtain ⟨⟨σ, π⟩, rfl⟩ := (factorEquiv hc).surjective u
      simp only [hΨ, Module.End.mul_apply, LinearMap.smul_apply, smul_eq_mul]
      obtain ⟨g, hg⟩ := hφdvd σ π f
      rw [hg, mul_left_comm]
      have h := (hι σ).dvd (rename ⇑σ.1⁻¹ P * g)
      rwa [coeff_zero_lineProduct, coeff_zero_lineProduct] at h
    obtain ⟨P, hP⟩ := exists_sum_of_leading a hc' Ψ hlin hdvd hlead hF hFdvd
    refine ⟨fun σ => ∑ π, rename ⇑σ.1⁻¹ (P (factorEquiv hc (σ, π))) • φ σ π,
      fun σ => ⟨fun s hs f => ?_, fun f => ?_⟩, ?_⟩
    · simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum,
        (hφ σ _).linear hs, mul_left_comm]
    · simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact Finset.dvd_sum fun π _ => (hφdvd σ π f).mul_left _
    · rw [hP, ← (factorEquiv hc).sum_comp, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun σ _ => by simp only [hΨ, Finset.mul_sum]
  · have hspan : ∀ σ, ∃ Q : Preserving (refine' c β) → MvPolynomial (Fin (n + 1)) R,
        X σ = ∑ π, Φ σ π (Q π) := by
      intro σ
      refine exists_sum_of_leading (refineMult a) hc (p := q)
        (p' := concatLayout β (p' * σ.1)) (Φ σ) (fun π P s hs f => ?_) (fun π P f => ?_)
        (fun π P => ?_) (hX σ).1 fun f => ?_
      · simp [hΦ, (hφ σ π).linear hs, mul_left_comm]
      · rw [rootProduct_entries_refine a ha, rootProduct_entries_refine a ha, hΦ,
          LinearMap.smul_apply, smul_eq_mul]
        exact (hφdvd σ π f).mul_left _
      · have h := Submodule.smul_mem _ P (hφlead σ π)
        rwa [smul_sub, smul_smul] at h
      · rw [rootProduct_entries_refine a ha, rootProduct_entries_refine a ha]
        exact (hX σ).2 f
    choose Q hQ using hspan
    let P : Preserving c → MvPolynomial (Fin (n + 1)) R := fun u =>
      rename ⇑((factorEquiv hc).symm u).1.1
        (Q ((factorEquiv hc).symm u).1 ((factorEquiv hc).symm u).2)
    have hP : ∑ u, Ψ u (P u) = 0 := by
      rw [← (factorEquiv hc).sum_comp, Fintype.sum_prod_type, ← hsum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hQ σ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      simp only [P, Equiv.symm_apply_apply, hΨ, hΦ]
      rw [rename_rename, ← Perm.coe_mul, inv_mul_cancel, Perm.coe_one, rename_id_apply]
    have h0 := eq_zero_of_sum_eq_zero a Ψ hlead hP
    funext σ
    rw [hQ σ]
    refine Finset.sum_eq_zero fun π _ => ?_
    have h : P (factorEquiv hc (σ, π)) = 0 := congrFun h0 _
    simp only [P, Equiv.symm_apply_apply] at h
    rw [(map_eq_zero_iff _ (rename_injective _ σ.1.injective)).1 h, map_zero]

end QuantumGroup.PositivityRoute.Young

end
