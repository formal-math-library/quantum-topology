import Canon.Lemmas.Subfactor.TowerShiftBy
import Canon.Lemmas.Subfactor.TowerExpectation
import Canon.Lemmas.SmallIndexSubfactors.Foundations.PrincipalGraph.CommutantSteps

/-!
# Twenty-seven elements of the fourth relative commutant

In an irreducible tower three orthogonal projections `a` of the second relative commutant with
nonzero traces give the nine words `a e₂ a'` of the third, orthogonal for the expectation onto the
second level, and so twenty-seven orthogonal elements `x e₃ y*` of the fourth.

## Main results

* `FarTopology.Subfactor.exists_threeProjections`
* `FarTopology.Subfactor.exists_linearIndependent_of_threeProjections`
-/

open Subfactor Subfactor.Tower SmallIndexSubfactors

universe u

namespace FarTopology.Subfactor

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  (h : IsAlgebraicJonesTower T e tr)
include h

/-- A projection orthogonal to the Jones projection gives three orthogonal projections with
nonzero traces, unless its trace is zero or that of the complement. -/
theorem exists_threeProjections {p : B} (hp : p ∈ relativeCommutant (T 0) (T 2))
    (hpp : IsStarProjection p) (hep : e 1 * p = 0) (htp : tr p ≠ 0)
    (htp' : tr p ≠ 1 - tr (e 1)) :
    ∃ a : Fin 3 → B, (∀ i, a i ∈ relativeCommutant (T 0) (T 2)) ∧ (∀ i, star (a i) = a i) ∧
      (∀ i j, a i * a j = if i = j then a i else 0) ∧ ∀ i, tr (a i) ≠ 0 := by
  have hes : star (e 1) = e 1 := h.star_e 0
  have hee : e 1 * e 1 = e 1 := h.e_mul_self 0
  have hps := hpp.isSelfAdjoint.star_eq
  have hpe : p * e 1 = 0 := by
    simpa [star_mul, hps, hes] using congrArg star hep
  have he : e 1 ∈ relativeCommutant (T 0) (T 2) := e_mem_relativeCommutant h le_rfl le_rfl
  refine ⟨![e 1, p, 1 - e 1 - p], fun i => ?_, fun i => ?_, fun i j => ?_, fun i => ?_⟩
  · fin_cases i
    exacts [he, hp, sub_mem (sub_mem (one_mem _) he) hp]
  · fin_cases i <;> simp [hes, hps]
  · fin_cases i <;> fin_cases j <;>
      simp [mul_sub, sub_mul, hee, hep, hpe, hpp.isIdempotentElem.eq]
  · fin_cases i
    · simpa using h.tau_ne_zero
    · simpa using htp
    · simp [h.tr_one, sub_ne_zero, Ne.symm htp']

/-- **Twenty-seven independent elements.** Three orthogonal projections of the second relative
commutant of an irreducible tower give twenty-seven independent elements of the fourth. -/
theorem exists_linearIndependent_of_threeProjections
    (hirr : ∀ z ∈ relativeCommutant (T 0) (T 1), ∃ c : ℂ, z = c • 1) {a : Fin 3 → B}
    (ha : ∀ i, a i ∈ relativeCommutant (T 0) (T 2)) (has : ∀ i, star (a i) = a i)
    (haa : ∀ i j, a i * a j = if i = j then a i else 0) (hat : ∀ i, tr (a i) ≠ 0) :
    ∃ v : Fin 27 → B, (∀ i, v i ∈ relativeCommutant (T 0) (T 4)) ∧ LinearIndependent ℂ v := by
  have ha2 : ∀ i, a i ∈ T 2 := fun i => (mem_relativeCommutant_iff.1 (ha i)).1
  have hE1 : ∀ i, e 2 * a i * e 2 = tr (a i) • e 2 := fun i => by
    obtain ⟨c, hc⟩ := hirr _ (cexp_mem_relativeCommutant h zero_le_one (ha i))
    have h1 := congrArg tr hc
    rw [tr_cexp h (ha2 i), map_smul, h.tr_one, smul_eq_mul, mul_one] at h1
    rw [e_mul_mul_e_eq_cexp h (ha2 i), hc, smul_mul_assoc, one_mul, h1]
  let u : Fin 3 → Fin 3 → B := fun i r => a i * e 2 * a r
  have hu : ∀ i r, u i r ∈ T 3 := fun i r =>
    mul_mem (mul_mem (h.mono 2 (ha2 i)) (h.e_mem 1)) (h.mono 2 (ha2 r))
  have hucom : ∀ i r, u i r ∈ relativeCommutant (T 0) (T 4) := fun i r =>
    mul_mem (mul_mem (relativeCommutant_le_of_le h (by norm_num) (ha i))
      (mem_relativeCommutant_iff.2 ⟨h.e_mem_of_le (by norm_num), fun s hs =>
        (h.e_commute 1 (h.mono 0 hs)).symm⟩))
      (relativeCommutant_le_of_le h (by norm_num) (ha r))
  have hEu : ∀ i r i' r', cexp T tr 2 (star (u i r) * u i' r') =
      if i = i' ∧ r = r' then (tr (a i) * tr (e 1)) • a r else 0 := fun i r i' r' => by
    have hprod : star (u i r) * u i' r' = a r * (e 2 * (a i * a i') * e 2) * a r' := by
      simp only [u, star_mul, has, h.star_e 1, mul_assoc]
    have hzero : cexp T tr 2 (0 : B) = 0 :=
      cexp_eq h (zero_mem _) (zero_mem _) fun z _ => rfl
    rw [hprod, haa]
    by_cases hi : i = i'
    · subst hi
      rw [if_pos rfl, hE1, mul_smul_comm, smul_mul_assoc, cexp_smul h _ (hu r r'),
        cexp_mul_e_mul h (ha2 r) (ha2 r'), haa]
      by_cases hr : r = r'
      · subst hr
        simp [smul_smul]
      · simp [hr]
    · simp [hi, hzero]
  let W : Fin 3 × Fin 3 × Fin 3 → B := fun p => u p.1 p.2.1 * e 3 * star (u p.2.2 p.2.1)
  have hW : ∀ p q, tr (star (W p) * W q) = if p = q then
      tr (a p.1) * tr (e 1) * (tr (e 1) * (tr (a p.2.2) * tr (e 1) * tr (a p.2.1))) else 0 := by
    rintro ⟨i, r, k⟩ ⟨i', r', k'⟩
    have hprod : star (W (i, r, k)) * W (i', r', k') =
        u k r * (e 3 * (star (u i r) * u i' r') * e 3) * star (u k' r') := by
      simp only [W, star_mul, star_star, h.star_e 2, mul_assoc]
    rw [hprod, e_mul_mul_e_eq_cexp h (mul_mem (star_mem (hu i r)) (hu i' r')), hEu]
    by_cases hir : i = i' ∧ r = r'
    · obtain ⟨rfl, rfl⟩ := hir
      rw [if_pos ⟨rfl, rfl⟩, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul,
        ← mul_assoc (u k r), show u k r * a r = u k r by
          simp only [u, mul_assoc, haa, if_pos],
        h.tr_mul_comm 4 (u k r * e 3) (mul_mem (h.mono 3 (hu k r)) (h.e_mem 2)) _
          (star_mem (h.mono 3 (hu k' r))), ← mul_assoc,
        h.markov 2 _ (mul_mem (star_mem (hu k' r)) (hu k r)),
        ← tr_cexp h (mul_mem (star_mem (hu k' r)) (hu k r)), hEu]
      by_cases hk : k' = k
      · subst hk
        simp
      · simp [hk, Ne.symm hk]
    · rw [if_neg hir, zero_mul, mul_zero, zero_mul, map_zero, if_neg]
      intro hc
      exact hir ⟨(Prod.ext_iff.1 hc).1, (Prod.ext_iff.1 (Prod.ext_iff.1 hc).2).1⟩
  have hind : LinearIndependent ℂ W := by
    refine Fintype.linearIndependent_iff.2 fun g hg p => ?_
    have := congrArg (fun w => tr (star (W p) * w)) hg
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, hW, mul_zero,
      map_zero, mul_ite, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero (mul_ne_zero (hat _) h.tau_ne_zero)
      (mul_ne_zero h.tau_ne_zero (mul_ne_zero (mul_ne_zero (hat _) h.tau_ne_zero) (hat _))))
  let E := (Fintype.equivFinOfCardEq (α := Fin 3 × Fin 3 × Fin 3) (by simp :
    Fintype.card (Fin 3 × Fin 3 × Fin 3) = 27)).symm
  exact ⟨W ∘ E, fun i => mul_mem (mul_mem (hucom _ _)
      (e_mem_relativeCommutant h (Nat.zero_le 2) le_rfl))
    (star_mem (hucom _ _)), hind.comp E E.injective⟩

end FarTopology.Subfactor
