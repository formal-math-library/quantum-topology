/-
Monomials modulo the left ideal of a baby Verma module.
-/
import Canon.Lemmas.QuantumGroup.DCK.BracketWeight
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationComul
import Canon.Lemmas.QuantumGroup.DCK.VermaIdeal
import Canon.Lemmas.QuantumInvariant.SingularFactor

/-!
# Monomials modulo the left ideal of a baby Verma module

A monomial of the specialised form lies in the left ideal of a baby Verma module, or it is a
monomial in the `F_β` with exponents below `l` times an element of the torus; then it is a multiple
of the monomial without the torus element, modulo the left ideal.

## Main results

* `QuantumGroup.Uq.counitSpec_posRootVector`: the counit of a root vector is zero.
* `QuantumGroup.Uq.counitSpec_specMonomial`: so is that of a monomial in them other than `1`.
* `QuantumGroup.Uq.specMonomial_mem_or_sub_smul_mem_vermaIdeal`
-/

noncomputable section

open Finsupp

namespace QuantumGroup

namespace Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}
  {l : ℕ} {w : List I}

/-- The counit of a root vector is zero. -/
theorem counitSpec_posRootVector (hC : C.IsFiniteType) (hg : IsGoodValue C ζ) (r : Fin w.length) :
    counitSpec k C ζ (deConciniKacSpecialization.posRootVector k C ζ w r) = 0 := by
  obtain ⟨x, hx, hx'⟩ := (specRootVector_eq hg hC w r).1
  have h := monoInc_mem_gradedPart (k := RatFunc k) (q := genericParameter k) hC
    genericParameter_not_root w (Pi.single r 1)
  rw [CartanDatum.wordWeight_apply, Finset.sum_eq_single r (fun s _ hs ↦ by simp [hs])
    (fun h ↦ absurd (Finset.mem_univ r) h), Pi.single_eq_same, OrderedMonomial.monoInc_single,
    one_smul] at h
  rw [← hx', counitSpec_mk, counitLocal_eq x (s := 0), map_zero]
  refine counit_eq_zero_of_mem_gradedPart (C.wordRoot_ne_zero w r) ?_
  rw [hx, (rootVector_eq_foldr_braid hC genericParameter_not_root w r).1]
  exact h

/-- A monomial is one without `E_β` times a monomial in the `E_β`. -/
theorem specMonomial_mul_pos (hC : C.IsFiniteType) (hg : IsGoodValue C ζ)
    (hw : C.IsLongestWord w) (a c : Fin w.length → ℕ) (μ : I →₀ ℤ) :
    specMonomial hC hg hw (a, μ, 0) * specMonomial hC hg hw (0, 0, c) =
      specMonomial hC hg hw (a, μ, c) := by
  rw [specMonomial_eq_mul hC hg hw, specMonomial_eq_mul hC hg hw 0 c,
    specMonomial_eq_mul hC hg hw a c,
    List.prod_eq_one (l := List.ofFn fun s => _ ^ (0 : Fin w.length → ℕ) s) (by simp), mul_one,
    map_one, one_mul, ← specHom_K hg 0, K_zero, map_one, one_mul]

/-- The counit kills the monomials in the `E_β` other than `1`. -/
theorem counitSpec_specMonomial (hC : C.IsFiniteType) (hg : IsGoodValue C ζ)
    (hw : C.IsLongestWord w) {c : Fin w.length → ℕ} (hc : c ≠ 0) :
    counitSpec k C ζ (specMonomial hC hg hw (0, 0, c)) = 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hc
  rw [specMonomial_eq_mul hC hg hw, map_mul, map_list_prod (counitSpec k C ζ) (List.ofFn _)]
  refine mul_eq_zero_of_right _ (List.prod_eq_zero ?_)
  rw [List.map_ofFn, List.mem_ofFn]
  exact ⟨r, by rw [Function.comp_apply, map_pow, counitSpec_posRootVector hC hg, zero_pow hr]⟩

omit [Fintype I] in
/-- An element of the subalgebra of the `E_i` is its counit modulo the left ideal. -/
theorem sub_counitSpec_mem_vermaIdeal (χ : (I →₀ ℤ) → k) {y : deConciniKacSpecialization k C ζ}
    (hy : y ∈ Algebra.adjoin k (Set.range (deConciniKacSpecialization.E k C ζ))) :
    y - algebraMap k _ (counitSpec k C ζ y) ∈ vermaIdeal C ζ w l χ := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [counitSpec_E, map_zero, sub_zero]
    exact Ideal.subset_span (.inl (.inl ⟨i, rfl⟩))
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hy hz
  | mul y z _ _ hy hz =>
    have h := add_mem (Ideal.mul_mem_left _ y hz)
      (Ideal.mul_mem_left _ (algebraMap k _ (counitSpec k C ζ z)) hy)
    rwa [mul_sub, mul_sub, Algebra.commutes _ y, sub_add_sub_cancel, ← map_mul, mul_comm,
      ← map_mul] at h

/-- **Monomials modulo the left ideal** of a baby Verma module. -/
theorem specMonomial_mem_or_sub_smul_mem_vermaIdeal (hC : C.IsFiniteType) (hg : IsGoodValue C ζ)
    (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
    (hw : C.IsLongestWord w) (χ : (I →₀ ℤ) → k)
    (p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
    specMonomial hC hg hw p ∈ vermaIdeal C ζ w l χ ∨ p.2.2 = 0 ∧ (∀ r, p.1 r < l) ∧
      specMonomial hC hg hw p - χ p.2.1 • specMonomial hC hg hw (p.1, 0, 0) ∈
        vermaIdeal C ζ w l χ := by
  obtain ⟨a, μ, c⟩ := p
  by_cases hc : c = 0
  · subst hc
    by_cases ha : ∀ r, a r < l
    · refine .inr ⟨rfl, ha, ?_⟩
      have e (ν) := specMonomial_eq_mul hC hg hw a 0 ν
      simp only [Pi.zero_apply, pow_zero, List.ofFn_const, List.prod_replicate, one_pow, mul_one]
        at e
      rw [e, e, ← specHom_K hg 0, K_zero, map_one, mul_one, Algebra.smul_def, Algebra.commutes,
        ← mul_sub]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (.inl (.inr ⟨μ, rfl⟩)))
    · push Not at ha
      obtain ⟨r, hr⟩ := ha
      refine .inl ?_
      obtain ⟨b, hb⟩ := exists_basis_specMonomial hC hg hw
      have : NeZero l := ⟨(zero_lt_one.trans hl).ne'⟩
      have hle : (Pi.single r l : Fin w.length → ℕ) + (a - Pi.single r l) = a := funext fun s ↦ by
        rcases eq_or_ne s r with rfl | h
        · simpa using add_tsub_cancel_of_le hr
        · simp [h]
      have h := (isCentralLattice_specMonomial hC hl hodd hd hζ hg hw b hb).mul_nsmul
        (Pi.single r 1, 0, 0) (a - Pi.single r l, μ, 0)
      rw [Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one,
        Prod.mk_add_mk, Prod.mk_add_mk, zero_add, zero_add, hle, hb] at h
      rw [← h, specMonomial_single_neg hC hg hw]
      refine Ideal.mul_mem_left _ _ ?_
      obtain ⟨c, hc, e⟩ := exists_negRootVector_eq_smul hC hg w r
      have hr : deConciniKacSpecialization.negRootVector k C ζ w r ^ l ∈ vermaIdeal C ζ w l χ :=
        Ideal.subset_span (.inr ⟨r, rfl⟩)
      rw [e, smul_pow] at hr
      have := Submodule.smul_of_tower_mem _ (c ^ l)⁻¹ hr
      rwa [inv_smul_smul₀ (pow_ne_zero l hc)] at this
  · refine .inl ?_
    have h := sub_counitSpec_mem_vermaIdeal (w := w) (l := l) χ ((SetLike.ext_iff.mp
      (adjoin_E_eq_span_specMonomial hC hg hw) _).mpr (Submodule.subset_span ⟨c, rfl⟩))
    rw [counitSpec_specMonomial hC hg hw hc, map_zero, sub_zero] at h
    rw [← specMonomial_mul_pos]
    exact Ideal.mul_mem_left _ _ h

end Uq

end QuantumGroup

end
