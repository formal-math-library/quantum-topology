import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Existence
import Canon.Lemmas.QuantumGroup.LusztigPBW.Integral

/-!
# The canonical basis and the PBW monomials are in bijection

In finite type each member `b` of the canonical basis is congruent to one PBW monomial of a
longest word modulo the `q ℤ[q]`-span of these monomials.  Both families are orthonormal at
`q = 0` and span `f`, so the assignment is a bijection.

## Main results

* `QuantumGroup.LusztigAlgebraB.exists_equiv_pbwMonomials`: the bijection.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

open Crystal

variable {I : Type*} {C : CartanDatum I}

/-- A member of the `q ℤ[q]`-span of a family pairs to a value in `q A₀` with every vector that
pairs regularly at `q = 0` with the family. -/
theorem evalZero_form_eq_zero_of_mem_span_X_smul {P : Set (LusztigAlgebraB C)}
    {y : LusztigAlgebraB C} (hy : ∀ p ∈ P, form C p y ∈ regularAtZero) {x : LusztigAlgebraB C}
    (hx : x ∈ Submodule.span (Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)})
      ((fun z => (RatFunc.X : RatFunc ℚ) • z) '' P)) :
    form C x y ∈ regularAtZero ∧ evalZero (form C x y) = 0 := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, hp, rfl⟩ := hz
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact ⟨mul_mem X_mem_regularAtZero (hy p hp), evalZero_X_mul (hy p hp)⟩
  | zero => simp
  | add z z' _ _ hz hz' =>
    rw [map_add, LinearMap.add_apply]
    refine ⟨add_mem hz.1 hz'.1, ?_⟩
    rw [evalZero_add hz.1 hz'.1, hz.2, hz'.2, add_zero]
  | smul a z _ hz =>
    have ha : (a : RatFunc ℚ) ∈ regularAtZero := by
      obtain ⟨a, ha⟩ := a
      show a ∈ regularAtZero
      induction ha using Algebra.adjoin_induction with
      | mem u hu =>
        rw [Set.mem_singleton_iff.1 hu]
        exact X_mem_regularAtZero
      | algebraMap r => simp
      | add u v _ _ hu hv => exact add_mem hu hv
      | mul u v _ _ hu hv => exact mul_mem hu hv
    rw [Subalgebra.smul_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact ⟨mul_mem ha hz.1, by rw [evalZero_mul ha hz.1, hz.2, mul_zero]⟩

variable [Fintype I]

/-- **The canonical basis and the PBW monomials of a longest word.**  In finite type there is a
bijection from the canonical basis onto the PBW monomials of a longest word that sends each
member to a monomial congruent to it modulo the `q ℤ[q]`-span of the monomials. -/
theorem exists_equiv_pbwMonomials (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w) :
    ∃ e : canonicalBasis C ≃ pbwMonomials C w, ∀ b : canonicalBasis C,
      (b : LusztigAlgebraB C) - e b ∈
        Submodule.span (Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)})
          ((fun x => (RatFunc.X : RatFunc ℚ) • x) '' pbwMonomials C w) := by
  classical
  have h := IntegrableModule.RootForm.loopOutput C
  have hf := globalInv C
  rw [canonicalBasis_eq_globalBasis h hf]
  set P := pbwMonomials C w
  set M := Submodule.span (Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)})
    ((fun x => (RatFunc.X : RatFunc ℚ) • x) '' P)
  have hP : ∀ p ∈ P, ∀ p' ∈ P, form C p p' ∈ regularAtZero ∧
      evalZero (form C p p') = if p = p' then 1 else 0 := by
    intro p hp p' hp'
    by_cases hpp : p = p'
    · subst hpp
      have h1 := evalZero_form_self_of_mem_pbwMonomials hC hw.1 hp
      exact ⟨mem_regularAtZero_of_evalZero_eq_one h1, by rw [if_pos rfl, h1]⟩
    · rw [form_eq_zero_of_mem_pbwMonomials hC hw.1 hp hp' hpp, if_neg hpp]
      exact ⟨zero_mem _, evalZero_zero⟩
  choose f hfP hfM using fun b : globalBasis C =>
    exists_pbwMonomial_sub_mem_of_mem_globalBasis hC hw b.2
  -- the pairings at `q = 0` of the members with the monomials
  have hbp : ∀ (b : globalBasis C), ∀ p ∈ P, form C (b : LusztigAlgebraB C) p ∈ regularAtZero ∧
      evalZero (form C (b : LusztigAlgebraB C) p) = if f b = p then 1 else 0 := by
    intro b p hp
    have h1 := evalZero_form_eq_zero_of_mem_span_X_smul (fun p' hp' => (hP p' hp' p hp).1) (hfM b)
    have h2 := hP (f b) (hfP b) p hp
    rw [← sub_add_cancel (b : LusztigAlgebraB C) (f b), map_add, LinearMap.add_apply]
    refine ⟨add_mem h1.1 h2.1, ?_⟩
    rw [evalZero_add h1.1 h2.1, h1.2, h2.2, zero_add]
  have hinj : Function.Injective fun b : globalBasis C => (⟨f b, hfP b⟩ : P) := by
    intro b b' hbb
    have heq : f b = f b' := congrArg Subtype.val hbb
    by_contra hne
    have h1 := evalZero_form_eq_zero_of_mem_span_X_smul (y := (b' : LusztigAlgebraB C))
      (fun p hp => by rw [form_symm]; exact (hbp b' p hp).1) (hfM b)
    have h2 := hbp b' (f b) (hfP b)
    rw [if_pos heq.symm, form_symm] at h2
    have h3 := evalZero_form_of_mem_globalBasis h hf b.2 b'.2
    rw [if_neg fun hc => hne (Subtype.ext hc), ← sub_add_cancel (b : LusztigAlgebraB C) (f b),
      map_add, LinearMap.add_apply, evalZero_add h1.1 h2.1, h1.2, h2.2, zero_add] at h3
    exact one_ne_zero h3
  have hsurj : Function.Surjective fun b : globalBasis C => (⟨f b, hfP b⟩ : P) := by
    rintro ⟨p, hp⟩
    by_contra hne
    push Not at hne
    have hp' : ∀ b : globalBasis C, f b ≠ p := fun b hb => hne b (Subtype.ext hb)
    let v : Option (globalBasis C) → LusztigAlgebraB C := fun o => o.elim p Subtype.val
    have hli : LinearIndependent (RatFunc ℚ) v := by
      refine Crystal.linearIndependent_of_evalZero_bilin (form C) v ?_ ?_ ?_
      · rintro (_ | b) (_ | b')
        · exact (hP p hp p hp).1
        · exact form_symm C p b' ▸ (hbp b' p hp).1
        · exact (hbp b p hp).1
        · exact h.form_mem_regularAtZero b.2.2.1 b'.2.2.1
      · rintro (_ | b) (_ | b') hne'
        · exact absurd rfl hne'
        · show evalZero (form C p b') = 0
          rw [form_symm, (hbp b' p hp).2, if_neg (hp' b')]
        · exact ((hbp b p hp).2).trans (if_neg (hp' b))
        · exact (evalZero_form_of_mem_globalBasis h hf b.2 b'.2).trans
            (if_neg fun hc => hne' (congrArg some (Subtype.ext hc)))
      · rintro (_ | b)
        · exact ((hP p hp p hp).2).trans (if_pos rfl)
        · exact (evalZero_form_of_mem_globalBasis h hf b.2 b.2).trans (if_pos rfl)
    refine hli.notMem_span_image (s := Set.range some) (x := none) (by simp) ?_
    have himg : v '' Set.range some = globalBasis C := by
      rw [← Set.range_comp]
      exact Subtype.range_coe
    rw [himg, (global_basis_of_globalInv h (toSubmodule_rationalForm_le_iSup C) hf).2.2.2.2.2]
    exact Submodule.mem_top
  exact ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun b => hfM b⟩

end LusztigAlgebraB

end QuantumGroup
