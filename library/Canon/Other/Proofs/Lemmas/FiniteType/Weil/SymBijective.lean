import Canon.Other.Proofs.Lemmas.FiniteType.Weil.SymInjective
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The Poincaré–Birkhoff–Witt isomorphism

Symmetrisation takes a product of variables to the mean of the products of generators in all
orders, and every element of the enveloping algebra is a symmetrised polynomial.

## Main results

* `Canon.FiniteType.Weil.MetrisedConstants.factorial_nsmul_sym_prod_X`: the mean over all orders.
* `Canon.FiniteType.Weil.MetrisedConstants.exists_sym_eq_prod`: a product of generators is the
  symmetrisation of a polynomial with coefficients in any subalgebra that has the structure
  constants.
* `Canon.FiniteType.Weil.MetrisedConstants.sym_bijective`: the isomorphism.
-/

noncomputable section

namespace Canon.FiniteType.Weil.MetrisedConstants

open MvPolynomial

variable {R β : Type*} [CommRing R] [Algebra ℚ R] [Fintype β] [DecidableEq β]
  (g : MetrisedConstants R β)

omit [DecidableEq β] in
/-- Symmetrisation on a monomial. -/
theorem sym_monomial (m : β →₀ ℕ) (r : R) :
    g.sym (monomial m r) = g.symLevel m.degree (monomial m r) := by
  rw [← mul_one r, ← smul_eq_mul, ← smul_monomial, map_smul, map_smul, sym]
  simpa using congrArg (r • ·) ((basisMonomials β R).constr_basis R
    (fun m ↦ g.symLevel m.degree (monomial m 1)) m)

omit [Algebra ℚ R] [Fintype β] [DecidableEq β] in
/-- A product of variables is a monomial. -/
theorem prod_X_eq_monomial {k : ℕ} (a : Fin k → β) :
    ∏ i, (X (a i) : MvPolynomial β R) = monomial (∑ i, Finsupp.single (a i) 1) 1 :=
  (monomial_sum_one _ _).symm

omit [DecidableEq β] in
/-- Symmetrisation of a product of variables is the corresponding level. -/
theorem sym_prod_X {k : ℕ} (a : Fin k → β) :
    g.sym (∏ i, X (a i)) = g.symLevel k (∏ i, X (a i)) := by
  rw [prod_X_eq_monomial, sym_monomial]
  congr
  simp [map_sum]

omit [Algebra ℚ R] [Fintype β] in
/-- The partial derivative of a product of variables. -/
theorem pderiv_prod_X {k : ℕ} (a : Fin (k + 1) → β) (b : β) :
    pderiv b (∏ i, X (a i) : MvPolynomial β R) =
      ∑ i, (if a i = b then 1 else 0) * ∏ p : Fin k, X (a (Equiv.swap 0 i p.succ)) := by
  have hi : ∀ i, (∑ q, Finsupp.single (a q) 1 : β →₀ ℕ) - Finsupp.single (a i) 1 =
      ∑ p : Fin k, Finsupp.single (a (Equiv.swap 0 i p.succ)) 1 := fun i ↦ by
    rw [← Equiv.sum_comp (Equiv.swap 0 i), Fin.sum_univ_succ, Equiv.swap_apply_left,
      add_tsub_cancel_left]
  simp only [prod_X_eq_monomial, pderiv_monomial, one_mul, ite_mul, zero_mul]
  rw [Finsupp.finsetSum_apply, Nat.cast_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · subst h
    rw [hi]
    simp
  · simp [Finsupp.single_eq_of_ne (Ne.symm h)]

/-- Symmetrisation of a product of variables, times the number of orders, is the sum of the
products of generators in all orders. -/
theorem factorial_nsmul_sym_prod_X : ∀ {k : ℕ} (a : Fin k → β),
    (k.factorial : R) • g.sym (∏ i, X (a i)) =
      ∑ σ : Equiv.Perm (Fin k), (List.ofFn fun p ↦ g.gen (a (σ p))).prod
  | 0, a => by
    rw [sym_prod_X]
    simp [symLevel]
  | k + 1, a => by
    have ih : ∀ i, (k.factorial : R) •
        g.symLevel k (∏ p : Fin k, X (a (Equiv.swap 0 i p.succ))) =
          ∑ σ : Equiv.Perm (Fin k),
            (List.ofFn fun p ↦ g.gen (a (Equiv.swap 0 i (σ p).succ))).prod := fun i ↦ by
      rw [← sym_prod_X g fun p ↦ a (Equiv.swap 0 i p.succ)]
      exact factorial_nsmul_sym_prod_X fun p ↦ a (Equiv.swap 0 i p.succ)
    have hc : ((k + 1).factorial : R) * algebraMap ℚ R (1 / (k + 1)) = (k.factorial : R) := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_natCast (algebraMap ℚ R)]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    rw [sym_prod_X, symLevel, LinearMap.smul_apply, smul_smul, hc]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, pderiv_prod_X, map_sum]
    rw [Finset.sum_comm, Finset.smul_sum, ← Equiv.Perm.decomposeFin.symm.sum_comp
      fun σ : Equiv.Perm (Fin (k + 1)) ↦ (List.ofFn fun p ↦ g.gen (a (σ p))).prod,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (a i) (fun b _ hb ↦ by simp [hb.symm]) (by simp), if_pos rfl, one_mul,
      ← mul_smul_comm, ih i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [List.ofFn_succ, List.prod_cons]
    simp

omit [DecidableEq β] [Algebra ℚ R] in
/-- Products of generators. -/
abbrev wordProd (w : List β) : g.Env := (w.map g.gen).prod

/-- A product of generators is the symmetrisation of a polynomial whose coefficients lie in any
subalgebra that contains the structure constants. -/
theorem exists_sym_eq_prod (A : Subalgebra ℚ R) (hA : ∀ a b c, g.f a b c ∈ A) (w : List β) :
    ∃ q : MvPolynomial β R, (∀ m, q.coeff m ∈ A) ∧ g.sym q = g.wordProd w := by
  let S : Set g.Env := {x | ∃ q : MvPolynomial β R, (∀ m, q.coeff m ∈ A) ∧ g.sym q = x}
  have hadd : ∀ {x y}, x ∈ S → y ∈ S → x + y ∈ S := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, fun m ↦ by rw [coeff_add]; exact A.add_mem (hp m) (hq m), map_add ..⟩
  have hsmul : ∀ {r x}, r ∈ A → x ∈ S → r • x ∈ S := by
    rintro r _ hr ⟨p, hp, rfl⟩
    exact ⟨r • p, fun m ↦ by rw [coeff_smul]; exact A.mul_mem hr (hp m), map_smul ..⟩
  have hzero : (0 : g.Env) ∈ S := ⟨0, fun m ↦ by simp, map_zero _⟩
  have hsum : ∀ {ι : Type} (s : Finset ι) (x : ι → g.Env), (∀ i ∈ s, x i ∈ S) →
      ∑ i ∈ s, x i ∈ S := fun s x h ↦
    Finset.sum_induction x (· ∈ S) (fun _ _ ↦ hadd) hzero h
  suffices h : ∀ n (w : List β), w.length = n → g.wordProd w ∈ S from h _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    have hcomm : ∀ {u v : List β}, u.Perm v → ∀ pre : List β, pre.length + u.length ≤ n →
        g.wordProd (pre ++ u) - g.wordProd (pre ++ v) ∈ S := by
      intro u v huv
      induction huv with
      | nil => intro pre _; simpa using hzero
      | cons x _ IH =>
        intro pre hpre
        simpa [List.append_assoc] using IH (pre ++ [x]) (by simpa [add_assoc, add_comm 1] using
            hpre)
      | swap x y l =>
        intro pre hpre
        have e : g.wordProd (pre ++ y :: x :: l) - g.wordProd (pre ++ x :: y :: l) =
            ∑ c, g.f y x c • g.wordProd (pre ++ c :: l) := by
          simp only [wordProd, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
          rw [← mul_assoc (g.gen y), g.gen_mul_gen y x]
          simp [add_mul, mul_add, mul_assoc, Finset.sum_mul, Finset.mul_sum]
        rw [e, ← Equiv.sum_comp (Fintype.equivFin β).symm]
        refine hsum _ _ fun c _ ↦ hsmul (hA _ _ _) (ih _ ?_ _ rfl)
        simp only [List.length_cons, List.length_append] at hpre ⊢
        omega
      | trans huv' _ IH1 IH2 =>
        intro pre hpre
        have := hadd (IH1 pre hpre) (IH2 pre (by rwa [← huv'.length_eq]))
        rwa [sub_add_sub_cancel] at this
    obtain ⟨a, rfl⟩ : ∃ a : Fin n → β, List.ofFn a = w := ⟨fun i ↦ w.get (i.cast hw.symm), by
      subst hw; exact List.ofFn_get w⟩
    have hP : g.sym (∏ i, X (a i)) ∈ S := ⟨_, fun m ↦ by
      rw [prod_X_eq_monomial, coeff_monomial]
      split_ifs
      exacts [A.one_mem, A.zero_mem], rfl⟩
    have hq : algebraMap ℚ R (1 / n.factorial) * (n.factorial : R) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, one_div_mul_cancel (by positivity), map_one]
    have hsplit : g.wordProd (List.ofFn a) = g.sym (∏ i, X (a i)) +
        algebraMap ℚ R (1 / n.factorial) • ∑ σ : Equiv.Perm (Fin n),
          (g.wordProd (List.ofFn a) - g.wordProd (List.ofFn (a ∘ σ))) := by
      have hs : ∑ σ : Equiv.Perm (Fin n), g.wordProd (List.ofFn (a ∘ σ)) =
          (n.factorial : R) • g.sym (∏ i, X (a i)) := by
        rw [factorial_nsmul_sym_prod_X]
        simp [wordProd, List.map_ofFn, Function.comp_def]
      rw [Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul R, ← smul_sub, smul_smul, hq, one_smul]
      abel
    rw [hsplit]
    refine hadd hP (hsmul (A.algebraMap_mem _) (Finset.sum_induction _ (· ∈ S) (fun _ _ ↦ hadd)
      hzero fun σ _ ↦ ?_))
    simpa using hcomm (Equiv.Perm.ofFn_comp_perm σ a).symm [] (by simp)

/-- The Poincaré–Birkhoff–Witt isomorphism: symmetrisation is bijective. -/
theorem sym_bijective : Function.Bijective g.sym := by
  refine ⟨g.sym_injective, fun x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R g.EnvRel x
  let W : Submodule R g.Env := Submodule.span R (Set.range g.wordProd)
  have hW : W ≤ LinearMap.range g.sym := Submodule.span_le.2 fun _ ⟨w, hw⟩ ↦ by
    obtain ⟨q, -, hq⟩ := g.exists_sym_eq_prod ⊤ (fun _ _ _ ↦ trivial) w
    exact ⟨q, hq.trans hw⟩
  suffices h : ∀ v ∈ W, RingQuot.mkAlgHom R g.EnvRel x * v ∈ W by
    simpa using hW (h 1 (Submodule.subset_span ⟨[], rfl⟩))
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    intro v hv
    rw [AlgHom.commutes, ← Algebra.smul_def]
    exact W.smul_mem r hv
  | grade1 a =>
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w, rfl⟩ := hv
      exact Submodule.subset_span ⟨a :: w, by simp [wordProd, gen]⟩
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add]; exact W.add_mem hu hv
    | smul r v _ hv => rw [mul_smul_comm]; exact W.smul_mem r hv
  | add x y hx hy =>
    intro v hv
    rw [map_add, add_mul]
    exact W.add_mem (hx v hv) (hy v hv)
  | mul x y hx hy =>
    intro v hv
    rw [map_mul, mul_assoc]
    exact hx _ (hy v hv)

end Canon.FiniteType.Weil.MetrisedConstants
