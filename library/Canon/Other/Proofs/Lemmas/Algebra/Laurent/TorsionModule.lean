import Canon.Other.Proofs.Lemmas.KnotPolynomial.ModuleOrderRational
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.AdjoinRoot

/-!
# Torsion modules over rational Laurent polynomials, and their coefficient rings

A finitely generated module over `ℚ[T;T⁻¹]` on which `T - 1` is surjective is killed by a monic
palindromic polynomial that vanishes neither at `0` nor at `1`, and is finite-dimensional. For
such a polynomial `G` the ring `ℚ[X]/G` is a quotient of `ℚ[T;T⁻¹]` with an involution inverting
the variable, and the top coefficient is a functional whose pairing is perfect.
-/

noncomputable section

open scoped LaurentPolynomial
open Polynomial

namespace Canon

namespace LaurentTorsion

/-- Reversing twice a polynomial with nonzero constant term gives it back. -/
lemma reverse_reverse {R : Type*} [Semiring R] {p : R[X]} (h : p.coeff 0 ≠ 0) :
    p.reverse.reverse = p := by
  have ht : p.natTrailingDegree = 0 := natTrailingDegree_eq_zero.2 (Or.inr h)
  ext n
  rw [coeff_reverse, coeff_reverse, reverse_natDegree, ht, Nat.sub_zero, revAt_invol]

variable {M : Type*} [AddCommGroup M] [Module ℚ[T;T⁻¹] M] [Module.Finite ℚ[T;T⁻¹] M]

/-- A finitely generated module on which `T - 1` is surjective is killed by a monic palindromic
polynomial that vanishes neither at `0` nor at `1`. -/
theorem exists_palindromic_smul_eq_zero
    (h : Function.Surjective fun m : M => (LaurentPolynomial.T 1 - 1 : ℚ[T;T⁻¹]) • m) :
    ∃ G : ℚ[X], G.Monic ∧ G.reverse = G ∧ G.coeff 0 ≠ 0 ∧ G.eval 1 ≠ 0 ∧
      ∀ m : M, toLaurent G • m = 0 := by
  obtain ⟨d, hd, hdvd⟩ := exists_mem_fittingIdeal_dvd_sub_one h
  have hd1 : LaurentPolynomial.eval₂ (RingHom.id ℚ) (1 : ℚˣ) d = 1 := by
    obtain ⟨e, he⟩ := hdvd
    refine sub_eq_zero.1 ?_
    simpa [map_sub] using congrArg (LaurentPolynomial.eval₂ (RingHom.id ℚ) (1 : ℚˣ)) he
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow d
  have hp1 : p.eval 1 = 1 := by
    have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℚ) (1 : ℚˣ)) hp
    simpa [LaurentPolynomial.eval₂_toLaurent, hd1, eval₂_at_one] using this
  have hp0 : p ≠ 0 := fun h0 => by simp [h0] at hp1
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  rw [map_zero, sub_zero] at hpq hq
  rw [X_dvd_iff] at hq
  have hq1 : q.eval 1 = 1 := by
    rw [hpq] at hp1
    simpa using hp1
  have hqM : ∀ m : M, toLaurent q • m = 0 := fun m => by
    have e : toLaurent q * LaurentPolynomial.T (p.rootMultiplicity 0 : ℤ) =
        d * LaurentPolynomial.T n := by
      rw [← hp]
      conv_rhs => rw [hpq]
      rw [map_mul, map_pow, toLaurent_X, LaurentPolynomial.T_pow, mul_one, mul_comm]
    refine (LaurentPolynomial.isUnit_T (R := ℚ) (p.rootMultiplicity 0 : ℤ)).smul_eq_zero.1 ?_
    rw [smul_smul, mul_comm, e, mul_comm, mul_smul, smul_eq_zero_of_mem_fittingIdeal hd, smul_zero]
  have hrev1 : q.reverse.eval 1 = 1 := by
    let : Invertible (1 : ℚ) := invertibleOne
    have := eval₂_reverse_mul_pow (RingHom.id ℚ) 1 q
    simpa [eval₂_at_one, hq1] using this
  have hne : q * q.reverse ≠ 0 := mul_ne_zero (fun h0 => hq (by simp [h0]))
    (fun h0 => by simp [h0] at hrev1)
  refine ⟨C (q * q.reverse).leadingCoeff⁻¹ * (q * q.reverse), ?_, ?_, ?_, ?_, fun m => ?_⟩
  · rw [mul_comm]; exact monic_mul_leadingCoeff_inv hne
  · rw [reverse_mul_of_domain, reverse_mul_of_domain, reverse_reverse hq, reverse_C,
      mul_comm q.reverse]
  · rw [coeff_C_mul, mul_coeff_zero, coeff_zero_reverse]
    exact mul_ne_zero (inv_ne_zero (leadingCoeff_ne_zero.2 hne))
      (mul_ne_zero hq (leadingCoeff_ne_zero.2 fun h0 => hq (by simp [h0])))
  · simp only [eval_mul, eval_C, hq1, hrev1, mul_one]
    exact inv_ne_zero (leadingCoeff_ne_zero.2 hne)
  · rw [map_mul, map_mul, mul_comm (toLaurent q), ← mul_assoc, mul_smul, hqM, smul_zero]

end LaurentTorsion

namespace LaurentQuotient

variable {G : ℚ[X]}

/-- The root of a polynomial with nonzero constant term is a unit. -/
lemma isUnit_root (h0 : G.coeff 0 ≠ 0) : IsUnit (AdjoinRoot.root G) := by
  refine IsUnit.of_mul_eq_one (AdjoinRoot.mk G (-(C (G.coeff 0)⁻¹ * G.divX))) ?_
  rw [AdjoinRoot.root, ← map_mul, ← map_one (AdjoinRoot.mk G), AdjoinRoot.mk_eq_mk]
  refine ⟨-C (G.coeff 0)⁻¹, ?_⟩
  have hC : C (G.coeff 0)⁻¹ * C (G.coeff 0) = (1 : ℚ[X]) := by
    rw [← map_mul, inv_mul_cancel₀ h0, map_one]
  conv_rhs => arg 1; rw [← X_mul_divX_add G]
  linear_combination hC

/-- The root as a unit. -/
def rootUnit (h0 : G.coeff 0 ≠ 0) : (AdjoinRoot G)ˣ := (isUnit_root h0).unit

/-- Rational Laurent polynomials read in `ℚ[X]/G`, the variable going to the root. -/
def ofLaurent (h0 : G.coeff 0 ≠ 0) : ℚ[T;T⁻¹] →+* AdjoinRoot G :=
  LaurentPolynomial.eval₂ (AdjoinRoot.of G) (rootUnit h0)

lemma ofLaurent_toLaurent (h0 : G.coeff 0 ≠ 0) (p : ℚ[X]) :
    ofLaurent h0 (toLaurent p) = AdjoinRoot.mk G p := by
  rw [ofLaurent, LaurentPolynomial.eval₂_toLaurent]
  exact AdjoinRoot.aeval_eq p

lemma ofLaurent_T (h0 : G.coeff 0 ≠ 0) (n : ℤ) :
    ofLaurent h0 (LaurentPolynomial.T n) = ((rootUnit h0 ^ n : (AdjoinRoot G)ˣ) : AdjoinRoot G) :=
  LaurentPolynomial.eval₂_T _ _ n

lemma ofLaurent_surjective (h0 : G.coeff 0 ≠ 0) : Function.Surjective (ofLaurent h0) := by
  intro a
  induction a using AdjoinRoot.induction_on with
  | _ p => exact ⟨toLaurent p, ofLaurent_toLaurent h0 p⟩

/-- The Laurent polynomials that vanish in `ℚ[X]/G` are the multiples of `G`. -/
lemma ker_ofLaurent (h0 : G.coeff 0 ≠ 0) :
    RingHom.ker (ofLaurent h0) = Ideal.span {toLaurent G} := by
  refine le_antisymm (fun r hr => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
  · obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow r
    have hdvd : G ∣ p := by
      rw [← AdjoinRoot.mk_eq_zero, ← ofLaurent_toLaurent h0, hp, map_mul,
        RingHom.mem_ker.1 hr, zero_mul]
    rw [Ideal.mem_span_singleton]
    have := map_dvd toLaurent hdvd
    rw [hp] at this
    exact (LaurentPolynomial.isUnit_T _).dvd_mul_right.1 this
  · rw [RingHom.mem_ker, ofLaurent_toLaurent, AdjoinRoot.mk_self]

/-- The coefficient of highest degree of the reduced representative. -/
def topCoeff (hG : G.Monic) : AdjoinRoot G →ₗ[ℚ] ℚ :=
  (lcoeff ℚ (G.natDegree - 1)).comp (AdjoinRoot.modByMonicHom hG)

/-- The pairing by the top coefficient has no kernel. -/
lemma exists_topCoeff_mul_ne_zero (hG : G.Monic) {a : AdjoinRoot G} (ha : a ≠ 0) :
    ∃ b, topCoeff hG (a * b) ≠ 0 := by
  set q := AdjoinRoot.modByMonicHom hG a with hq
  have haq : AdjoinRoot.mk G q = a := AdjoinRoot.mk_leftInverse hG a
  have hq0 : q ≠ 0 := fun h => ha (by rw [← haq, h, map_zero])
  have hG1 : G ≠ 1 := fun h => ha (by
    rw [← haq, AdjoinRoot.mk_eq_zero, h]; exact one_dvd _)
  have hlt : q.natDegree < G.natDegree := by
    induction a using AdjoinRoot.induction_on with
    | _ p =>
      rw [hq, AdjoinRoot.modByMonicHom_mk]
      exact natDegree_modByMonic_lt p hG hG1
  refine ⟨AdjoinRoot.mk G (X ^ (G.natDegree - 1 - q.natDegree)), ?_⟩
  rw [← haq, ← map_mul, topCoeff, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff hG).2 ?_, lcoeff_apply]
  · conv => arg 1; arg 2; rw [show G.natDegree - 1 =
      q.natDegree + (G.natDegree - 1 - q.natDegree) by omega]
    rw [coeff_mul_X_pow]
    exact leadingCoeff_ne_zero.2 hq0
  · rw [degree_eq_natDegree (mul_ne_zero hq0 (pow_ne_zero _ X_ne_zero)),
      degree_eq_natDegree hG.ne_zero, Nat.cast_lt, natDegree_mul hq0 (pow_ne_zero _ X_ne_zero),
      natDegree_X_pow]
    omega

/-- The root of a palindromic polynomial may be replaced by its inverse. -/
lemma eval₂_inv_rootUnit (h0 : G.coeff 0 ≠ 0) (hrev : G.reverse = G) :
    G.eval₂ (algebraMap ℚ (AdjoinRoot G)) ((rootUnit h0)⁻¹ : (AdjoinRoot G)ˣ) = 0 := by
  let : Invertible ((rootUnit h0 : (AdjoinRoot G)ˣ) : AdjoinRoot G) := (rootUnit h0).invertible
  have h := eval₂_reverse_mul_pow (algebraMap ℚ (AdjoinRoot G))
    ((rootUnit h0 : (AdjoinRoot G)ˣ) : AdjoinRoot G) G
  rw [hrev, show eval₂ (algebraMap ℚ (AdjoinRoot G))
      ((rootUnit h0 : (AdjoinRoot G)ˣ) : AdjoinRoot G)
    G = 0 from AdjoinRoot.eval₂_root G, invOf_units] at h
  exact ((rootUnit h0).isUnit.pow _).mul_left_eq_zero.1 h

/-- The automorphism of `ℚ[X]/G` inverting the root, for a palindromic `G`. -/
def conjAlgHom (h0 : G.coeff 0 ≠ 0) (hrev : G.reverse = G) : AdjoinRoot G →ₐ[ℚ] AdjoinRoot G :=
  AdjoinRoot.liftAlgHom G (Algebra.ofId ℚ (AdjoinRoot G))
    (((rootUnit h0)⁻¹ : (AdjoinRoot G)ˣ) : AdjoinRoot G) (eval₂_inv_rootUnit h0 hrev)

lemma conjAlgHom_rootUnit (h0 : G.coeff 0 ≠ 0) (hrev : G.reverse = G) :
    conjAlgHom h0 hrev (rootUnit h0 : (AdjoinRoot G)ˣ) =
      (((rootUnit h0)⁻¹ : (AdjoinRoot G)ˣ) : AdjoinRoot G) :=
  AdjoinRoot.lift_root (eval₂_inv_rootUnit h0 hrev)

/-- Inverting the root is an involution. -/
lemma conjAlgHom_conjAlgHom (h0 : G.coeff 0 ≠ 0) (hrev : G.reverse = G) (a : AdjoinRoot G) :
    conjAlgHom h0 hrev (conjAlgHom h0 hrev a) = a := by
  suffices (conjAlgHom h0 hrev).comp (conjAlgHom h0 hrev) = AlgHom.id ℚ _ from
    DFunLike.congr_fun this a
  refine AdjoinRoot.algHom_ext ?_
  show conjAlgHom h0 hrev (conjAlgHom h0 hrev (rootUnit h0 : (AdjoinRoot G)ˣ)) = rootUnit h0
  rw [conjAlgHom_rootUnit]
  have h := congrArg Units.val
    (map_inv (Units.map (conjAlgHom h0 hrev : AdjoinRoot G →* AdjoinRoot G)) (rootUnit h0))
  simp only [Units.coe_map] at h
  refine h.trans ?_
  have h' : Units.map (conjAlgHom h0 hrev : AdjoinRoot G →* AdjoinRoot G) (rootUnit h0) =
      (rootUnit h0)⁻¹ := Units.ext (conjAlgHom_rootUnit h0 hrev)
  rw [h', inv_inv]

end LaurentQuotient

namespace LaurentTorsion

/-- A finitely generated module killed by a monic polynomial with nonzero constant term is
finite-dimensional. -/
theorem finite_rat {M : Type*} [AddCommGroup M] [Module ℚ[T;T⁻¹] M] [Module ℚ M]
    [IsScalarTower ℚ ℚ[T;T⁻¹] M] [Module.Finite ℚ[T;T⁻¹] M] {G : ℚ[X]} (hG : G.Monic)
    (h0 : G.coeff 0 ≠ 0) (hM : ∀ m : M, toLaurent G • m = 0) : Module.Finite ℚ M := by
  obtain ⟨n, x, hx⟩ := Module.Finite.exists_fin (R := ℚ[T;T⁻¹]) (M := M)
  let L : (Fin n → degreeLT ℚ G.natDegree) →ₗ[ℚ] M :=
    { toFun := fun f => ∑ j, toLaurent (f j : ℚ[X]) • x j
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.smul_eq_C_mul, map_mul, toLaurent_C, mul_smul,
          show (LaurentPolynomial.C c : ℚ[T;T⁻¹]) = algebraMap ℚ _ c from rfl, algebraMap_smul] }
  have : Module.Finite ℚ (degreeLT ℚ G.natDegree) :=
    Module.Finite.equiv (degreeLTEquiv ℚ G.natDegree).symm
  refine Module.Finite.of_surjective L fun y => ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ[T;T⁻¹]).1
    (hx ▸ Submodule.mem_top : y ∈ Submodule.span ℚ[T;T⁻¹] (Set.range x))
  refine ⟨fun j => ⟨AdjoinRoot.modByMonicHom hG (LaurentQuotient.ofLaurent h0 (c j)),
    mem_degreeLT.2 ?_⟩, ?_⟩
  · induction LaurentQuotient.ofLaurent h0 (c j) using AdjoinRoot.induction_on with
    | _ p =>
      rw [AdjoinRoot.modByMonicHom_mk, ← degree_eq_natDegree hG.ne_zero]
      exact degree_modByMonic_lt p hG
  · show ∑ j, toLaurent (AdjoinRoot.modByMonicHom hG (LaurentQuotient.ofLaurent h0 (c j))) • x j =
      ∑ j, c j • x j
    refine Finset.sum_congr rfl fun j _ => sub_eq_zero.1 ?_
    have hmem : toLaurent (AdjoinRoot.modByMonicHom hG (LaurentQuotient.ofLaurent h0 (c j))) -
        c j ∈ Ideal.span {toLaurent G} := by
      rw [← LaurentQuotient.ker_ofLaurent h0, RingHom.mem_ker, map_sub,
        LaurentQuotient.ofLaurent_toLaurent, AdjoinRoot.mk_leftInverse hG, sub_self]
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hmem
    rw [← sub_smul, ← hw, mul_smul, hM, smul_zero]

end LaurentTorsion

end Canon

end
