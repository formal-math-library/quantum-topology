/-
The growth of a finitely generated algebra and its Krull dimension.
-/
import Canon.Lemmas.InvariantTheory.Restriction.KrullDimension
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.NoetherNormalization

/-!
# Growth and Krull dimension

For an ideal `I` of a polynomial ring in finitely many variables over a field, the images in the
quotient of the polynomials of total degree at most `j` have dimension bounded by a multiple of
`(j + 1) ^ d` exactly when the Krull dimension of the quotient is at most `d`. Both directions
come from a Noether normalisation.

## Main results

* `MvPolynomial.exists_finrank_map_restrictTotalDegree_le`: the bound from the dimension.
* `MvPolynomial.ringKrullDim_quotient_le_of_finrank_le`: the dimension from the bound.
-/

noncomputable section

open Module

namespace MvPolynomial

variable {k : Type*} [Field k] {σ : Type*} [Finite σ] (I : Ideal (MvPolynomial σ k))

/-- The polynomials in `s` variables of degree at most `i` in each variable have dimension
`(i + 1) ^ s`. -/
theorem finrank_restrictDegree_fin (s i : ℕ) :
    finrank k (restrictDegree (Fin s) k i) = (i + 1) ^ s := by
  have e : {t : Fin s →₀ ℕ | ∀ a, t a ≤ i} ≃ (Fin s → Fin (i + 1)) :=
    { toFun := fun t a => ⟨t.1 a, Nat.lt_succ_of_le (t.2 a)⟩
      invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm fun a => (f a : ℕ),
        fun a => Nat.le_of_lt_succ (f a).2⟩
      left_inv := fun t => Subtype.ext <| Finsupp.ext fun a => rfl
      right_inv := fun f => rfl }
  change finrank k (restrictSupport k {t : Fin s →₀ ℕ | ∀ a, t a ≤ i}) = _
  rw [finrank_eq_nat_card_basis (basisRestrictSupport k _), Nat.card_congr e]
  simp [Nat.card_eq_fintype_card]

omit [Finite σ] in
/-- A Noether normalisation of the quotient has as many variables as the dimension. -/
theorem ringKrullDim_quotient_eq {s : ℕ} (g : MvPolynomial (Fin s) k →ₐ[k] MvPolynomial σ k ⧸ I)
    (hg : Function.Injective g) (hfin : g.Finite) :
    ringKrullDim (MvPolynomial σ k ⧸ I) = s := by
  let := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin s) k) (MvPolynomial σ k ⧸ I) := hfin
  rw [ringKrullDim_eq_of_isIntegral_of_injective (R := MvPolynomial (Fin s) k) hg,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_fin]

/-- The images of the polynomials of bounded total degree grow at most like the power of the
degree given by the dimension. -/
theorem exists_finrank_map_restrictTotalDegree_le {d : ℕ}
    (hd : ringKrullDim (MvPolynomial σ k ⧸ I) ≤ d) :
    ∃ c, ∀ j, finrank k ((restrictTotalDegree σ k j).map (Ideal.Quotient.mkₐ k I).toLinearMap) ≤
      c * (j + 1) ^ d := by
  rcases subsingleton_or_nontrivial (MvPolynomial σ k ⧸ I) with h | h
  · exact ⟨0, fun j => by rw [zero_mul, nonpos_iff_eq_zero]; exact finrank_zero_of_subsingleton⟩
  obtain ⟨s, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k (MvPolynomial σ k ⧸ I)
  have hs : s ≤ d := by
    rw [ringKrullDim_quotient_eq I g hg hfin] at hd
    exact_mod_cast hd
  let := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin s) k) (MvPolynomial σ k ⧸ I) := hfin
  obtain ⟨L, b, hb⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin s) k)
    (M := MvPolynomial σ k ⧸ I)
  have hspan : ∀ x, ∃ P : Fin L → MvPolynomial (Fin s) k, ∑ l, g (P l) * b l = x := fun x => by
    obtain ⟨P, hP⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
      (hb.symm ▸ Submodule.mem_top : x ∈ Submodule.span (MvPolynomial (Fin s) k) (Set.range b))
    exact ⟨P, hP⟩
  have := Fintype.ofFinite σ
  choose P hP using fun (i : σ) (l : Fin L) => hspan (Ideal.Quotient.mk I (X i) * b l)
  obtain ⟨Q, hQ⟩ := hspan 1
  let C := (Finset.univ.sup fun p : σ × Fin L × Fin L => (P p.1 p.2.1 p.2.2).totalDegree) ⊔
    Finset.univ.sup fun l => (Q l).totalDegree
  let W : ℕ → Submodule k (MvPolynomial σ k ⧸ I) := fun e =>
    ⨆ l, (restrictTotalDegree (Fin s) k e).map ((LinearMap.mulRight k (b l)).comp g.toLinearMap)
  have hmem : ∀ {e} (T : Fin L → MvPolynomial (Fin s) k), (∀ l, (T l).totalDegree ≤ e) →
      ∑ l, g (T l) * b l ∈ W e := fun T hT => Submodule.sum_mem _ fun l _ =>
    Submodule.mem_iSup_of_mem l ⟨T l, (mem_restrictTotalDegree _ _ _).2 (hT l), rfl⟩
  have hmul : ∀ (i : σ) e, ∀ x ∈ W e, Ideal.Quotient.mk I (X i) * x ∈ W (e + C) := by
    intro i e x hx
    induction hx using Submodule.iSup_induction' with
    | mem l x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      have : Ideal.Quotient.mk I (X i) * (g p * b l) = ∑ m, g (p * P i l m) * b m := by
        rw [mul_left_comm, ← hP i l, Finset.mul_sum]
        simp [map_mul, mul_assoc]
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply]
      rw [this]
      exact hmem _ fun m => (totalDegree_mul _ _).trans (Nat.add_le_add
        ((mem_restrictTotalDegree _ _ _).1 hp)
        ((Finset.le_sup (f := fun p : σ × Fin L × Fin L => (P p.1 p.2.1 p.2.2).totalDegree)
          (Finset.mem_univ (i, l, m))).trans le_sup_left))
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  have hmono : Monotone W := fun e e' h => iSup_mono fun l => Submodule.map_mono fun p hp =>
    (mem_restrictTotalDegree _ _ _).2 (((mem_restrictTotalDegree _ _ _).1 hp).trans h)
  have hpoly : ∀ j (t : σ →₀ ℕ), Finsupp.degree t ≤ j →
      Ideal.Quotient.mk I (monomial t 1) ∈ W (C * (j + 1)) := by
    intro j
    induction j with
    | zero =>
      intro t ht
      obtain rfl : t = 0 := (Finsupp.degree_eq_zero_iff t).1 (Nat.le_zero.1 ht)
      simp only [monomial_zero', map_one, zero_add, mul_one]
      rw [← hQ]
      exact hmem Q fun l => (Finset.le_sup (f := fun l => (Q l).totalDegree)
        (Finset.mem_univ l)).trans le_sup_right
    | succ j ih =>
      intro t ht
      rcases Nat.lt_or_ge (Finsupp.degree t) (j + 1) with h' | h'
      · exact hmono (Nat.mul_le_mul_left _ (Nat.le_succ _)) (ih t (Nat.le_of_lt_succ h'))
      obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
        by_contra! hcon
        rw [(Finsupp.ext hcon : t = 0), map_zero] at h'
        omega
      obtain ⟨t', rfl⟩ : ∃ t', t = Finsupp.single i 1 + t' :=
        ⟨t - Finsupp.single i 1, (add_tsub_cancel_of_le
          (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
      rw [map_add, Finsupp.degree_single] at ht
      rw [monomial_single_add, pow_one, map_mul, mul_add C (j + 1) 1, mul_one]
      exact hmul i _ _ (ih t' (by omega))
  refine ⟨L * (C + 1) ^ d, fun j => ?_⟩
  have hle : (restrictTotalDegree σ k j).map (Ideal.Quotient.mkₐ k I).toLinearMap ≤
      W (C * (j + 1)) := by
    rintro _ ⟨q, hq, rfl⟩
    rw [q.as_sum, map_sum]
    refine Submodule.sum_mem _ fun t ht => ?_
    rw [show monomial t (coeff t q) = coeff t q • monomial t 1 by simp [smul_monomial], map_smul]
    exact Submodule.smul_mem _ _ (hpoly j t
      ((le_totalDegree ht).trans ((mem_restrictTotalDegree _ _ _).1 hq)))
  have hW : ∀ e, finrank k (W e) ≤ L * (e + 1) ^ s := fun e => by
    let Φ : (Fin L → restrictTotalDegree (Fin s) k e) →ₗ[k] MvPolynomial σ k ⧸ I :=
      LinearMap.lsum k _ k fun l =>
        ((LinearMap.mulRight k (b l)).comp g.toLinearMap).comp (Submodule.subtype _)
    have hΦ : W e ≤ LinearMap.range Φ := iSup_le fun l => by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨Pi.single l ⟨p, hp⟩, ?_⟩
      simp [Φ, Pi.single_apply, apply_ite]
    refine (Submodule.finrank_mono hΦ).trans ((LinearMap.finrank_range_le _).trans ?_)
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    refine Nat.mul_le_mul_left _ ?_
    rw [← finrank_restrictDegree_fin (k := k) s e]
    exact Submodule.finrank_mono (restrictTotalDegree_le_restrictDegree (Fin s) k e)
  calc finrank k ((restrictTotalDegree σ k j).map (Ideal.Quotient.mkₐ k I).toLinearMap)
      ≤ finrank k (W (C * (j + 1))) := Submodule.finrank_mono hle
    _ ≤ L * (C * (j + 1) + 1) ^ s := hW _
    _ ≤ L * ((C + 1) * (j + 1)) ^ d := Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (by nlinarith) s).trans (Nat.pow_le_pow_right (by positivity) hs))
    _ = L * (C + 1) ^ d * (j + 1) ^ d := by rw [mul_pow, mul_assoc]

/-- If the images of the polynomials of bounded total degree grow at most like the `d`-th power
of the degree, the dimension is at most `d`. -/
theorem ringKrullDim_quotient_le_of_finrank_le {c d : ℕ}
    (h : ∀ j, finrank k ((restrictTotalDegree σ k j).map (Ideal.Quotient.mkₐ k I).toLinearMap) ≤
      c * (j + 1) ^ d) :
    ringKrullDim (MvPolynomial σ k ⧸ I) ≤ d := by
  rcases subsingleton_or_nontrivial (MvPolynomial σ k ⧸ I) with hI | hI
  · exact ringKrullDim_eq_bot_of_subsingleton.trans_le bot_le
  obtain ⟨s, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k (MvPolynomial σ k ⧸ I)
  rw [ringKrullDim_quotient_eq I g hg hfin]
  suffices s ≤ d by exact_mod_cast this
  by_contra! hlt
  choose q hq using fun a => Ideal.Quotient.mk_surjective (g (X a))
  set E := (Finset.univ.sup fun a => (q a).totalDegree) + 1
  have hfac : (Ideal.Quotient.mkₐ k I).comp (aeval q) = g := algHom_ext fun a => by simp [hq]
  have key : ∀ i, (i + 1) ^ s ≤ c * (s * E * i + 1) ^ d := fun i => by
    refine le_trans ?_ (h (s * E * i))
    rw [← finrank_restrictDegree_fin (k := k) s i]
    refine LinearMap.finrank_le_finrank_of_injective (f := g.toLinearMap.restrict
      (p := restrictDegree (Fin s) k i) (q := (restrictTotalDegree σ k (s * E * i)).map
        (Ideal.Quotient.mkₐ k I).toLinearMap) fun p hp => ⟨aeval q p, ?_, ?_⟩) ?_
    · rw [p.as_sum, map_sum]
      refine Submodule.sum_mem _ fun t ht => ?_
      rw [show monomial t (coeff t p) = coeff t p • monomial t 1 by simp [smul_monomial], map_smul]
      refine Submodule.smul_mem _ _ ((mem_restrictTotalDegree _ _ _).2 ?_)
      rw [aeval_monomial, map_one, one_mul]
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ a ∈ t.support, (q a ^ t a).totalDegree
          ≤ ∑ _a ∈ t.support, E * i := Finset.sum_le_sum fun a _ =>
            (totalDegree_pow _ _).trans ((mul_comm _ _).trans_le (Nat.mul_le_mul
              ((Finset.le_sup (f := fun a => (q a).totalDegree) (Finset.mem_univ a)).trans
                (Nat.le_succ _)) ((mem_restrictDegree _ _ _).1 hp t ht a)))
        _ ≤ s * E * i := by
            rw [Finset.sum_const, smul_eq_mul, mul_assoc]
            exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (Fintype.card_fin s).le)
    · exact AlgHom.congr_fun hfac p
    · exact fun a b hab => Subtype.ext (hg (congrArg Subtype.val hab :))
  set i := c * (s * E + 1) ^ d with hi
  have h1 : (i + 1) ^ (d + 1) ≤ i * (i + 1) ^ d := calc
    (i + 1) ^ (d + 1) ≤ (i + 1) ^ s := Nat.pow_le_pow_right i.succ_pos hlt
    _ ≤ c * (s * E * i + 1) ^ d := key i
    _ ≤ c * ((s * E + 1) * (i + 1)) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) d)
    _ = i * (i + 1) ^ d := by rw [mul_pow, ← mul_assoc]
  rw [pow_succ'] at h1
  have := Nat.le_of_mul_le_mul_right h1 (pow_pos i.succ_pos d)
  omega

end MvPolynomial
