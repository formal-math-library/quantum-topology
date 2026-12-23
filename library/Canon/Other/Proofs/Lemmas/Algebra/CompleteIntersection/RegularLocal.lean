import Canon.Other.Proofs.Lemmas.Algebra.CompleteIntersection.RegularChain
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Regular local rings have a regular chain of full length

If the maximal ideal of a Noetherian local ring is generated modulo an ideal `J` by at most
`dim (R / J)` elements then `J` is prime and carries a regular chain of that length. In particular a
regular local ring is a domain with a regular chain as long as its dimension.
-/

namespace Canon.Lemmas.CompleteIntersection

variable {R : Type*} [CommRing R]

/-- Prime avoidance for a coset: if no prime of a finite family contains both `x` and `K`, then
some element of `x + K` avoids them all. -/
theorem exists_add_notMem {S : Set (Ideal R)} (hS : S.Finite) (hp : ∀ q ∈ S, q.IsPrime)
    {x : R} {K : Ideal R} (h : ∀ q ∈ S, x ∈ q → ¬ K ≤ q) :
    ∃ y ∈ K, ∀ q ∈ S, x + y ∉ q := by
  induction hn : S.ncard generalizing S with
  | zero =>
    rw [(Set.ncard_eq_zero hS).1 hn]
    exact ⟨0, K.zero_mem, by simp⟩
  | succ n ih =>
    classical
    obtain ⟨q, hqS, hqmin⟩ := hS.exists_minimal (Set.nonempty_of_ncard_ne_zero (by omega))
    obtain ⟨y, hyK, hy⟩ := ih (S := S \ {q}) hS.sdiff (fun p hp' => hp p hp'.1)
      (fun p hp' => h p hp'.1) (by rw [Set.ncard_sdiff_singleton_of_mem hqS, hn]; omega)
    by_cases hxy : x + y ∈ q
    · have hKq : ¬ K ≤ q := fun hKq => h q hqS (by simpa using q.sub_mem hxy (hKq hyK)) hKq
      have hne : ¬ K * ∏ p ∈ (hS.toFinset.erase q), p ≤ q := by
        rw [(hp q hqS).mul_le, not_or, (hp q hqS).prod_le]
        refine ⟨hKq, ?_⟩
        rintro ⟨p, hp', hle⟩
        rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hp'
        exact hp'.1 (le_antisymm hle (hqmin hp'.2 hle))
      obtain ⟨z, hz, hzq⟩ := SetLike.not_le_iff_exists.1 hne
      have hle' : K * ∏ p ∈ hS.toFinset.erase q, p ≤ K := Ideal.mul_le_left
      have hzK : z ∈ K := hle' hz
      refine ⟨y + z, K.add_mem hyK hzK, fun p hpS hmem => ?_⟩
      by_cases hpq : p = q
      · subst hpq
        have hd := p.sub_mem hmem hxy
        rw [← add_assoc, add_sub_cancel_left] at hd
        exact hzq hd
      · have hpT : p ∈ hS.toFinset.erase q := by simp [hpS, hpq]
        have hle : K * ∏ p ∈ hS.toFinset.erase q, p ≤ p :=
          (Ideal.mul_le_right.trans Ideal.prod_le_inf).trans (Finset.inf_le hpT)
        have hzp : z ∈ p := SetLike.le_def.1 hle hz
        have hd := p.sub_mem hmem hzp
        rw [← add_assoc, add_sub_cancel_right] at hd
        exact hy p ⟨hpS, hpq⟩ hd
    · refine ⟨y, hyK, fun p hpS => ?_⟩
      by_cases hpq : p = q
      · exact hpq ▸ hxy
      · exact hy p ⟨hpS, hpq⟩

section Local

variable [IsLocalRing R] [IsNoetherianRing R]

open IsLocalRing

/-- Adjoining an element of the maximal ideal lowers the dimension of the quotient at most by
one. -/
theorem ringKrullDim_quotient_le_sup_add_one {J : Ideal R} (hJ : J ≤ maximalIdeal R) {x : R}
    (hx : x ∈ maximalIdeal R) :
    ringKrullDim (R ⧸ J) ≤ ringKrullDim (R ⧸ (J ⊔ Ideal.span {x})) + 1 := by
  have : Nontrivial (R ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.2 fun h =>
      (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ hJ))
  have : IsLocalRing (R ⧸ J) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hxm : Ideal.Quotient.mk J x ∈ maximalIdeal (R ⧸ J) := by
    rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ hx
  have e : (R ⧸ (J ⊔ Ideal.span {x})) ≃+*
      ((R ⧸ J) ⧸ Ideal.span {Ideal.Quotient.mk J x}) :=
    (DoubleQuot.quotQuotEquivQuotSup J (Ideal.span {x})).symm.trans
      (Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton]))
  rw [ringKrullDim_eq_of_ringEquiv e, ← maximalIdeal_height_eq_ringKrullDim]
  exact Ideal.height_le_ringKrullDim_quotient_add_one hxm

omit [IsNoetherianRing R] in
/-- A quotient of positive dimension has no minimal prime equal to the maximal ideal. -/
theorem maximalIdeal_notMem_minimalPrimes {J : Ideal R}
    (h : (1 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ J)) : maximalIdeal R ∉ J.minimalPrimes := by
  intro hm
  have hJ : J ≤ maximalIdeal R := hm.1.2
  have : Nontrivial (R ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.2 fun h =>
      (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ hJ))
  have : IsLocalRing (R ⧸ J) := .of_surjective' _ Ideal.Quotient.mk_surjective
  rw [Ideal.minimalPrimes_eq_comap] at hm
  obtain ⟨q, hq, hqm⟩ := hm
  have := Ideal.IsMinimalPrime.isPrime hq
  have hq' : q = maximalIdeal (R ⧸ J) := by
    rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← hqm,
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  rw [← maximalIdeal_height_eq_ringKrullDim, ← hq', Ideal.height_eq_zero_iff.2 hq] at h
  exact absurd h (by decide)

/-- If `k` elements generate the maximal ideal modulo `J` and `R / J` has dimension at least `k`,
then `J` is prime and has a regular chain of length `k`. -/
theorem isPrime_and_hasRegularChain {k : ℕ} (J : Ideal R) (v : Fin k → R)
    (hv : J ⊔ Ideal.span (Set.range v) = maximalIdeal R)
    (hdim : (k : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ J)) :
    J.IsPrime ∧ HasRegularChain k J := by
  induction k generalizing J with
  | zero =>
    obtain rfl : J = maximalIdeal R := by simpa using hv
    refine ⟨(maximalIdeal.isMaximal R).isPrime, 1, ?_, fun z hz => by simpa using hz⟩
    exact fun h => (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h)
  | succ k ih =>
    set K := J ⊔ Ideal.span (Set.range (v ∘ Fin.succ)) with hKdef
    have hgen : K ⊔ Ideal.span {v 0} = maximalIdeal R := by
      rw [hKdef, sup_assoc, ← Ideal.span_union, ← hv, Fin.range_fin_succ, Set.union_singleton]
      rfl
    have h1 : (1 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ J) :=
      le_trans (by exact_mod_cast Nat.succ_pos k) hdim
    obtain ⟨y, hyK, hy⟩ := exists_add_notMem (S := J.minimalPrimes)
      J.finite_minimalPrimes_of_isNoetherianRing (fun q hq => hq.1.1) (x := v 0) (K := K)
      (fun q hq hx hKq => maximalIdeal_notMem_minimalPrimes h1
        ((maximalIdeal.isMaximal R).eq_of_le hq.1.1.ne_top
          (hgen ▸ sup_le hKq ((Ideal.span_singleton_le_iff_mem q).2 hx)) ▸ hq))
    set x := v 0 + y with hxdef
    have hKm : K ≤ maximalIdeal R := hgen ▸ le_sup_left
    have hv0m : v 0 ∈ maximalIdeal R :=
      hgen ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    have hxm : x ∈ maximalIdeal R := add_mem hv0m (hKm hyK)
    have hgen' : J ⊔ Ideal.span {x} ⊔ Ideal.span (Set.range (v ∘ Fin.succ)) = maximalIdeal R := by
      rw [sup_right_comm, ← hKdef]
      refine le_antisymm (sup_le hKm ((Ideal.span_singleton_le_iff_mem _).2 hxm))
        (hgen.ge.trans (sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).2 ?_)))
      rw [show v 0 = x - y by rw [hxdef]; ring]
      exact sub_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        (Ideal.mem_sup_left hyK)
    have hdim' : (k : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ (J ⊔ Ideal.span {x})) := by
      have h := hdim.trans (ringKrullDim_quotient_le_sup_add_one (le_sup_left.trans hKm) hxm)
      rw [Nat.cast_succ] at h
      exact ENat.WithBot.add_le_add_one_right_iff.1 h
    obtain ⟨hprime, hchain⟩ := ih _ _ hgen' hdim'
    obtain ⟨q, hq, hqle⟩ := Ideal.exists_minimalPrimes_le (I := J) (J := J ⊔ Ideal.span {x})
      le_sup_left
    have hJ : J = q := by
      refine le_antisymm hq.1.2
        (Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R)
          (IsNoetherian.noetherian q)
          (jacobson_eq_maximalIdeal _ bot_ne_top).ge fun a ha => ?_)
      obtain ⟨j, hj, b, rfl⟩ := mem_sup_span_singleton.1 (hqle ha)
      have hb : b ∈ q := (hq.1.1.mem_or_mem (by simpa using q.sub_mem ha (hq.1.2 hj))).resolve_left
        (hy q hq)
      exact Submodule.add_mem_sup hj (Ideal.mul_mem_mul hxm hb)
    rw [← hJ] at hq
    exact ⟨hq.1.1, x, hxm, fun a ha => (hq.1.1.mem_or_mem ha).resolve_left (hy J hq), hchain⟩

end Local

/-- A regular local ring has a regular chain over zero as long as its dimension. -/
theorem exists_hasRegularChain_bot (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    ∃ d : ℕ, (d : WithBot ℕ∞) = ringKrullDim R ∧ HasRegularChain d (⊥ : Ideal R) := by
  have fg := (IsLocalRing.maximalIdeal R).fg_of_isNoetherianRing
  have hd := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  have hfin := Submodule.FG.finite_generators fg
  let e := (Nat.card_coe_set_eq _).trans (Submodule.FG.generators_ncard fg)
  have := hfin.to_subtype
  let v : Fin (IsLocalRing.maximalIdeal R).spanFinrank → R := fun i =>
    ((Finite.equivFinOfCardEq e).symm i).1
  refine ⟨_, hd, (isPrime_and_hasRegularChain ⊥ v ?_ ?_).2⟩
  · rw [bot_sup_eq, show Set.range v = (IsLocalRing.maximalIdeal R).generators from
      ((Finite.equivFinOfCardEq e).symm.surjective.range_comp _).trans Subtype.range_coe,
      Ideal.span, Submodule.span_generators]
  · rw [hd, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)]

end Canon.Lemmas.CompleteIntersection
