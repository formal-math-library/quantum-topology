import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.Lemmas.CharacterVariety.PlaneCurve

/-!
# A plane model of the characters

Where two functions on the characters generate the coordinate ring and map the characters onto
the zeros of a squarefree polynomial, the irreducible components are the curves of its irreducible
factors. So two different monic irreducible curves give two components.

## Main results

* `Canon.CharacterVariety.mem_componentIdeals_iff`
* `Canon.CharacterVariety.ncard_componentIdeals_eq_two_of_plane_curves`
-/

noncomputable section

open Polynomial

namespace Canon.CharacterVariety

section Plane

variable {G : Type*} [Group G] {u v : coordinateRing G}

/-- A polynomial in two functions on the characters takes its value at their values. -/
theorem coe_aevalAeval_apply (p : ℂ[X][X]) (χ : characterVariety G) :
    (aevalAeval u v p).1 χ = p.evalEval (u.1 χ) (v.1 χ) := by
  have h : ((Pi.evalAlgHom ℂ (fun _ => ℂ) χ).comp (coordinateRing G).val).comp (aevalAeval u v) =
      aevalAeval (u.1 χ) (v.1 χ) :=
    algHom_ext' (algHom_ext (by simp)) (by simp)
  rw [← coe_aevalAeval_eq_evalEval, ← h]
  rfl

variable {g : ℂ[X][X]}
  (hsurj : Function.Surjective (aevalAeval u v : ℂ[X][X] →ₐ[ℂ] coordinateRing G))
  (hg : Squarefree g)
  (himage : ∀ x y, (∃ χ, u.1 χ = x ∧ v.1 χ = y) ↔ g.evalEval x y = 0)

include hg himage

/-- The relations between the two functions are the multiples of the polynomial. -/
theorem aevalAeval_eq_zero_iff_dvd (p : ℂ[X][X]) : aevalAeval u v p = 0 ↔ g ∣ p := by
  refine ⟨fun hp => ?_, ?_⟩
  · refine PlaneCurve.dvd_of_irreducible_dvd hg hg.ne_zero fun q hq hqg =>
      PlaneCurve.dvd_of_zeros_subset hq fun x y hxy => ?_
    obtain ⟨k, hk⟩ := hqg
    obtain ⟨χ, rfl, rfl⟩ := (himage x y).2 (by rw [hk, evalEval_mul, hxy, zero_mul])
    rw [← coe_aevalAeval_apply, hp]
    rfl
  · rintro ⟨k, rfl⟩
    refine Subtype.ext (funext fun χ => ?_)
    rw [coe_aevalAeval_apply, evalEval_mul, (himage _ _).1 ⟨χ, rfl, rfl⟩, zero_mul]
    rfl

omit hg himage in
theorem forall_mem_map_span_iff (p : ℂ[X][X]) (χ : characterVariety G) :
    (∀ f ∈ Ideal.map (aevalAeval u v) (Ideal.span {p}), f.1 χ = 0) ↔
      p.evalEval (u.1 χ) (v.1 χ) = 0 := by
  rw [← coe_aevalAeval_apply, Ideal.map_span, Set.image_singleton]
  refine ⟨fun h => h _ (Ideal.mem_span_singleton_self _), fun h f hf => ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hf
  show c.1 χ * _ = 0
  rw [h, mul_zero]

include hsurj

theorem comap_map_span {p : ℂ[X][X]} (hp : p ∣ g) :
    Ideal.comap (aevalAeval u v) (Ideal.map (aevalAeval u v) (Ideal.span {p})) =
      Ideal.span {p} := by
  rw [Ideal.comap_map_of_surjective _ hsurj, sup_eq_left]
  intro q hq
  rw [Ideal.mem_comap, Ideal.mem_bot, aevalAeval_eq_zero_iff_dvd hg himage] at hq
  exact Ideal.mem_span_singleton.2 (hp.trans hq)

/-- The components are the curves of the irreducible factors. -/
theorem mem_componentIdeals_iff {I : Ideal (coordinateRing G)} :
    I ∈ componentIdeals G ↔
      ∃ p, Irreducible p ∧ p ∣ g ∧ I = Ideal.map (aevalAeval u v) (Ideal.span {p}) := by
  set θ : ℂ[X][X] →ₐ[ℂ] coordinateRing G := aevalAeval u v
  have hprime : ∀ p : ℂ[X][X], Irreducible p → p ∣ g →
      (Ideal.map θ (Ideal.span {p})).IsPrime := fun p hp hpg => by
    have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp.prime
    refine Ideal.map_isPrime_of_surjective hsurj fun q hq => ?_
    exact Ideal.mem_span_singleton.2
      (hpg.trans ((aevalAeval_eq_zero_iff_dvd hg himage q).1 hq))
  -- a prime ideal contains the curve of an irreducible factor
  have hfactor : ∀ J : Ideal (coordinateRing G), J.IsPrime →
      ∃ p, Irreducible p ∧ p ∣ g ∧ p ∈ Ideal.comap θ J := fun J hJ => by
    obtain ⟨s, hs, hprod⟩ := UniqueFactorizationMonoid.exists_prime_factors g hg.ne_zero
    have : (Ideal.comap θ J).IsPrime := Ideal.comap_isPrime θ J
    have hmem : s.prod ∈ Ideal.comap θ J := by
      rw [Ideal.mem_comap,
        (aevalAeval_eq_zero_iff_dvd hg himage s.prod).2 hprod.symm.dvd]
      exact J.zero_mem
    obtain ⟨p, hps, hp⟩ := (this.multiset_prod_mem_iff_exists_mem s).1 hmem
    exact ⟨p, (hs p hps).irreducible, (Multiset.dvd_prod hps).trans hprod.dvd, hp⟩
  rw [componentIdeals, minimalPrimes_eq_minimals]
  refine ⟨fun hI => ?_, ?_⟩
  · obtain ⟨p, hp, hpg, hpI⟩ := hfactor I hI.prop
    refine ⟨p, hp, hpg, (hI.eq_of_le (hprime p hp hpg) ?_).symm⟩
    exact Ideal.map_le_iff_le_comap.2 ((Ideal.span_singleton_le_iff_mem _).2 hpI)
  · rintro ⟨p, hp, hpg, rfl⟩
    refine ⟨hprime p hp hpg, fun J hJ hle => ?_⟩
    obtain ⟨q, hq, hqg, hqJ⟩ := hfactor J hJ
    have hpq : p ∣ q := by
      have := Ideal.comap_mono (f := θ) hle hqJ
      rwa [comap_map_span hsurj hg himage hpg, Ideal.mem_span_singleton] at this
    refine Ideal.map_le_iff_le_comap.2 ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    exact Ideal.mem_of_dvd _ ((hp.associated_of_dvd hq hpq).symm.dvd) hqJ

end Plane

/-- Two functions that generate make every function a polynomial in them. -/
theorem aevalAeval_surjective_of_adjoin_eq_top {G : Type*} [Group G] {u v : coordinateRing G}
    (hgen : Algebra.adjoin ℂ {u, v} = ⊤) :
    Function.Surjective (aevalAeval u v : ℂ[X][X] →ₐ[ℂ] coordinateRing G) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← hgen]
  refine Algebra.adjoin_le ?_
  rintro f (rfl | rfl)
  · exact ⟨C X, by simp⟩
  · exact ⟨X, by simp⟩

/-- Two generators of the coordinate ring whose values fill two irreducible plane curves: there
are two components. -/
theorem ncard_componentIdeals_eq_two_of_plane_curves {G : Type*} [Group G]
    (f g : coordinateRing G) (hgen : Algebra.adjoin ℂ {f, g} = ⊤) {P Q : ℂ[X][X]} (hP : P.Monic)
    (hQ : Q.Monic) (hPi : Irreducible P) (hQi : Irreducible Q) (hne : P ≠ Q)
    (hon : ∀ χ : characterVariety G,
      P.evalEval (f.1 χ) (g.1 χ) = 0 ∨ Q.evalEval (f.1 χ) (g.1 χ) = 0)
    (honto : ∀ x y : ℂ, P.evalEval x y = 0 ∨ Q.evalEval x y = 0 →
      ∃ χ : characterVariety G, f.1 χ = x ∧ g.1 χ = y) :
    (componentIdeals G).ncard = 2 := by
  have hPQ : ¬Associated P Q := fun h => hne (eq_of_monic_of_associated hP hQ h)
  have hsurj := aevalAeval_surjective_of_adjoin_eq_top hgen
  have hrel : IsRelPrime P Q :=
    hPi.isRelPrime_iff_not_dvd.2 fun h => hPQ (hPi.associated_of_dvd hQi h)
  have hg : Squarefree (P * Q) := squarefree_mul_iff.2 ⟨hrel, hPi.squarefree, hQi.squarefree⟩
  have himage : ∀ x y, (∃ χ, f.1 χ = x ∧ g.1 χ = y) ↔ (P * Q).evalEval x y = 0 := fun x y => by
    rw [evalEval_mul, mul_eq_zero]
    exact ⟨fun ⟨χ, hx, hy⟩ => hx ▸ hy ▸ hon χ, honto x y⟩
  have hset : componentIdeals G = {Ideal.map (aevalAeval f g) (Ideal.span {P}),
      Ideal.map (aevalAeval f g) (Ideal.span {Q})} := by
    ext I
    rw [mem_componentIdeals_iff hsurj hg himage, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨p, hp, hpg, hI⟩ => ?_, ?_⟩
    · rcases hp.prime.dvd_or_dvd hpg with h | h
      · left; rw [hI, Ideal.span_singleton_eq_span_singleton.2 (hp.associated_of_dvd hPi h)]
      · right; rw [hI, Ideal.span_singleton_eq_span_singleton.2 (hp.associated_of_dvd hQi h)]
    · rintro (rfl | rfl)
      exacts [⟨P, hPi, dvd_mul_right P Q, rfl⟩, ⟨Q, hQi, dvd_mul_left Q P, rfl⟩]
  rw [hset, Set.ncard_pair]
  intro h
  have h' := congrArg
    (Ideal.comap (aevalAeval f g : ℂ[X][X] →ₐ[ℂ] coordinateRing G)) h
  rw [comap_map_span hsurj hg himage (dvd_mul_right P Q),
    comap_map_span hsurj hg himage (dvd_mul_left Q P)] at h'
  exact hPQ (Ideal.span_singleton_eq_span_singleton.1 h')

end Canon.CharacterVariety

end
