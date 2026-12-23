import Canon.Lemmas.StatementNotions.EtaleCohomology.Tube.Level

/-!
# The section `b * X = a` of a strict localisation of the affine line

Let `V` be a normal domain with algebraically closed fraction field over a perfect field, and `C` a
strict localisation of `V[X]` in which `τ = b * X - a` is no unit, but `b` is.

## Main results

* `EtaleTube.prime_section`: `τ` is a prime element of `C`.
* `EtaleTube.eq_zero_of_section_dvd`: the elements of `V` that `τ` divides vanish.
* `EtaleTube.exists_section_dvd_sub`: modulo `τ`, the elements of `C` are fractions of
  elements of `V`.
-/

universe u

open Polynomial TensorProduct StatementNotions.EtaleCohomology

namespace StatementNotions.EtaleTube

section

variable (k K : Type*) {V C : Type u} [Field k] [PerfectField k] [CommRing V] [Algebra k V]
  [IsDomain V] [IsIntegrallyClosed V] [Field K] [PerfectField K] [Algebra V K] [IsFractionRing V K]
  [CommRing C] [Algebra V[X] C] (hC : IsStrictLocalization V[X] C) {a b : V}
  (hb : IsUnit (algebraMap V[X] C (.C b))) (ha : ¬ IsUnit (algebraMap V[X] C (.C b * X - .C a)))

include k K hC hb ha

/-- The equation of the section is a prime element. -/
theorem prime_section : Prime (algebraMap V[X] C (.C b * X - .C a)) := by
  have := hC.isLocalRing
  refine ⟨fun h => ?_, ha, fun x y ⟨z, hz⟩ => ?_⟩
  · have h0 := congrArg (coeff · 1) ((map_eq_zero_iff _ hC.algebraMap_injective).1 h)
    simp only [coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, sub_zero, coeff_zero]
      at h0
    rw [h0, C_0, map_zero] at hb
    exact not_isUnit_zero hb
  · obtain ⟨A, D, _, _, _, _, _, a₀, φ, ⟨_, _, _, _⟩, h₁, -, hφ, hτ, hS, -⟩ :=
      exists_level k K hC hb ha (Set.toFinite {x, y, algebraMap V[X] C (.C b) * z}) Set.finite_empty
    obtain ⟨x, rfl⟩ := hS (.inl rfl)
    obtain ⟨y, rfl⟩ := hS (.inr (.inl rfl))
    obtain ⟨z', hz'⟩ := hS (.inr (.inr rfl))
    rw [← hτ]
    have h : x * y ∈ Ideal.span {algebraMap A[X] D (X - .C a₀)} :=
      Ideal.mem_span_singleton.2 ⟨z', hφ (by rw [map_mul, hz, ← hτ, map_mul, hz']; ring)⟩
    exact (h₁.mem_or_mem h).imp
      (fun h => hb.mul_left_dvd.2 (map_dvd φ (Ideal.mem_span_singleton.1 h)))
      fun h => hb.mul_left_dvd.2 (map_dvd φ (Ideal.mem_span_singleton.1 h))

/-- No nonzero element of `V` vanishes on the section. -/
theorem eq_zero_of_section_dvd {v : V}
    (hv : algebraMap V[X] C (.C b * X - .C a) ∣ algebraMap V[X] C (.C v)) : v = 0 := by
  have := hC.isLocalRing
  obtain ⟨z, hz⟩ := hv
  obtain ⟨A, D, _, _, _, _, _, a₀, φ, ⟨_, _, _, _⟩, h₁, -, hφ, hτ, hS, hT⟩ :=
    exists_level k K hC hb ha (Set.toFinite {algebraMap V[X] C (.C b) * z}) (Set.toFinite {v})
  obtain ⟨z', hz'⟩ := hS rfl
  obtain ⟨v₀, hv₀⟩ := hT v rfl
  let _ : Algebra A D := ((algebraMap A[X] D).comp Polynomial.C).toAlgebra
  have : IsScalarTower A A[X] D := .of_algebraMap_eq' rfl
  have := etale_quotient (D := D) a₀
  have h0 : v₀ = 0 := FaithfulSMul.algebraMap_injective A
    (D ⧸ Ideal.span {algebraMap A[X] D (X - .C a₀)}) (by
      rw [map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2
        ⟨z', hφ (by rw [map_mul, hz']; exact hv₀.trans (by rw [hz, ← hτ]; ring))⟩))
  rw [h0, C_0, map_zero, map_zero, eq_comm, map_eq_zero_iff _ hC.algebraMap_injective, C_eq_zero]
    at hv₀
  exact hv₀

/-- On the section, the elements of `C` are fractions of elements of `V`. -/
theorem exists_section_dvd_sub [IsAlgClosed K] {z : C}
    (hz : ¬ algebraMap V[X] C (.C b * X - .C a) ∣ z) : ∃ p q : V, p ≠ 0 ∧ q ≠ 0 ∧
      algebraMap V[X] C (.C b * X - .C a) ∣
        algebraMap V[X] C (.C q) * z - algebraMap V[X] C (.C p) := by
  have := hC.isLocalRing
  have := hC.isDomain
  have hp := prime_section k K hC hb ha
  have hV {v : V} := eq_zero_of_section_dvd k K hC hb ha (v := v)
  set τ := algebraMap V[X] C (.C b * X - .C a) with hτ
  have : (Ideal.span {τ}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  let M := FractionRing (C ⧸ Ideal.span {τ})
  let j : C →+* M := (algebraMap _ M).comp (Ideal.Quotient.mk (Ideal.span {τ}))
  have hj (c : C) : j c = 0 ↔ τ ∣ c := by
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ M),
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  let g : V →+* M := j.comp ((algebraMap V[X] C).comp Polynomial.C)
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun v hv => hV ((hj _).1 hv)
  let _ : Algebra K M := (IsFractionRing.lift hg).toAlgebra
  have hgK (v : V) : algebraMap K M (algebraMap V K v) = g v := IsFractionRing.lift_algebraMap hg v
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [C_0, map_zero] at hb
    exact not_isUnit_zero hb
  -- the fibre of an étale algebra over the generic point of the section
  obtain ⟨E, _, _, _, φ, hφ⟩ := exists_etale_range hC.ind_etaleAlgebras (Set.finite_singleton z)
  obtain ⟨e, he⟩ := hφ rfl
  let _ : Algebra V[X] K := (aeval (algebraMap V K a / algebraMap V K b)).toRingHom.toAlgebra
  obtain ⟨χ, hχ, hχ'⟩ := exists_ringHom_tensorProduct (A := V[X]) (B := K) (C := E) (algebraMap K M)
    (j.comp (φ : E →+* C)) (by
      have hφj (p : V[X]) : j (φ (algebraMap V[X] E p)) = j (algebraMap V[X] C p) :=
        congrArg j (φ.commutes p)
      refine Polynomial.ringHom_ext (fun v => ?_) ?_
      · refine Eq.trans ?_ (hφj (.C v)).symm
        exact (congrArg (algebraMap K M) (aeval_C _ v)).trans (hgK v)
      · refine Eq.trans ?_ (hφj X).symm
        refine (congrArg (algebraMap K M) (aeval_X _)).trans ?_
        have h : j (algebraMap V[X] C (.C b * X - .C a)) = 0 := (hj τ).2 dvd_rfl
        rw [map_sub, map_sub, map_mul, map_mul, sub_eq_zero, mul_comm] at h
        rw [map_div₀, hgK, hgK, div_eq_iff ((map_ne_zero_iff g hg).2 hb0)]
        exact h.symm)
  have : Module.Finite K (K ⊗[V[X]] E) := Algebra.FormallyUnramified.finite_of_free K _
  have hint : IsIntegral K (j z) := by
    have := (Algebra.IsIntegral.isIntegral (R := K) (1 ⊗ₜ[V[X]] e : K ⊗[V[X]] E)).map
      (⟨χ, hχ⟩ : K ⊗[V[X]] E →ₐ[K] M)
    rwa [show (⟨χ, hχ⟩ : K ⊗[V[X]] E →ₐ[K] M) (1 ⊗ₜ e) = j z from
      (hχ' e).trans (congrArg j he)] at this
  obtain ⟨κ, hκ⟩ := minpoly.mem_range_of_degree_eq_one K (j z)
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hint))
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := V) κ
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hdvd : τ ∣ algebraMap V[X] C (.C q) * z - algebraMap V[X] C (.C p) := by
    rw [← hj, map_sub, map_mul, ← hκ, map_div₀, hgK, hgK, sub_eq_zero]
    exact mul_div_cancel₀ _ ((map_ne_zero_iff g hg).2 hq0)
  refine ⟨p, q, ?_, hq0, hdvd⟩
  rintro rfl
  rw [C_0, map_zero, sub_zero] at hdvd
  exact (hp.dvd_or_dvd hdvd).elim (fun h => hq0 (hV h)) hz

end

end StatementNotions.EtaleTube
