import Canon.Lemmas.RingTheory.CohenMacaulay.Unmixed

/-!
# Relations between parameters of a Cohen-Macaulay ring

In a Cohen-Macaulay local ring let all minimal primes over the ideal of `n` elements have height at
least `n`.  Then the coefficients of every linear relation between these elements are in the ideal.

## Main result

* `IsCohenMacaulayLocalRing.mem_span_of_sum_mul_eq_zero`
-/

universe u

open IsLocalRing RingTheory.Sequence

namespace IsCohenMacaulayLocalRing

/-- **Relations between parameters** have coefficients in the ideal of the parameters. -/
theorem mem_span_of_sum_mul_eq_zero {R : Type u} [CommRing R] (h : IsCohenMacaulayLocalRing R)
    {n : ℕ} {t : Fin n → R}
    (ht : ∀ q ∈ (Ideal.span (Set.range t)).minimalPrimes, (n : ℕ∞) ≤ q.height) {c : Fin n → R}
    (hc : ∑ i, c i * t i = 0) (i : Fin n) : c i ∈ Ideal.span (Set.range t) := by
  induction n generalizing R with
  | zero => exact i.elim0
  | succ n ih =>
    by_cases htop : Ideal.span (Set.range t) = ⊤
    · exact htop ▸ Submodule.mem_top
    have := h.isLocalRing
    have := h.isNoetherianRing
    -- no element of the family is a zero divisor
    have hins (j : Fin (n + 1)) : Set.range t = insert (t j) (Set.range (t ∘ j.succAbove)) := by
      refine (Set.range_subset_iff.2 fun k => ?_).antisymm
        (Set.insert_subset ⟨j, rfl⟩ (Set.range_comp_subset_range _ _))
      obtain rfl | ⟨k, rfl⟩ := j.eq_self_or_eq_succAbove k
      exacts [.inl rfl, .inr ⟨k, rfl⟩]
    have hreg (j : Fin (n + 1)) : IsSMulRegular R (t j) := by
      have e : Ideal.ofList (t j :: List.ofFn (t ∘ j.succAbove)) = Ideal.span (Set.range t) :=
        congrArg Ideal.span <| (Set.ext fun x => by simp).trans (hins j).symm
      refine h.isSMulRegular_of_le_height (e ▸ htop) (by rwa [e, List.length_cons, List.length_ofFn])
    obtain rfl | n := n
    · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      have h1 : t 0 * c 0 = 0 := by simpa [mul_comm] using hc
      rw [hreg 0 (h1.trans (mul_zero _).symm)]
      exact zero_mem _
    -- divide by another element
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj.symm
    let π := Ideal.Quotient.mk (Ideal.span {t j})
    have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
    have hπj : π (t j) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    have hcomap : (Ideal.span (Set.range fun k => π (t (j.succAbove k)))).comap π =
        Ideal.span (Set.range t) := by
      have h1 : (Set.range fun k => π (t (j.succAbove k))) = π '' Set.range (t ∘ j.succAbove) :=
        Set.range_comp π (t ∘ j.succAbove)
      rw [hins j, Ideal.span_insert, h1, ← Ideal.map_span, Ideal.comap_map_of_surjective _ hπ,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]
    have h1 := ih (h.quotient_span_singleton ((mem_maximalIdeal _).1
      (le_maximalIdeal htop (Ideal.subset_span ⟨j, rfl⟩))) (hreg j))
      (t := fun k => π (t (j.succAbove k))) (c := fun k => π (c (j.succAbove k))) (fun q hq => ?_) ?_ k
    · rwa [← Ideal.mem_comap, hcomap] at h1
    · have := hq.1.1
      have h1 := ht _ (hcomap ▸ Ideal.minimalPrimes_comap_of_surjective hπ hq)
      have h2 := Ideal.height_le_height_add_one_of_mem
        (show t j ∈ q.comap π by rw [Ideal.mem_comap, hπj]; exact zero_mem q)
      rw [Ideal.map_comap_of_surjective _ hπ] at h2
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 (by simpa using h1.trans h2)
    · rw [Fin.sum_univ_succAbove _ j] at hc
      simpa [hπj] using congrArg π hc

end IsCohenMacaulayLocalRing
