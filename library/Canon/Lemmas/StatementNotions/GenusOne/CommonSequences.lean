import Canon.Lemmas.RingTheory.CohenMacaulay.Grade

/-!
# Sequences that are regular on several algebras

## Main result

* `StatementNotions.GenusOne.exists_forall_isWeaklyRegular_of_le_height`
-/

open RingTheory.Sequence

namespace StatementNotions.GenusOne

/-- **One sequence of scalars** that is regular on finitely many regular algebras. -/
theorem exists_forall_isWeaklyRegular_of_le_height {R : Type*} [CommRing R] {ι : Type*} [Finite ι]
    {O : ι → Type*} [∀ i, CommRing (O i)] [∀ i, IsNoetherianRing (O i)] [∀ i, Algebra R (O i)]
    (hO : ∀ i, ∀ P : Ideal (O i), ∀ [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P))
    {J : Ideal R} {n : ℕ}
    (h : ∀ i, ∀ P : Ideal (O i), P.IsPrime → J ≤ P.comap (algebraMap R (O i)) → n ≤ P.height) :
    ∃ rs : List R, (∀ r ∈ rs, r ∈ J) ∧ rs.length = n ∧ ∀ i, IsWeaklyRegular (O i) rs := by
  induction n with
  | zero => exact ⟨[], by simp, rfl, fun i => IsWeaklyRegular.nil R (O i)⟩
  | succ n ih =>
    obtain ⟨rs, hrs, hn, hreg⟩ := ih fun i P hP hJ => (by exact_mod_cast n.le_succ :
      (n : ℕ∞) ≤ (n + 1 : ℕ)).trans (h i P hP hJ)
    let Q (i : ι) := O i ⧸ Ideal.ofList (rs.map (algebraMap R (O i)))
    have hfin : (⋃ i, Ideal.comap (algebraMap R (O i)) '' associatedPrimes (O i) (Q i)).Finite :=
      Set.finite_iUnion fun i => (associatedPrimes.finite (O i) (Q i)).image _
    obtain ⟨r, hr, hr'⟩ : ∃ r ∈ J, ∀ i, ∀ P ∈ associatedPrimes (O i) (Q i),
        algebraMap R (O i) r ∉ P := by
      by_contra! hJ
      have hsub : (J : Set R) ⊆ ⋃ p ∈ (hfin.toFinset : Set (Ideal R)), (p : Set R) := fun r hr => by
        obtain ⟨i, P, hP, hrP⟩ := hJ r hr
        exact Set.mem_biUnion (x := P.comap (algebraMap R (O i))) (hfin.coe_toFinset.ge
          (Set.mem_iUnion.2 ⟨i, P, hP, rfl⟩)) hrP
      obtain ⟨p, hp, hJp⟩ := (Ideal.subset_union_prime (f := id) ⊤ ⊤ fun p hp _ _ => by
        obtain ⟨i, P, hP, rfl⟩ := Set.mem_iUnion.1 (hfin.mem_toFinset.1 hp)
        have := hP.isPrime
        exact Ideal.comap_isPrime _ P).1 hsub
      obtain ⟨i, P, hP, rfl⟩ := Set.mem_iUnion.1 (hfin.mem_toFinset.1 hp)
      have := hP.isPrime
      have := hO i P
      have h1 := (h i P ‹_› hJp).trans (IsRegularLocalRing.height_le_length_of_mem_associatedPrimes
        ((isWeaklyRegular_map_algebraMap_iff (O i) (O i) rs).2 (hreg i)) hP)
      rw [List.length_map, hn] at h1
      exact absurd h1 (by exact_mod_cast n.lt_succ_self.not_ge)
    refine ⟨rs ++ [r], fun s hs => ?_, by simp [hn], fun i => ?_⟩
    · obtain hs | hs := List.mem_append.1 hs
      · exact hrs s hs
      · rwa [List.mem_singleton.1 hs]
    · rw [← isWeaklyRegular_map_algebraMap_iff (O i), List.map_append, List.map_singleton,
        isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
      refine ⟨(isWeaklyRegular_map_algebraMap_iff (O i) (O i) rs).2 (hreg i), ?_⟩
      rw [smul_eq_mul, Ideal.mul_top]
      have h2 := biUnion_associatedPrimes_eq_compl_regular (O i) (Q i)
      by_contra h3
      obtain ⟨P, hP, hrP⟩ := Set.mem_iUnion₂.1 (h2.ge h3)
      exact hr' i P hP hrP

end StatementNotions.GenusOne
