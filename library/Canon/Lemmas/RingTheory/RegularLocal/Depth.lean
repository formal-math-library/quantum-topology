import Canon.Lemmas.RingTheory.CohenMacaulay.Quotient
import Canon.Lemmas.RingTheory.RegularLocal.Syzygy

/-!
# Depth and syzygies over regular local rings

Over a regular local ring of dimension `d` a finite module with a regular sequence of length `n` has
free syzygies of order `d - n`.

## Main results

* `IsLocalRing.exists_notMem_sq_isSMulRegular`: regular elements outside the square of the maximal
  ideal.
* `IsRegularLocalRing.syzygiesFree_of_isWeaklyRegular`: free syzygies.
-/

universe u

open RingTheory.Sequence IsLocalRing

/-- If the syzygies of some order are free, so are those of higher order. -/
theorem Module.SyzygiesFree.mono {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {m n : ℕ} (hmn : m ≤ n) {M : Type u} [AddCommGroup M] [Module R M]
    (h : Module.SyzygiesFree R m M) : Module.SyzygiesFree R n M := by
  induction n generalizing m M with
  | zero => rwa [Nat.le_zero.1 hmn] at h
  | succ n ih =>
    intro k π hπ
    cases m with
    | zero =>
      have : Module.Free R M := h
      obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
      let ρ : (Fin k → R) →ₗ[R] LinearMap.ker π := (LinearMap.id - σ ∘ₗ π).codRestrict _ fun v => by
        simpa [sub_eq_zero] using (LinearMap.congr_fun hσ (π v)).symm
      have : Module.Projective R (LinearMap.ker π) :=
        .of_split (LinearMap.ker π).subtype ρ (LinearMap.ext fun v => Subtype.ext (by simp [ρ]))
      exact ih n.zero_le (Module.free_of_flat_of_isLocalRing : Module.Free R (LinearMap.ker π))
    | succ m => exact ih (Nat.succ_le_succ_iff.1 hmn) (h k π hπ)

/-- A finite module with a regular element in the maximal ideal has one outside the square of this
ideal. -/
theorem IsLocalRing.exists_notMem_sq_isSMulRegular {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Nontrivial M] {r : R} (hr : r ∈ maximalIdeal R) (h : IsSMulRegular M r) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ IsSMulRegular M x := by
  have hM := biUnion_associatedPrimes_eq_compl_regular R M
  by_contra! H
  obtain ⟨p, rfl | hp, hp'⟩ := (Ideal.subset_union_prime_finite
    ((associatedPrimes.finite R M).insert _) (f := id) (maximalIdeal R ^ 2) (maximalIdeal R ^ 2)
      fun p hp hp' _ => (hp.resolve_left hp').isPrime).1 fun x hx => by
    rw [Set.biUnion_insert]
    exact (em (x ∈ maximalIdeal R ^ 2)).imp id fun hx' => hM.ge (H x hx hx')
  · have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
      (maximalIdeal R).fg_of_isNoetherianRing (by rwa [smul_eq_mul, ← pow_two])
      (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    obtain rfl : r = 0 := by simpa [hbot] using hr
    exact not_subsingleton M (IsSMulRegular.zero_iff_subsingleton.1 h)
  · exact hM.le (Set.mem_biUnion hp (hp' hr)) h

/-- Over a regular local ring of dimension at most `n + e`, the `e`-th syzygies of a finite module
with a weakly regular sequence of length `n` in the maximal ideal are free. -/
theorem IsRegularLocalRing.syzygiesFree_of_isWeaklyRegular {R : Type u} [CommRing R]
    [IsRegularLocalRing R] {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {rs : List R} (hrs : ∀ r ∈ rs, r ∈ maximalIdeal R) (h : IsWeaklyRegular M rs) {e : ℕ}
    (he : ringKrullDim R ≤ (rs.length + e : ℕ)) : Module.SyzygiesFree R e M := by
  generalize hn : rs.length = n at he
  induction n generalizing R M rs with
  | zero =>
    refine (syzygiesFree R M).mono ?_
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, zero_add] at he
    exact_mod_cast he
  | succ n ih =>
    obtain hM | hM := subsingleton_or_nontrivial M
    · exact Module.SyzygiesFree.mono e.zero_le (inferInstance : Module.Free R M)
    obtain _ | ⟨r, rs⟩ := rs
    · simp at hn
    obtain ⟨x, hx, hx2, hxM⟩ := exists_notMem_sq_isSMulRegular (hrs r List.mem_cons_self)
      ((isWeaklyRegular_cons_iff M r rs).1 h).1
    obtain ⟨rs', hlen, hmem, hrs'⟩ := exists_isRegular_quotSMulTop
      (.of_isWeaklyRegular_of_mem_maximalIdeal _ hrs h) hrs hx hxM
    obtain ⟨_, hdim⟩ := quotient_span_singleton_of_notMem_sq hx hx2
    have : IsDomain R := IsRegularLocalRing.isDomain R
    have hx0 : x ≠ 0 := fun h => hx2 (h ▸ zero_mem _)
    have : Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
      Module.Finite.of_restrictScalars_finite R _ _
    refine .of_quotSMulTop (fun a b h => mul_left_cancel₀ hx0 h)
      (by rwa [jacobson_eq_maximalIdeal ⊥ bot_ne_top]) hxM
        (ih (rs := rs'.map (algebraMap R (R ⧸ Ideal.span {x}))) ?_
          ((isWeaklyRegular_map_algebraMap_iff (R ⧸ Ideal.span {x}) _ rs').2 hrs'.toIsWeaklyRegular)
            ?_ ?_)
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      exact (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).le
        (Ideal.mem_map_of_mem _ (hmem a ha))
    · rw [List.length_map, hlen, hn, Nat.add_sub_cancel]
    · rw [← hdim, ← IsRegularLocalRing.spanFinrank_maximalIdeal] at he
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal]
      norm_cast at he ⊢
      omega
