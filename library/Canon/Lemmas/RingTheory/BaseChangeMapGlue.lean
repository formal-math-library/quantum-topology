import Canon.Lemmas.RingTheory.BaseChangeMapLocalization

/-!
# Trivial base changes and gluing over two basic opens

A linear form and an element can show that a module becomes free of rank one where an element of
the ring is invertible.

If `f 0` and `f 1` generate the unit ideal of `k`, an element of a `k`-module is the same as a pair
of elements of its localizations at `f 0` and `f 1` which agree in the localization at `f 0 * f 1`.
Trivializations of the two localizations that agree on the overlap glue to one of the module.

## Main results

* `RingHom.IsBaseChangeMap.nonempty_linearEquiv_of_isUnit`: a criterion for triviality.
* `RingHom.IsBaseChangeMap.exists_glue`: agreeing elements of the two localizations glue.
* `RingHom.IsBaseChangeMap.nonempty_linearEquiv_of_glue`: agreeing trivializations glue.
-/

universe u

namespace RingHom.IsBaseChangeMap

/-- If `l x • e = l e • x` for a linear form `l` and all `x`, then the module becomes free with
generator `e` where `l e` is invertible. -/
theorem nonempty_linearEquiv_of_isUnit {R S M N : Type u} [CommRing R] [CommRing S] {φ : R →+* S}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {u : M →+ N}
    (hu : φ.IsBaseChangeMap u) (l : M →ₗ[R] R) (e : M) (hl : ∀ x, l x • e = l e • x)
    (he : IsUnit (φ (l e))) : Nonempty (N ≃ₗ[S] S) := by
  obtain ⟨w, hw, -⟩ := hu.existsUnique S (φ.toAddMonoidHom.comp l.toAddMonoidHom) fun r x ↦ by simp
  obtain ⟨c, hc⟩ := he.exists_left_inv
  refine ⟨.ofLinearMap w (LinearMap.toSpanSingleton S N (c • u e)) ?_ ?_⟩
  · ext
    simp [hw, hc]
  · refine hu.hom_ext fun x ↦ ?_
    have := congr(c • u $(hl x))
    rw [hu.map_smul, hu.map_smul, smul_smul c (φ (l e)), hc, one_smul] at this
    simpa [hw, smul_comm c] using this

variable {k M : Type u} [CommRing k] [AddCommGroup M] [Module k M] {f : Fin 2 → k}
  {R : Fin 2 → Type u} [∀ i, CommRing (R i)] {S : Type u} [CommRing S] {φ : ∀ i, k →+* R i}
  {ψ : ∀ i, R i →+* S} {N : Fin 2 → Type u} [∀ i, AddCommGroup (N i)] [∀ i, Module (R i) (N i)]
  {Q : Type u} [AddCommGroup Q] [Module S Q] {u : ∀ i, M →+ N i} {v : ∀ i, N i →+ Q}

/-- Elements of the localizations at `f 0` and `f 1` which agree in the localization at
`f 0 * f 1` come from an element of the module. -/
theorem exists_glue (hf : Ideal.span (Set.range f) = ⊤)
    (hφ : ∀ i, letI := (φ i).toAlgebra; IsLocalization.Away (f i) (R i))
    (hψ : letI := ((ψ 0).comp (φ 0)).toAlgebra; IsLocalization.Away (f 0 * f 1) S)
    (hcomp : (ψ 0).comp (φ 0) = (ψ 1).comp (φ 1)) (hu : ∀ i, (φ i).IsBaseChangeMap (u i))
    (hv : ∀ i, (ψ i).IsBaseChangeMap (v i)) (huv : (v 0).comp (u 0) = (v 1).comp (u 1))
    (y : ∀ i, N i) (hy : v 0 (y 0) = v 1 (y 1)) : ∃ x, ∀ i, u i x = y i := by
  have hc (a : k) : ψ 0 (φ 0 a) = ψ 1 (φ 1 a) := congr($hcomp a)
  have hw (x : M) : v 0 (u 0 x) = v 1 (u 1 x) := congr($huv x)
  have hfu (i) : IsUnit (φ i (f i)) :=
    letI := (φ i).toAlgebra; have := hφ i; IsLocalization.Away.algebraMap_isUnit (f i)
  -- numerators with a common exponent
  obtain ⟨m, a, ha⟩ : ∃ (m : ℕ) (a : Fin 2 → M), ∀ i, u i (a i) = φ i (f i) ^ m • y i := by
    choose n x hx using fun i ↦ (((isBaseChangeMap_iff_of_away (f i) (hφ i) (hu i).map_smul).1
      (hu i)).1 (y i))
    refine ⟨n 0 + n 1, fun i ↦ f i ^ (n 0 + n 1 - n i) • x i, fun i ↦ ?_⟩
    have hi : n i ≤ n 0 + n 1 := by fin_cases i <;> simp
    rw [(hu i).map_smul, hx, map_pow, smul_smul, ← pow_add, Nat.sub_add_cancel hi]
  -- they agree after multiplication by a power of `f 0 * f 1`
  obtain ⟨l, hl⟩ := ((isBaseChangeMap_iff_of_away (f 0 * f 1) hψ
    ((hu 0).comp (hv 0)).map_smul).1 ((hu 0).comp (hv 0))).2 (f 1 ^ m • a 0 - f 0 ^ m • a 1) (by
      rw [map_sub, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hw (f 0 ^ m • a 1),
        (hu 0).map_smul, (hu 1).map_smul, ha, ha, (hv 0).map_smul, (hv 0).map_smul,
        (hv 1).map_smul, (hv 1).map_smul, hy]
      simp only [map_pow, hc, smul_smul, mul_comm (ψ 1 (φ 1 (f 1)) ^ m), sub_self])
  have hab : f 1 ^ (m + l) • f 0 ^ l • a 0 = f 0 ^ (m + l) • f 1 ^ l • a 1 := by
    rw [smul_sub, sub_eq_zero, mul_pow, smul_smul, smul_smul] at hl
    rw [smul_smul, smul_smul]
    convert hl using 2 <;> ring
  obtain ⟨c, hc1⟩ : ∃ c : Fin 2 → k, ∑ i, c i * f i ^ (m + l) = 1 := by
    refine Ideal.mem_span_range_iff_exists_fun.1 ?_
    have := Ideal.span_pow_eq_top _ hf (m + l)
    rw [← Set.range_comp] at this
    exact this ▸ Submodule.mem_top
  rw [Fin.sum_univ_two] at hc1
  refine ⟨c 0 • f 0 ^ l • a 0 + c 1 • f 1 ^ l • a 1, fun i ↦ ?_⟩
  have hx : f i ^ (m + l) • (c 0 • f 0 ^ l • a 0 + c 1 • f 1 ^ l • a 1) = f i ^ l • a i := by
    match i with
    | 0 => rw [smul_add, smul_comm _ (c 1), ← hab, smul_smul, smul_smul (c 1), ← add_smul,
        mul_comm, hc1, one_smul]
    | 1 => rw [smul_add, smul_comm _ (c 0), hab, smul_smul (c 0), smul_smul _ (c 1), ← add_smul,
        mul_comm _ (c 1), hc1, one_smul]
  have := congr(u i $hx)
  rw [(hu i).map_smul, (hu i).map_smul, ha, map_pow, map_pow, smul_smul (_ ^ l), ← pow_add,
    add_comm l m] at this
  exact ((hfu i).pow (m + l)).smul_left_cancel.1 this

/-- Trivializations of the localizations at `f 0` and `f 1` which agree in the localization at
`f 0 * f 1` glue to a trivialization of the module. -/
theorem nonempty_linearEquiv_of_glue (hf : Ideal.span (Set.range f) = ⊤)
    (hφ : ∀ i, letI := (φ i).toAlgebra; IsLocalization.Away (f i) (R i))
    (hψ : letI := ((ψ 0).comp (φ 0)).toAlgebra; IsLocalization.Away (f 0 * f 1) S)
    (hcomp : (ψ 0).comp (φ 0) = (ψ 1).comp (φ 1)) (hu : ∀ i, (φ i).IsBaseChangeMap (u i))
    (hv : ∀ i, (ψ i).IsBaseChangeMap (v i)) (huv : (v 0).comp (u 0) = (v 1).comp (u 1))
    (θ : ∀ i, N i ≃ₗ[R i] R i) (θ' : Q ≃ₗ[S] S) (hθ : ∀ i x, θ' (v i x) = ψ i (θ i x)) :
    Nonempty (M ≃ₗ[k] k) := by
  obtain ⟨g, hg⟩ := exists_glue hf hφ hψ hcomp hu hv huv (fun i ↦ (θ i).symm 1)
    (θ'.injective (by simp [hθ]))
  refine ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton k M g)
    ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ ?_, LinearMap.range_eq_top.1 ?_⟩).symm⟩
  · refine (Submodule.mem_bot k).1 (Submodule.mem_of_span_eq_top_of_smul_pow_mem ⊥ _ hf a
      (Set.forall_subtype_range_iff.2 fun i ↦ ?_))
    let := (φ i).toAlgebra
    have := hφ i
    have h : φ i a = 0 := by
      have := congr(θ i (u i $ha))
      simpa [(hu i).map_smul, hg] using this
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (f i)) (R i) a).1 h
    exact ⟨n, hn⟩
  · refine eq_top_iff.2 fun x _ ↦ Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hf x
      (Set.forall_subtype_range_iff.2 fun i ↦ ?_)
    let := (φ i).toAlgebra
    have := hφ i
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (f i) (θ i (u i x))
    obtain ⟨m, hm⟩ := ((isBaseChangeMap_iff_of_away (f i) (hφ i) (hu i).map_smul).1 (hu i)).2
      (f i ^ n • x - b • g) ((θ i).injective (by
        rw [map_sub, (hu i).map_smul, (hu i).map_smul, hg, map_sub, (θ i).map_smul,
          (θ i).map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul, mul_one,
          map_pow, mul_comm, map_zero, sub_eq_zero]
        exact hb))
    refine ⟨m + n, f i ^ m * b, ?_⟩
    rw [LinearMap.toSpanSingleton_apply, mul_smul, pow_add, mul_smul]
    rw [smul_sub, sub_eq_zero] at hm
    exact hm.symm

end RingHom.IsBaseChangeMap
