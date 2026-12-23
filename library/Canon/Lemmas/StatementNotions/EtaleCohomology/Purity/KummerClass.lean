/-
The order of the Kummer class of a smooth coordinate.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Purity.Coordinate
import Canon.Lemmas.StatementNotions.EtaleCohomology.TorsionEquiv

/-!
# The Kummer class of a coordinate

Let `c` be a smooth coordinate with a zero. Its Kummer class in the cohomology of `N`-th roots of
unity where `c` is invertible has the order `N`.

## Main results

* `EtaleCohomology.UnitsResolution.dvd_of_isTorsionBoundary_zsmul`: the order of the class.
-/

universe u v

open Polynomial

namespace StatementNotions.EtaleCohomology

/-- A power of `X` is an `N`-th power modulo a higher power of `X`, up to a factor without zero,
only if its exponent is a multiple of `N`. -/
lemma dvd_of_X_pow_dvd {K : Type*} [Field K] {N s : ℕ} {p q : K[X]} (hq : ¬X ∣ q)
    (h : X ^ (s + 1) ∣ X ^ s - q * p ^ N) : N ∣ s := by
  have h₁ : emultiplicity X (q * p ^ N) = s := by
    refine emultiplicity_eq_coe.2 ⟨?_, fun h' ↦ ?_⟩
    · exact (dvd_sub_right dvd_rfl).1 ((pow_dvd_pow _ s.le_succ).trans h)
    · have := (dvd_sub_left h').1 h
      exact (Nat.lt_irrefl s) ((pow_dvd_pow_iff X_ne_zero not_isUnit_X).1 this)
  rw [emultiplicity_mul prime_X, emultiplicity_eq_zero.2 hq, zero_add,
    emultiplicity_pow prime_X] at h₁
  obtain rfl | hN := eq_or_ne N 0
  · simpa using h₁.symm
  obtain ⟨e, he⟩ : ∃ e : ℕ, emultiplicity X p = e := by
    refine ENat.ne_top_iff_exists.1 (fun h' ↦ ?_) |>.imp fun _ ↦ Eq.symm
    rw [h', ENat.mul_top (by simpa using hN)] at h₁
    exact ENat.top_ne_natCast _ h₁
  rw [he] at h₁
  exact ⟨e, by exact_mod_cast h₁.symm⟩

/-- An étale algebra over `B[X]` with a zero of `X` has values in truncated power series that map
`X` to `X`. -/
lemma exists_ringHom_truncated {B R : Type u} [CommRing B] [CommRing R] [Algebra B[X] R]
    [Algebra.FormallySmooth B[X] R] (P : Ideal R) [P.IsPrime] (hP : algebraMap B[X] R X ∈ P)
    (j : ℕ) :
    ∃ φ : R →+* P.ResidueField[X] ⧸ Ideal.span {(X : P.ResidueField[X]) ^ (j + 1)},
      φ (algebraMap B[X] R X) = Ideal.Quotient.mk _ X := by
  let K := P.ResidueField
  let S := K[X] ⧸ Ideal.span {(X : K[X]) ^ (j + 1)}
  let f : B →+* K := ((algebraMap R K).comp (algebraMap B[X] R)).comp C
  let : Algebra B[X] S := ((Ideal.Quotient.mk _).comp (mapRingHom f)).toAlgebra
  let : Algebra B[X] K := Algebra.compHom K (algebraMap B[X] R)
  have : IsScalarTower B[X] R K := .of_algebraMap_eq' rfl
  have hX : algebraMap B[X] K X = 0 := by
    rw [IsScalarTower.algebraMap_apply B[X] R K]
    exact Ideal.algebraMap_residueField_eq_zero.2 hP
  let g₀ : S →+* K := Ideal.Quotient.lift _ (evalRingHom 0) fun p hp ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
    simp
  have hg (p : K[X]) : g₀ (Ideal.Quotient.mk _ p) = p.eval 0 := rfl
  have hS (p : B[X]) : algebraMap B[X] S p = Ideal.Quotient.mk _ (p.map f) := rfl
  have h : g₀.comp (algebraMap B[X] S) = algebraMap B[X] K := by
    refine ringHom_ext (fun b ↦ ?_) ?_
    · rw [RingHom.comp_apply, hS, hg, map_C, eval_C]
      rfl
    · rw [RingHom.comp_apply, hS, hg, map_X, eval_X, hX]
  let g : S →ₐ[B[X]] K := ⟨g₀, fun p ↦ congr($h p)⟩
  refine ⟨Algebra.FormallySmooth.liftOfSurjective (IsScalarTower.toAlgHom B[X] R K) g
    (fun x ↦ ⟨Ideal.Quotient.mk _ (C x), by
      change g₀ _ = x
      rw [hg, eval_C]⟩) ⟨j + 1, ?_⟩, ?_⟩
  · have : RingHom.ker (g : S →+* K) ≤ (Ideal.span {(X : K[X])}).map (Ideal.Quotient.mk _) := by
      intro a ha
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.2 (X_dvd_iff.2 ?_))
      rwa [coeff_zero_eq_eval_zero]
    refine eq_bot_mono (Ideal.pow_right_mono this (j + 1)) ?_
    rw [← Ideal.map_pow, Ideal.span_singleton_pow, Ideal.map_quotient_self]
  · refine (AlgHom.commutes _ _).trans ?_
    rw [hS, map_X]

/-- A power of the coordinate is an `N`-th power where the coordinate is invertible, up to a unit,
only if its exponent is a multiple of `N`. -/
lemma dvd_of_zpow_eq_mul_pow {B R R' : Type u} [CommRing B] [CommRing R] [CommRing R']
    [Algebra B[X] R] [Algebra.FormallySmooth B[X] R] (P : Ideal R) [P.IsPrime]
    (hP : algebraMap B[X] R X ∈ P) [Algebra R R'] [IsLocalization.Away (algebraMap B[X] R X) R']
    {N : ℕ} (hN : N ≠ 0) {τ v : R'ˣ} (hτ : (τ : R') = algebraMap R R' (algebraMap B[X] R X))
    (t : Rˣ) {m : ℤ} (h : τ ^ m = Units.map (algebraMap R R') t * v ^ N) : (N : ℤ) ∣ m := by
  obtain ⟨⟨r, _, a, rfl⟩, hr⟩ := IsLocalization.surj (.powers (algebraMap B[X] R X)) (v : R')
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = m + N * (a + m.natAbs) :=
    ⟨(m + N * (a + m.natAbs)).toNat, Int.toNat_of_nonneg (by
      have h₁ : (1 : ℤ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
      have h₂ : -(m.natAbs : ℤ) ≤ m := by omega
      nlinarith [Int.natCast_nonneg a, Int.natCast_nonneg m.natAbs])⟩
  suffices N ∣ s by
    have h' : (N : ℤ) ∣ m + N * (a + m.natAbs) := hs ▸ Int.natCast_dvd_natCast.2 this
    exact (Int.dvd_add_left (dvd_mul_right _ _)).1 h'
  set c := algebraMap B[X] R X with hc
  have h₀ : τ ^ s = Units.map (algebraMap R R') t * (v * τ ^ a * τ ^ m.natAbs) ^ N := by
    rw [← zpow_natCast τ s, hs, zpow_add, h, mul_assoc v, ← pow_add, mul_pow, ← pow_mul,
      ← Nat.cast_add, ← Nat.cast_mul, zpow_natCast, Nat.mul_comm, mul_assoc]
  have h₁ : algebraMap R R' (c ^ s) = algebraMap R R' (t * (r * c ^ m.natAbs) ^ N) := by
    have := congr_arg Units.val h₀
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, hτ, Units.coe_map, MonoidHom.coe_coe]
      at this
    rw [map_pow, map_mul, map_pow, map_mul, map_pow, this, ← hr, map_pow]
  obtain ⟨⟨_, e, rfl⟩, he⟩ := (IsLocalization.eq_iff_exists (.powers c) R').1 h₁
  obtain ⟨φ, hφ⟩ := exists_ringHom_truncated P hP (e + s)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (φ (r * c ^ m.natAbs))
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (φ t)
  obtain ⟨q', hq'⟩ := Ideal.Quotient.mk_surjective (φ ↑t⁻¹)
  have hXq : ¬X ∣ q := fun h ↦ by
    have h' : Ideal.Quotient.mk (Ideal.span {(X : P.ResidueField[X]) ^ (e + s + 1)}) (q * q') =
        Ideal.Quotient.mk _ 1 := by
      rw [map_mul, hq, hq', ← map_mul, Units.mul_inv, map_one, map_one]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h'
    exact not_isUnit_X (isUnit_of_dvd_one ((dvd_sub_right (h.mul_right q')).1
      ((dvd_pow_self X (Nat.succ_ne_zero _)).trans h')))
  have h₂ := congr_arg φ he
  simp only [map_mul φ, map_pow φ] at h₂
  rw [← map_pow φ c m.natAbs, ← map_mul φ, ← hp, ← hq, hφ, ← map_pow, ← map_pow, ← map_pow,
    ← map_mul, ← map_mul, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton, ← mul_sub,
    add_assoc, pow_add] at h₂
  exact dvd_of_X_pow_dvd hXq ((mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).1 h₂)

/-- The order of the Kummer class of a coordinate with a zero, up to a unit. -/
theorem UnitsResolution.dvd_of_isTorsionBoundary_zsmul {k F R R' : Type u} [CommRing k]
    (J : UnitsResolution.{u, v} k) [CommRing F] [CommRing R] [CommRing R'] [Algebra F R]
    {c : R} (hc : IsSmoothCoordinate F c) (P : Ideal R) [P.IsPrime] (hP : c ∈ P) [Algebra R R']
    [IsLocalization.Away c R'] [Algebra k R'] {N : ℕ} (hN : N ≠ 0) {c' : R} (hc' : Associated c' c)
    {τ : R'ˣ} (hτ : (τ : R') = algebraMap R R' c') {u : J.obj 0 R'}
    (hu : N • u = J.ε R' (.ofMul τ)) {m : ℤ} (h : J.IsTorsionBoundary N 1 (m • J.d 0 R' u)) :
    (N : ℤ) ∣ m := by
  obtain ⟨s, hs⟩ := hc'
  obtain ⟨y, hNy, hy⟩ := h
  obtain ⟨v, hv⟩ := (J.d_eq_zero_iff (m • u - y)).1 (by rw [map_sub, map_zsmul, hy, sub_self])
  obtain ⟨v, rfl⟩ := Additive.ofMul.surjective v
  have h₀ : τ ^ m = v ^ N := Additive.ofMul.injective (J.ε_injective R' (by
    rw [ofMul_zpow, map_zsmul, ← hu, ofMul_pow, map_nsmul, hv, smul_sub, hNy, sub_zero, smul_comm]))
  obtain ⟨G, _, _, _, π, _, -, ⟨t, ht⟩, hπ⟩ := hc
  let Q : Ideal G := P.comap π
  obtain ⟨g, hg, B, _, _, _, _, hB⟩ := exists_etale_polynomial_of_smooth (F := F) Q
  let E := Localization.Away g
  let e : E := algebraMap B[X] E X
  have he : e = algebraMap G E (algebraMap F[X] G X) := by
    rw [← IsScalarTower.algebraMap_apply F[X] G E, ← hB, map_X]
  have hQ : (Q.map (algebraMap G E)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (.powers g) E Q inferInstance
      ((Ideal.disjoint_powers_iff_notMem_of_isPrime g).2 hg)
  have heQ : e ∈ Q.map (algebraMap G E) :=
    he ▸ Ideal.mem_map_of_mem _ (by rwa [Ideal.mem_comap, hπ])
  let E' := Localization.Away e
  let j : R →+* E' := (algebraMap E E').comp ((algebraMap G E).comp (algebraMap R G))
  let t' : Eˣ := Units.map (algebraMap G E) (Units.map (algebraMap R G) s * t)
  let σ : E'ˣ := (IsLocalization.Away.algebraMap_isUnit e).unit
  have hσ : j c' * algebraMap E E' t' = σ := by
    change algebraMap E E' (algebraMap G E _) *
      algebraMap E E' (algebraMap G E (algebraMap R G s * t)) = _
    rw [← map_mul, ← map_mul, ← mul_assoc, ← map_mul, hs, ht, ← he]
    rfl
  have hj : IsUnit (j c) := by
    rw [← hs, map_mul]
    exact (isUnit_of_mul_isUnit_left (hσ ▸ σ.isUnit)).mul (s.isUnit.map j)
  let ι : R' →+* E' := IsLocalization.Away.lift c hj
  have hτ' : Units.map ι τ * Units.map (algebraMap E E') t' = σ := Units.ext (by
    rw [← hσ]
    exact congr_arg (· * _) ((congr_arg ι hτ).trans (IsLocalization.Away.lift_eq c hj c')))
  refine dvd_of_zpow_eq_mul_pow (B := B) (R := E) (R' := E') _ heQ hN (τ := σ) (v := Units.map ι v)
    rfl (t' ^ m) ?_
  rw [← hτ', mul_zpow, ← map_zpow, h₀, map_pow, ← map_zpow, mul_comm]

end StatementNotions.EtaleCohomology
