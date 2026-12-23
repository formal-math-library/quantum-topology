/-
Orthogonal splitting of a torsion module with a nondegenerate sesquilinear pairing into cyclic
summands with conjugation invariant orders.
-/
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Splitting a sesquilinear torsion pairing

Let `R` be a principal ideal domain with an endomorphism `σ` in which the nonzero integers are
units, `K` its field of fractions and `M` a finite module, killed by `Δ ≠ 0`, with a pairing
`β` into `K ⧸ R` that is linear on the left, `σ`-linear on the right and nondegenerate on the
left.  If `u - σ u` is prime to `Δ` for some `u`, polarisation shows that some `a` pairs with
itself to a value of the same order as the module; the submodule that it generates splits off.
So `M` is a sum of cyclic modules `R ⧸ (d)` with `σ d` associated to `d` and `d ∣ Δ`.
-/

namespace StandardForms.LevineModules

variable {R K M : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup M] [Module R M]

omit [IsFractionRing R K] in
/-- The class of the fraction `g / d` modulo `R`, multiplied by `f`. -/
theorem smul_mk_div (f g d : R) :
    f • (Submodule.Quotient.mk (algebraMap R K g / algebraMap R K d) :
        K ⧸ (1 : Submodule R K)) =
      Submodule.Quotient.mk (algebraMap R K (f * g) / algebraMap R K d) := by
  rw [← Submodule.Quotient.mk_smul, Algebra.smul_def, map_mul, mul_div_assoc]

/-- A fraction `g / d` is integral exactly when `d` divides `g`. -/
theorem mk_div_eq_zero_iff {g d : R} (hd : d ≠ 0) :
    (Submodule.Quotient.mk (algebraMap R K g / algebraMap R K d) : K ⧸ (1 : Submodule R K)) = 0 ↔
      d ∣ g := by
  have hd' : algebraMap R K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hd
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, IsFractionRing.injective R K ?_⟩
    rw [map_mul, hr, mul_div_cancel₀ _ hd']
  · rintro ⟨r, rfl⟩
    exact ⟨r, by rw [map_mul, mul_div_cancel_left₀ _ hd']⟩

/-- A class modulo `R` that `d` kills is the class of a fraction with denominator `d`. -/
theorem exists_eq_mk_div {d : R} (hd : d ≠ 0) {v : K ⧸ (1 : Submodule R K)} (h : d • v = 0) :
    ∃ g, v = Submodule.Quotient.mk (algebraMap R K g / algebraMap R K d) := by
  have hd' : algebraMap R K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hd
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_one] at h
  obtain ⟨r, hr⟩ := h
  exact ⟨r, by rw [hr, Algebra.smul_def, mul_div_cancel_left₀ _ hd']⟩

/-- A quadratic expression `v₀ + n v₁ + n ^ 2 v₂` with `v₀` or `v₂` not zero vanishes for
finitely many natural numbers `n` only, if the nonzero integers are units. -/
theorem finite_setOf_quadratic_eq_zero {N : Type*} [AddCommGroup N] [Module R N]
    (hint : ∀ n : ℤ, n ≠ 0 → IsUnit (n : R)) {v₀ v₁ v₂ : N} (h : v₀ ≠ 0 ∨ v₂ ≠ 0) :
    {n : ℕ | v₀ + (n : R) • v₁ + ((n : R) * n) • v₂ = 0}.Finite := by
  by_contra hinf
  rw [← Set.not_infinite, not_not] at hinf
  obtain ⟨i, hi⟩ := hinf.nonempty
  obtain ⟨j, hj, hji⟩ := (hinf.sdiff (Set.finite_singleton i)).nonempty
  obtain ⟨k, hk, hkij⟩ := (hinf.sdiff (Set.toFinite {i, j})).nonempty
  simp only [Set.mem_singleton_iff, Set.mem_insert_iff, not_or] at hji hkij
  have cancel : ∀ {a b : ℕ}, a ≠ b → ∀ w : N, ((a : R) - b) • w = 0 → w = 0 := by
    intro a b hab w hw
    have hu : IsUnit ((a : R) - b) := by
      have := hint ((a : ℤ) - b) (sub_ne_zero.2 (by exact_mod_cast hab))
      simpa using this
    exact hu.smul_eq_zero.1 hw
  have key : ∀ {a b : ℕ}, a ∈ {n : ℕ | v₀ + (n : R) • v₁ + ((n : R) * n) • v₂ = 0} →
      b ∈ {n : ℕ | v₀ + (n : R) • v₁ + ((n : R) * n) • v₂ = 0} → a ≠ b →
      v₁ + ((a : R) + b) • v₂ = 0 := by
    intro a b ha hb hab
    refine cancel hab _ ?_
    calc ((a : R) - b) • (v₁ + ((a : R) + b) • v₂)
        = (v₀ + (a : R) • v₁ + ((a : R) * a) • v₂) -
            (v₀ + (b : R) • v₁ + ((b : R) * b) • v₂) := by module
      _ = 0 := by rw [ha, hb, sub_zero]
  have h₂ : v₂ = 0 := by
    refine cancel (Ne.symm hkij.2) _ ?_
    calc ((j : R) - k) • v₂
        = (v₁ + ((i : R) + j) • v₂) - (v₁ + ((i : R) + k) • v₂) := by module
      _ = 0 := by
        rw [key hi hj (Ne.symm hji), key hi hk (Ne.symm hkij.1), sub_zero]
  have h₁ : v₁ = 0 := by simpa [h₂] using key hi hj (Ne.symm hji)
  have hi' : v₀ + (i : R) • v₁ + ((i : R) * i) • v₂ = 0 := hi
  rcases h with h | h
  · exact h (by simpa [h₁, h₂] using hi')
  · exact h h₂

variable (σ : R →+* R) (β : M → M → K ⧸ (1 : Submodule R K))

omit [IsFractionRing R K] in
variable {σ β} in
/-- Finitely many values `f • β x x` which are not identically zero on a submodule are nonzero at
one common vector, if the nonzero integers are units. -/
theorem exists_forall_smul_self_ne_zero (hint : ∀ n : ℤ, n ≠ 0 → IsUnit (n : R))
    (hadd : ∀ x x' y, β (x + x') y = β x y + β x' y)
    (hsmul : ∀ (r : R) x y, β (r • x) y = r • β x y)
    (haddr : ∀ x y y', β x (y + y') = β x y + β x y')
    (hsmulr : ∀ (r : R) x y, β x (r • y) = σ r • β x y)
    {N : Submodule R M} (s : Finset R) (hs : ∀ f ∈ s, ∃ x ∈ N, f • β x x ≠ 0) :
    ∃ a ∈ N, ∀ f ∈ s, f • β a a ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, N.zero_mem, fun f hf => absurd hf (Finset.notMem_empty f)⟩
  | insert f s _ ih =>
    obtain ⟨a, haN, ha⟩ := ih fun g hg => hs g (Finset.mem_insert_of_mem hg)
    obtain ⟨b, hbN, hb⟩ := hs f (Finset.mem_insert_self f s)
    have hexp : ∀ (g : R) (n : ℕ), g • β (a + (n : R) • b) (a + (n : R) • b) =
        g • β a a + (n : R) • (g • β a b + g • β b a) + ((n : R) * n) • (g • β b b) := by
      intro g n
      rw [hadd, haddr, haddr, hsmul, hsmul, hsmulr, hsmulr, map_natCast]
      module
    let bad : R → Set ℕ := fun g =>
      {n : ℕ | g • β a a + (n : R) • (g • β a b + g • β b a) + ((n : R) * n) • (g • β b b) = 0}
    have hfin : ((⋃ g ∈ s, bad g) ∪ bad f).Finite := by
      refine Set.Finite.union (s.finite_toSet.biUnion fun g hg => ?_) ?_
      · exact finite_setOf_quadratic_eq_zero hint (Or.inl (ha g hg))
      · exact finite_setOf_quadratic_eq_zero hint (Or.inr hb)
    obtain ⟨n, hn⟩ := hfin.exists_notMem
    rw [Set.mem_union, not_or] at hn
    refine ⟨a + (n : R) • b, N.add_mem haN (N.smul_mem _ hbN), fun g hg => ?_⟩
    rw [hexp g n]
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact hn.2
    · exact fun h => hn.1 (Set.mem_biUnion hg h)

variable [IsDomain R] [IsPrincipalIdealRing R] [IsNoetherian R M]

/-- **Orthogonal splitting into cyclic modules.**  A finite module killed by `Δ ≠ 0` with a left
nondegenerate sesquilinear pairing into `K ⧸ R` is a product of cyclic modules with orders that
divide `Δ` and are associated to their conjugates, if the nonzero integers are units and `Δ` is
prime to some `u - σ u`. -/
theorem exists_linearEquiv_pi_quotient_of_sesquilinear
    (hint : ∀ n : ℤ, n ≠ 0 → IsUnit (n : R)) (hσ : ∀ r, σ (σ r) = r) {Δ u : R} (hΔ0 : Δ ≠ 0)
    (hΔ : ∀ x : M, Δ • x = 0) (hu : IsCoprime (u - σ u) Δ)
    (hadd : ∀ x x' y, β (x + x') y = β x y + β x' y)
    (hsmul : ∀ (r : R) x y, β (r • x) y = r • β x y)
    (haddr : ∀ x y y', β x (y + y') = β x y + β x y')
    (hsmulr : ∀ (r : R) x y, β x (r • y) = σ r • β x y)
    (hnd : ∀ x, (∀ y, β x y = 0) → x = 0) :
    ∃ (k : ℕ) (d : Fin k → R), (∀ i, Associated (σ (d i)) (d i) ∧ d i ∣ Δ) ∧
      Nonempty (M ≃ₗ[R] ((i : Fin k) → R ⧸ Ideal.span {d i})) := by
  classical
  suffices key : ∀ (C N : Submodule R M), IsCompl C N →
      (∀ x ∈ N, (∀ y ∈ N, β x y = 0) → x = 0) →
      ∃ (k : ℕ) (d : Fin k → R), (∀ i, Associated (σ (d i)) (d i) ∧ d i ∣ Δ) ∧
        Nonempty (N ≃ₗ[R] ((i : Fin k) → R ⧸ Ideal.span {d i})) by
    obtain ⟨k, d, hd, ⟨e⟩⟩ :=
      key ⊥ ⊤ isCompl_bot_top fun x _ h => hnd x fun y => h y Submodule.mem_top
    exact ⟨k, d, hd, ⟨Submodule.topEquiv.symm.trans e⟩⟩
  intro C
  induction C using (wellFounded_gt (α := Submodule R M)).induction with
  | h C ih =>
  intro N hCN hN
  rcases eq_or_ne N ⊥ with rfl | hN0
  · exact ⟨0, Fin.elim0, fun i => i.elim0,
      ⟨⟨(0 : ↥(⊥ : Submodule R M) →ₗ[R] _), 0, fun x => Subsingleton.elim _ _,
        fun x => funext fun i => i.elim0⟩⟩⟩
  -- the exact order `d` of the summand
  obtain ⟨d, hdspan⟩ := (IsPrincipalIdealRing.principal N.annihilator).principal
  have hann : ∀ f, (∀ x ∈ N, f • x = 0) ↔ d ∣ f := fun f => by
    rw [← Submodule.mem_annihilator, hdspan, Ideal.submodule_span_eq, Ideal.mem_span_singleton]
  have hdΔ : d ∣ Δ := (hann Δ).1 fun x _ => hΔ x
  have hd0 : d ≠ 0 := fun h => hΔ0 (zero_dvd_iff.1 (h ▸ hdΔ))
  have hdunit : ¬IsUnit d := fun h => hN0 <| (Submodule.eq_bot_iff N).2 fun x hx => by
    simpa using (hann 1).2 h.dvd x hx
  have hzero : ∀ f, (∀ x ∈ N, ∀ y ∈ N, f • β x y = 0) → d ∣ f := fun f hf =>
    (hann f).1 fun x hx => hN _ (N.smul_mem f hx) fun y hy => by rw [hsmul, hf x hx y hy]
  have hβzero : ∀ y, β y 0 = 0 := fun y => by simpa using haddr y 0 0
  have hdσ : d ∣ σ d := hzero _ fun x hx y hy => by
    rw [← hsmulr, (hann d).2 dvd_rfl y hy, hβzero]
  have hass : Associated (σ d) d := by
    refine associated_of_dvd_dvd ?_ hdσ
    have h := map_dvd σ hdσ
    rwa [hσ] at h
  -- polarisation: no proper divisor of `d` kills all the values `β x x`
  have hpol : ∀ f, ¬d ∣ f → ∃ x ∈ N, f • β x x ≠ 0 := by
    intro f hf
    by_contra hno
    push Not at hno
    refine hf (hzero f fun x hx y hy => ?_)
    have h1 : ∀ x ∈ N, ∀ y ∈ N, f • β x y + f • β y x = 0 := fun x hx y hy => by
      have h := hno (x + y) (N.add_mem hx hy)
      rw [hadd, haddr, haddr, smul_add, smul_add, smul_add, hno x hx, hno y hy] at h
      simpa using h
    have h2 : (u - σ u) • (f • β x y) = 0 := by
      have h := h1 (u • x) (N.smul_mem u hx) y hy
      rw [hsmul, hsmulr, eq_neg_of_add_eq_zero_right (h1 x hx y hy) |> fun e =>
        show f • (σ u • β y x) = σ u • (-(f • β x y)) by rw [smul_comm, e]] at h
      rw [← h]
      module
    obtain ⟨a, b, hab⟩ := hu
    have h3 : Δ • (f • β x y) = 0 := by
      rw [smul_comm, ← hsmul, hΔ]
      have hz : β 0 y = 0 := by simpa using hadd 0 0 y
      rw [hz, smul_zero]
    calc f • β x y = (a * (u - σ u) + b * Δ) • (f • β x y) := by rw [hab, one_smul]
      _ = 0 := by rw [add_smul, mul_smul, mul_smul, h2, h3, smul_zero, smul_zero, add_zero]
  -- a vector pairing with itself to a value of exact order `d`
  choose e he using fun (p : {p // p ∈ UniqueFactorizationMonoid.factors d}) =>
    UniqueFactorizationMonoid.dvd_of_mem_factors p.2
  obtain ⟨a, haN, ha⟩ := exists_forall_smul_self_ne_zero (σ := σ) (β := β) hint hadd hsmul haddr
    hsmulr (N := N) ((UniqueFactorizationMonoid.factors d).toFinset.attach.image
      fun (p : ↥(UniqueFactorizationMonoid.factors d).toFinset) => e ⟨p.1, Multiset.mem_toFinset.1 p.2⟩) (by
    intro f hf
    obtain ⟨⟨p, hp⟩, -, rfl⟩ := Finset.mem_image.1 hf
    refine hpol _ fun hdvd => ?_
    have hp' := Multiset.mem_toFinset.1 hp
    have hirr := UniqueFactorizationMonoid.irreducible_of_factor p hp'
    obtain ⟨c, hc⟩ := hdvd
    have hde : d = p * e ⟨p, hp'⟩ := he ⟨p, hp'⟩
    have : d * 1 = d * (p * c) := by
      conv_lhs => rw [mul_one, hde, hc]
      ring
    exact hirr.not_isUnit (IsUnit.of_mul_eq_one c (mul_left_cancel₀ hd0 this).symm))
  have hda : d • a = 0 := (hann d).2 dvd_rfl a haN
  have hz : ∀ y, β 0 y = 0 := fun y => by simpa using hadd 0 0 y
  obtain ⟨g, hg⟩ := exists_eq_mk_div hd0
    (show d • β a a = 0 by rw [← hsmul, hda, hz])
  have hcop : IsCoprime g d := by
    refine isCoprime_of_prime_dvd (fun h => hd0 h.2) fun p hp hpg hpd => ?_
    obtain ⟨q, hq, hpq⟩ :=
      UniqueFactorizationMonoid.exists_mem_factors_of_dvd hd0 hp.irreducible hpd
    refine ha (e ⟨q, hq⟩) (Finset.mem_image.2
      ⟨⟨q, Multiset.mem_toFinset.2 hq⟩, Finset.mem_attach _ _, rfl⟩) ?_
    rw [hg, smul_mk_div, mk_div_eq_zero_iff hd0]
    obtain ⟨g', rfl⟩ := hpq.symm.dvd.trans hpg
    exact ⟨g', (mul_left_comm _ _ _).trans <| (mul_assoc _ _ _).symm.trans <|
      congrArg (· * g') (he ⟨q, hq⟩).symm⟩
  have horder : ∀ f : R, f • β a a = 0 → d ∣ f := fun f hf => by
    rw [hg, smul_mk_div, mk_div_eq_zero_iff hd0] at hf
    exact hcop.symm.dvd_of_dvd_mul_right hf
  -- the orthogonal complement of `a` inside `N`
  let evalA : M →ₗ[R] K ⧸ (1 : Submodule R K) :=
    { toFun := fun x => β x a
      map_add' := fun x x' => hadd x x' a
      map_smul' := fun r x => hsmul r x a }
  let N' : Submodule R M := N ⊓ LinearMap.ker evalA
  have hN'mem : ∀ x, x ∈ N' ↔ x ∈ N ∧ β x a = 0 := fun x => Iff.rfl
  have hsplit : ∀ x ∈ N, ∃ f : R, x - f • a ∈ N' := by
    intro x hx
    obtain ⟨h, hh⟩ := exists_eq_mk_div hd0
      (show d • β x a = 0 by rw [← hsmul, (hann d).2 dvd_rfl x hx, hz])
    obtain ⟨r, s, hrs⟩ := hcop
    refine ⟨h * r, (hN'mem _).2 ⟨N.sub_mem hx (N.smul_mem _ haN), ?_⟩⟩
    rw [sub_eq_add_neg, hadd, ← neg_smul, hsmul, hh, hg, smul_mk_div, ← Submodule.Quotient.mk_add,
      ← add_div, ← map_add, mk_div_eq_zero_iff hd0]
    exact ⟨h * s, by linear_combination (-h : R) * hrs⟩
  have hdisj : ∀ f : R, f • a ∈ N' → f • a = 0 := by
    intro f hf
    have h := ((hN'mem _).1 hf).2
    rw [hsmul] at h
    obtain ⟨c, rfl⟩ := horder f h
    rw [mul_comm, mul_smul, hda, smul_zero]
  have haC : a ∉ C := fun haC => hdunit <| by
    have h0 : a = 0 := Submodule.disjoint_def.1 hCN.disjoint a haC haN
    exact isUnit_of_dvd_one (horder 1 (by rw [one_smul, h0, hz]))
  have hlt : C < C ⊔ Submodule.span R {a} := by
    refine lt_of_le_of_ne le_sup_left fun h => haC ?_
    rw [h]
    exact le_sup_right (a := C) (Submodule.mem_span_singleton_self a)
  have hC'N' : IsCompl (C ⊔ Submodule.span R {a}) N' := by
    refine ⟨Submodule.disjoint_def.2 fun x hx hxN' => ?_, ?_⟩
    · obtain ⟨c, hc, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have hc0 : c = 0 := by
        refine Submodule.disjoint_def.1 hCN.disjoint c hc ?_
        have := N.sub_mem ((hN'mem _).1 hxN').1 (N.smul_mem f haN)
        rwa [add_sub_cancel_right] at this
      rw [hc0, zero_add] at hxN' ⊢
      exact hdisj f hxN'
    · rw [codisjoint_iff, eq_top_iff]
      intro m _
      obtain ⟨c, hc, n, hn, rfl⟩ :=
        Submodule.mem_sup.1 (hCN.sup_eq_top ▸ Submodule.mem_top : m ∈ C ⊔ N)
      obtain ⟨f, hf⟩ := hsplit n hn
      refine Submodule.mem_sup.2 ⟨c + f • a, Submodule.add_mem_sup hc
        (Submodule.smul_mem _ f (Submodule.mem_span_singleton_self a)), _, hf, by abel⟩
  have hN' : ∀ x ∈ N', (∀ y ∈ N', β x y = 0) → x = 0 := by
    intro x hx h
    refine hN x hx.1 fun y hy => ?_
    obtain ⟨f, hf⟩ := hsplit y hy
    rw [← sub_add_cancel y (f • a), haddr, h _ hf, hsmulr, ((hN'mem x).1 hx).2, smul_zero,
      add_zero]
  obtain ⟨k, d', hd', ⟨E⟩⟩ := ih _ hlt N' hC'N' hN'
  -- the splitting of `N`
  let F : (R ⧸ Ideal.span {d}) →ₗ[R] N :=
    Submodule.liftQ _ (LinearMap.toSpanSingleton R N ⟨a, haN⟩) fun r hr => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hr
      refine Subtype.ext ?_
      show (d * c) • a = 0
      rw [mul_comm, mul_smul, hda, smul_zero]
  have hF : ∀ r, (F (Submodule.Quotient.mk r) : M) = r • a := fun r => rfl
  let Φ : ((R ⧸ Ideal.span {d}) × N') →ₗ[R] N := F.coprod (Submodule.inclusion inf_le_left)
  have hΦ : Function.Bijective Φ := by
    refine ⟨?_, fun x => ?_⟩
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨q, n⟩ h
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have h' : r • a + (n : M) = 0 := congrArg Subtype.val h
      have hr : r • a ∈ N' := by
        rw [eq_neg_of_add_eq_zero_left h']
        exact N'.neg_mem n.2
      have hr0 : r • a = 0 := hdisj r hr
      have hn : (n : M) = 0 := by rwa [hr0, zero_add] at h'
      refine Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 (Ideal.mem_span_singleton.2 ?_))
        (Subtype.ext hn)
      exact horder r (by rw [← hsmul, hr0, hz])
    · obtain ⟨f, hf⟩ := hsplit x x.2
      exact ⟨(Submodule.Quotient.mk f, ⟨_, hf⟩), Subtype.ext (by
        show f • a + ((x : M) - f • a) = x
        abel)⟩
  refine ⟨k + 1, Fin.cons d d', Fin.cases ⟨hass, hdΔ⟩ fun i => hd' i, ⟨?_⟩⟩
  exact (LinearEquiv.ofBijective Φ hΦ).symm.trans <|
    ((LinearEquiv.refl R (R ⧸ Ideal.span {d})).prodCongr E).trans
      (Fin.consLinearEquiv R fun i : Fin (k + 1) => R ⧸ Ideal.span {(Fin.cons d d' : _ → R) i})

end StandardForms.LevineModules
