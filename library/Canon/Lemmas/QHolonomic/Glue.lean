import Canon.QHolonomic.Holonomic
import Canon.Lemmas.QHolonomic.Action
import Canon.Lemmas.QHolonomic.Summation
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# From growth of the spaces of shifts to `q`-holonomicity

The elementary growth condition `HasGrowth` on a function `F` on the lattice `ι → ℤ` with values
in a field `K` implies that the restriction of `F` to the points with non-negative coordinates
is `q`-holonomic over a domain `R` contained in `K`, when `q` is a power of the unit `v` of `K`
used to measure growth and `K` has finite rank over `R`. In one variable a `q`-holonomic
function satisfies a nontrivial recursion relation.

## Main results

* `QHolonomic.isQHolonomic_of_hasGrowth`: growth implies `q`-holonomicity, for `K`-valued
  functions.
* `QHolonomic.IsQHolonomic.of_recursionIdeal_le`, `QHolonomic.IsQHolonomic.comp_linearMap`:
  `q`-holonomicity passes to functions with a larger recursion ideal.
* `QHolonomic.IsQHolonomic.recursionIdeal_ne_bot`: in one variable the recursion ideal of a
  `q`-holonomic function is not zero.
* `QHolonomic.isQHolonomic_of_recursionIdeal_ne_bot`: conversely, in one variable, over a domain
  and for a generic `q`, a function with a nonzero recursion ideal is `q`-holonomic.
* `QHolonomic.pow_T_one_injective`: the variable of `ℤ[T;T⁻¹]` is generic.
* `QHolonomic.IsQHolonomic.extend`: over a domain, extension by a dummy variable keeps
  `q`-holonomicity.
* `QHolonomic.isQHolonomic_map_of_hasGrowth`: the form used for functions with values in a ring
  `B` that is finite over the image of `R`.

* `QHolonomic.QWeylAlgebra.mul_mem_degreeLE`, `QHolonomic.linearIndependent_shifts_indicator`:
  degrees add under products, and the twisted shifts of the indicator function of the powers of
  two in the first of two variables are linearly independent; they show that in two variables a
  function with a nonzero recursion ideal need not be `q`-holonomic.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace QHolonomic

/-- The powers of the variable `T` of `ℤ[T;T⁻¹]` are pairwise distinct: `q = T 1` is generic. -/
theorem pow_T_one_injective :
    Function.Injective fun k : ℕ => (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ k := by
  intro a b h
  have h1 := congrArg
    (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)) h
  simp only [map_pow, LaurentPolynomial.eval₂_T, zpow_one, Units.val_mk0] at h1
  exact pow_right_injective₀ two_pos (by norm_num) h1

open Cardinal

/-- The rank over a domain `R` of a finite-dimensional vector space over a field `K` that
contains `R` and has finite rank over it: the product of the rank of `K` over `R` and the
dimension over `K`. -/
theorem rank_eq_finrank_mul_finrank {R K N : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [FaithfulSMul R K] (hK : 0 < Module.finrank R K) [AddCommGroup N] [Module K N]
    [Module R N] [IsScalarTower R K N] [Module.Finite K N] :
    Module.rank R N = ((Module.finrank R K * Module.finrank K N : ℕ) : Cardinal) := by
  let := FractionRing.liftAlgebra R K
  have := FractionRing.isScalarTower_liftAlgebra R K
  let : Module (FractionRing R) N := Module.compHom N (algebraMap (FractionRing R) K)
  have h1 : IsScalarTower (FractionRing R) K N :=
    IsScalarTower.of_algebraMap_smul fun r x => rfl
  have h2 : IsScalarTower R (FractionRing R) N := by
    refine IsScalarTower.of_algebraMap_smul fun r x => ?_
    change algebraMap (FractionRing R) K (algebraMap R (FractionRing R) r) • x = r • x
    rw [← IsScalarTower.algebraMap_apply, algebraMap_smul]
  have h3 : Module.finrank (FractionRing R) K = Module.finrank R K :=
    IsFractionRing.finrank_right_eq R (FractionRing R) K
  have h4 : Module.Finite (FractionRing R) K := Module.finite_of_finrank_pos (h3 ▸ hK)
  have h5 : Module.Finite (FractionRing R) N := Module.Finite.trans K N
  rw [← IsFractionRing.rank_right_eq R (FractionRing R) N, ← Module.finrank_eq_rank,
    ← Module.finrank_mul_finrank (FractionRing R) K N, h3]

section Degree

variable {R : Type*} [CommRing R] {q : R} {ι : Type*}

/-- The filtration by the degree is increasing. -/
theorem QWeylAlgebra.degreeLE_mono {m m' : ℕ} (h : m ≤ m') :
    QWeylAlgebra.degreeLE q ι m ≤ QWeylAlgebra.degreeLE q ι m' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨l, hl.trans h, rfl⟩

/-- The monomial `Q i ^ a * E i ^ b` has degree at most `a + b`. -/
theorem QWeylAlgebra.Q_pow_mul_E_pow_mem_degreeLE (i : ι) (a b : ℕ) :
    QWeylAlgebra.Q q i ^ a * QWeylAlgebra.E q i ^ b ∈ QWeylAlgebra.degreeLE q ι (a + b) := by
  refine Submodule.subset_span
    ⟨List.replicate a (Sum.inl i) ++ List.replicate b (Sum.inr i), by simp, ?_⟩
  simp [List.prod_replicate]

variable [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommMonoid M] [Module R M]

/-- The operators of degree at most `m` send `f` into the span of the twisted shifts of `f` with
exponents at most `m`. -/
theorem map_evalAt_degreeLE_le (f : (ι → ℕ) → M) (m : ℕ) :
    Submodule.map (evalAt q f) (QWeylAlgebra.degreeLE q ι m) ≤
      Submodule.span R
        {g | ∃ a b : ι → ℕ, (∀ i, a i ≤ m) ∧ (∀ i, b i ≤ m) ∧ g = twist q a b f} := by
  rw [QWeylAlgebra.degreeLE, Submodule.map_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
  obtain ⟨c, a, b, ha, hb, h⟩ := exists_toEnd_listProd (q := q) (M := M) l
  rw [evalAt_apply, h f]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨a, b, fun i => (ha i).trans hl, fun i => (hb i).trans hl, rfl⟩)

end Degree

section Quotient

universe u v w

variable {R : Type u} [CommRing R] {q : R} {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Type w}
  [AddCommGroup M] [Module R M]

omit [Fintype ι] in
/-- The image of `F_m` in the quotient by the recursion ideal of `f` embeds into the space of
the functions `P • f` with `P` of degree at most `m`, so its rank is at most the rank of that
space. -/
theorem lift_rank_map_mkQ_degreeLE_le (f : (ι → ℕ) → M) (m : ℕ) :
    Cardinal.lift.{max v w} (Module.rank R
        ↥(Submodule.map ((recursionIdeal q f).restrictScalars R).mkQ
          (QWeylAlgebra.degreeLE q ι m))) ≤
      Cardinal.lift.{max u v} (Module.rank R
        ↥(Submodule.map (evalAt q f) (QWeylAlgebra.degreeLE q ι m))) := by
  have hker : (recursionIdeal q f).restrictScalars R = LinearMap.ker (evalAt q f) :=
    (ker_evalAt f).symm
  set I := (recursionIdeal q f).restrictScalars R
  set L := I.liftQ (evalAt q f) hker.le with hL
  have hLinj : Function.Injective L :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ hker)
  have hmap : Submodule.map L (Submodule.map I.mkQ (QWeylAlgebra.degreeLE q ι m)) =
      Submodule.map (evalAt q f) (QWeylAlgebra.degreeLE q ι m) := by
    rw [← Submodule.map_comp, Submodule.liftQ_mkQ]
  have h1 := (L.submoduleMap
    (Submodule.map I.mkQ (QWeylAlgebra.degreeLE q ι m))).lift_rank_le_of_injective
      (LinearMap.submoduleMap_injective hLinj _)
  rw [hmap] at h1
  exact h1

/-- If the twisted shifts of `f` with exponents at most `m` lie in the span of a finite set of
functions, then the rank of the image of `F_m` in the quotient by the recursion ideal of `f` is
at most the number of these functions. -/
theorem rank_map_mkQ_degreeLE_le_card [Nontrivial R] {f : (ι → ℕ) → M} {m : ℕ}
    (s : Finset ((ι → ℕ) → M))
    (hmem : ∀ a b : ι → ℕ, (∀ i, a i ≤ m) → (∀ i, b i ≤ m) →
      twist q a b f ∈ Submodule.span R (s : Set ((ι → ℕ) → M))) :
    Module.rank R ↥(Submodule.map ((recursionIdeal q f).restrictScalars R).mkQ
      (QWeylAlgebra.degreeLE q ι m)) ≤ (s.card : Cardinal) := by
  have h1 := lift_rank_map_mkQ_degreeLE_le (q := q) f m
  have h2 : Submodule.map (evalAt q f) (QWeylAlgebra.degreeLE q ι m) ≤
      Submodule.span R (s : Set ((ι → ℕ) → M)) := by
    refine (map_evalAt_degreeLE_le f m).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact hmem a b ha hb
  have h3 := (Submodule.rank_mono h2).trans (rank_span_finset_le s)
  have h4 := h1.trans (Cardinal.lift_le.2 h3)
  rw [Cardinal.lift_natCast] at h4
  exact Cardinal.lift_le_nat_iff.1 h4

/-- A criterion for `q`-holonomicity over a domain, for a generic `q`: `f` is `q`-holonomic when, for every `m`, its twisted
shifts with exponents at most `m` lie in the span of at most `C * (m + 1) ^ r` functions, with
`r` the number of variables. -/
theorem isQHolonomic_of_forall_twist_mem [IsDomain R] (hq : Function.Injective fun k : ℕ => q ^ k)
    {f : (ι → ℕ) → M} (C : ℕ)
    (h : ∀ m : ℕ, ∃ s : Finset ((ι → ℕ) → M), s.card ≤ C * (m + 1) ^ Fintype.card ι ∧
      ∀ a b : ι → ℕ, (∀ i, a i ≤ m) → (∀ i, b i ≤ m) →
        twist q a b f ∈ Submodule.span R (s : Set ((ι → ℕ) → M))) :
    IsQHolonomic q f := by
  refine ⟨inferInstance, hq, C, fun m => ?_⟩
  obtain ⟨s, hs, hmem⟩ := h m
  exact (rank_map_mkQ_degreeLE_le_card s hmem).trans (Nat.cast_le.2 hs)

end Quotient

section Field

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {ι : Type*} [Fintype ι]

/-- Restriction of a function on the lattice `ι → ℤ` to the points with non-negative
coordinates. -/
def natRestrict (K : Type*) [Field K] (ι : Type*) : ((ι → ℤ) → K) →ₗ[K] ((ι → ℕ) → K) :=
  LinearMap.funLeft K K fun (n : ι → ℕ) (i : ι) => (n i : ℤ)

omit [Fintype ι] in
theorem natRestrict_apply (F : (ι → ℤ) → K) (n : ι → ℕ) :
    natRestrict K ι F n = F fun i => (n i : ℤ) :=
  rfl

/-- A twisted shift of the restriction of `F` is the restriction of a shift of `F`, when `q` is
the `e`-th power of `v`. -/
theorem twist_natRestrict {q : R} {v : Kˣ} {e : ℕ} (hq : algebraMap R K q = ((v ^ e : Kˣ) : K))
    (a b : ι → ℕ) (F : (ι → ℤ) → K) :
    twist q a b (natRestrict K ι F) = natRestrict K ι fun x =>
      qchar v (fun i => (e : ℤ) * (a i : ℤ)) x * F (x + fun i => (b i : ℤ)) := by
  funext n
  simp only [twist, natRestrict_apply, Algebra.smul_def, map_pow, hq]
  congr 1
  simp only [qchar]
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, ← zpow_natCast]
  congr 2
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

variable [DecidableEq ι] [IsDomain R] [FaithfulSMul R K]

/-- From growth to `q`-holonomicity: let `K` be a field of finite rank over a domain `R` and let
`q : R` be the `e`-th power of the unit `v` of `K`. If the spaces of shifts of a function `F` on
the lattice `ι → ℤ` grow at most like `(m + 1) ^ r`, with `r` the number of variables, then the
restriction of `F` to the points with non-negative coordinates is `q`-holonomic. -/
theorem isQHolonomic_of_hasGrowth (hK : 0 < Module.finrank R K) {q : R}
    (hqgen : Function.Injective fun k : ℕ => q ^ k) {v : Kˣ} {e : ℕ}
    (hq : algebraMap R K q = ((v ^ e : Kˣ) : K)) {F : (ι → ℤ) → K}
    (hF : HasGrowth v (Fintype.card ι) F) :
    IsQHolonomic q fun n : ι → ℕ => F fun i => (n i : ℤ) := by
  obtain ⟨C, hC⟩ := hF
  refine ⟨inferInstance, hqgen, Module.finrank R K * C * (e + 1) ^ Fintype.card ι, fun m => ?_⟩
  have hf : (fun n : ι → ℕ => F fun i => (n i : ℤ)) = natRestrict K ι F := rfl
  rw [hf]
  set f : (ι → ℕ) → K := natRestrict K ι F
  set V' : Submodule K ((ι → ℕ) → K) :=
    Submodule.map (natRestrict K ι) (shiftSpan v ((e + 1) * m) F) with hV'
  have hfd : FiniteDimensional K (shiftSpan v ((e + 1) * m) F) := finiteDimensional_shiftSpan _ _ _
  have hV'fd : Module.Finite K V' := Module.Finite.map _ _
  -- the operators of degree at most `m` send `f` into the restrictions of the shifts of `F`
  have hA : Submodule.map (evalAt q f) (QWeylAlgebra.degreeLE q ι m) ≤ V'.restrictScalars R := by
    refine (map_evalAt_degreeLE_le f m).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨a, b, ha, hb, rfl⟩
    change twist q a b f ∈ V'
    rw [twist_natRestrict hq]
    refine Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, _, ?_, ?_, rfl⟩)
    · rw [mem_box]
      intro i
      rw [abs_of_nonneg (by positivity)]
      have := ha i
      have h1 : e * a i ≤ (e + 1) * m := Nat.mul_le_mul (Nat.le_succ e) this
      exact_mod_cast h1
    · rw [mem_box]
      intro i
      rw [abs_of_nonneg (by positivity)]
      have := hb i
      have h1 : b i ≤ (e + 1) * m := this.trans (Nat.le_mul_of_pos_left m (Nat.succ_pos e))
      exact_mod_cast h1
  -- the rank of the space of these restrictions
  have hB : Module.rank R ↥(V'.restrictScalars R) ≤
      ((Module.finrank R K * C * (e + 1) ^ Fintype.card ι * (m + 1) ^ Fintype.card ι : ℕ) :
        Cardinal) := by
    have h1 : Module.rank R ↥(V'.restrictScalars R) = Module.rank R ↥V' := rfl
    rw [h1, rank_eq_finrank_mul_finrank hK]
    have h2 : Module.finrank K V' ≤ C * ((e + 1) * m + 1) ^ Fintype.card ι :=
      (Submodule.finrank_map_le _ _).trans (hC _)
    have h3 : ((e + 1) * m + 1) ^ Fintype.card ι ≤
        (e + 1) ^ Fintype.card ι * (m + 1) ^ Fintype.card ι := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by nlinarith) _
    have h4 : Module.finrank R K * Module.finrank K V' ≤
        Module.finrank R K * C * (e + 1) ^ Fintype.card ι * (m + 1) ^ Fintype.card ι := by
      calc Module.finrank R K * Module.finrank K V'
          ≤ Module.finrank R K * (C * ((e + 1) * m + 1) ^ Fintype.card ι) :=
            Nat.mul_le_mul_left _ h2
        _ ≤ Module.finrank R K * (C * ((e + 1) ^ Fintype.card ι * (m + 1) ^ Fintype.card ι)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
        _ = _ := by ring
    exact_mod_cast h4
  -- transfer to the quotient by the recursion ideal
  have h1 := lift_rank_map_mkQ_degreeLE_le (q := q) f m
  have h2 := (Submodule.rank_mono hA).trans hB
  have h3 := h1.trans (Cardinal.lift_le.2 h2)
  rw [Cardinal.lift_natCast] at h3
  exact Cardinal.lift_le_nat_iff.1 h3

end Field

section Module

variable {R : Type*} [CommRing R] {q : R} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [AddCommMonoid M] [Module R M]

/-- A function whose recursion ideal contains the recursion ideal of a `q`-holonomic function
is `q`-holonomic. -/
theorem IsQHolonomic.of_recursionIdeal_le {M' : Type*} [AddCommMonoid M'] [Module R M']
    {f : (ι → ℕ) → M} {g : (ι → ℕ) → M'} (hf : IsQHolonomic q f)
    (h : recursionIdeal q f ≤ recursionIdeal q g) : IsQHolonomic q g := by
  obtain ⟨hR, hq, C, hC⟩ := hf
  refine ⟨hR, hq, C, fun m => le_trans ?_ (hC m)⟩
  have hle : (recursionIdeal q f).restrictScalars R ≤ (recursionIdeal q g).restrictScalars R :=
    fun P hP => h hP
  have hmap : Submodule.map ((recursionIdeal q g).restrictScalars R).mkQ
      (QWeylAlgebra.degreeLE q ι m) = Submodule.map (Submodule.factor hle)
        (Submodule.map ((recursionIdeal q f).restrictScalars R).mkQ
          (QWeylAlgebra.degreeLE q ι m)) := by
    rw [← Submodule.map_comp, Submodule.factor_comp_mk]
  rw [hmap]
  exact rank_map_le _ _

/-- The composition of a `q`-holonomic function with a linear map of the module of values is
`q`-holonomic. -/
theorem IsQHolonomic.comp_linearMap {M' : Type*} [AddCommMonoid M'] [Module R M']
    {f : (ι → ℕ) → M} (hf : IsQHolonomic q f) (ψ : M →ₗ[R] M') :
    IsQHolonomic q fun n => ψ (f n) :=
  hf.of_recursionIdeal_le (recursionIdeal_le_comp ψ f)

/-- A function is `q`-holonomic when its composition with an injective linear map of the module
of values is. -/
theorem IsQHolonomic.of_comp_injective {M' : Type*} [AddCommMonoid M'] [Module R M']
    {f : (ι → ℕ) → M} (ψ : M →ₗ[R] M') (hψ : Function.Injective ψ)
    (hf : IsQHolonomic q fun n => ψ (f n)) : IsQHolonomic q f :=
  hf.of_recursionIdeal_le (recursionIdeal_comp_of_injective ψ hψ f).le

/-- In one variable a `q`-holonomic function satisfies a nontrivial recursion relation. -/
theorem IsQHolonomic.recursionIdeal_ne_bot [Unique ι] {f : (ι → ℕ) → M}
    (hf : IsQHolonomic q f) : recursionIdeal q f ≠ ⊥ := by
  intro hbot
  obtain ⟨hR, -, C, hC⟩ := hf
  set k := 2 * C with hk
  have hC' := hC (k + k)
  rw [Fintype.card_unique, pow_one] at hC'
  -- the monomials of degree at most `k` in each generator, in the quotient
  let w : Fin (k + 1) × Fin (k + 1) → QWeylAlgebra R q ι := fun p =>
    QWeylAlgebra.Q q default ^ (p.1 : ℕ) * QWeylAlgebra.E q default ^ (p.2 : ℕ)
  have hw : LinearIndependent R w :=
    (QWeylAlgebra.linearIndependent_Q_pow_mul_E_pow q default).comp
      (fun p : Fin (k + 1) × Fin (k + 1) => ((p.1 : ℕ), (p.2 : ℕ)))
      (fun p p' h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  have hker : LinearMap.ker ((recursionIdeal q f).restrictScalars R).mkQ = ⊥ := by
    rw [Submodule.ker_mkQ, hbot, Submodule.restrictScalars_bot]
  have hw' := hw.map' _ hker
  have hmem : ∀ p, ((recursionIdeal q f).restrictScalars R).mkQ (w p) ∈
      Submodule.map ((recursionIdeal q f).restrictScalars R).mkQ
        (QWeylAlgebra.degreeLE q ι (k + k)) := by
    intro p
    refine Submodule.mem_map_of_mem (QWeylAlgebra.degreeLE_mono ?_
      (QWeylAlgebra.Q_pow_mul_E_pow_mem_degreeLE default _ _))
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    omega
  have hw'' : LinearIndependent R fun p => (⟨_, hmem p⟩ :
      ↥(Submodule.map ((recursionIdeal q f).restrictScalars R).mkQ
        (QWeylAlgebra.degreeLE q ι (k + k)))) :=
    LinearIndependent.of_comp (Submodule.subtype _) hw'
  have h1 := hw''.cardinal_lift_le_rank
  rw [Cardinal.mk_fintype, Fintype.card_prod, Fintype.card_fin, Cardinal.lift_natCast,
    Cardinal.lift_id'] at h1
  have h2 := h1.trans hC'
  have h3 : (k + 1) * (k + 1) ≤ C * (k + k + 1) := by exact_mod_cast h2
  nlinarith

end Module

section Tower

variable {R B K : Type*} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B] [Field K]
  [Algebra R B] [Algebra B K] [Algebra R K] [IsScalarTower R B K] [IsFractionRing B K]
  [FaithfulSMul R B] [Module.Finite R B] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- From growth to `q`-holonomicity for functions with values in a domain `B` that is a finite
module over the domain `R`: if `q : R` becomes the `e`-th power of a unit `v` in the fraction
field `K` of `B`, and a `B`-valued discrete function `g` is the restriction of a function `F` on
the lattice whose spaces of shifts grow at most like `(m + 1) ^ r`, with `r` the number of
variables, then `g` is `q`-holonomic. -/
theorem isQHolonomic_of_hasGrowth_of_finite {q : R}
    (hqgen : Function.Injective fun k : ℕ => q ^ k) {v : Kˣ} {e : ℕ}
    (hq : algebraMap R K q = ((v ^ e : Kˣ) : K)) {F : (ι → ℤ) → K}
    (hF : HasGrowth v (Fintype.card ι) F) {g : (ι → ℕ) → B}
    (hg : ∀ n : ι → ℕ, algebraMap B K (g n) = F fun i => (n i : ℤ)) : IsQHolonomic q g := by
  have hBK : Function.Injective (algebraMap B K) := IsFractionRing.injective B K
  have hRK : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R B K]
    exact hBK.comp (FaithfulSMul.algebraMap_injective R B)
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 hRK
  have : Module.IsTorsionFree R B := FaithfulSMul.to_isTorsionFree R B
  have hB : 0 < Module.finrank R B := Module.finrank_pos_iff.2 inferInstance
  have hK : 0 < Module.finrank R K := by
    rw [← IsFractionRing.finrank_left_eq R B K]
    exact hB
  have h1 := isQHolonomic_of_hasGrowth hK hqgen hq hF
  refine IsQHolonomic.of_comp_injective (IsScalarTower.toAlgHom R B K).toLinearMap hBK ?_
  simpa [hg] using h1

end Tower

section RingHom

variable {R B K S : Type*} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B] [Field K]
  [Algebra B K] [IsFractionRing B K] [CommRing S] [Algebra R S] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The form of `isQHolonomic_of_hasGrowth_of_finite` in which the structure of `B` over `R` is
given by an injective ring homomorphism `ψ`, finiteness by a finite family `b` that spans `B`
over the image of `ψ`, and the values are pushed to any `R`-algebra `S` along a ring
homomorphism `φ : B →+* S` compatible with `ψ`. -/
theorem isQHolonomic_map_of_hasGrowth (ψ : R →+* B) (hψ : Function.Injective ψ) {r : ℕ}
    (b : Fin r → B) (hb : ∀ x : B, ∃ c : Fin r → R, x = ∑ j, ψ (c j) * b j) (φ : B →+* S)
    (hφ : ∀ x : R, φ (ψ x) = algebraMap R S x) {q : R}
    (hqgen : Function.Injective fun k : ℕ => q ^ k) {v : Kˣ} {e : ℕ}
    (hq : algebraMap B K (ψ q) = ((v ^ e : Kˣ) : K)) {F : (ι → ℤ) → K}
    (hF : HasGrowth v (Fintype.card ι) F) {g : (ι → ℕ) → B}
    (hg : ∀ n : ι → ℕ, algebraMap B K (g n) = F fun i => (n i : ℤ)) :
    IsQHolonomic q fun n => φ (g n) := by
  let _ : Algebra R B := ψ.toAlgebra
  let _ : Algebra R K := ((algebraMap B K).comp ψ).toAlgebra
  have : IsScalarTower R B K := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).2 hψ
  have : Module.Finite R B := by
    refine Module.Finite.of_surjective (Fintype.linearCombination R b) fun x => ?_
    obtain ⟨c, hc⟩ := hb x
    refine ⟨c, ?_⟩
    rw [Fintype.linearCombination_apply, hc]
    rfl
  have h1 : IsQHolonomic q g := isQHolonomic_of_hasGrowth_of_finite (R := R) hqgen hq hF hg
  let φl : B →ₗ[R] S :=
    { toFun := φ
      map_add' := map_add φ
      map_smul' := fun x y => by
        change φ (ψ x * y) = x • φ y
        rw [map_mul, hφ, Algebra.smul_def] }
  exact h1.comp_linearMap φl

end RingHom

section Separation

variable {R : Type*} [CommRing R] {q : R}

/-- Degrees add under products: the product of an operator of degree at most `m` and one of
degree at most `m'` has degree at most `m + m'`. -/
theorem QWeylAlgebra.mul_mem_degreeLE {ι : Type*} {m m' : ℕ} {x y : QWeylAlgebra R q ι}
    (hx : x ∈ QWeylAlgebra.degreeLE q ι m) (hy : y ∈ QWeylAlgebra.degreeLE q ι m') :
    x * y ∈ QWeylAlgebra.degreeLE q ι (m + m') := by
  have h := Submodule.mul_mem_mul hx hy
  rw [QWeylAlgebra.degreeLE, QWeylAlgebra.degreeLE, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨l', hl', rfl⟩, rfl⟩
  exact ⟨l ++ l', by rw [List.length_append]; exact Nat.add_le_add hl hl', by simp⟩

/-- If a combination of the functions `N ↦ q ^ (e x * N)` vanishes at infinitely many `N`, then
for every exponent `d` the coefficients of the terms with `e x = d` add up to zero, when `R` is
a domain and the powers of `q` are pairwise distinct. -/
theorem sum_filter_eq_zero_of_infinite [IsDomain R] (hq : Function.Injective fun n : ℕ => q ^ n)
    {α : Type*} (t : Finset α) (e : α → ℕ) (μ : α → R)
    (h : {N : ℕ | ∑ x ∈ t, μ x * q ^ (e x * N) = 0}.Infinite) (d : ℕ) :
    ∑ x ∈ t with e x = d, μ x = 0 := by
  classical
  set P : Polynomial R := ∑ x ∈ t, Polynomial.monomial (e x) (μ x) with hP
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P ((h.image hq.injOn).mono ?_)
    rintro _ ⟨N, hN, rfl⟩
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hP, Polynomial.eval_finsetSum]
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) hN
    rw [Polynomial.eval_monomial, ← pow_mul, mul_comm N]
  have h2 := congrArg (fun A => Polynomial.coeff A d) hP0
  simp only [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at h2
  rw [Finset.sum_filter]
  exact h2

/-- The functions `(n₀, n₁) ↦ q ^ (a * n₀) * q ^ (c * n₁) * g (n₀ + b)`, with `g` the indicator
function of the powers of two, are linearly independent for distinct triples `(a, b, c)`, when
`R` is a domain and the powers of `q` are pairwise distinct. -/
theorem linearIndependent_shifts_indicator [IsDomain R]
    (hq : Function.Injective fun n : ℕ => q ^ n) :
    LinearIndependent R (fun p : ℕ × ℕ × ℕ => fun n : Fin 2 → ℕ =>
      q ^ (p.1 * n 0) * (q ^ (p.2.2 * n 1) *
        Set.indicator {N : ℕ | ∃ k : ℕ, N = 2 ^ k} (fun _ => (1 : R)) (n 0 + p.2.1))) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc p₀ hp₀
  set B := s.sup (fun p => p.2.1) with hB
  have hBle : ∀ p ∈ s, p.2.1 ≤ B := fun p hp => Finset.le_sup (f := fun p => p.2.1) hp
  have hval : ∀ n0 n1 : ℕ, ∑ p ∈ s, c p * (q ^ (p.1 * n0) * (q ^ (p.2.2 * n1) *
      if ∃ k : ℕ, n0 + p.2.1 = 2 ^ k then (1 : R) else 0)) = 0 := by
    intro n0 n1
    have h1 := congrFun hc ![n0, n1]
    simpa [Finset.sum_apply, Set.indicator_apply] using h1
  have key : ∑ p ∈ s.filter (fun p => p.2.1 = p₀.2.1 ∧ p.2.2 = p₀.2.2) with p.1 = p₀.1,
      c p = 0 := by
    refine sum_filter_eq_zero_of_infinite hq _ (fun p => p.1) c
      (Set.infinite_of_forall_exists_gt fun N₀ => ?_) p₀.1
    set k := N₀ + B + 2 with hk
    have hpow : N₀ + B + 2 < 2 ^ k := Nat.lt_two_pow_self
    have hpow' : 2 ^ k = 2 * 2 ^ (N₀ + B + 1) := by rw [hk, pow_succ']
    have hpow'' : N₀ + B + 1 < 2 ^ (N₀ + B + 1) := Nat.lt_two_pow_self
    have hp₀B := hBle p₀ hp₀
    refine ⟨2 ^ k - p₀.2.1, ?_, by omega⟩
    have h2 := sum_filter_eq_zero_of_infinite hq (s.filter fun p => p.2.1 = p₀.2.1)
      (fun p => p.2.2) (fun p => c p * q ^ (p.1 * (2 ^ k - p₀.2.1)))
      (Set.infinite_of_forall_exists_gt fun n1 => ⟨n1 + 1, ?_, Nat.lt_succ_self n1⟩) p₀.2.2
    · rw [Set.mem_ofPred_eq]
      rw [Finset.filter_filter] at h2
      exact h2
    · rw [Set.mem_ofPred_eq, Finset.sum_filter]
      refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) (hval (2 ^ k - p₀.2.1) (n1 + 1))
      have hpB := hBle p hp
      by_cases hp2 : p.2.1 = p₀.2.1
      · have hex : ∃ j : ℕ, 2 ^ k - p₀.2.1 + p.2.1 = 2 ^ j := ⟨k, by omega⟩
        rw [if_pos hp2, if_pos hex]
        ring
      · have hnex : ¬∃ j : ℕ, 2 ^ k - p₀.2.1 + p.2.1 = 2 ^ j := by
          rintro ⟨j, hj⟩
          have hjk : j = k := by
            refine pow_two_eq_of_lt_of_lt ?_ ?_ <;> omega
          subst hjk
          omega
        rw [if_neg hp2, if_neg hnex]
        ring
  rw [Finset.filter_filter, Finset.sum_eq_single_of_mem p₀
    (Finset.mem_filter.2 ⟨hp₀, ⟨rfl, rfl⟩, rfl⟩)] at key
  · exact key
  · intro p hp hne
    rw [Finset.mem_filter] at hp
    exact (hne (Prod.ext hp.2.2 (Prod.ext hp.2.1.1 hp.2.1.2))).elim

end Separation

section Extension

open QWeylAlgebra

variable {R : Type*} [CommRing R] (q : R) {ι : Type*} [DecidableEq ι] {M : Type*}
  [AddCommMonoid M] [Module R M]

/-- Extension of a discrete function by a dummy variable, twisted by a power of `q` in the new
variable: the function `g` of the variables `ι` gives the function
`n ↦ q ^ (c * n_new) • g (n restricted to ι)` of the variables `ι ⊕ Unit`. -/
def extendL (c : ℕ) : ((ι → ℕ) → M) →ₗ[R] ((ι ⊕ Unit → ℕ) → M) where
  toFun g n := q ^ (c * n (Sum.inr ())) • g fun i => n (Sum.inl i)
  map_add' g g' := by
    funext n
    simp
  map_smul' a g := by
    funext n
    simp [smul_comm a]

omit [DecidableEq ι] in
theorem extendL_apply (c : ℕ) (g : (ι → ℕ) → M) (n : ι ⊕ Unit → ℕ) :
    extendL q c g n = q ^ (c * n (Sum.inr ())) • g fun i => n (Sum.inl i) :=
  rfl

/-- A product of generators in the variables `ι ⊕ Unit` sends the extension of `f` by a dummy
variable to a power of `q` times a twisted extension of the image of `f` under a product of at
most as many generators in the variables `ι`. -/
theorem exists_toEnd_listProd_extend (f : (ι → ℕ) → M) (l : List ((ι ⊕ Unit) ⊕ (ι ⊕ Unit))) :
    ∃ (e c : ℕ) (l' : List (ι ⊕ ι)), l'.length ≤ l.length ∧ c ≤ l.length ∧
      toEnd M q (l.map (Sum.elim (Q q) (E q))).prod (extendL q 0 f) =
        q ^ e • extendL q c (toEnd M q (l'.map (Sum.elim (Q q) (E q))).prod f) := by
  induction l with
  | nil => exact ⟨0, 0, [], le_rfl, le_rfl, by simp⟩
  | cons x l ih =>
    obtain ⟨e, c, l', hl', hc, h⟩ := ih
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, h, map_smul]
    rcases x with (i | ⟨⟩) | (i | ⟨⟩)
    · refine ⟨e, c, Sum.inl i :: l', by simpa using hl', by simp; omega, ?_⟩
      congr 1
      funext n
      simp only [Sum.elim_inl, toEnd_Q_apply, extendL_apply, List.map_cons, List.prod_cons,
        map_mul, Module.End.mul_apply, smul_smul, mul_comm]
    · refine ⟨e, c + 1, l', by simp; omega, by simp; omega, ?_⟩
      congr 1
      funext n
      simp only [Sum.elim_inl, toEnd_Q_apply, extendL_apply, smul_smul, ← pow_add]
      congr 2
      ring
    · refine ⟨e, c, Sum.inr i :: l', by simpa using hl', by simp; omega, ?_⟩
      congr 1
      funext n
      simp only [Sum.elim_inr, toEnd_E_apply, extendL_apply, List.map_cons, List.prod_cons,
        map_mul, Module.End.mul_apply, Pi.add_apply]
      have h1 : (Pi.single (Sum.inl i) 1 : ι ⊕ Unit → ℕ) (Sum.inr ()) = 0 :=
        Pi.single_eq_of_ne (by simp) _
      have h2 : (fun j => n (Sum.inl j) + (Pi.single (Sum.inl i) 1 : ι ⊕ Unit → ℕ) (Sum.inl j)) =
          (fun j => n (Sum.inl j)) + Pi.single i 1 := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp
        · have hj' : (Sum.inl j : ι ⊕ Unit) ≠ Sum.inl i := fun h => hj (Sum.inl.inj h)
          simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj']
      rw [h1, h2, add_zero]
    · refine ⟨e + c, c, l', by simp; omega, by simp; omega, ?_⟩
      rw [pow_add, mul_smul]
      congr 1
      funext n
      simp only [Sum.elim_inr, toEnd_E_apply, extendL_apply, Pi.add_apply, Pi.single_eq_same,
        Pi.smul_apply, smul_smul, ← pow_add]
      have h2 : (fun j => n (Sum.inl j) + (Pi.single (Sum.inr ()) 1 : ι ⊕ Unit → ℕ) (Sum.inl j)) =
          fun j => n (Sum.inl j) := by
        funext j
        simp
      rw [h2]
      congr 2
      ring

end Extension

section ExtensionRank

open QWeylAlgebra

universe u v w

variable {R : Type u} [CommRing R] {q : R} {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Type w}
  [AddCommGroup M] [Module R M]

omit [Fintype ι] in
/-- The space of the functions `P • f` with `P` of degree at most `m` is a quotient of the image
of `F_m` in the quotient by the recursion ideal of `f`, so its rank is at most the rank of that
image. -/
theorem lift_rank_map_evalAt_degreeLE_le (f : (ι → ℕ) → M) (m : ℕ) :
    Cardinal.lift.{max u v} (Module.rank R
        ↥(Submodule.map (evalAt q f) (QWeylAlgebra.degreeLE q ι m))) ≤
      Cardinal.lift.{max v w} (Module.rank R
        ↥(Submodule.map ((recursionIdeal q f).restrictScalars R).mkQ
          (QWeylAlgebra.degreeLE q ι m))) := by
  have key : Submodule.map (evalAt q f) (degreeLE q ι m) =
      Submodule.map (((recursionIdeal q f).restrictScalars R).liftQ (evalAt q f)
          (ker_evalAt f).symm.le)
        (Submodule.map ((recursionIdeal q f).restrictScalars R).mkQ (degreeLE q ι m)) := by
    rw [← Submodule.map_comp, Submodule.liftQ_mkQ]
  rw [key]
  exact lift_rank_map_le _ _

/-- Extension by a dummy variable keeps `q`-holonomicity, over a domain: if `f` is a
`q`-holonomic function of the variables `ι`, then the function of the variables `ι ⊕ Unit` that
does not depend on the new variable and is `f` in the others is `q`-holonomic. The operators of
degree at most `m` send it into the sum over `c ≤ m` of the spaces of the functions
`n ↦ q ^ (c * n_new) • g (n restricted to ι)` with `g` in the space of the functions `P • f`,
`P` of degree at most `m`. -/
theorem IsQHolonomic.extend [IsDomain R] {f : (ι → ℕ) → M} (hf : IsQHolonomic q f) :
    IsQHolonomic q fun n : ι ⊕ Unit → ℕ => f fun i => n (Sum.inl i) := by
  classical
  obtain ⟨-, hq, C, hC⟩ := hf
  refine ⟨inferInstance, hq, C, fun m => ?_⟩
  have hh : (fun n : ι ⊕ Unit → ℕ => f fun i => n (Sum.inl i)) = extendL q 0 f := by
    funext n
    simp [extendL_apply]
  rw [hh]
  set S := Submodule.map (evalAt q f) (degreeLE q ι m) with hS
  -- the rank of the space of the functions `P • f`
  have hSrank : Module.rank R ↥S ≤ ((C * (m + 1) ^ Fintype.card ι : ℕ) : Cardinal) := by
    have h := (lift_rank_map_evalAt_degreeLE_le (q := q) f m).trans (Cardinal.lift_le.2 (hC m))
    rw [Cardinal.lift_natCast] at h
    exact Cardinal.lift_le_nat_iff.1 h
  -- the operators of degree at most `m` send the extension into a sum of twisted extensions
  have h1 : Submodule.map (evalAt q (extendL q 0 f)) (degreeLE q (ι ⊕ Unit) m) ≤
      (Finset.range (m + 1)).sup fun c => Submodule.map (extendL q c) S := by
    rw [degreeLE, Submodule.map_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    obtain ⟨e, c, l', hl', hc, h⟩ := exists_toEnd_listProd_extend q f l
    rw [evalAt_apply, h]
    have hcm : c ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    refine Submodule.smul_mem _ _
      (Finset.le_sup (f := fun c => Submodule.map (extendL q c) S) hcm ?_)
    refine Submodule.mem_map_of_mem ⟨_, Submodule.subset_span ⟨l', hl'.trans hl, rfl⟩, ?_⟩
    rw [evalAt_apply]
  -- the rank of a finite sum of these spaces
  have h2 : ∀ s : Finset ℕ, Module.rank R ↥(s.sup fun c => Submodule.map (extendL q c) S) ≤
      ((s.card * (C * (m + 1) ^ Fintype.card ι) : ℕ) : Cardinal) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty, rank_bot]
      exact zero_le
    | insert a s ha ih =>
      rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
      refine (Submodule.rank_add_le_rank_add_rank _ _).trans ?_
      have h3 : Module.rank R ↥(Submodule.map (extendL q a) S) ≤
          ((C * (m + 1) ^ Fintype.card ι : ℕ) : Cardinal) := (rank_map_le _ _).trans hSrank
      have h4 := add_le_add h3 ih
      rw [← Nat.cast_add] at h4
      refine h4.trans (Nat.cast_le.2 ?_)
      rw [add_mul, one_mul, add_comm]
  have h5 := (Submodule.rank_mono h1).trans (h2 (Finset.range (m + 1)))
  rw [Finset.card_range] at h5
  have h6 := (lift_rank_map_mkQ_degreeLE_le (q := q) (extendL q 0 f) m).trans
    (Cardinal.lift_le.2 h5)
  rw [Cardinal.lift_natCast] at h6
  refine (Cardinal.lift_le_nat_iff.1 h6).trans (Nat.cast_le.2 ?_)
  rw [Fintype.card_sum, Fintype.card_unit, pow_succ]
  exact le_of_eq (by ring)

end ExtensionRank

section OneVariable

open QWeylAlgebra

/-- Over a domain, a submodule all of whose elements have a nonzero multiple in the span of a
finite set has rank at most the number of elements of that set. -/
theorem rank_le_card_of_forall_exists_smul_mem {R N : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup N] [Module R N] (V : Submodule R N) (s : Finset N)
    (h : ∀ x ∈ V, ∃ a : R, a ≠ 0 ∧ a • x ∈ Submodule.span R (s : Set N)) :
    Module.rank R V ≤ (s.card : Cardinal) := by
  set S := Submodule.span R (s : Set N) with hS
  set T := V ⊔ S with hT
  have h1 : Module.rank R V ≤ Module.rank R T := Submodule.rank_mono le_sup_left
  have h2 := rank_quotient_add_rank_of_isDomain (S.submoduleOf T)
  have h3 : Module.rank R (↥T ⧸ S.submoduleOf T) = 0 := by
    rw [rank_eq_zero_iff]
    intro x
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v, hv, s₀, hs₀, hvs⟩ := Submodule.mem_sup.1 t.2
    obtain ⟨a, ha, hav⟩ := h v hv
    refine ⟨a, ha, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    show ((a • t : T) : N) ∈ S
    rw [Submodule.coe_smul, ← hvs, smul_add]
    exact S.add_mem hav (S.smul_mem a hs₀)
  have h4 : Module.rank R (S.submoduleOf T) = Module.rank R S :=
    (Submodule.submoduleOfEquivOfLe (le_sup_right : S ≤ T)).rank_eq
  rw [h3, zero_add, h4] at h2
  rw [← h2] at h1
  exact h1.trans (rank_span_finset_le s)

/-- The saturation of a submodule of a module over a domain: the elements with a nonzero
multiple in the submodule. -/
def saturation {R N : Type*} [CommRing R] [IsDomain R] [AddCommGroup N] [Module R N]
    (S : Submodule R N) : Submodule R N where
  carrier := {x | ∃ a : R, a ≠ 0 ∧ a • x ∈ S}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [smul_add]
    refine S.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]
      exact S.smul_mem b hx
    · rw [mul_smul]
      exact S.smul_mem a hy
  smul_mem' := by
    rintro c x ⟨a, ha, hx⟩
    exact ⟨a, ha, by rw [smul_comm]; exact S.smul_mem c hx⟩

theorem mem_saturation_of_smul_mem {R N : Type*} [CommRing R] [IsDomain R] [AddCommGroup N]
    [Module R N] {S : Submodule R N} {b : R} (hb : b ≠ 0) {x : N} (h : b • x ∈ saturation S) :
    x ∈ saturation S := by
  obtain ⟨a, ha, hx⟩ := h
  exact ⟨a * b, mul_ne_zero ha hb, by rwa [mul_smul]⟩

theorem le_saturation {R N : Type*} [CommRing R] [IsDomain R] [AddCommGroup N]
    [Module R N] (S : Submodule R N) : S ≤ saturation S :=
  fun x hx => ⟨1, one_ne_zero, by rwa [one_smul]⟩

variable {R : Type*} [CommRing R] {q : R} {ι : Type*}

/-- In one variable the operators of degree at most `m` are the combinations of the normally
ordered monomials `Q ^ a * E ^ b` with `a + b ≤ m`. -/
theorem QWeylAlgebra.degreeLE_eq_span_monomials [Unique ι] (m : ℕ) :
    degreeLE q ι m = Submodule.span R
      {x | ∃ a b : ℕ, a + b ≤ m ∧ x = Q q (default : ι) ^ a * E q (default : ι) ^ b} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨l, hl, rfl⟩
    have key : ∀ l : List (ι ⊕ ι), ∃ (c : R) (a b : ℕ), a + b = l.length ∧
        (l.map (Sum.elim (Q q) (E q))).prod = c • (Q q (default : ι) ^ a * E q default ^ b) := by
      intro l
      induction l with
      | nil => exact ⟨1, 0, 0, rfl, by simp⟩
      | cons x l ih =>
        obtain ⟨c, a, b, hab, h⟩ := ih
        rcases x with i | i
        · refine ⟨c, a + 1, b, by simp [← hab]; omega, ?_⟩
          rw [List.map_cons, List.prod_cons, h, Sum.elim_inl, mul_smul_comm, ← mul_assoc,
            Unique.eq_default i, ← pow_succ']
        · refine ⟨c * q ^ a, a, b + 1, by simp [← hab]; omega, ?_⟩
          rw [List.map_cons, List.prod_cons, h, Sum.elim_inr, mul_smul_comm, ← mul_assoc,
            Unique.eq_default i, E_mul_Q_pow, smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ']
    obtain ⟨c, a, b, hab, h⟩ := key l
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b, hab.le.trans hl, rfl⟩)
  · rintro _ ⟨a, b, hab, rfl⟩
    exact degreeLE_mono hab (Q_pow_mul_E_pow_mem_degreeLE default a b)

variable [IsDomain R] [Fintype ι] [DecidableEq ι] [Unique ι] {M : Type*} [AddCommMonoid M]
  [Module R M]

/-- In one variable, over a domain and for a generic `q`, a function with a nonzero recursion
ideal is `q`-holonomic. -/
theorem isQHolonomic_of_recursionIdeal_ne_bot (hqgen : Function.Injective fun k : ℕ => q ^ k)
    {f : (ι → ℕ) → M}
    (h : recursionIdeal q f ≠ ⊥) : IsQHolonomic q f := by
  classical
  have hq : q ≠ 0 := by
    rintro rfl
    exact absurd (@hqgen 1 2 (by simp)) (by decide)
  obtain ⟨P, hP, hP0⟩ := (Submodule.ne_bot_iff _).1 h
  set mon : ℕ × ℕ → QWeylAlgebra R q ι :=
    fun p => Q q (default : ι) ^ p.1 * E q (default : ι) ^ p.2 with hmon
  have hspan : P ∈ Submodule.span R (Set.range mon) := by
    rw [span_Q_pow_mul_E_pow]
    trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hspan
  have hc0 : c.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    exact hP0 (by simpa using hc.symm)
  obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image c.support
    (fun p : ℕ × ℕ => toLex (p.1 + p.2, p.1)) hc0
  set I := (recursionIdeal q f).restrictScalars R with hI
  refine ⟨inferInstance, hqgen, p₀.1 + p₀.2, fun m => ?_⟩
  set idx : Finset (ℕ × ℕ) := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
      fun p => p.1 + p.2 ≤ m ∧ (p.1 < p₀.1 ∨ p.2 < p₀.2) with hidx
  set s : Finset (QWeylAlgebra R q ι ⧸ I) := idx.image (fun p => I.mkQ (mon p)) with hs
  have hcard : s.card ≤ (p₀.1 + p₀.2) * (m + 1) ^ Fintype.card ι := by
    rw [Fintype.card_unique, pow_one]
    refine Finset.card_image_le.trans ?_
    have hsub : idx ⊆ (Finset.range p₀.1 ×ˢ Finset.range (m + 1)) ∪
        (Finset.range (m + 1) ×ˢ Finset.range p₀.2) := by
      intro p hp
      simp only [hidx, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range]
      omega
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    simp only [Finset.card_product, Finset.card_range]
    exact le_of_eq (by ring)
  refine le_trans ?_ (Nat.cast_le.2 hcard)
  refine rank_le_card_of_forall_exists_smul_mem _ s ?_
  have hmono : ∀ (k : ℕ ×ₗ ℕ) (p : ℕ × ℕ), toLex (p.1 + p.2, p.1) = k → p.1 + p.2 ≤ m →
      I.mkQ (mon p) ∈ saturation (Submodule.span R (s : Set (QWeylAlgebra R q ι ⧸ I))) := by
    intro k
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      intro p hk hpm
      by_cases hred : p.1 < p₀.1 ∨ p.2 < p₀.2
      · refine le_saturation _ (Submodule.subset_span ?_)
        rw [hs, Finset.coe_image]
        refine ⟨p, Finset.mem_coe.2 ?_, rfl⟩
        simp only [hidx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · have hXP : mon (p.1 - p₀.1, p.2 - p₀.2) * P ∈ recursionIdeal q f :=
          Ideal.mul_mem_left _ _ hP
        have hexp : mon (p.1 - p₀.1, p.2 - p₀.2) * P =
            ∑ r ∈ c.support, (c r * q ^ (r.1 * (p.2 - p₀.2))) •
              mon (p.1 - p₀.1 + r.1, p.2 - p₀.2 + r.2) := by
          rw [← hc, Finsupp.sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [mul_smul_comm, hmon]
          simp only
          rw [monomial_mul_monomial, smul_smul]
        have hzero : I.mkQ (mon (p.1 - p₀.1, p.2 - p₀.2) * P) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact hXP
        rw [hexp, map_sum, ← Finset.add_sum_erase _ _ hp₀] at hzero
        have hp : (p.1 - p₀.1 + p₀.1, p.2 - p₀.2 + p₀.2) = p := by
          ext <;> simp only <;> omega
        rw [hp, map_smul] at hzero
        have hlead : (c p₀ * q ^ (p₀.1 * (p.2 - p₀.2))) • I.mkQ (mon p) =
            -∑ r ∈ c.support.erase p₀, I.mkQ ((c r * q ^ (r.1 * (p.2 - p₀.2))) •
              mon (p.1 - p₀.1 + r.1, p.2 - p₀.2 + r.2)) :=
          eq_neg_of_add_eq_zero_left hzero
        refine mem_saturation_of_smul_mem (b := c p₀ * q ^ (p₀.1 * (p.2 - p₀.2)))
          (mul_ne_zero (Finsupp.mem_support_iff.1 hp₀) (pow_ne_zero _ hq)) ?_
        rw [hlead]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun r hr => ?_)
        rw [map_smul]
        refine Submodule.smul_mem _ _ ?_
        obtain ⟨hne, hr'⟩ := Finset.mem_erase.1 hr
        have hle := hmax r hr'
        rw [Prod.Lex.le_iff] at hle
        simp only [ofLex_toLex] at hle
        have hne' : r.1 ≠ p₀.1 ∨ r.2 ≠ p₀.2 := by
          by_contra hcon
          exact hne (Prod.ext (by omega) (by omega))
        refine ih (toLex (p.1 - p₀.1 + r.1 + (p.2 - p₀.2 + r.2), p.1 - p₀.1 + r.1)) ?_ _ rfl ?_
        · rw [← hk, Prod.Lex.lt_iff]
          simp only [ofLex_toLex]
          omega
        · simp only
          omega
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [SetLike.mem_coe, QWeylAlgebra.degreeLE_eq_span_monomials] at hy
  have hle : Submodule.span R
      {x | ∃ a b : ℕ, a + b ≤ m ∧ x = Q q (default : ι) ^ a * E q (default : ι) ^ b} ≤
      Submodule.comap I.mkQ
        (saturation (Submodule.span R (s : Set (QWeylAlgebra R q ι ⧸ I)))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, hab, rfl⟩
    exact hmono _ (a, b) rfl hab
  exact hle hy

end OneVariable

end QHolonomic

end
