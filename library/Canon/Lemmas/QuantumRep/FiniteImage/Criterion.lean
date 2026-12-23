/-
Finiteness criteria for groups of linear maps with cyclotomic matrix entries.
-/
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Finiteness criteria for linear maps with cyclotomic matrix entries

Let `A` be a primitive `N`-th root of unity in `ℂ`.  A complex number `q(A)`, for a polynomial
`q` with integer coefficients, is an algebraic integer of the cyclotomic field, and its
conjugates are the numbers `q(A')` for the primitive `N`-th roots of unity `A'`.  Hence only
finitely many such numbers have all their conjugates bounded by a given constant.

Consider linear automorphisms `g` of a complex vector space `V` spanned by finitely many vectors
`x i`, and finitely many linear forms `ℓ k` on `V` that separate the points.  Then `g` is
determined by the matrix `ℓ k (g (x i))`, and

* a set of automorphisms whose matrix entries are values `q(A)` with all conjugates bounded by
  one constant is finite;
* a group of automorphisms that preserves a set `X` containing the `x i`, such that every
  `ℓ k v`, `v ∈ X`, is a value `q(A)` all of whose conjugates have a power of a fixed integer
  `p ≥ 2` as the square of their absolute value, is finite.  Here the elements of the group
  that are congruent to the identity modulo a high power of `p`, on the lattice spanned by `X`
  over `ℤ[A]`, have the same absolute values of the entries as the identity, and they form a
  subset of finite index.

The square of the absolute value of `q(A)` is the value at `A` of the integer polynomial
`q(X) q(X ^ (N - 1))`; if it is an integer, it is therefore the same integer at all the primitive
`N`-th roots of unity.  So both criteria only need the absolute values at the one root `A`
(`QuantumRep.finite_of_forall_norm_sq_le`, `QuantumRep.finite_of_forall_norm_sq_eq_pow`), and the
same transfer holds for the values of Laurent polynomials with integer coefficients
(`QuantumRep.norm_sq_eval₂_eq_of_isPrimitiveRoot`).

## Main statements

* `QuantumRep.finite_setOf_aeval_norm_le`
* `QuantumRep.finite_of_forall_aeval_norm_le`
* `QuantumRep.finite_of_forall_aeval_norm_sq_eq_pow`
* `QuantumRep.norm_sq_aeval_eq_of_isPrimitiveRoot`
* `QuantumRep.finite_of_forall_norm_sq_le`
* `QuantumRep.finite_of_forall_norm_sq_eq_pow`
* `QuantumRep.finite_of_forall_exists_norm_sq_le`, `QuantumRep.finite_of_forall_mem_norm_sq_eq_pow`:
  the two criteria for a finite-dimensional space, a spanning set of vectors and a separating
  set of linear forms, from which finite families are chosen.
-/

open Polynomial

namespace QuantumRep

/-- The value of a polynomial at an integral element is integral. -/
theorem isIntegral_aeval {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {x : B}
    (hx : IsIntegral R x) (q : R[X]) : IsIntegral R (aeval x q) :=
  (Algebra.adjoin_le (S := integralClosure R B) (Set.singleton_subset_iff.2 hx))
    (aeval_mem_adjoin_singleton R x)

/-- For a primitive `N`-th root of unity `A` in `ℂ`, only finitely many values `q(A)` of
polynomials `q` with integer coefficients have all their conjugates `q(A')`, `A'` a primitive
`N`-th root of unity, of absolute value at most `B`. -/
theorem finite_setOf_aeval_norm_le {N : ℕ} [NeZero N] {A : ℂ} (hA : IsPrimitiveRoot A N)
    (B : ℝ) :
    {z : ℂ | ∃ q : ℤ[X], z = aeval A q ∧
      ∀ A' : ℂ, IsPrimitiveRoot A' N → ‖aeval A' q‖ ≤ B}.Finite := by
  have hirr : Irreducible (cyclotomic N ℚ) := cyclotomic.irreducible_rat (NeZero.pos N)
  have : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  have hζ := IsCyclotomicExtension.zeta_spec N ℚ (CyclotomicField N ℚ)
  set ζ := IsCyclotomicExtension.zeta N ℚ (CyclotomicField N ℚ) with hζdef
  -- the embedding of the cyclotomic field that sends `ζ` to `A`
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : CyclotomicField N ℚ →ₐ[ℚ] ℂ, φ₀ ζ = A := by
    refine ⟨(hζ.embeddingsEquivPrimitiveRoots ℂ hirr).symm
      ⟨A, (mem_primitiveRoots (NeZero.pos N)).2 hA⟩, ?_⟩
    have h := hζ.embeddingsEquivPrimitiveRoots_apply_coe ℂ hirr
      ((hζ.embeddingsEquivPrimitiveRoots ℂ hirr).symm
        ⟨A, (mem_primitiveRoots (NeZero.pos N)).2 hA⟩)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hfin := NumberField.Embeddings.finite_of_norm_le (CyclotomicField N ℚ) ℂ B
  refine (hfin.image φ₀).subset ?_
  rintro z ⟨q, rfl, hq⟩
  refine ⟨aeval ζ q, ⟨?_, fun φ => ?_⟩, ?_⟩
  · exact isIntegral_aeval (hζ.isIntegral (NeZero.pos N)) q
  · have h1 : φ (aeval ζ q) = aeval (φ ζ) q := (aeval_algHom_apply φ.toIntAlgHom ζ q).symm
    rw [h1]
    exact hq _ (hζ.map_of_injective φ.injective)
  · have h1 : φ₀ (aeval ζ q) = aeval (φ₀ ζ) q :=
      (aeval_algHom_apply (φ₀ : CyclotomicField N ℚ →+* ℂ).toIntAlgHom ζ q).symm
    rw [h1, hφ₀]

/-- A polynomial with integer coefficients that vanishes at a primitive `N`-th root of unity
vanishes at all of them. -/
theorem aeval_eq_zero_of_isPrimitiveRoot {N : ℕ} [NeZero N] {A A' : ℂ}
    (hA : IsPrimitiveRoot A N) (hA' : IsPrimitiveRoot A' N) {q : ℤ[X]} (h : aeval A q = 0) :
    aeval A' q = 0 := by
  have hdvd : cyclotomic N ℤ ∣ q := by
    rw [cyclotomic_eq_minpoly hA (NeZero.pos N)]
    exact minpoly.isIntegrallyClosed_dvd (hA.isIntegral (NeZero.pos N)) h
  obtain ⟨s, rfl⟩ := hdvd
  have h0 : aeval A' (cyclotomic N ℤ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hA'.isRoot_cyclotomic (NeZero.pos N)
  rw [map_mul, h0, zero_mul]

/-- An integer `a` that is `b` times an algebraic integer is divisible by `b`. -/
theorem int_dvd_of_isIntegral {a b : ℤ} (hb : b ≠ 0) {w : ℂ} (hw : IsIntegral ℤ w)
    (h : (a : ℂ) = b * w) : b ∣ a := by
  have hb' : (b : ℂ) ≠ 0 := Int.cast_ne_zero.2 hb
  have hr : IsIntegral ℤ ((a : ℚ) / b) := by
    have h1 : algebraMap ℚ ℂ ((a : ℚ) / b) = w := by
      rw [eq_ratCast]
      push_cast
      rw [h, mul_div_cancel_left₀ _ hb']
    rw [← h1] at hw
    exact (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).1 hw
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hr
  refine ⟨y, ?_⟩
  have hb'' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb
  rw [eq_intCast, eq_div_iff hb''] at hy
  have : (a : ℚ) = ((b * y : ℤ) : ℚ) := by
    push_cast
    rw [← hy, mul_comm]
  exact_mod_cast this

/-- Two different powers of an integer `p ≥ 2` are not congruent modulo a power of `p` higher
than the smaller of them. -/
theorem not_pow_succ_dvd_pow_sub_pow {p : ℤ} (hp : 2 ≤ p) {a b : ℕ} (hab : a < b) :
    ¬ p ^ (a + 1) ∣ p ^ b - p ^ a := by
  intro h
  have hp0 : p ≠ 0 := by omega
  have e : p ^ b - p ^ a = p ^ a * (p ^ (b - a) - 1) := by
    rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hab.le, mul_one]
  rw [e, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero a hp0)] at h
  have h1 : p ∣ p ^ (b - a) := dvd_pow_self p (by omega)
  have h2 : p ∣ 1 := by
    have := dvd_sub h1 h
    rwa [sub_sub_cancel] at this
  have := Int.le_of_dvd one_pos h2
  omega

/-- Two powers of an integer `p ≥ 2` that are congruent modulo a power of `p` higher than one
of them are equal. -/
theorem eq_of_pow_dvd_pow_sub_pow {p : ℤ} (hp : 2 ≤ p) {e m m₀ : ℕ} (hm₀ : m₀ < e)
    (h : p ^ e ∣ p ^ m - p ^ m₀) : m = m₀ := by
  rcases lt_trichotomy m m₀ with hlt | heq | hgt
  · exfalso
    refine not_pow_succ_dvd_pow_sub_pow hp hlt ?_
    rw [← neg_sub, dvd_neg]
    exact (pow_dvd_pow p (by omega)).trans h
  · exact heq
  · exfalso
    exact not_pow_succ_dvd_pow_sub_pow hp hgt ((pow_dvd_pow p (by omega)).trans h)

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι κ : Type*}

/-- A linear automorphism of a space spanned by the vectors `x i` is determined by the values
on the images of the `x i` of linear forms that separate the points. -/
theorem eq_of_forall_apply_apply_eq {x : ι → V} (hx : Submodule.span ℂ (Set.range x) = ⊤)
    {ℓ : κ → V →ₗ[ℂ] ℂ} (hℓ : ∀ v, (∀ k, ℓ k v = 0) → v = 0) {g g' : V ≃ₗ[ℂ] V}
    (h : ∀ i k, ℓ k (g (x i)) = ℓ k (g' (x i))) : g = g' := by
  apply LinearEquiv.toLinearMap_injective
  refine LinearMap.ext_on_range hx fun i => ?_
  exact sub_eq_zero.1 (hℓ (g (x i) - g' (x i)) fun k => by rw [map_sub, h i k, sub_self])

variable [Finite ι] [Finite κ]

/-- **Finiteness criterion, bounded case.**  Let `A` be a primitive `N`-th root of unity, let the
vectors `x i` span the complex vector space `V` and let the linear forms `ℓ k` separate its
points, both families being finite.  A set of linear automorphisms `g` of `V` such that every
`ℓ k (g (x i))` is the value at `A` of a polynomial with integer coefficients whose values at
all the primitive `N`-th roots of unity have absolute value at most `B` is finite. -/
theorem finite_of_forall_aeval_norm_le {N : ℕ} [NeZero N] {A : ℂ} (hA : IsPrimitiveRoot A N)
    {x : ι → V} (hx : Submodule.span ℂ (Set.range x) = ⊤) {ℓ : κ → V →ₗ[ℂ] ℂ}
    (hℓ : ∀ v, (∀ k, ℓ k v = 0) → v = 0) (G : Set (V ≃ₗ[ℂ] V)) (B : ℝ)
    (hG : ∀ g ∈ G, ∀ i k, ∃ q : ℤ[X], ℓ k (g (x i)) = aeval A q ∧
      ∀ A' : ℂ, IsPrimitiveRoot A' N → ‖aeval A' q‖ ≤ B) : G.Finite := by
  have hF := finite_setOf_aeval_norm_le hA B
  have hpi : (Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : κ =>
      {z : ℂ | ∃ q : ℤ[X], z = aeval A q ∧
        ∀ A' : ℂ, IsPrimitiveRoot A' N → ‖aeval A' q‖ ≤ B}).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => hF
  refine Set.Finite.of_finite_image (f := fun (g : V ≃ₗ[ℂ] V) i k => ℓ k (g (x i)))
    (hpi.subset ?_) ?_
  · rintro _ ⟨g, hg, rfl⟩ i - k -
    exact hG g hg i k
  · intro g _ g' _ h
    exact eq_of_forall_apply_apply_eq hx hℓ fun i k => congrFun (congrFun h i) k

end

/-- A finitely generated abelian group has finitely many classes modulo `n`, for a non-zero
integer `n`: the image of a finitely generated subgroup `Λ` in the quotient by `n Λ` is
finite. -/
theorem finite_map_mkQ_of_fg {V : Type*} [AddCommGroup V] {Λ : Submodule ℤ V} (hΛ : Λ.FG)
    {n : ℤ} (hn : n ≠ 0) :
    (↑(Λ.map ((Λ.map (n • (LinearMap.id : V →ₗ[ℤ] V))).mkQ)) :
      Set (V ⧸ Λ.map (n • (LinearMap.id : V →ₗ[ℤ] V)))).Finite := by
  set T := Λ.map ((Λ.map (n • (LinearMap.id : V →ₗ[ℤ] V))).mkQ) with hT
  have : Module.Finite ℤ T := Module.Finite.iff_fg.2 (hΛ.map _)
  have htors : Module.IsTorsion ℤ T := by
    rintro ⟨_, u, hu, rfl⟩
    refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩
    apply Subtype.ext
    change n • (Λ.map (n • (LinearMap.id : V →ₗ[ℤ] V))).mkQ u = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨u, hu, rfl⟩
  have := Module.finite_of_fg_torsion T htors
  exact Set.toFinite _

/-! ### The lattice spanned by a set of vectors over `ℤ[A]` -/

section Lattice

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {κ : Type*}

/-- The additive group spanned by the multiples `q(A) • v` of the vectors `v` of a set `X` by
the values at `A` of the polynomials with integer coefficients: the span of `X` over `ℤ[A]`. -/
def latticeSpan (A : ℂ) (X : Set V) : Submodule ℤ V :=
  Submodule.span ℤ {w | ∃ q : ℤ[X], ∃ v ∈ X, w = (aeval A q : ℂ) • v}

/-- The vectors of `X` lie in the lattice spanned by `X`. -/
theorem subset_latticeSpan (A : ℂ) (X : Set V) {v : V} (hv : v ∈ X) : v ∈ latticeSpan A X :=
  Submodule.subset_span ⟨1, v, hv, by rw [map_one, one_smul]⟩

/-- A linear map that preserves `X` preserves the lattice spanned by `X`. -/
theorem map_mem_latticeSpan {A : ℂ} {X : Set V} (g : V →ₗ[ℂ] V) (hg : ∀ v ∈ X, g v ∈ X) {u : V}
    (hu : u ∈ latticeSpan A X) : g u ∈ latticeSpan A X := by
  have h : latticeSpan A X ≤ (latticeSpan A X).comap (g.restrictScalars ℤ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, v, hv, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.restrictScalars_apply, map_smul]
    exact Submodule.subset_span ⟨q, g v, hg v hv, rfl⟩
  exact h hu

/-- A linear form whose values on `X` are values at `A` of polynomials with integer
coefficients has such values on the lattice spanned by `X`. -/
theorem exists_apply_eq_aeval_of_mem_latticeSpan {A : ℂ} {X : Set V} (ℓ : V →ₗ[ℂ] ℂ)
    (hℓ : ∀ v ∈ X, ∃ q : ℤ[X], ℓ v = aeval A q) {u : V} (hu : u ∈ latticeSpan A X) :
    ∃ q : ℤ[X], ℓ u = aeval A q := by
  have h : latticeSpan A X ≤
      ((aeval A : ℤ[X] →ₐ[ℤ] ℂ).range.toSubmodule).comap (ℓ.restrictScalars ℤ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, v, hv, rfl⟩
    obtain ⟨q', hq'⟩ := hℓ v hv
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.restrictScalars_apply, map_smul, hq',
      smul_eq_mul, ← map_mul]
    exact ⟨q * q', rfl⟩
  obtain ⟨q, hq⟩ := h hu
  exact ⟨q, hq.symm⟩

/-- The lattice spanned by `X` over `ℤ[A]`, for a root of unity `A`, is a finitely generated
abelian group, if finitely many linear forms with values in `ℤ[A]` on `X` separate the
points. -/
theorem fg_latticeSpan [Finite κ] {N : ℕ} [NeZero N] {A : ℂ} (hA : IsPrimitiveRoot A N)
    {X : Set V} {ℓ : κ → V →ₗ[ℂ] ℂ} (hℓ : ∀ v, (∀ k, ℓ k v = 0) → v = 0)
    (hX : ∀ v ∈ X, ∀ k, ∃ q : ℤ[X], ℓ k v = aeval A q) : (latticeSpan A X).FG := by
  -- the forms embed the lattice into a power of `ℤ[A]`
  let Φ : V →ₗ[ℤ] (κ → ℂ) := LinearMap.pi fun k => (ℓ k).restrictScalars ℤ
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact hℓ v fun k => congrFun hv k
  have hR : ((aeval A : ℤ[X] →ₐ[ℤ] ℂ).range.toSubmodule).FG := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact (hA.isIntegral (NeZero.pos N)).fg_adjoin_singleton
  have hpi : (Submodule.pi Set.univ fun _ : κ =>
      (aeval A : ℤ[X] →ₐ[ℤ] ℂ).range.toSubmodule).FG := Submodule.fg_pi fun _ => hR
  have hle : (latticeSpan A X).map Φ ≤ Submodule.pi Set.univ fun _ : κ =>
      (aeval A : ℤ[X] →ₐ[ℤ] ℂ).range.toSubmodule := by
    rintro _ ⟨u, hu, rfl⟩ k -
    obtain ⟨q, hq⟩ := exists_apply_eq_aeval_of_mem_latticeSpan (ℓ k) (fun v hv => hX v hv k) hu
    exact ⟨q, hq.symm⟩
  have := isNoetherian_of_fg_of_noetherian _ hpi
  exact Submodule.fg_of_fg_map_injective Φ hΦ (Submodule.FG.of_le_of_isNoetherian hle)

end Lattice

/-- The complex conjugate of an algebraic integer is an algebraic integer. -/
theorem isIntegral_conj {z : ℂ} (hz : IsIntegral ℤ z) : IsIntegral ℤ (starRingEnd ℂ z) :=
  hz.map (starRingEnd ℂ).toIntAlgHom

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι κ : Type*} [Finite ι] [Finite κ]

/-- **Finiteness criterion, congruence case.**  Let `A` be a primitive `N`-th root of unity and
`p ≥ 2` an integer; let the vectors `x i` span the complex vector space `V` and let the linear
forms `ℓ k` separate its points, both families being finite.  Let `G` be a group of linear
automorphisms of `V` that preserves a set `X` containing the `x i`, such that for every
`v ∈ X` every `ℓ k v` is the value at `A` of a polynomial with integer coefficients all of
whose values at the primitive `N`-th roots of unity have a power of `p` as the square of their
absolute value.  Then `G` is finite. -/
theorem finite_of_forall_aeval_norm_sq_eq_pow {N : ℕ} [NeZero N] {A : ℂ}
    (hA : IsPrimitiveRoot A N) {p : ℤ} (hp : 2 ≤ p) {x : ι → V}
    (hx : Submodule.span ℂ (Set.range x) = ⊤) {ℓ : κ → V →ₗ[ℂ] ℂ}
    (hℓ : ∀ v, (∀ k, ℓ k v = 0) → v = 0) (G : Subgroup (V ≃ₗ[ℂ] V)) {X : Set V}
    (hGX : ∀ g ∈ G, ∀ v ∈ X, g v ∈ X) (hxX : ∀ i, x i ∈ X)
    (hX : ∀ v ∈ X, ∀ k, ∃ q : ℤ[X], ℓ k v = aeval A q ∧
      ∀ A' : ℂ, IsPrimitiveRoot A' N → ∃ m : ℕ, ‖aeval A' q‖ ^ 2 = (p : ℝ) ^ m) :
    (G : Set (V ≃ₗ[ℂ] V)).Finite := by
  have hX' : ∀ v ∈ X, ∀ k, ∃ q : ℤ[X], ℓ k v = aeval A q :=
    fun v hv k => (hX v hv k).imp fun q hq => hq.1
  -- polynomials for the vectors `x i`, and a bound of their values
  choose q₀ hq₀ hq₀' using fun i k => hX (x i) (hxX i) k
  have : Finite {A' : ℂ // IsPrimitiveRoot A' N} :=
    Finite.of_injective
      (fun a => (⟨a.1, (mem_primitiveRoots (NeZero.pos N)).2 a.2⟩ : primitiveRoots N ℂ))
      fun a b h => Subtype.ext (congrArg (fun z : primitiveRoots N ℂ => (z : ℂ)) h)
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, ∀ i k (A' : ℂ), IsPrimitiveRoot A' N →
      ‖aeval A' (q₀ i k)‖ ≤ B₀ := by
    obtain ⟨B₀, hB₀⟩ := (Set.finite_range fun t : ι × κ × {A' : ℂ // IsPrimitiveRoot A' N} =>
      ‖aeval t.2.2.1 (q₀ t.1 t.2.1)‖).bddAbove
    exact ⟨B₀, fun i k A' hA' => hB₀ ⟨(i, k, ⟨A', hA'⟩), rfl⟩⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : (1 : ℤ) < p)
  obtain ⟨e, he⟩ : ∃ e : ℕ, B₀ ^ 2 < (p : ℝ) ^ e := pow_unbounded_of_one_lt _ hp1
  have hpe : p ^ e ≠ 0 := pow_ne_zero e (by omega)
  have hΛfg : (latticeSpan A X).FG := fg_latticeSpan hA hℓ hX'
  have hT := finite_map_mkQ_of_fg hΛfg hpe
  -- the elements of the group that are congruent to the identity modulo `p ^ e`
  have hHfin : {h : V ≃ₗ[ℂ] V | h ∈ G ∧ ∀ i, h (x i) - x i ∈
      (latticeSpan A X).map ((p ^ e) • (LinearMap.id : V →ₗ[ℤ] V))}.Finite := by
    refine finite_of_forall_aeval_norm_le hA hx hℓ _ B₀ ?_
    rintro h ⟨hhG, hh⟩ i k
    obtain ⟨q, hq, hq'⟩ := hX (h (x i)) (hGX h hhG _ (hxX i)) k
    refine ⟨q, hq, fun A' hA' => ?_⟩
    obtain ⟨u, hu, hu'⟩ := hh i
    obtain ⟨c, hc⟩ := exists_apply_eq_aeval_of_mem_latticeSpan (ℓ k) (fun v hv => hX' v hv k) hu
    have h1 : aeval A (q - q₀ i k - C (p ^ e) * c) = 0 := by
      rw [map_sub, map_sub, map_mul, aeval_C, ← hq, ← hq₀, ← hc, ← map_sub, ← hu',
        LinearMap.smul_apply, LinearMap.id_apply, map_zsmul, zsmul_eq_mul, eq_intCast, sub_self]
    have h2 := aeval_eq_zero_of_isPrimitiveRoot hA hA' h1
    rw [map_sub, map_sub, map_mul, aeval_C, eq_intCast] at h2
    obtain ⟨m, hm⟩ := hq' A' hA'
    obtain ⟨m₀, hm₀⟩ := hq₀' i k A' hA'
    have hint := hA'.isIntegral (NeZero.pos N)
    have hbint : IsIntegral ℤ (aeval A' (q₀ i k)) := isIntegral_aeval hint _
    have hcint : IsIntegral ℤ (aeval A' c) := isIntegral_aeval hint _
    have hnormsq : ∀ z : ℂ, z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have key : ((p ^ m - p ^ m₀ : ℤ) : ℂ) = ((p ^ e : ℤ) : ℂ) *
        (aeval A' c * starRingEnd ℂ (aeval A' (q₀ i k))
          + aeval A' (q₀ i k) * starRingEnd ℂ (aeval A' c)
          + ((p ^ e : ℤ) : ℂ) * (aeval A' c * starRingEnd ℂ (aeval A' c))) := by
      have ha := hnormsq (aeval A' q)
      have hb := hnormsq (aeval A' (q₀ i k))
      rw [hm] at ha
      rw [hm₀] at hb
      have hab : aeval A' q = aeval A' (q₀ i k) + ((p ^ e : ℤ) : ℂ) * aeval A' c := by
        linear_combination h2
      rw [hab, map_add, map_mul, map_intCast] at ha
      push_cast at ha hb ⊢
      linear_combination hb - ha
    have hw : IsIntegral ℤ (aeval A' c * starRingEnd ℂ (aeval A' (q₀ i k))
        + aeval A' (q₀ i k) * starRingEnd ℂ (aeval A' c)
        + ((p ^ e : ℤ) : ℂ) * (aeval A' c * starRingEnd ℂ (aeval A' c))) :=
      ((hcint.mul (isIntegral_conj hbint)).add (hbint.mul (isIntegral_conj hcint))).add
        ((eq_intCast (algebraMap ℤ ℂ) (p ^ e) ▸ isIntegral_algebraMap).mul
          (hcint.mul (isIntegral_conj hcint)))
    have hdvd : p ^ e ∣ p ^ m - p ^ m₀ := int_dvd_of_isIntegral hpe hw key
    have hb2 : ‖aeval A' (q₀ i k)‖ ^ 2 ≤ B₀ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hB₀ i k A' hA') 2
    have hm₀e : m₀ < e := by
      by_contra hcon
      have h3 : (p : ℝ) ^ e ≤ (p : ℝ) ^ m₀ := pow_le_pow_right₀ hp1.le (not_lt.1 hcon)
      rw [hm₀] at hb2
      linarith
    have hmm : m = m₀ := eq_of_pow_dvd_pow_sub_pow hp hm₀e hdvd
    have h4 : ‖aeval A' q‖ ^ 2 = ‖aeval A' (q₀ i k)‖ ^ 2 := by rw [hm, hm₀, hmm]
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h4]
    exact hB₀ i k A' hA'
  -- the group is a finite union of translates of this set
  refine Set.Finite.of_finite_fibers (fun (g : V ≃ₗ[ℂ] V) (i : ι) =>
    ((latticeSpan A X).map ((p ^ e) • (LinearMap.id : V →ₗ[ℤ] V))).mkQ (g (x i))) ?_ ?_
  · refine (Set.Finite.pi fun _ : ι => hT).subset ?_
    rintro _ ⟨g, hg, rfl⟩ i -
    exact ⟨g (x i), subset_latticeSpan A X (hGX g hg _ (hxX i)), rfl⟩
  · rintro _ ⟨g₀, hg₀, rfl⟩
    refine (hHfin.image fun h => g₀ * h).subset ?_
    rintro g ⟨hg, hfg⟩
    refine ⟨g₀⁻¹ * g, ⟨G.mul_mem (G.inv_mem hg₀) hg, fun i => ?_⟩, mul_inv_cancel_left g₀ g⟩
    have h1 : g (x i) - g₀ (x i) ∈
        (latticeSpan A X).map ((p ^ e) • (LinearMap.id : V →ₗ[ℤ] V)) :=
      (Submodule.Quotient.eq _).1 (congrFun hfg i)
    obtain ⟨u, hu, hu'⟩ := h1
    refine ⟨g₀⁻¹ u, map_mem_latticeSpan (g₀⁻¹ : V ≃ₗ[ℂ] V).toLinearMap
      (fun v hv => hGX _ (G.inv_mem hg₀) v hv) hu, ?_⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply] at hu' ⊢
    rw [← map_zsmul, hu', map_sub, LinearEquiv.mul_apply, LinearEquiv.coe_inv,
      LinearEquiv.symm_apply_apply]

end

/-- For a primitive `N`-th root of unity `A` in `ℂ` and a polynomial `q` with integer
coefficients, the square of the absolute value of `q(A)` is the value at `A` of the polynomial
`q(X) q(X ^ (N - 1))`. -/
theorem aeval_mul_comp_eq_norm_sq {N : ℕ} [NeZero N] {A : ℂ} (hA : IsPrimitiveRoot A N)
    (q : ℤ[X]) : aeval A (q * q.comp (X ^ (N - 1))) = ((‖aeval A q‖ ^ 2 : ℝ) : ℂ) := by
  have hN : 1 ≤ N := NeZero.pos N
  have hconj : A ^ (N - 1) = starRingEnd ℂ A := by
    rw [← Complex.inv_eq_conj (hA.norm'_eq_one (NeZero.ne N))]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel hN, hA.pow_eq_one]
  have h1 : aeval A (q.comp (X ^ (N - 1))) = starRingEnd ℂ (aeval A q) := by
    rw [aeval_comp, map_pow, aeval_X, hconj]
    exact aeval_algHom_apply (starRingEnd ℂ).toIntAlgHom A q
  rw [map_mul, h1, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- If the square of the absolute value of `q(A)` is an integer `c`, for a polynomial `q` with
integer coefficients and a primitive `N`-th root of unity `A` in `ℂ`, then the square of the
absolute value of `q(A')` is `c` for every primitive `N`-th root of unity `A'`. -/
theorem norm_sq_aeval_eq_of_isPrimitiveRoot {N : ℕ} [NeZero N] {A A' : ℂ}
    (hA : IsPrimitiveRoot A N) (hA' : IsPrimitiveRoot A' N) {q : ℤ[X]} {c : ℤ}
    (h : ‖aeval A q‖ ^ 2 = c) : ‖aeval A' q‖ ^ 2 = c := by
  have h0 : aeval A (q * q.comp (X ^ (N - 1)) - C c) = 0 := by
    rw [map_sub, aeval_mul_comp_eq_norm_sq hA, h, aeval_C]
    simp
  have h1 := aeval_eq_zero_of_isPrimitiveRoot hA hA' h0
  rw [map_sub, aeval_mul_comp_eq_norm_sq hA', aeval_C, sub_eq_zero] at h1
  have h2 : ((‖aeval A' q‖ ^ 2 : ℝ) : ℂ) = ((c : ℝ) : ℂ) := by
    rw [h1]; simp
  exact_mod_cast h2


/-- The values of a Laurent polynomial with integer coefficients at the complex `N`-th roots of
unity are the values of one polynomial with integer coefficients. -/
theorem exists_aeval_eq_eval₂ {N : ℕ} [NeZero N] (f : LaurentPolynomial ℤ) :
    ∃ q : ℤ[X], ∀ x : ℂˣ, (x : ℂ) ^ N = 1 →
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x f = aeval (x : ℂ) q := by
  obtain ⟨n, f', hf'⟩ := LaurentPolynomial.exists_T_pow f
  refine ⟨f' * X ^ (N * n - n), fun x hx => ?_⟩
  have hle : n ≤ N * n := Nat.le_mul_of_pos_left n (NeZero.pos N)
  have h1 : aeval (x : ℂ) f' = LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x f * (x : ℂ) ^ n := by
    rw [← LaurentPolynomial.eval₂_T_n (Int.castRingHom ℂ) x n, ← map_mul, ← hf',
      LaurentPolynomial.eval₂_toLaurent, aeval_def]
    rfl
  rw [map_mul, map_pow, aeval_X, h1, mul_assoc, ← pow_add, Nat.add_sub_cancel' hle, pow_mul, hx,
    one_pow, mul_one]

/-- If the square of the absolute value of the value of a Laurent polynomial with integer
coefficients at a primitive `N`-th root of unity of `ℂ` is an integer `c`, then it is `c` at
every primitive `N`-th root of unity. -/
theorem norm_sq_eval₂_eq_of_isPrimitiveRoot {N : ℕ} [NeZero N] {x x' : ℂˣ}
    (hx : IsPrimitiveRoot (x : ℂ) N) (hx' : IsPrimitiveRoot (x' : ℂ) N) {f : LaurentPolynomial ℤ}
    {c : ℤ} (h : ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x f‖ ^ 2 = c) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x' f‖ ^ 2 = c := by
  obtain ⟨q, hq⟩ := exists_aeval_eq_eval₂ (N := N) f
  rw [hq x hx.pow_eq_one] at h
  rw [hq x' hx'.pow_eq_one]
  exact norm_sq_aeval_eq_of_isPrimitiveRoot hx hx' h

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι κ : Type*} [Finite ι] [Finite κ]

/-- **Finiteness criterion, bounded case, with the values at one root.**  Let `A` be a primitive
`N`-th root of unity, let the vectors `x i` span the complex vector space `V` and let the linear
forms `ℓ k` separate its points, both families being finite.  A set of linear automorphisms `g`
of `V` such that every `ℓ k (g (x i))` is the value at `A` of a polynomial with integer
coefficients and has an integer at most `B` as the square of its absolute value is finite. -/
theorem finite_of_forall_norm_sq_le {N : ℕ} [NeZero N] {A : ℂ} (hA : IsPrimitiveRoot A N)
    {x : ι → V} (hx : Submodule.span ℂ (Set.range x) = ⊤) {ℓ : κ → V →ₗ[ℂ] ℂ}
    (hℓ : ∀ v, (∀ k, ℓ k v = 0) → v = 0) (G : Set (V ≃ₗ[ℂ] V)) (B : ℤ)
    (hG : ∀ g ∈ G, ∀ i k, (∃ q : ℤ[X], ℓ k (g (x i)) = aeval A q) ∧
      ∃ n : ℤ, ‖ℓ k (g (x i))‖ ^ 2 = n ∧ n ≤ B) : G.Finite := by
  refine finite_of_forall_aeval_norm_le hA hx hℓ G (Real.sqrt B) fun g hg i k => ?_
  obtain ⟨⟨q, hq⟩, n, hn, hnB⟩ := hG g hg i k
  refine ⟨q, hq, fun A' hA' => ?_⟩
  rw [hq] at hn
  have h1 := norm_sq_aeval_eq_of_isPrimitiveRoot hA hA' hn
  refine Real.le_sqrt_of_sq_le ?_
  rw [h1]
  exact_mod_cast hnB

/-- **Finiteness criterion, congruence case, with the values at one root.**  Let `A` be a
primitive `N`-th root of unity and `p ≥ 2` an integer; let the vectors `x i` span the complex
vector space `V` and let the linear forms `ℓ k` separate its points, both families being finite.
Let `G` be a group of linear automorphisms of `V` that preserves a set `X` containing the `x i`,
such that for every `v ∈ X` every `ℓ k v` is the value at `A` of a polynomial with integer
coefficients and has a power of `p` as the square of its absolute value.  Then `G` is finite. -/
theorem finite_of_forall_norm_sq_eq_pow {N : ℕ} [NeZero N] {A : ℂ}
    (hA : IsPrimitiveRoot A N) {p : ℤ} (hp : 2 ≤ p) {x : ι → V}
    (hx : Submodule.span ℂ (Set.range x) = ⊤) {ℓ : κ → V →ₗ[ℂ] ℂ}
    (hℓ : ∀ v, (∀ k, ℓ k v = 0) → v = 0) (G : Subgroup (V ≃ₗ[ℂ] V)) {X : Set V}
    (hGX : ∀ g ∈ G, ∀ v ∈ X, g v ∈ X) (hxX : ∀ i, x i ∈ X)
    (hX : ∀ v ∈ X, ∀ k, (∃ q : ℤ[X], ℓ k v = aeval A q) ∧
      ∃ m : ℕ, ‖ℓ k v‖ ^ 2 = (p : ℝ) ^ m) :
    (G : Set (V ≃ₗ[ℂ] V)).Finite := by
  refine finite_of_forall_aeval_norm_sq_eq_pow hA hp hx hℓ G hGX hxX fun v hv k => ?_
  obtain ⟨⟨q, hq⟩, m, hm⟩ := hX v hv k
  refine ⟨q, hq, fun A' hA' => ⟨m, ?_⟩⟩
  rw [hq] at hm
  have h1 := norm_sq_aeval_eq_of_isPrimitiveRoot (c := p ^ m) hA hA' (by rw [hm]; push_cast; rfl)
  rw [h1]
  push_cast
  rfl

end

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

/-- In a finite-dimensional complex vector space, a set of linear forms that separates the points
has a finite subset that separates the points. -/
theorem exists_finset_forall_apply_eq_zero_imp {Λ : Set (V →ₗ[ℂ] ℂ)}
    (hΛ : ∀ v, (∀ ℓ ∈ Λ, ℓ v = 0) → v = 0) :
    ∃ F : Finset (V →ₗ[ℂ] ℂ), ↑F ⊆ Λ ∧ ∀ v, (∀ ℓ ∈ F, ℓ v = 0) → v = 0 := by
  have hfg : (Submodule.span ℂ Λ).FG := IsNoetherian.noetherian _
  obtain ⟨F, hFΛ, hF⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Λ).1 hfg
  refine ⟨F, hFΛ, fun v hv => hΛ v fun ℓ hℓ => ?_⟩
  have hmem : ℓ ∈ Submodule.span ℂ (F : Set (V →ₗ[ℂ] ℂ)) := hF ▸ Submodule.subset_span hℓ
  exact Submodule.span_induction (p := fun φ _ => φ v = 0) (fun φ hφ => hv φ hφ) (by simp)
    (fun φ ψ _ _ h1 h2 => by simp [h1, h2]) (fun c φ _ h => by simp [h]) hmem

/-- **Finiteness criterion, bounded case, for a finite-dimensional space.**  Let `A` be a
primitive `N`-th root of unity, let `V` be a finite-dimensional complex vector space, `X` a set
of vectors that spans `V` and `Λ` a set of linear forms that separates the points of `V`.  Let
`G` be a set of linear automorphisms of `V` such that, for every `v ∈ X` and `ℓ ∈ Λ`, the numbers
`ℓ (g v)`, `g ∈ G`, are values at `A` of polynomials with integer coefficients and have integers
bounded independently of `g` as the squares of their absolute values.  Then `G` is finite. -/
theorem finite_of_forall_exists_norm_sq_le {N : ℕ} [NeZero N] {A : ℂ} (hA : IsPrimitiveRoot A N)
    {X : Set V} (hX : Submodule.span ℂ X = ⊤) {Λ : Set (V →ₗ[ℂ] ℂ)}
    (hΛ : ∀ v, (∀ ℓ ∈ Λ, ℓ v = 0) → v = 0) (G : Set (V ≃ₗ[ℂ] V))
    (hG : ∀ v ∈ X, ∀ ℓ ∈ Λ, ∃ B : ℤ, ∀ g ∈ G, (∃ q : ℤ[X], ℓ (g v) = aeval A q) ∧
      ∃ n : ℤ, ‖ℓ (g v)‖ ^ 2 = n ∧ n ≤ B) : G.Finite := by
  obtain ⟨s, hsX, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset X).1
    (hX ▸ Module.Finite.fg_top)
  rw [hX] at hs
  obtain ⟨F, hFΛ, hF⟩ := exists_finset_forall_apply_eq_zero_imp hΛ
  choose! B hB using hG
  refine finite_of_forall_norm_sq_le hA (x := fun i : s => (i : V))
    (by rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]; exact hs.symm)
    (ℓ := fun k : F => (k : V →ₗ[ℂ] ℂ))
    (fun v hv => hF v fun ℓ hℓ => hv ⟨ℓ, hℓ⟩) G (∑ v ∈ s, ∑ ℓ ∈ F, |B v ℓ|) fun g hg i k => ?_
  obtain ⟨hq, n, hn, hnB⟩ := hB i (hsX i.2) k (hFΛ k.2) g hg
  refine ⟨hq, n, hn, hnB.trans ?_⟩
  calc B i k ≤ |B i k| := le_abs_self _
    _ ≤ ∑ ℓ ∈ F, |B i ℓ| :=
      Finset.single_le_sum (f := fun ℓ => |B i ℓ|) (fun _ _ => abs_nonneg _) k.2
    _ ≤ ∑ v ∈ s, ∑ ℓ ∈ F, |B v ℓ| :=
      Finset.single_le_sum (f := fun v => ∑ ℓ ∈ F, |B v ℓ|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) i.2

/-- **Finiteness criterion, congruence case, for a finite-dimensional space.**  Let `A` be a
primitive `N`-th root of unity and `p ≥ 2` an integer; let `V` be a finite-dimensional complex
vector space, `X` a set of vectors that spans `V` and `Λ` a set of linear forms that separates
the points of `V`, such that for `v ∈ X` and `ℓ ∈ Λ` the number `ℓ v` is the value at `A` of a
polynomial with integer coefficients and has a power of `p` as the square of its absolute value.
Then every group of linear automorphisms of `V` that preserves `X` is finite. -/
theorem finite_of_forall_mem_norm_sq_eq_pow {N : ℕ} [NeZero N] {A : ℂ}
    (hA : IsPrimitiveRoot A N) {p : ℤ} (hp : 2 ≤ p) {X : Set V}
    (hX : Submodule.span ℂ X = ⊤) {Λ : Set (V →ₗ[ℂ] ℂ)}
    (hΛ : ∀ v, (∀ ℓ ∈ Λ, ℓ v = 0) → v = 0) (G : Subgroup (V ≃ₗ[ℂ] V))
    (hGX : ∀ g ∈ G, ∀ v ∈ X, g v ∈ X)
    (hval : ∀ v ∈ X, ∀ ℓ ∈ Λ, (∃ q : ℤ[X], ℓ v = aeval A q) ∧
      ∃ m : ℕ, ‖ℓ v‖ ^ 2 = (p : ℝ) ^ m) :
    (G : Set (V ≃ₗ[ℂ] V)).Finite := by
  obtain ⟨s, hsX, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset X).1
    (hX ▸ Module.Finite.fg_top)
  rw [hX] at hs
  obtain ⟨F, hFΛ, hF⟩ := exists_finset_forall_apply_eq_zero_imp hΛ
  exact finite_of_forall_norm_sq_eq_pow hA hp (x := fun i : s => (i : V))
    (by rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]; exact hs.symm)
    (ℓ := fun k : F => (k : V →ₗ[ℂ] ℂ))
    (fun v hv => hF v fun ℓ hℓ => hv ⟨ℓ, hℓ⟩) G hGX (fun i => hsX i.2)
    fun v hv k => hval v hv k (hFΛ k.2)

end

end QuantumRep
