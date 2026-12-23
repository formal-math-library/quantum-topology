/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Regular.LinearMap

/-!
# Cochains on a projective resolution and regular sequences in the annihilator

Let `F` be a projective resolution of a module `N`, given as a family of modules with maps
`d q : F (q + 1) →ₗ F q` and `e : F 0 →ₗ N`, and let `M` be a module. We study exactness of
`Hom (F, M)` degree by degree, without the `Ext` groups.

## Main results

* `LinearMap.exists_homotopy_of_smul_eq_zero`: an element killing `N` is null-homotopic on `F`.
* `LinearMap.cochainsExactAt_of_lt_length`: a regular sequence on `M` that kills `N` makes
  `Hom (F, M)` exact in degrees below its length.
* `LinearMap.subsingleton_of_cochainsExactAt_length`: exactness in the degree of the length
  forces `Hom (N, M / rs M) = 0`.
-/

open RingTheory.Sequence
open scoped Pointwise

universe u w

namespace LinearMap

variable {R : Type*} [CommRing R] {F : ℕ → Type u} [∀ q, AddCommGroup (F q)]
  [∀ q, Module R (F q)] {N : Type*} [AddCommGroup N] [Module R N]

/-- The complex `Hom (F, M)` of a chain complex `(F, d)` has no cohomology in the given degree. -/
def CochainsExactAt (d : ∀ q, F (q + 1) →ₗ[R] F q) (M : Type*) [AddCommGroup M] [Module R M] :
    ℕ → Prop
  | 0 => ∀ φ : F 0 →ₗ[R] M, φ ∘ₗ d 0 = 0 → φ = 0
  | q + 1 => ∀ φ : F (q + 1) →ₗ[R] M, φ ∘ₗ d (q + 1) = 0 → ∃ ψ : F q →ₗ[R] M, ψ ∘ₗ d q = φ

/-- Exactness of the dual complex in positive degree is exactness of the dual maps. -/
theorem cochainsExactAt_succ_iff (d : ∀ q, F (q + 1) →ₗ[R] F q)
    (hdd : ∀ q, d q ∘ₗ d (q + 1) = 0) (q : ℕ) :
    CochainsExactAt d R (q + 1) ↔ Function.Exact (d q).dualMap (d (q + 1)).dualMap := by
  refine ⟨fun h φ => ⟨h φ, ?_⟩, fun h φ => (h φ).1⟩
  rintro ⟨ψ, rfl⟩
  change (ψ ∘ₗ d q) ∘ₗ d (q + 1) = 0
  rw [comp_assoc, hdd, comp_zero]

variable [∀ q, Module.Projective R (F q)] {d : ∀ q, F (q + 1) →ₗ[R] F q} {e : F 0 →ₗ[R] N}

/-- A map into the range of an exact pair lifts along the first map. -/
theorem exists_comp_eq_of_exact {P A B C : Type*} [AddCommGroup P] [Module R P]
    [Module.Projective R P] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Function.Exact f g)
    (φ : P →ₗ[R] B) (hφ : g ∘ₗ φ = 0) : ∃ ψ : P →ₗ[R] A, f ∘ₗ ψ = φ := by
  have hmem : ∀ x, φ x ∈ range f := fun x => (h _).1 (LinearMap.congr_fun hφ x)
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property f.rangeRestrict (φ.codRestrict _ hmem)
    f.surjective_rangeRestrict
  exact ⟨ψ, ext fun x => congrArg Subtype.val (LinearMap.congr_fun hψ x)⟩

/-- An element that kills `N` is null-homotopic on a projective resolution of `N`. -/
theorem exists_homotopy_of_smul_eq_zero (he : Function.Exact (d 0) e)
    (hd : ∀ q, Function.Exact (d (q + 1)) (d q)) {a : R} (ha : ∀ n : N, a • n = 0) (q : ℕ) :
    ∃ (g : F q →ₗ[R] F (q + 1)) (g' : F (q + 1) →ₗ[R] F (q + 2)),
      d (q + 1) ∘ₗ g' + g ∘ₗ d q = a • LinearMap.id := by
  induction q with
  | zero =>
    obtain ⟨g, hg⟩ := exists_comp_eq_of_exact he (a • LinearMap.id)
      (ext fun x => by simp [ha])
    obtain ⟨g', hg'⟩ := exists_comp_eq_of_exact (hd 0) (a • LinearMap.id - g ∘ₗ d 0) (by
      rw [comp_sub, ← comp_assoc, hg]
      ext x
      simp)
    exact ⟨g, g', by rw [hg']; abel⟩
  | succ q ih =>
    obtain ⟨g, g', h⟩ := ih
    obtain ⟨g'', hg''⟩ := exists_comp_eq_of_exact (hd (q + 1))
      (a • LinearMap.id - g' ∘ₗ d (q + 1)) (by
        have hdg : d (q + 1) ∘ₗ g' = a • LinearMap.id - g ∘ₗ d q := eq_sub_of_add_eq h
        rw [comp_sub, ← comp_assoc, hdg, sub_comp, comp_assoc, (hd q).linearMap_comp_eq_zero]
        ext x
        simp)
    exact ⟨g', g'', by rw [hg'']; abel⟩

variable {M : Type w} [AddCommGroup M] [Module R M]

/-- An element regular on `M` that kills `N` leaves no cocycles of degree zero. -/
theorem cochainsExactAt_zero (he : Function.Exact (d 0) e) {a : R} (ha : ∀ n : N, a • n = 0)
    (hreg : IsSMulRegular M a) : CochainsExactAt d M 0 := by
  intro φ hφ
  obtain ⟨g, hg⟩ := exists_comp_eq_of_exact he (a • LinearMap.id) (ext fun x => by simp [ha])
  ext x
  refine hreg.right_eq_zero_of_smul ?_
  have h := LinearMap.congr_fun hg x
  simp only [coe_comp, Function.comp_apply, smul_apply, id_coe, id_eq] at h
  rw [← map_smul, ← h]
  exact LinearMap.congr_fun hφ (g x)

/-- If `a` is regular on `M` and kills `N`, exactness in degree `q` with coefficients in `M / a M`
gives exactness in degree `q + 1` with coefficients in `M`. -/
theorem cochainsExactAt_succ (he : Function.Exact (d 0) e)
    (hd : ∀ q, Function.Exact (d (q + 1)) (d q)) {a : R} (ha : ∀ n : N, a • n = 0)
    (hreg : IsSMulRegular M a) {q : ℕ} (h : CochainsExactAt d (QuotSMulTop a M) q) :
    CochainsExactAt d M (q + 1) := by
  intro φ hφ
  obtain ⟨g, g', hgg⟩ := exists_homotopy_of_smul_eq_zero he hd ha q
  -- `a • φ` is the coboundary of `ψ = φ ∘ g`
  set ψ : F q →ₗ[R] M := φ ∘ₗ g with hψdef
  have hψ : ψ ∘ₗ d q = a • φ := by
    have := congrArg (φ ∘ₗ ·) hgg
    simp only [comp_add, ← comp_assoc, hφ, zero_comp, zero_add, comp_smul, comp_id] at this
    exact this
  set π : M →ₗ[R] QuotSMulTop a M := Submodule.mkQ (a • (⊤ : Submodule R M)) with hπ
  have hcoc : (π ∘ₗ ψ) ∘ₗ d q = 0 := by
    rw [comp_assoc, hψ]
    ext x
    exact (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.smul_mem_pointwise_smul (φ x) a ⊤ trivial)
  -- correct `ψ` by a coboundary so that it becomes divisible by `a`
  obtain ⟨ψ', hψ', hdiv⟩ : ∃ ψ' : F q →ₗ[R] M, ψ' ∘ₗ d q = a • φ ∧ π ∘ₗ ψ' = 0 := by
    cases q with
    | zero => exact ⟨ψ, hψ, h _ hcoc⟩
    | succ r =>
      obtain ⟨θ, hθ⟩ := h _ hcoc
      obtain ⟨θ', hθ'⟩ := Module.projective_lifting_property π θ (Submodule.mkQ_surjective _)
      refine ⟨ψ - θ' ∘ₗ d r, ?_, ?_⟩
      · rw [sub_comp, comp_assoc (d (r + 1)) (d r), (hd r).linearMap_comp_eq_zero, comp_zero,
          sub_zero, hψ]
      · rw [comp_sub, ← comp_assoc (d r), hθ', hθ, sub_self]
  have hex : Function.Exact (DistribSMul.toLinearMap R M a) π := by
    rw [hπ]
    refine LinearMap.exact_iff.2 ?_
    rw [Submodule.ker_mkQ, LinearMap.range_eq_map]
    rfl
  obtain ⟨ω, hω⟩ := exists_comp_eq_of_exact hex ψ' hdiv
  refine ⟨ω, ext fun x => hreg ?_⟩
  have := LinearMap.congr_fun hψ' x
  rw [← hω] at this
  exact this

/-- If `a` is regular on `M`, exactness in degrees `q` and `q + 1` with coefficients in `M` gives
exactness in degree `q` with coefficients in `M / a M`. -/
theorem cochainsExactAt_quotSMulTop (hd : ∀ q, Function.Exact (d (q + 1)) (d q)) {a : R}
    (hreg : IsSMulRegular M a) {q : ℕ} (h : CochainsExactAt d M q)
    (h' : CochainsExactAt d M (q + 1)) : CochainsExactAt d (QuotSMulTop a M) q := by
  set π : M →ₗ[R] QuotSMulTop a M := Submodule.mkQ (a • (⊤ : Submodule R M)) with hπ
  have hπa : ∀ m : M, π (a • m) = 0 := fun m => (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.smul_mem_pointwise_smul m a ⊤ trivial)
  have hex : Function.Exact (DistribSMul.toLinearMap R M a) π := by
    rw [hπ]
    refine LinearMap.exact_iff.2 ?_
    rw [Submodule.ker_mkQ, LinearMap.range_eq_map]
    rfl
  -- every cocycle with values in `M / a M` lifts to a cocycle with values in `M`
  have key : ∀ φ : F q →ₗ[R] QuotSMulTop a M, φ ∘ₗ d q = 0 →
      ∃ φ' : F q →ₗ[R] M, φ' ∘ₗ d q = 0 ∧ π ∘ₗ φ' = φ := by
    intro φ hφ
    obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property π φ (Submodule.mkQ_surjective _)
    obtain ⟨ω, hω⟩ := exists_comp_eq_of_exact hex (ψ ∘ₗ d q) (by rw [← comp_assoc, hψ, hφ])
    obtain ⟨θ, hθ⟩ := h' ω (by
      ext x
      refine hreg.right_eq_zero_of_smul ?_
      change a • ω (d (q + 1) x) = 0
      have h1 := LinearMap.congr_fun hω (d (q + 1) x)
      simp only [coe_comp, Function.comp_apply, (hd q).apply_apply_eq_zero, map_zero] at h1
      exact h1)
    refine ⟨ψ - a • θ, ?_, ?_⟩
    · rw [sub_comp, smul_comp, hθ, ← hω, sub_eq_zero]
      rfl
    · rw [comp_sub, hψ, sub_eq_self]
      ext x
      exact hπa _
  cases q with
  | zero =>
    intro φ hφ
    obtain ⟨φ', h1, rfl⟩ := key φ hφ
    rw [h _ h1, comp_zero]
  | succ r =>
    intro φ hφ
    obtain ⟨φ', h1, rfl⟩ := key φ hφ
    obtain ⟨η, rfl⟩ := h _ h1
    exact ⟨π ∘ₗ η, comp_assoc _ _ _⟩

/-- A regular sequence on `M` that kills `N` makes `Hom (F, M)` exact below its length. -/
theorem cochainsExactAt_of_lt_length (he : Function.Exact (d 0) e)
    (hd : ∀ q, Function.Exact (d (q + 1)) (d q)) {rs : List R} (hrs : IsWeaklyRegular M rs)
    (hann : ∀ r ∈ rs, ∀ n : N, r • n = 0) {q : ℕ} (hq : q < rs.length) :
    CochainsExactAt d M q := by
  induction rs generalizing M q with
  | nil => simp at hq
  | cons a l ih =>
    rw [isWeaklyRegular_cons_iff] at hrs
    simp only [List.mem_cons, forall_eq_or_imp] at hann
    cases q with
    | zero => exact cochainsExactAt_zero he hann.1 hrs.1
    | succ r =>
      exact cochainsExactAt_succ he hd hann.1 hrs.1
        (ih hrs.2 hann.2 (Nat.lt_of_succ_lt_succ hq))

/-- If `Hom (F, M)` is exact in the degree of the length of a regular sequence on `M` that kills
`N`, then there is no non-zero map from `N` to `M / rs M`. -/
theorem subsingleton_of_cochainsExactAt_length (he : Function.Exact (d 0) e)
    (hes : Function.Surjective e) (hd : ∀ q, Function.Exact (d (q + 1)) (d q)) {rs : List R}
    (hrs : IsWeaklyRegular M rs) (hann : ∀ r ∈ rs, ∀ n : N, r • n = 0)
    (h : CochainsExactAt d M rs.length) :
    Subsingleton (N →ₗ[R] M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M)) := by
  induction rs generalizing M with
  | nil =>
    refine subsingleton_of_forall_eq 0 fun f => ?_
    have hbot : (Ideal.ofList ([] : List R) • ⊤ : Submodule R M) = ⊥ := by simp
    let ε := Submodule.quotEquivOfEqBot _ hbot
    have h0 := h ((ε.toLinearMap ∘ₗ f) ∘ₗ e) (by
      rw [comp_assoc, he.linearMap_comp_eq_zero, comp_zero])
    ext n
    obtain ⟨x, rfl⟩ := hes n
    exact ε.injective (by simpa using LinearMap.congr_fun h0 x)
  | cons a l ih =>
    rw [isWeaklyRegular_cons_iff] at hrs
    simp only [List.mem_cons, forall_eq_or_imp] at hann
    have h1 : CochainsExactAt d M l.length := by
      have hrs' : IsWeaklyRegular M (a :: l) := (isWeaklyRegular_cons_iff M a l).2 hrs
      exact cochainsExactAt_of_lt_length he hd hrs'
        (by simpa only [List.mem_cons, forall_eq_or_imp] using hann)
        (by simp)
    have := ih hrs.2 hann.2 (cochainsExactAt_quotSMulTop hd hrs.1 h1 h)
    exact (LinearEquiv.congrRight
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M a l)).toEquiv.subsingleton

end LinearMap
