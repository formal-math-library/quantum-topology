/-
Relative singular cochains: membership, a coboundary in all degrees, and classes.
-/
import Canon.AlgebraicTopology.RelativeSum
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.SingularCohomology.Relative

/-!
# Relative cochains, cocycles and coboundaries

The relative cochains of a pair `(X, S)` are the singular cochains of `X` which vanish on the
singular simplices lying in `S`.  This file collects the tools for arguing with representatives
of relative cohomology classes:

* membership in the relative cochains, cocycles and coboundaries, and the value of a relative
  cochain on an integral chain carried by `S`;
* the coboundary `AlgebraicTopology.singularCoboundaryTo` into degree `n`, from degree `n - 1`,
  which is zero for `n = 0`, so that the relative coboundaries of degree `n` are its image in
  every degree;
* when the class of a relative cocycle vanishes.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Type v} [AddCommGroup A] [Module R A]

/-! ### Relative cochains -/

/-- A cochain is a relative cochain of `(X, S)` exactly when it vanishes on every singular
simplex of `X` lying in `S`. -/
theorem mem_relativeCochains_iff_forall {S : Set X} {n : ℕ} {φ : singularCochain X A n} :
    φ ∈ relativeCochains R X A S n ↔
      ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌,
        (∀ s, SingularSimplex.toMap σ s ∈ S) → φ σ = 0 := by
  rw [relativeCochains, LinearMap.mem_ker, singularCochainMap_restrict_eq_zero_iff]

/-- A relative cochain of `(X, S)` vanishes on the integral chains carried by `S`. -/
theorem linearCombination_eq_zero_of_mem_relativeCochains {S : Set X} {n : ℕ}
    {φ : singularCochain X A n} (hφ : φ ∈ relativeCochains R X A S n) {c : singularChain X n}
    (hc : c ∈ singularChainsIn X S n) : Finsupp.linearCombination ℤ φ c = 0 := by
  rw [mem_singularChainsIn_iff] at hc
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  rw [mem_relativeCochains_iff_forall.1 hφ σ (hc σ hσ), smul_zero]

/-- The relative cochains of a pair are relative cochains of every pair with a smaller
subset. -/
theorem relativeCochains_le_of_subset {S T : Set X} (h : T ⊆ S) (n : ℕ) :
    relativeCochains R X A S n ≤ relativeCochains R X A T n := fun _ hφ =>
  mem_relativeCochains_iff_forall.2 fun σ hσ =>
    mem_relativeCochains_iff_forall.1 hφ σ fun s => h (hσ s)

/-- The coboundary of a relative cochain is a relative cochain. -/
theorem singularCoboundary_mem_relativeCochains_of_mem {S : Set X} {n : ℕ}
    {φ : singularCochain X A n} (hφ : φ ∈ relativeCochains R X A S n) :
    singularCoboundary R X A n φ ∈ relativeCochains R X A S (n + 1) := by
  rw [mem_relativeCochains_iff_forall] at hφ ⊢
  intro σ hσ
  rw [singularCoboundary_apply_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hφ _ fun s => ?_, smul_zero]
  obtain ⟨s', hs'⟩ := toMap_δ_mem_range σ i s
  rw [← hs']
  exact hσ s'

/-! ### The coboundary into a given degree -/

variable (R X A) in
/-- The coboundary of singular cochains into degree `n`: the coboundary from degree `n - 1` for
`n ≥ 1`, and the zero map from the cochains of degree `0` for `n = 0`. -/
noncomputable def singularCoboundaryTo (n : ℕ) :
    singularCochain X A (n - 1) →ₗ[R] singularCochain X A n :=
  match n with
  | 0 => 0
  | m + 1 => singularCoboundary R X A m

/-- The coboundary into degree `0` is zero. -/
theorem singularCoboundaryTo_zero (η : singularCochain X A 0) :
    singularCoboundaryTo R X A 0 η = 0 :=
  rfl

/-- The coboundary into degree `m + 1` is the coboundary from degree `m`. -/
theorem singularCoboundaryTo_succ (m : ℕ) (η : singularCochain X A m) :
    singularCoboundaryTo R X A (m + 1) η = singularCoboundary R X A m η :=
  rfl

/-- The value of a coboundary on an integral chain is the value of the cochain on the boundary
of the chain. -/
theorem linearCombination_singularCoboundaryTo (n : ℕ) (η : singularCochain X A (n - 1))
    (c : singularChain X n) :
    Finsupp.linearCombination ℤ (singularCoboundaryTo R X A n η) c =
      Finsupp.linearCombination ℤ η (singularChainBoundary X n c) := by
  cases n with
  | zero =>
    rw [singularCoboundaryTo_zero]
    have h : singularChainBoundary X 0 c = 0 := rfl
    rw [h, map_zero]
    exact (Finsupp.linearCombination_zero (R := ℤ) (M := A)
      (α := (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌)).symm ▸ rfl
  | succ m => exact linearCombination_singularCoboundary_eq m η c

/-- A coboundary is a cocycle. -/
theorem singularCoboundary_singularCoboundaryTo (n : ℕ) (η : singularCochain X A (n - 1)) :
    singularCoboundary R X A n (singularCoboundaryTo R X A n η) = 0 := by
  cases n with
  | zero => rw [singularCoboundaryTo_zero, map_zero]
  | succ m => exact singularCoboundary_sq_apply R X A m η

/-- The pull-back of cochains along a continuous map commutes with the coboundary into a given
degree. -/
theorem singularCochainMap_singularCoboundaryTo (n : ℕ) (f : C(X, Y))
    (η : singularCochain Y A (n - 1)) :
    singularCochainMap R A n f (singularCoboundaryTo R Y A n η) =
      singularCoboundaryTo R X A n (singularCochainMap R A (n - 1) f η) := by
  cases n with
  | zero => rw [singularCoboundaryTo_zero, singularCoboundaryTo_zero, map_zero]
  | succ m => exact singularCochainMap_singularCoboundary R A m f η

/-- The coboundary into a given degree of a relative cochain is a relative cochain. -/
theorem singularCoboundaryTo_mem_relativeCochains {S : Set X} (n : ℕ)
    {η : singularCochain X A (n - 1)} (hη : η ∈ relativeCochains R X A S (n - 1)) :
    singularCoboundaryTo R X A n η ∈ relativeCochains R X A S n := by
  cases n with
  | zero =>
    rw [singularCoboundaryTo_zero]
    exact Submodule.zero_mem _
  | succ m => exact singularCoboundary_mem_relativeCochains_of_mem hη

/-! ### Relative cocycles and coboundaries -/

/-- A cochain is a relative cocycle of `(X, S)` exactly when it is a relative cochain with
vanishing coboundary. -/
theorem mem_relativeCocycles_iff {S : Set X} {n : ℕ} {φ : singularCochain X A n} :
    φ ∈ relativeCocycles R X A S n ↔
      φ ∈ relativeCochains R X A S n ∧ singularCoboundary R X A n φ = 0 :=
  Iff.rfl

/-- A cochain is a relative coboundary of `(X, S)` exactly when it is the coboundary of a
relative cochain of `(X, S)`; in degree `0` this says that it is zero. -/
theorem mem_relativeCoboundaries_iff {S : Set X} {n : ℕ} {φ : singularCochain X A n} :
    φ ∈ relativeCoboundaries R X A S n ↔
      ∃ η ∈ relativeCochains R X A S (n - 1), singularCoboundaryTo R X A n η = φ := by
  cases n with
  | zero =>
    change φ = 0 ↔ _
    constructor
    · rintro rfl
      exact ⟨0, Submodule.zero_mem _, rfl⟩
    · rintro ⟨η, -, rfl⟩
      rfl
  | succ m => exact Iff.rfl

/-- A cochain of degree `0` is a relative coboundary exactly when it is zero. -/
theorem mem_relativeCoboundaries_zero_iff {S : Set X} {φ : singularCochain X A 0} :
    φ ∈ relativeCoboundaries R X A S 0 ↔ φ = 0 :=
  Iff.rfl

/-- A cochain of degree `m + 1` is a relative coboundary of `(X, S)` exactly when it is the
coboundary of a relative cochain of degree `m`. -/
theorem mem_relativeCoboundaries_succ_iff {S : Set X} {m : ℕ}
    {φ : singularCochain X A (m + 1)} :
    φ ∈ relativeCoboundaries R X A S (m + 1) ↔
      ∃ η ∈ relativeCochains R X A S m, singularCoboundary R X A m η = φ :=
  Iff.rfl

/-- The coboundary of a relative cochain is a relative cocycle. -/
theorem singularCoboundaryTo_mem_relativeCocycles {S : Set X} (n : ℕ)
    {η : singularCochain X A (n - 1)} (hη : η ∈ relativeCochains R X A S (n - 1)) :
    singularCoboundaryTo R X A n η ∈ relativeCocycles R X A S n :=
  ⟨singularCoboundaryTo_mem_relativeCochains n hη, singularCoboundary_singularCoboundaryTo n η⟩

/-- The relative coboundaries are relative cocycles. -/
theorem relativeCoboundaries_le_relativeCocycles_of (S : Set X) (n : ℕ) :
    relativeCoboundaries R X A S n ≤ relativeCocycles R X A S n := by
  intro φ hφ
  obtain ⟨η, hη, rfl⟩ := mem_relativeCoboundaries_iff.1 hφ
  exact singularCoboundaryTo_mem_relativeCocycles n hη

/-! ### Classes -/

/-- The class of a relative cocycle vanishes exactly when the cocycle is a relative
coboundary. -/
theorem relativeCohomology.mk_eq_zero_iff {S : Set X} {n : ℕ}
    (φ : relativeCocycles R X A S n) :
    (Submodule.Quotient.mk φ : relativeCohomology R X A S n) = 0 ↔
      (φ : singularCochain X A n) ∈ relativeCoboundaries R X A S n := by
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

/-- Two relative cocycles have the same class exactly when their difference is a relative
coboundary. -/
theorem relativeCohomology.mk_eq_mk_iff {S : Set X} {n : ℕ}
    (φ ψ : relativeCocycles R X A S n) :
    (Submodule.Quotient.mk φ : relativeCohomology R X A S n) = Submodule.Quotient.mk ψ ↔
      (φ : singularCochain X A n) - ψ ∈ relativeCoboundaries R X A S n := by
  rw [Submodule.Quotient.eq]
  rfl

/-- The relative cohomology of a pair vanishes in degree `n` as soon as every relative cocycle
of degree `n` is a relative coboundary. -/
theorem relativeCohomology.subsingleton_of_forall {S : Set X} {n : ℕ}
    (h : ∀ φ ∈ relativeCocycles R X A S n, φ ∈ relativeCoboundaries R X A S n) :
    Subsingleton (relativeCohomology R X A S n) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact (relativeCohomology.mk_eq_zero_iff φ).2 (h _ φ.2)

/-- If the relative cohomology of a pair vanishes in degree `n`, every relative cocycle of
degree `n` is a relative coboundary. -/
theorem mem_relativeCoboundaries_of_subsingleton {S : Set X} {n : ℕ}
    [Subsingleton (relativeCohomology R X A S n)] {φ : singularCochain X A n}
    (hφ : φ ∈ relativeCocycles R X A S n) : φ ∈ relativeCoboundaries R X A S n :=
  (relativeCohomology.mk_eq_zero_iff ⟨φ, hφ⟩).1 (Subsingleton.elim _ _)

end AlgebraicTopology
