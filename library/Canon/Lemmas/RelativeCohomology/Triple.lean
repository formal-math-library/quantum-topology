/-
The two isomorphisms of relative cohomology given by a triple of spaces.
-/
import Canon.Lemmas.RelativeCohomology.Basic

/-!
# Isomorphisms from a triple

Let `T ⊆ S` be subsets of a space `X`, and write `(S, T)` for the pair of the subspace `S` and
the part of it in `T`.  The long exact sequence of the triple `(X, S, T)` is used in two cases,
which are proved here directly on cochains.

* If the cohomology of `(S, T)` vanishes in all degrees, then the homomorphism
  `H^n(X, S) → H^n(X, T)` induced by the identity is bijective
  (`AlgebraicTopology.relativeCohomology.bijective_map_id_of_subsingleton`).
* If the cohomology of `(X, T)` vanishes in all degrees, then the connecting homomorphism
  `H^n(S, T) → H^(n + 1)(X, S)` is bijective
  (`AlgebraicTopology.relativeCohomology.bijective_connecting_of_subsingleton`).

## Main definitions

* `AlgebraicTopology.relativeCohomology.connecting`: the connecting homomorphism
  `H^n(S, T') → H^(n + 1)(X, S)`: the class of a cocycle `ψ` of the subspace `S` goes to the
  class of the coboundary of the extension of `ψ` by zero.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The inclusion of a subspace is injective. -/
theorem restrict_id_injective (S : Set X) :
    Function.Injective ((ContinuousMap.id X).restrict S) :=
  Subtype.val_injective

variable {R A} in
/-- A cochain of `X` is a relative cochain of `(X, S)` exactly when its restriction to the
subspace `S` vanishes. -/
theorem mem_relativeCochains_iff_restrict_eq_zero {S : Set X} {n : ℕ}
    {φ : singularCochain X A n} :
    φ ∈ relativeCochains R X A S n ↔
      singularCochainMap R A n ((ContinuousMap.id X).restrict S) φ = 0 :=
  Iff.rfl

variable {R A} in
/-- The restriction to the subspace `S` of a relative cochain of `(X, T)` is a relative cochain
of the subspace `S` relative to its part in `T`. -/
theorem restrict_mem_relativeCochains {S T : Set X} {n : ℕ} {φ : singularCochain X A n}
    (hφ : φ ∈ relativeCochains R X A T n) :
    singularCochainMap R A n ((ContinuousMap.id X).restrict S) φ ∈
      relativeCochains R ↥S A (Subtype.val ⁻¹' T) n :=
  singularCochainMap_mem_relativeCochains_of_mapsTo R A n ((ContinuousMap.id X).restrict S)
    (show Set.MapsTo ((ContinuousMap.id X).restrict S) (Subtype.val ⁻¹' T) T from
      fun _ hx => hx) hφ

variable {R A} in
/-- The extension by zero of a relative cochain of the subspace `S` relative to its part in `T`
is a relative cochain of `(X, T)`. -/
theorem extend_mem_relativeCochains {S T : Set X} {n : ℕ} {ζ : singularCochain ↥S A n}
    (hζ : ζ ∈ relativeCochains R ↥S A (Subtype.val ⁻¹' T) n) :
    singularCochainExtend R A n ((ContinuousMap.id X).restrict S) ζ ∈
      relativeCochains R X A T n :=
  singularCochainExtend_mem_relativeCochains n ((ContinuousMap.id X).restrict S)
    (restrict_id_injective S)
    (show ((ContinuousMap.id X).restrict S) ⁻¹' T ⊆ Subtype.val ⁻¹' T from fun _ hx => hx) hζ

/-- **The first isomorphism of a triple.**  Let `T ⊆ S` be subsets of `X`.  If the relative
cohomology of the subspace `S` relative to `T` vanishes in all degrees, then the homomorphism
`H^n(X, S; A) → H^n(X, T; A)` induced by the identity of `X` is bijective. -/
theorem relativeCohomology.bijective_map_id_of_subsingleton {S T : Set X}
    (h : ∀ k, Subsingleton (relativeCohomology R ↥S A (Subtype.val ⁻¹' T) k)) (n : ℕ)
    (hid : Set.MapsTo (ContinuousMap.id X) T S) :
    Function.Bijective (relativeCohomology.map R A n (ContinuousMap.id X) hid) := by
  set ι : C(↥S, X) := (ContinuousMap.id X).restrict S with hι
  have hιinj : Function.Injective ι := restrict_id_injective S
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff] at hc
    rw [relativeCohomology.mk_eq_zero_iff]
    have hc' : (φ : singularCochain X A n) ∈ relativeCoboundaries R X A T n := by
      have e : singularCochainMap R A n (ContinuousMap.id X) (φ : singularCochain X A n) =
          φ := by
        rw [singularCochainMap_id, LinearMap.id_apply]
      rw [← e]
      exact hc
    have hφS : singularCochainMap R A n ι (φ : singularCochain X A n) = 0 := φ.2.1
    cases n with
    | zero =>
      rw [mem_relativeCoboundaries_zero_iff] at hc' ⊢
      exact hc'
    | succ m =>
      obtain ⟨η, hη, hηφ⟩ := mem_relativeCoboundaries_succ_iff.1 hc'
      -- the restriction of `η` to `S` is a relative cocycle, hence a relative coboundary
      have hηS : singularCochainMap R A m ι η ∈
          relativeCocycles R ↥S A (Subtype.val ⁻¹' T) m := by
        refine mem_relativeCocycles_iff.2 ⟨restrict_mem_relativeCochains hη, ?_⟩
        rw [← singularCochainMap_singularCoboundary, hηφ, hφS]
      have := h m
      obtain ⟨ζ, hζ, hζη⟩ := mem_relativeCoboundaries_iff.1
        (mem_relativeCoboundaries_of_subsingleton hηS)
      refine mem_relativeCoboundaries_succ_iff.2
        ⟨η - singularCoboundaryTo R X A m (singularCochainExtend R A (m - 1) ι ζ), ?_, ?_⟩
      · rw [mem_relativeCochains_iff_restrict_eq_zero, map_sub,
          singularCochainMap_singularCoboundaryTo,
          singularCochainMap_singularCochainExtend (m - 1) ι hιinj, hζη, sub_self]
      · rw [map_sub, hηφ, singularCoboundary_singularCoboundaryTo, sub_zero]
  · intro c
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hψS : singularCochainMap R A n ι (ψ : singularCochain X A n) ∈
        relativeCocycles R ↥S A (Subtype.val ⁻¹' T) n := by
      refine mem_relativeCocycles_iff.2 ⟨restrict_mem_relativeCochains ψ.2.1, ?_⟩
      rw [← singularCochainMap_singularCoboundary,
        show singularCoboundary R X A n (ψ : singularCochain X A n) = 0 from ψ.2.2, map_zero]
    have := h n
    obtain ⟨ζ, hζ, hζψ⟩ := mem_relativeCoboundaries_iff.1
      (mem_relativeCoboundaries_of_subsingleton hψS)
    have hφ : (ψ : singularCochain X A n) -
        singularCoboundaryTo R X A n (singularCochainExtend R A (n - 1) ι ζ) ∈
        relativeCocycles R X A S n := by
      refine mem_relativeCocycles_iff.2 ⟨?_, ?_⟩
      · rw [mem_relativeCochains_iff_restrict_eq_zero, map_sub,
          singularCochainMap_singularCoboundaryTo,
          singularCochainMap_singularCochainExtend (n - 1) ι hιinj, hζψ, sub_self]
      · rw [map_sub, singularCoboundary_singularCoboundaryTo,
          show singularCoboundary R X A n (ψ : singularCochain X A n) = 0 from ψ.2.2, sub_zero]
    refine ⟨Submodule.Quotient.mk ⟨_, hφ⟩, ?_⟩
    rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff]
    change singularCochainMap R A n (ContinuousMap.id X)
        ((ψ : singularCochain X A n) -
          singularCoboundaryTo R X A n (singularCochainExtend R A (n - 1) ι ζ)) -
      (ψ : singularCochain X A n) ∈ relativeCoboundaries R X A T n
    rw [singularCochainMap_id, LinearMap.id_apply, sub_sub_cancel_left]
    exact mem_relativeCoboundaries_iff.2
      ⟨-singularCochainExtend R A (n - 1) ι ζ,
        Submodule.neg_mem _ (extend_mem_relativeCochains hζ), map_neg _ _⟩

/-- The coboundary of the extension by zero of a relative cocycle of the subspace `S` is a
relative cocycle of `(X, S)`. -/
theorem singularCoboundary_extend_mem_relativeCocycles (S : Set X) (T' : Set ↥S) (n : ℕ)
    {ψ : singularCochain ↥S A n} (hψ : ψ ∈ relativeCocycles R ↥S A T' n) :
    singularCoboundary R X A n
        (singularCochainExtend R A n ((ContinuousMap.id X).restrict S) ψ) ∈
      relativeCocycles R X A S (n + 1) := by
  refine mem_relativeCocycles_iff.2 ⟨?_, singularCoboundary_sq_apply R X A n _⟩
  rw [mem_relativeCochains_iff_restrict_eq_zero, singularCochainMap_singularCoboundary,
    singularCochainMap_singularCochainExtend n _ (restrict_id_injective S)]
  exact hψ.2

/-- The connecting homomorphism on cocycles: a relative cocycle `ψ` of the subspace `S` goes
to the coboundary of its extension by zero, a relative cocycle of `(X, S)`. -/
noncomputable def relativeCocycleConnecting (S : Set X) (T' : Set ↥S) (n : ℕ) :
    relativeCocycles R ↥S A T' n →ₗ[R] relativeCocycles R X A S (n + 1) :=
  ((singularCoboundary R X A n).comp
    ((singularCochainExtend R A n ((ContinuousMap.id X).restrict S)).comp
      (relativeCocycles R ↥S A T' n).subtype)).codRestrict _ fun ψ =>
    singularCoboundary_extend_mem_relativeCocycles R A S T' n ψ.2

/-- **The connecting homomorphism** `H^n(S, T'; A) → H^(n + 1)(X, S; A)` of a subspace `S` of `X`
and a subset `T'` of `S`: the class of a relative cocycle `ψ` of `(S, T')` goes to the class of
the coboundary of the extension of `ψ` by zero to the singular simplices of `X`. -/
noncomputable def relativeCohomology.connecting (S : Set X) (T' : Set ↥S) (n : ℕ) :
    relativeCohomology R ↥S A T' n →ₗ[R] relativeCohomology R X A S (n + 1) :=
  Submodule.mapQ _ _ (relativeCocycleConnecting R A S T' n) <| by
    rintro ⟨ψ, hψ⟩ hb
    change singularCoboundary R X A n
      (singularCochainExtend R A n ((ContinuousMap.id X).restrict S) ψ) ∈
        relativeCoboundaries R X A S (n + 1)
    change ψ ∈ relativeCoboundaries R ↥S A T' n at hb
    obtain ⟨ζ, -, rfl⟩ := mem_relativeCoboundaries_iff.1 hb
    refine mem_relativeCoboundaries_succ_iff.2
      ⟨singularCochainExtend R A n ((ContinuousMap.id X).restrict S)
          (singularCoboundaryTo R ↥S A n ζ) -
        singularCoboundaryTo R X A n
          (singularCochainExtend R A (n - 1) ((ContinuousMap.id X).restrict S) ζ), ?_, ?_⟩
    · rw [mem_relativeCochains_iff_restrict_eq_zero, map_sub,
        singularCochainMap_singularCoboundaryTo,
        singularCochainMap_singularCochainExtend n _ (restrict_id_injective S),
        singularCochainMap_singularCochainExtend (n - 1) _ (restrict_id_injective S), sub_self]
    · rw [map_sub, singularCoboundary_singularCoboundaryTo, sub_zero]

/-- The connecting homomorphism sends the class of a relative cocycle `ψ` of the subspace to
the class of the coboundary of the extension of `ψ` by zero. -/
theorem relativeCohomology.connecting_mk (S : Set X) (T' : Set ↥S) (n : ℕ)
    (ψ : relativeCocycles R ↥S A T' n) :
    relativeCohomology.connecting R A S T' n (Submodule.Quotient.mk ψ) =
      Submodule.Quotient.mk (relativeCocycleConnecting R A S T' n ψ) :=
  rfl

/-- **The second isomorphism of a triple.**  Let `T ⊆ S` be subsets of `X`.  If the relative
cohomology of `(X, T)` vanishes in all degrees, then the connecting homomorphism
`H^n(S, T; A) → H^(n + 1)(X, S; A)` is bijective. -/
theorem relativeCohomology.bijective_connecting_of_subsingleton {S T : Set X} (hTS : T ⊆ S)
    (h : ∀ k, Subsingleton (relativeCohomology R X A T k)) (n : ℕ) :
    Function.Bijective (relativeCohomology.connecting R A S (Subtype.val ⁻¹' T) n) := by
  set ι : C(↥S, X) := (ContinuousMap.id X).restrict S with hι
  have hιinj : Function.Injective ι := restrict_id_injective S
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [relativeCohomology.connecting_mk, relativeCohomology.mk_eq_zero_iff] at hc
    rw [relativeCohomology.mk_eq_zero_iff]
    obtain ⟨η, hη, hηψ⟩ := mem_relativeCoboundaries_succ_iff.1 hc
    change singularCoboundary R X A n η =
      singularCoboundary R X A n (singularCochainExtend R A n ι (ψ : singularCochain ↥S A n))
      at hηψ
    -- the difference is a relative cocycle of `(X, T)`, hence a relative coboundary
    have hθ : singularCochainExtend R A n ι (ψ : singularCochain ↥S A n) - η ∈
        relativeCocycles R X A T n := by
      refine mem_relativeCocycles_iff.2 ⟨Submodule.sub_mem _
        (extend_mem_relativeCochains ψ.2.1) (relativeCochains_le_of_subset hTS n hη), ?_⟩
      rw [map_sub, hηψ, sub_self]
    have := h n
    obtain ⟨ξ, hξ, hξθ⟩ := mem_relativeCoboundaries_iff.1
      (mem_relativeCoboundaries_of_subsingleton hθ)
    refine mem_relativeCoboundaries_iff.2
      ⟨singularCochainMap R A (n - 1) ι ξ, restrict_mem_relativeCochains hξ, ?_⟩
    rw [← singularCochainMap_singularCoboundaryTo, hξθ, map_sub,
      singularCochainMap_singularCochainExtend n ι hιinj,
      mem_relativeCochains_iff_restrict_eq_zero.1 hη, sub_zero]
  · intro c
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hφT : (φ : singularCochain X A (n + 1)) ∈ relativeCocycles R X A T (n + 1) :=
      ⟨relativeCochains_le_of_subset hTS (n + 1) φ.2.1, φ.2.2⟩
    have := h (n + 1)
    obtain ⟨η, hη, hηφ⟩ := mem_relativeCoboundaries_succ_iff.1
      (mem_relativeCoboundaries_of_subsingleton hφT)
    have hψ : singularCochainMap R A n ι η ∈ relativeCocycles R ↥S A (Subtype.val ⁻¹' T) n := by
      refine mem_relativeCocycles_iff.2 ⟨restrict_mem_relativeCochains hη, ?_⟩
      rw [← singularCochainMap_singularCoboundary, hηφ]
      exact φ.2.1
    refine ⟨Submodule.Quotient.mk ⟨_, hψ⟩, ?_⟩
    rw [relativeCohomology.connecting_mk, relativeCohomology.mk_eq_mk_iff]
    change singularCoboundary R X A n
        (singularCochainExtend R A n ι (singularCochainMap R A n ι η)) -
      (φ : singularCochain X A (n + 1)) ∈ relativeCoboundaries R X A S (n + 1)
    refine mem_relativeCoboundaries_succ_iff.2
      ⟨singularCochainExtend R A n ι (singularCochainMap R A n ι η) - η, ?_, ?_⟩
    · rw [mem_relativeCochains_iff_restrict_eq_zero, map_sub,
        singularCochainMap_singularCochainExtend n ι hιinj, sub_self]
    · rw [map_sub, hηφ]

end AlgebraicTopology
