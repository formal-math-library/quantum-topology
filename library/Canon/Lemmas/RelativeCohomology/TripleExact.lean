/-
The long exact sequence of a triple in relative singular cohomology.
-/
import Canon.Lemmas.RelativeCohomology.Triple

/-!
# The exact sequence of a triple

Let `T ⊆ S` be subsets of a space `X`, and write `(S, T)` for the pair of the subspace `S` and
the part of it in `T`.  The sequence of the triple `(X, S, T)`

`H^n(X, S) → H^n(X, T) → H^n(S, T) → H^(n + 1)(X, S) → H^(n + 1)(X, T)`

is made of the homomorphism induced by the identity of `X`, the restriction to `S`, the
connecting homomorphism and again the homomorphism induced by the identity.  This file proves
that it is exact at its three middle places, and that the connecting homomorphism is natural.
All the proofs are on cochains, with the extension of a cochain of `S` by zero.

## Main results

* `AlgebraicTopology.relativeCohomology.map_restrict_map_id`,
  `AlgebraicTopology.relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero`: exactness at
  `H^n(X, T)`.
* `AlgebraicTopology.relativeCohomology.connecting_map_restrict`,
  `AlgebraicTopology.relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero`: exactness
  at `H^n(S, T)`.
* `AlgebraicTopology.relativeCohomology.map_id_connecting`,
  `AlgebraicTopology.relativeCohomology.exists_connecting_eq_of_map_id_eq_zero`: exactness at
  `H^(n + 1)(X, S)`.
* `AlgebraicTopology.relativeCohomology.map_connecting`: the connecting homomorphism commutes
  with the homomorphisms induced by a map of pairs and by its restriction to the subspaces.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-! ### Exactness at `H^n(X, T)` -/

/-- The restriction to `(S, T)` of a class of `(X, T)` that comes from `(X, S)` is zero. -/
theorem relativeCohomology.map_restrict_map_id {S T : Set X} (n : ℕ)
    (hid : Set.MapsTo (ContinuousMap.id X) T S)
    (hι : Set.MapsTo ((ContinuousMap.id X).restrict S) (Subtype.val ⁻¹' T) T)
    (c : relativeCohomology R X A S n) :
    relativeCohomology.map R A n ((ContinuousMap.id X).restrict S) hι
      (relativeCohomology.map R A n (ContinuousMap.id X) hid c) = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.map_mk, relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff]
  change singularCochainMap R A n ((ContinuousMap.id X).restrict S)
    (singularCochainMap R A n (ContinuousMap.id X) (φ : singularCochain X A n)) ∈
      relativeCoboundaries R ↥S A (Subtype.val ⁻¹' T) n
  rw [singularCochainMap_id, LinearMap.id_apply,
    mem_relativeCochains_iff_restrict_eq_zero.1 φ.2.1]
  exact Submodule.zero_mem _

/-- A class of `(X, T)` whose restriction to `(S, T)` is zero comes from `(X, S)`. -/
theorem relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero {S T : Set X} (n : ℕ)
    (hid : Set.MapsTo (ContinuousMap.id X) T S)
    (hι : Set.MapsTo ((ContinuousMap.id X).restrict S) (Subtype.val ⁻¹' T) T)
    (c : relativeCohomology R X A T n)
    (hc : relativeCohomology.map R A n ((ContinuousMap.id X).restrict S) hι c = 0) :
    ∃ c' : relativeCohomology R X A S n,
      relativeCohomology.map R A n (ContinuousMap.id X) hid c' = c := by
  set ι : C(↥S, X) := (ContinuousMap.id X).restrict S with hιdef
  have hιinj : Function.Injective ι := restrict_id_injective S
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff] at hc
  obtain ⟨ζ, hζ, hζψ⟩ := mem_relativeCoboundaries_iff.1 hc
  change singularCoboundaryTo R ↥S A n ζ =
    singularCochainMap R A n ι (ψ : singularCochain X A n) at hζψ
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

/-! ### Exactness at `H^n(S, T)` -/

/-- The connecting homomorphism kills the restriction to `(S, T)` of a class of `(X, T)`. -/
theorem relativeCohomology.connecting_map_restrict {S T : Set X} (n : ℕ)
    (hι : Set.MapsTo ((ContinuousMap.id X).restrict S) (Subtype.val ⁻¹' T) T)
    (c : relativeCohomology R X A T n) :
    relativeCohomology.connecting R A S (Subtype.val ⁻¹' T) n
      (relativeCohomology.map R A n ((ContinuousMap.id X).restrict S) hι c) = 0 := by
  set ι : C(↥S, X) := (ContinuousMap.id X).restrict S with hιdef
  have hιinj : Function.Injective ι := restrict_id_injective S
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.map_mk, relativeCohomology.connecting_mk,
    relativeCohomology.mk_eq_zero_iff]
  change singularCoboundary R X A n (singularCochainExtend R A n ι
    (singularCochainMap R A n ι (ψ : singularCochain X A n))) ∈
      relativeCoboundaries R X A S (n + 1)
  refine mem_relativeCoboundaries_succ_iff.2
    ⟨singularCochainExtend R A n ι (singularCochainMap R A n ι (ψ : singularCochain X A n)) -
      (ψ : singularCochain X A n), ?_, ?_⟩
  · rw [mem_relativeCochains_iff_restrict_eq_zero, map_sub,
      singularCochainMap_singularCochainExtend n ι hιinj, sub_self]
  · rw [map_sub, show singularCoboundary R X A n (ψ : singularCochain X A n) = 0 from ψ.2.2,
      sub_zero]

/-- A class of `(S, T)` that the connecting homomorphism kills is the restriction of a class of
`(X, T)`. -/
theorem relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero {S T : Set X} (n : ℕ)
    (hTS : T ⊆ S)
    (hι : Set.MapsTo ((ContinuousMap.id X).restrict S) (Subtype.val ⁻¹' T) T)
    (c : relativeCohomology R ↥S A (Subtype.val ⁻¹' T) n)
    (hc : relativeCohomology.connecting R A S (Subtype.val ⁻¹' T) n c = 0) :
    ∃ c' : relativeCohomology R X A T n,
      relativeCohomology.map R A n ((ContinuousMap.id X).restrict S) hι c' = c := by
  set ι : C(↥S, X) := (ContinuousMap.id X).restrict S with hιdef
  have hιinj : Function.Injective ι := restrict_id_injective S
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.connecting_mk, relativeCohomology.mk_eq_zero_iff] at hc
  obtain ⟨η, hη, hηψ⟩ := mem_relativeCoboundaries_succ_iff.1 hc
  change singularCoboundary R X A n η =
    singularCoboundary R X A n (singularCochainExtend R A n ι (ψ : singularCochain ↥S A n))
    at hηψ
  have hθ : singularCochainExtend R A n ι (ψ : singularCochain ↥S A n) - η ∈
      relativeCocycles R X A T n := by
    refine mem_relativeCocycles_iff.2 ⟨Submodule.sub_mem _
      (extend_mem_relativeCochains ψ.2.1) (relativeCochains_le_of_subset hTS n hη), ?_⟩
    rw [map_sub, hηψ, sub_self]
  refine ⟨Submodule.Quotient.mk ⟨_, hθ⟩, ?_⟩
  rw [relativeCohomology.map_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change singularCochainMap R A n ι
    (singularCochainExtend R A n ι (ψ : singularCochain ↥S A n) - η) = ψ
  rw [map_sub, singularCochainMap_singularCochainExtend n ι hιinj,
    mem_relativeCochains_iff_restrict_eq_zero.1 hη, sub_zero]

/-! ### Exactness at `H^(n + 1)(X, S)` -/

/-- The image of the connecting homomorphism goes to zero in the cohomology of `(X, T)`. -/
theorem relativeCohomology.map_id_connecting {S T : Set X} (n : ℕ)
    (hid : Set.MapsTo (ContinuousMap.id X) T S)
    (c : relativeCohomology R ↥S A (Subtype.val ⁻¹' T) n) :
    relativeCohomology.map R A (n + 1) (ContinuousMap.id X) hid
      (relativeCohomology.connecting R A S (Subtype.val ⁻¹' T) n c) = 0 := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.connecting_mk, relativeCohomology.map_mk,
    relativeCohomology.mk_eq_zero_iff]
  change singularCochainMap R A (n + 1) (ContinuousMap.id X)
    (singularCoboundary R X A n (singularCochainExtend R A n
      ((ContinuousMap.id X).restrict S) (ψ : singularCochain ↥S A n))) ∈
        relativeCoboundaries R X A T (n + 1)
  rw [singularCochainMap_id, LinearMap.id_apply]
  exact mem_relativeCoboundaries_succ_iff.2 ⟨_, extend_mem_relativeCochains ψ.2.1, rfl⟩

/-- A class of `(X, S)` that goes to zero in the cohomology of `(X, T)` is in the image of the
connecting homomorphism. -/
theorem relativeCohomology.exists_connecting_eq_of_map_id_eq_zero {S T : Set X} (n : ℕ)
    (hid : Set.MapsTo (ContinuousMap.id X) T S) (c : relativeCohomology R X A S (n + 1))
    (hc : relativeCohomology.map R A (n + 1) (ContinuousMap.id X) hid c = 0) :
    ∃ c' : relativeCohomology R ↥S A (Subtype.val ⁻¹' T) n,
      relativeCohomology.connecting R A S (Subtype.val ⁻¹' T) n c' = c := by
  set ι : C(↥S, X) := (ContinuousMap.id X).restrict S with hιdef
  have hιinj : Function.Injective ι := restrict_id_injective S
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff] at hc
  change singularCochainMap R A (n + 1) (ContinuousMap.id X)
    (φ : singularCochain X A (n + 1)) ∈ relativeCoboundaries R X A T (n + 1) at hc
  rw [singularCochainMap_id, LinearMap.id_apply] at hc
  obtain ⟨η, hη, hηφ⟩ := mem_relativeCoboundaries_succ_iff.1 hc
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

/-! ### Naturality of the connecting homomorphism -/

/-- Naturality of the connecting homomorphism.  Let `f : X → Y` map `S` into `S₂`, and let
`f' : S → S₂` be the map that `f` induces on the subspaces, which maps `T'` into `T₂'`.  Then
pulling a class of `(S₂, T₂')` back by `f'` and applying the connecting homomorphism of `S` is
the same as applying the connecting homomorphism of `S₂` and pulling back by `f`. -/
theorem relativeCohomology.map_connecting {Y : Type u} [TopologicalSpace Y] (f : C(X, Y))
    {S : Set X} {S₂ : Set Y} (hS : Set.MapsTo f S S₂) (f' : C(↥S, ↥S₂))
    (hf' : ∀ s, (f' s : Y) = f s) {T' : Set ↥S} {T₂' : Set ↥S₂} (hT : Set.MapsTo f' T' T₂')
    (n : ℕ) (c : relativeCohomology R ↥S₂ A T₂' n) :
    relativeCohomology.map R A (n + 1) f hS (relativeCohomology.connecting R A S₂ T₂' n c) =
      relativeCohomology.connecting R A S T' n (relativeCohomology.map R A n f' hT c) := by
  set ι : C(↥S, X) := (ContinuousMap.id X).restrict S with hιdef
  set ι₂ : C(↥S₂, Y) := (ContinuousMap.id Y).restrict S₂ with hι₂def
  have hιinj : Function.Injective ι := restrict_id_injective S
  have hι₂inj : Function.Injective ι₂ := restrict_id_injective S₂
  have hcomm : f.comp ι = ι₂.comp f' := ContinuousMap.ext fun s => (hf' s).symm
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.connecting_mk, relativeCohomology.map_mk, relativeCohomology.map_mk,
    relativeCohomology.connecting_mk, relativeCohomology.mk_eq_mk_iff]
  change singularCochainMap R A (n + 1) f
      (singularCoboundary R Y A n
        (singularCochainExtend R A n ι₂ (ψ : singularCochain ↥S₂ A n))) -
    singularCoboundary R X A n
      (singularCochainExtend R A n ι
        (singularCochainMap R A n f' (ψ : singularCochain ↥S₂ A n))) ∈
      relativeCoboundaries R X A S (n + 1)
  refine mem_relativeCoboundaries_succ_iff.2
    ⟨singularCochainMap R A n f
        (singularCochainExtend R A n ι₂ (ψ : singularCochain ↥S₂ A n)) -
      singularCochainExtend R A n ι
        (singularCochainMap R A n f' (ψ : singularCochain ↥S₂ A n)), ?_, ?_⟩
  · have h1 : singularCochainMap R A n ι (singularCochainMap R A n f
        (singularCochainExtend R A n ι₂ (ψ : singularCochain ↥S₂ A n))) =
        singularCochainMap R A n f' (ψ : singularCochain ↥S₂ A n) := by
      rw [← LinearMap.comp_apply, ← singularCochainMap_comp, hcomm, singularCochainMap_comp,
        LinearMap.comp_apply, singularCochainMap_singularCochainExtend n ι₂ hι₂inj]
    rw [mem_relativeCochains_iff_restrict_eq_zero, map_sub, h1,
      singularCochainMap_singularCochainExtend n ι hιinj, sub_self]
  · rw [map_sub, singularCochainMap_singularCoboundary]

end AlgebraicTopology
