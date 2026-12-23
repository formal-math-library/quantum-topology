import Canon.Models.SingularCupCommFamily
import Canon.Lemmas.Duality.SmallCochains

/-!
# Small simplices for cochains relative to a family of open sets

Let `𝒜` be a family of open subsets of a space `X`, with union `W = ⋃₀ 𝒜`.  The cochains of `X`
that vanish on the simplices lying in a member of `𝒜` and the cochains that vanish on the
simplices lying in `W` have the same cohomology.  In terms of cochains of the concrete model
`AlgebraicTopology.relativeSingularCochains`:

* `SingularCup.exists_sub_mem_coboundaries_of_isOpen`: a cocycle relative to `𝒜` differs from a
  cocycle relative to `{W}` by a coboundary relative to `𝒜`;
* `SingularCup.mem_coboundaries_sUnion_of_isOpen`: a cochain relative to `{W}` that is a
  coboundary relative to `𝒜` is a coboundary relative to `{W}`.

Both come from the theorem on small simplices for cochains
(`AlgebraicTopology.exists_small_cochain_operators`) on the subspace `W`, for the family of the
traces on `W` of the members of `𝒜`: a cochain of `X` is restricted to `W`, and a cochain of `W`
is extended by zero to `X`.
-/

universe u

open CategoryTheory Opposite AlgebraicTopology Simplicial

namespace SingularCup

variable (R : Type u) [CommRing R] (X : TopCat.{u})

/-- The coboundary of the concrete model is the coboundary of singular cochains up to the sign
`(-1) ^ n`. -/
theorem singularCochainCoboundary_eq_zsmul (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → R) :
    singularCochainCoboundary R R X n c = (-1 : ℤ) ^ n • singularCoboundary R X R n c := by
  funext σ
  simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_apply, LinearMap.funLeft_apply, Pi.smul_apply]
  rfl

/-- A cochain is a cocycle of the concrete model exactly when its coboundary as a singular
cochain vanishes. -/
theorem singularCochainCoboundary_eq_zero_iff (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → R) :
    singularCochainCoboundary R R X n c = 0 ↔ singularCoboundary R X R n c = 0 := by
  rw [singularCochainCoboundary_eq_zsmul]
  constructor
  · intro h
    have h2 := congrArg (fun x => (-1 : ℤ) ^ n • x) h
    simp only [smul_zero, ← mul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at h2
    exact h2
  · intro h
    rw [h, smul_zero]

/-- The coboundary of singular cochains is, up to sign, a coboundary of the concrete model. -/
theorem singularCoboundary_eq_coboundary_zsmul (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → R) :
    singularCoboundary R X R n c =
      singularCochainCoboundary R R X n ((-1 : ℤ) ^ n • c) := by
  rw [map_zsmul, singularCochainCoboundary_eq_zsmul, ← mul_smul, ← mul_pow, neg_mul_neg, one_mul,
    one_pow, one_smul]

/-- A cochain is relative to the one-member family `{S}` exactly when it vanishes on `S`. -/
theorem mem_cochains_singleton_iff (S : Set X) (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → R) :
    c ∈ relativeSingularCochains R R X {S} n ↔ IsVanishingOn (X := X) c S := by
  rw [mem_familyCochains_iff]
  constructor
  · intro h σ hσ
    exact h σ ⟨S, rfl, Set.range_subset_iff.2 hσ⟩
  · rintro h σ ⟨A, rfl, hσ⟩
    exact h σ fun t => hσ ⟨t, rfl⟩

/-- The traces on the union `⋃₀ 𝒜` of the members of the family `𝒜`. -/
def traces (𝒜 : Set (Set X)) : Set (Set ↥(⋃₀ 𝒜)) :=
  (fun A : Set X => (Subtype.val ⁻¹' A : Set ↥(⋃₀ 𝒜))) '' 𝒜

variable {X}

/-- The interiors of the traces of a family of open sets cover its union. -/
theorem iUnion_interior_traces {𝒜 : Set (Set X)} (h𝒜 : ∀ A ∈ 𝒜, IsOpen A) :
    ⋃ V ∈ traces X 𝒜, interior V = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  obtain ⟨A, hA, hx⟩ := Set.mem_sUnion.1 x.2
  refine Set.mem_biUnion (x := Subtype.val ⁻¹' A) ⟨A, hA, rfl⟩ ?_
  rw [((h𝒜 A hA).preimage continuous_subtype_val).interior_eq]
  exact hx

variable {R}

/-- The restriction to the union of the family of a cochain relative to the family vanishes on
the simplices that are small for the traces. -/
theorem isVanishingOnSmall_restrict {𝒜 : Set (Set X)} {n : ℕ}
    {c : (TopCat.toSSet.obj X) _⦋n⦌ → R} (hc : c ∈ relativeSingularCochains R R X 𝒜 n) :
    IsVanishingOnSmall (traces X 𝒜) (singularCochainMap R R n (subsetInclusion (⋃₀ 𝒜)) c) := by
  rw [mem_familyCochains_iff] at hc
  rintro τ ⟨V, ⟨A, hA, rfl⟩, hτ⟩
  refine hc _ ⟨A, hA, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hτ ⟨t, rfl⟩

/-- The extension by zero of a cochain of the union of the family that vanishes on the simplices
small for the traces is relative to the family. -/
theorem extendByZero_mem {𝒜 : Set (Set X)} {n : ℕ} {χ : singularCochain ↥(⋃₀ 𝒜) R n}
    (hχ : IsVanishingOnSmall (traces X 𝒜) χ) :
    extendByZero (⋃₀ 𝒜) χ ∈ relativeSingularCochains R R X 𝒜 n := by
  rw [mem_familyCochains_iff]
  rintro σ ⟨A, hA, hσ⟩
  have h : ∀ t, SingularSimplex.toMap σ t ∈ ⋃₀ 𝒜 := fun t =>
    Set.mem_sUnion.2 ⟨A, hA, hσ ⟨t, rfl⟩⟩
  refine (extendByZero_apply_of_mem χ σ h).trans (hχ _ ⟨_, ⟨A, hA, rfl⟩, ?_⟩)
  rintro _ ⟨t, rfl⟩
  change (SingularSimplex.toMap (restrictSimplex σ h) t : X) ∈ A
  rw [toMap_restrictSimplex]
  exact hσ ⟨t, rfl⟩

/-- A cochain whose restriction to a subspace is zero vanishes on the subspace. -/
theorem isVanishingOn_of_restrict_eq_zero {S : Set X} {n : ℕ}
    {c : (TopCat.toSSet.obj X) _⦋n⦌ → R}
    (h : singularCochainMap R R n (subsetInclusion S) c = 0) : IsVanishingOn (X := X) c S :=
  (isVanishingOn_iff_comp_singularSimplexMap _).2 fun τ => congrFun h τ

/-- The restriction to a subspace of a cochain that vanishes on it is zero. -/
theorem restrict_eq_zero_of_isVanishingOn {S : Set X} {n : ℕ}
    {c : (TopCat.toSSet.obj X) _⦋n⦌ → R} (h : IsVanishingOn (X := X) c S) :
    singularCochainMap R R n (subsetInclusion S) c = 0 :=
  funext fun τ => (isVanishingOn_iff_comp_singularSimplexMap _).1 h τ

/-- The restriction to a subspace of the extension by zero of a cochain is that cochain. -/
theorem restrict_extendByZero {S : Set X} {n : ℕ} (χ : singularCochain ↥S R n) :
    singularCochainMap R R n (subsetInclusion S) (extendByZero S χ) = χ :=
  funext fun τ => extendByZero_singularSimplexMap χ τ

variable (R X)

/-- **Small simplices, surjectivity.**  For a family `𝒜` of open subsets of `X`, a cocycle
vanishing on the simplices that lie in a member of `𝒜` differs from a cocycle vanishing on the
simplices that lie in the union `⋃₀ 𝒜` by the coboundary of a cochain vanishing on the simplices
that lie in a member of `𝒜`. -/
theorem exists_sub_mem_coboundaries_of_isOpen (𝒜 : Set (Set X)) (h𝒜 : ∀ A ∈ 𝒜, IsOpen A)
    (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → R)
    (hc : c ∈ relativeSingularCocycles R R X 𝒜 n) :
    ∃ d ∈ relativeSingularCocycles R R X {⋃₀ 𝒜} n,
      d - c ∈ relativeSingularCoboundaries R R X 𝒜 n := by
  obtain ⟨-, h2, h3⟩ :=
    exists_small_cochain_operators (R := R) (A := R) (iUnion_interior_traces h𝒜)
  have hδ' : singularCochainCoboundary R R X n c = 0 := hc.2
  have hδ : singularCoboundary R X R n c = 0 :=
    (singularCochainCoboundary_eq_zero_iff R X n c).1 hδ'
  have hres := isVanishingOnSmall_restrict hc.1
  have hdres : singularCoboundary R ↥(⋃₀ 𝒜) R n
      (singularCochainMap R R n (subsetInclusion (⋃₀ 𝒜)) c) = 0 := by
    rw [← singularCochainMap_singularCoboundary, hδ, map_zero]
  cases n with
  | zero =>
    refine ⟨c, ⟨(mem_cochains_singleton_iff R X _ 0 c).2
      (isVanishingOn_of_restrict_eq_zero (h2 _ hres hdres)), hδ'⟩, ?_⟩
    rw [sub_self]
    exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨ζ, hζ, hdζ⟩ := h3 m _ hres hdres
    refine ⟨c - singularCoboundary R X R m (extendByZero (⋃₀ 𝒜) ζ), ⟨?_, ?_⟩, ?_⟩
    · refine (mem_cochains_singleton_iff R X _ (m + 1) _).2 (isVanishingOn_of_restrict_eq_zero ?_)
      rw [map_sub, singularCochainMap_singularCoboundary, restrict_extendByZero, hdζ, sub_self]
    · refine LinearMap.mem_ker.2 ((singularCochainCoboundary_eq_zero_iff R X (m + 1) _).2 ?_)
      rw [map_sub, hδ, singularCoboundary_singularCoboundary, sub_zero]
    · refine ⟨-((-1 : ℤ) ^ m • extendByZero (⋃₀ 𝒜) ζ),
        Submodule.neg_mem _ (zsmul_mem (extendByZero_mem hζ) _), ?_⟩
      rw [map_neg, ← singularCoboundary_eq_coboundary_zsmul, sub_sub_cancel_left]

/-- **Small simplices, injectivity.**  For a family `𝒜` of open subsets of `X`, a cochain
vanishing on the simplices in `⋃₀ 𝒜` that is the coboundary of a cochain vanishing on the
simplices in a member of `𝒜` is the coboundary of a cochain vanishing on the simplices in
`⋃₀ 𝒜`. -/
theorem mem_coboundaries_sUnion_of_isOpen (𝒜 : Set (Set X)) (h𝒜 : ∀ A ∈ 𝒜, IsOpen A)
    (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → R)
    (hc : c ∈ relativeSingularCochains R R X {⋃₀ 𝒜} n)
    (hc' : c ∈ relativeSingularCoboundaries R R X 𝒜 n) :
    c ∈ relativeSingularCoboundaries R R X {⋃₀ 𝒜} n := by
  obtain ⟨-, h2, h3⟩ :=
    exists_small_cochain_operators (R := R) (A := R) (iUnion_interior_traces h𝒜)
  cases n with
  | zero => exact hc'
  | succ m =>
    obtain ⟨e, he, rfl⟩ := hc'
    have hres := isVanishingOnSmall_restrict he
    have hcW := restrict_eq_zero_of_isVanishingOn
      ((mem_cochains_singleton_iff R X _ (m + 1) _).1 hc)
    rw [singularCochainCoboundary_eq_zsmul, map_zsmul, singularCochainMap_singularCoboundary]
      at hcW
    have hdres : singularCoboundary R ↥(⋃₀ 𝒜) R m
        (singularCochainMap R R m (subsetInclusion (⋃₀ 𝒜)) e) = 0 := by
      have h := congrArg (fun x => (-1 : ℤ) ^ m • x) hcW
      simp only [smul_zero, ← mul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at h
      exact h
    cases m with
    | zero =>
      exact ⟨e, (mem_cochains_singleton_iff R X _ 0 e).2
        (isVanishingOn_of_restrict_eq_zero (h2 _ hres hdres)), rfl⟩
    | succ k =>
      obtain ⟨ζ, hζ, hdζ⟩ := h3 k _ hres hdres
      refine ⟨e - singularCoboundary R X R k (extendByZero (⋃₀ 𝒜) ζ), ?_, ?_⟩
      · refine (mem_cochains_singleton_iff R X _ (k + 1) _).2
          (isVanishingOn_of_restrict_eq_zero ?_)
        rw [map_sub, singularCochainMap_singularCoboundary, restrict_extendByZero, hdζ, sub_self]
      · rw [map_sub, singularCochainCoboundary_eq_zsmul R X (k + 1)
          (singularCoboundary R X R k _), singularCoboundary_singularCoboundary, smul_zero,
          sub_zero]

end SingularCup
