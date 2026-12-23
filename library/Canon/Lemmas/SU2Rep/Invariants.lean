import Canon.SU2Rep.Cohomology
import Canon.Lemmas.SU2Rep.Coordinates

/-!
# Invariants and first cohomology of the adjoint representation: lemmas

For `ρ : Γ →* SU(2)`: the invariants of `Ad ρ` on `su(2)` and the values of `h⁰`; crossed
homomorphisms and the values of `h¹`, on cyclic, free and finite groups; invariance of `h⁰` and
`h¹` under conjugation and under isomorphisms of groups; the comparison with Mathlib's group
cohomology; finitely generated groups, groups whose representations are all central, perfect
groups, commutative groups and free abelian groups.
-/

/-!
## The invariants of `Ad ρ` and the value of `h⁰`

For `ρ : Γ →* SU(2)` the invariants of the adjoint action on `su(2)` are all of `su(2)` when
`ρ` takes central values, a line when its values commute and one of them is not central, and
zero when two values do not commute. Accordingly `h⁰(ρ)` is `3`, `1` or `0`.
-/

namespace SU2Rep

open Matrix

variable {Γ : Type*} [Group Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)

/-- A matrix is invariant under `Ad ρ` exactly when it lies in `su(2)` and commutes with every
`ρ(g)`. -/
theorem mem_invariants_iff {X : Matrix (Fin 2) (Fin 2) ℂ} :
    X ∈ invariants ρ ↔ X ∈ su2 ∧ ∀ g : Γ, (ρ g).1 * X = X * (ρ g).1 := by
  constructor
  · rintro ⟨hX, h⟩
    exact ⟨hX, fun g => (conj_eq_iff (ρ g) X).mp (h g)⟩
  · rintro ⟨hX, h⟩
    exact ⟨hX, fun g => (conj_eq_iff (ρ g) X).mpr (h g)⟩

/-- The invariants form a subspace of `su(2)`. -/
theorem invariants_le_su2 : invariants ρ ≤ su2 := fun _ hX => hX.1

/-- If every `ρ(g)` is central (`1` or `-1`), all of `su(2)` is invariant. -/
theorem invariants_eq_su2_of_central (h : ∀ g : Γ, vecPart (ρ g).1 = 0) : invariants ρ = su2 := by
  apply le_antisymm (invariants_le_su2 ρ)
  intro X hX
  rw [mem_invariants_iff]
  refine ⟨hX, fun g => ?_⟩
  rw [commute_iff_commute_vecPart, h g, zero_mul, mul_zero]

/-- `h⁰ = 3` for a representation with central values. -/
theorem h0_eq_three_of_central (h : ∀ g : Γ, vecPart (ρ g).1 = 0) : h0 ρ = 3 := by
  rw [h0, invariants_eq_su2_of_central ρ h, finrank_su2]

/-- `h⁰ = 3` for the trivial representation. -/
theorem h0_one : h0 (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ) = 3 := by
  apply h0_eq_three_of_central
  intro g
  rw [vecPart_eq_zero_iff]
  left
  rfl

/-- If two values of `ρ` do not commute, there is no non-zero invariant. -/
theorem invariants_eq_bot_of_not_commute {g h : Γ}
    (hgh : (ρ g).1 * (ρ h).1 ≠ (ρ h).1 * (ρ g).1) : invariants ρ = ⊥ := by
  rw [eq_bot_iff]
  intro X hX
  rw [mem_invariants_iff] at hX
  obtain ⟨hX, hc⟩ := hX
  have hg : vecPart (ρ g).1 ≠ 0 := by
    intro h0
    apply hgh
    rw [commute_iff_commute_vecPart, h0, zero_mul, mul_zero]
  have hh : vecPart (ρ h).1 ≠ 0 := by
    intro h0
    apply hgh
    have := commute_iff_commute_vecPart (ρ h) (ρ g).1
    rw [h0, zero_mul, mul_zero] at this
    exact (this.mpr rfl).symm
  obtain ⟨t, ht⟩ := exists_smul_vecPart_of_commute (ρ g) hg hX (hc g)
  obtain ⟨s, hs⟩ := exists_smul_vecPart_of_commute (ρ h) hh hX (hc h)
  by_contra hX0
  have hX0' : X ≠ 0 := hX0
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hX0' (by rw [ht, zero_smul])
  apply hgh
  rw [commute_iff_vecPart_commute]
  have e : vecPart (ρ g).1 = (t⁻¹ * s) • vecPart (ρ h).1 := by
    rw [mul_smul, ← hs, ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  rw [e, smul_mul_assoc, mul_smul_comm]

/-- `h⁰ = 0` for a representation with two non-commuting values. -/
theorem h0_eq_zero_of_not_commute {g h : Γ}
    (hgh : (ρ g).1 * (ρ h).1 ≠ (ρ h).1 * (ρ g).1) : h0 ρ = 0 := by
  rw [h0, invariants_eq_bot_of_not_commute ρ hgh, finrank_bot]

/-- If the values of `ρ` commute and `ρ(g₀)` is not central, the invariants are the line spanned
by the `su(2)`-part of `ρ(g₀)`. -/
theorem invariants_eq_span_of_commute (hab : ∀ g h : Γ, (ρ g).1 * (ρ h).1 = (ρ h).1 * (ρ g).1)
    {g₀ : Γ} (h₀ : vecPart (ρ g₀).1 ≠ 0) :
    invariants ρ = Submodule.span ℝ {vecPart (ρ g₀).1} := by
  apply le_antisymm
  · intro X hX
    rw [mem_invariants_iff] at hX
    obtain ⟨t, ht⟩ := exists_smul_vecPart_of_commute (ρ g₀) h₀ hX.1 (hX.2 g₀)
    rw [ht]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    show vecPart (ρ g₀).1 ∈ invariants ρ
    rw [mem_invariants_iff]
    refine ⟨vecPart_mem _, fun g => ?_⟩
    exact ((commute_iff_commute_vecPart (ρ g₀) (ρ g).1).mp (hab g₀ g)).symm

/-- `h⁰ = 1` for a representation with commuting values, one of them not central. -/
theorem h0_eq_one_of_commute (hab : ∀ g h : Γ, (ρ g).1 * (ρ h).1 = (ρ h).1 * (ρ g).1)
    {g₀ : Γ} (h₀ : vecPart (ρ g₀).1 ≠ 0) : h0 ρ = 1 := by
  rw [h0, invariants_eq_span_of_commute ρ hab h₀, finrank_span_singleton h₀]

/-- `h⁰(ρ)` is `0`, `1` or `3`. -/
theorem h0_eq_zero_or_one_or_three : h0 ρ = 0 ∨ h0 ρ = 1 ∨ h0 ρ = 3 := by
  by_cases hc : ∃ g h : Γ, (ρ g).1 * (ρ h).1 ≠ (ρ h).1 * (ρ g).1
  · obtain ⟨g, h, hgh⟩ := hc
    exact Or.inl (h0_eq_zero_of_not_commute ρ hgh)
  · push Not at hc
    by_cases hz : ∀ g : Γ, vecPart (ρ g).1 = 0
    · exact Or.inr (Or.inr (h0_eq_three_of_central ρ hz))
    · push Not at hz
      obtain ⟨g₀, h₀⟩ := hz
      exact Or.inr (Or.inl (h0_eq_one_of_commute ρ hc h₀))

/-- `h⁰(ρ) = 0` exactly when two values of `ρ` do not commute. -/
theorem h0_eq_zero_iff :
    h0 ρ = 0 ↔ ∃ g h : Γ, (ρ g).1 * (ρ h).1 ≠ (ρ h).1 * (ρ g).1 := by
  constructor
  · intro h0'
    by_contra hc
    push Not at hc
    by_cases hz : ∀ g : Γ, vecPart (ρ g).1 = 0
    · have := h0_eq_three_of_central ρ hz
      omega
    · push Not at hz
      obtain ⟨g₀, h₀⟩ := hz
      have := h0_eq_one_of_commute ρ hc h₀
      omega
  · rintro ⟨g, h, hgh⟩
    exact h0_eq_zero_of_not_commute ρ hgh

/-- `h⁰(ρ) = 3` exactly when every value of `ρ` is the matrix `1` or `-1`. -/
theorem h0_eq_three_iff : h0 ρ = 3 ↔ ∀ g : Γ, (ρ g).1 = 1 ∨ (ρ g).1 = -1 := by
  constructor
  · intro h3 g
    rw [← vecPart_eq_zero_iff]
    by_contra hg
    by_cases hc : ∀ g h : Γ, (ρ g).1 * (ρ h).1 = (ρ h).1 * (ρ g).1
    · have := h0_eq_one_of_commute ρ hc hg
      omega
    · push Not at hc
      obtain ⟨a, b, hab⟩ := hc
      have := h0_eq_zero_of_not_commute ρ hab
      omega
  · intro h
    exact h0_eq_three_of_central ρ fun g => (vecPart_eq_zero_iff (ρ g)).mpr (h g)

/-- `h⁰(ρ) = 1` exactly when the values of `ρ` commute and one of them is neither `1` nor
`-1`. -/
theorem h0_eq_one_iff :
    h0 ρ = 1 ↔ (∀ g h : Γ, (ρ g).1 * (ρ h).1 = (ρ h).1 * (ρ g).1) ∧
      ∃ g : Γ, (ρ g).1 ≠ 1 ∧ (ρ g).1 ≠ -1 := by
  constructor
  · intro h1
    constructor
    · by_contra hc
      push Not at hc
      obtain ⟨a, b, hab⟩ := hc
      have := h0_eq_zero_of_not_commute ρ hab
      omega
    · by_contra hz
      push Not at hz
      have h3 : h0 ρ = 3 := (h0_eq_three_iff ρ).mpr fun g => by
        by_cases h : (ρ g).1 = 1
        · exact Or.inl h
        · exact Or.inr (hz g h)
      omega
  · rintro ⟨hc, g, hg1, hg2⟩
    apply h0_eq_one_of_commute ρ hc (g₀ := g)
    rw [Ne, vecPart_eq_zero_iff]
    push Not
    exact ⟨hg1, hg2⟩

end SU2Rep

/-!
## Crossed homomorphisms into `su(2)` and the value of `h¹`

General facts on the spaces of crossed homomorphisms and of principal crossed homomorphisms
attached to `ρ : Γ →* SU(2)`: the principal ones form a subspace of dimension `3 - h⁰(ρ)`; for a
finite group every crossed homomorphism is principal, so that `h¹ = 0`.
-/

namespace SU2Rep

open Matrix

variable {Γ : Type*} [Group Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)

/-- Membership in the space of crossed homomorphisms, unfolded. -/
theorem mem_cocycles_iff {f : Γ → Matrix (Fin 2) (Fin 2) ℂ} :
    f ∈ cocycles ρ ↔ (∀ g : Γ, f g ∈ su2) ∧
      ∀ g h : Γ, f (g * h) = f g + (ρ g).1 * f h * (ρ g)⁻¹.1 := Iff.rfl

/-- Membership in the space of principal crossed homomorphisms, unfolded. -/
theorem mem_coboundaries_iff {f : Γ → Matrix (Fin 2) (Fin 2) ℂ} :
    f ∈ coboundaries ρ ↔ ∃ X ∈ su2, f = fun g => (ρ g).1 * X * (ρ g)⁻¹.1 - X := by
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X, hX, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X, hX, rfl⟩

/-- Every principal crossed homomorphism is a crossed homomorphism. -/
theorem coboundaries_le_cocycles : coboundaries ρ ≤ cocycles ρ := by
  intro f hf
  obtain ⟨X, hX, rfl⟩ := (mem_coboundaries_iff ρ).mp hf
  refine ⟨fun g => su2.sub_mem (conj_mem_su2 _ hX) hX, fun g h => ?_⟩
  have e : (ρ (g * h)).1 = (ρ g).1 * (ρ h).1 := by rw [map_mul]; rfl
  have e' : ((ρ (g * h))⁻¹).1 = ((ρ h)⁻¹).1 * ((ρ g)⁻¹).1 := by
    rw [map_mul, _root_.mul_inv_rev]; rfl
  simp only [e, e', mul_sub, sub_mul, mul_assoc]
  abel

/-- A crossed homomorphism vanishes at the identity. -/
theorem cocycle_one {f : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hf : f ∈ cocycles ρ) : f 1 = 0 := by
  have h := hf.2 1 1
  simp only [mul_one, map_one, inv_one, OneMemClass.coe_one, one_mul] at h
  exact (left_eq_add.mp h)

/-- The restriction of the coboundary map to `su(2)`. -/
noncomputable def coboundaryOnSu2 : su2 →ₗ[ℝ] (Γ → Matrix (Fin 2) (Fin 2) ℂ) :=
  (coboundaryMap ρ).comp su2.subtype

/-- The principal crossed homomorphisms are the range of the coboundary map on `su(2)`. -/
theorem range_coboundaryOnSu2 : LinearMap.range (coboundaryOnSu2 ρ) = coboundaries ρ := by
  rw [coboundaryOnSu2, LinearMap.range_comp, Submodule.range_subtype]
  rfl

/-- The kernel of the coboundary map on `su(2)` is the space of invariants. -/
theorem ker_coboundaryOnSu2 :
    (LinearMap.ker (coboundaryOnSu2 ρ)).map su2.subtype = invariants ρ := by
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨Y.2, fun g => ?_⟩
    have := congrFun (LinearMap.mem_ker.mp hY) g
    exact sub_eq_zero.mp this
  · rintro ⟨hX, h⟩
    refine ⟨⟨X, hX⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    funext g
    exact sub_eq_zero.mpr (h g)

/-- The space of principal crossed homomorphisms has dimension `3 - h⁰(ρ)`. -/
theorem finrank_coboundaries_add_h0 :
    Module.finrank ℝ (coboundaries ρ) + h0 ρ = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker (coboundaryOnSu2 ρ)
  rw [finrank_su2, range_coboundaryOnSu2] at h
  rw [h0, ← ker_coboundaryOnSu2, Submodule.finrank_map_subtype_eq]
  exact h


/-- When the space of crossed homomorphisms is finite-dimensional, `h¹` is its dimension minus
that of the space of principal crossed homomorphisms. -/
theorem h1_add_finrank_coboundaries [Module.Finite ℝ (cocycles ρ)] :
    h1 ρ + Module.finrank ℝ (coboundaries ρ) = Module.finrank ℝ (cocycles ρ) := by
  have h := Submodule.finrank_quotient_add_finrank ((coboundaries ρ).submoduleOf (cocycles ρ))
  rw [(Submodule.submoduleOfEquivOfLe (coboundaries_le_cocycles ρ)).finrank_eq] at h
  exact h

/-- When the space of crossed homomorphisms is finite-dimensional,
`h¹(ρ) + 3 = dim Z¹(ρ) + h⁰(ρ)`. -/
theorem h1_add_three [Module.Finite ℝ (cocycles ρ)] :
    h1 ρ + 3 = Module.finrank ℝ (cocycles ρ) + h0 ρ := by
  have h1 := h1_add_finrank_coboundaries ρ
  have h2 := finrank_coboundaries_add_h0 ρ
  omega

/-- If every crossed homomorphism is principal then `h¹ = 0`. -/
theorem h1_eq_zero_of_cocycles_le (h : cocycles ρ ≤ coboundaries ρ) : h1 ρ = 0 := by
  have htop : (coboundaries ρ).submoduleOf (cocycles ρ) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    exact h f.2
  rw [h1, htop]
  have : Subsingleton (↥(cocycles ρ) ⧸ (⊤ : Submodule ℝ ↥(cocycles ρ))) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

/-- For a finite group every crossed homomorphism into `su(2)` is principal (averaging). -/
theorem cocycles_le_coboundaries_of_finite [Finite Γ] : cocycles ρ ≤ coboundaries ρ := by
  classical
  cases nonempty_fintype Γ
  intro f hf
  rw [mem_coboundaries_iff]
  obtain ⟨hf1, hf2⟩ := hf
  set m : Matrix (Fin 2) (Fin 2) ℂ := ∑ h : Γ, f h with hm
  have hm_mem : m ∈ su2 := Submodule.sum_mem _ fun h _ => hf1 h
  have hcard : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨-((Fintype.card Γ : ℝ)⁻¹ • m), su2.neg_mem (su2.smul_mem _ hm_mem), ?_⟩
  funext g
  have hsum : m = (Fintype.card Γ : ℝ) • f g + (ρ g).1 * m * (ρ g)⁻¹.1 := by
    calc m = ∑ h : Γ, f (g * h) := by
          rw [hm]
          exact (Fintype.sum_equiv (Equiv.mulLeft g) (fun h => f (g * h)) f (fun h => rfl)).symm
      _ = ∑ h : Γ, (f g + (ρ g).1 * f h * (ρ g)⁻¹.1) := by simp only [hf2]
      _ = (Fintype.card Γ : ℝ) • f g + (ρ g).1 * m * (ρ g)⁻¹.1 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hm, Finset.mul_sum,
            Finset.sum_mul, Nat.cast_smul_eq_nsmul]
  have hfg : f g = (Fintype.card Γ : ℝ)⁻¹ • (m - (ρ g).1 * m * (ρ g)⁻¹.1) := by
    rw [eq_inv_smul_iff₀ hcard]
    rw [eq_sub_iff_add_eq]
    exact hsum.symm
  rw [hfg]
  simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
  abel

/-- `h¹ = 0` for every representation of a finite group. -/
theorem h1_eq_zero_of_finite [Finite Γ] : h1 ρ = 0 :=
  h1_eq_zero_of_cocycles_le ρ (cocycles_le_coboundaries_of_finite ρ)

end SU2Rep

/-!
## Crossed homomorphisms on the infinite cyclic group

A crossed homomorphism of `ℤ` into `su(2)` is determined by its value on the generator, and every
value occurs: the space of crossed homomorphisms is three-dimensional. Hence `h¹(ρ) = h⁰(ρ)` for
every `ρ : ℤ →* SU(2)`. Crossed homomorphisms are built as components of homomorphisms from `ℤ`
into the semidirect product of the additive group of matrices by `SU(2)`.
-/

namespace SU2Rep

open Matrix

/-- Conjugation by matrices of `SU(2)`, as automorphisms of the additive group of all `2 × 2`
complex matrices written multiplicatively. It serves to build crossed homomorphisms as components
of homomorphisms into a semidirect product. -/
def conjAut :
    specialUnitaryGroup (Fin 2) ℂ →* MulAut (Multiplicative (Matrix (Fin 2) (Fin 2) ℂ)) where
  toFun A :=
    { toFun := fun X => Multiplicative.ofAdd (A.1 * Multiplicative.toAdd X * (A⁻¹).1)
      invFun := fun X => Multiplicative.ofAdd ((A⁻¹).1 * Multiplicative.toAdd X * A.1)
      left_inv := fun X => by
        simp only [toAdd_ofAdd, coe_inv, ← mul_assoc, star_mul_self, one_mul]
        simp only [mul_assoc, star_mul_self, mul_one, ofAdd_toAdd]
      right_inv := fun X => by
        simp only [toAdd_ofAdd, coe_inv, ← mul_assoc, mul_star_self, one_mul]
        simp only [mul_assoc, mul_star_self, mul_one, ofAdd_toAdd]
      map_mul' := fun X Y => by
        simp only [toAdd_mul, mul_add, add_mul, ofAdd_add] }
  map_one' := by
    ext X
    simp
  map_mul' := fun A B => by
    ext X
    simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.mul_apply, toAdd_ofAdd, _root_.mul_inv_rev,
      Submonoid.coe_mul, mul_assoc]

/-- The value of `conjAut A` on a matrix `X` is `A X A⁻¹`. -/
theorem conjAut_apply (A : specialUnitaryGroup (Fin 2) ℂ)
    (X : Multiplicative (Matrix (Fin 2) (Fin 2) ℂ)) :
    conjAut A X = Multiplicative.ofAdd (A.1 * Multiplicative.toAdd X * (A⁻¹).1) := rfl


variable (ρ : Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ)

/-- The homomorphism from `ℤ` to the semidirect product of the matrices by `SU(2)` with
prescribed value on the generator. -/
noncomputable def liftHom (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Multiplicative ℤ →* Multiplicative (Matrix (Fin 2) (Fin 2) ℂ) ⋊[conjAut]
      specialUnitaryGroup (Fin 2) ℂ :=
  zpowersHom _ ⟨Multiplicative.ofAdd X, ρ (Multiplicative.ofAdd 1)⟩

/-- The `SU(2)`-component of `liftHom ρ X` is `ρ`. -/
theorem liftHom_right (X : Matrix (Fin 2) (Fin 2) ℂ) (n : Multiplicative ℤ) :
    (liftHom ρ X n).right = ρ n := by
  have : SemidirectProduct.rightHom.comp (liftHom ρ X) = ρ := by
    apply MonoidHom.ext_mint
    simp [liftHom]
  exact DFunLike.congr_fun this n

/-- The crossed homomorphism on `ℤ` with value `X` on the generator. -/
noncomputable def cocycleOfValue (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Multiplicative ℤ → Matrix (Fin 2) (Fin 2) ℂ :=
  fun n => Multiplicative.toAdd (liftHom ρ X n).left

/-- `cocycleOfValue ρ X` takes the value `X` on the generator. -/
theorem cocycleOfValue_gen (X : Matrix (Fin 2) (Fin 2) ℂ) :
    cocycleOfValue ρ X (Multiplicative.ofAdd 1) = X := by
  simp [cocycleOfValue, liftHom]

/-- `cocycleOfValue ρ X` satisfies the crossed homomorphism identity. -/
theorem cocycleOfValue_mul (X : Matrix (Fin 2) (Fin 2) ℂ) (m n : Multiplicative ℤ) :
    cocycleOfValue ρ X (m * n) =
      cocycleOfValue ρ X m + (ρ m).1 * cocycleOfValue ρ X n * (ρ m)⁻¹.1 := by
  simp only [cocycleOfValue, map_mul, SemidirectProduct.mul_left, toAdd_mul, liftHom_right,
    conjAut_apply, toAdd_ofAdd]

/-- `cocycleOfValue ρ X` vanishes at the identity. -/
theorem cocycleOfValue_one (X : Matrix (Fin 2) (Fin 2) ℂ) : cocycleOfValue ρ X 1 = 0 := by
  simp [cocycleOfValue]

/-- If `X` lies in `su(2)`, so do all values of `cocycleOfValue ρ X`. -/
theorem cocycleOfValue_mem_su2 {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2)
    (n : Multiplicative ℤ) : cocycleOfValue ρ X n ∈ su2 := by
  have hinv : cocycleOfValue ρ X (Multiplicative.ofAdd (-1)) ∈ su2 := by
    have h := cocycleOfValue_mul ρ X (Multiplicative.ofAdd (-1)) (Multiplicative.ofAdd 1)
    rw [← ofAdd_add, neg_add_cancel, ofAdd_zero, cocycleOfValue_one, cocycleOfValue_gen] at h
    have h' : cocycleOfValue ρ X (Multiplicative.ofAdd (-1)) =
        -((ρ (Multiplicative.ofAdd (-1))).1 * X * (ρ (Multiplicative.ofAdd (-1)))⁻¹.1) :=
      eq_neg_of_add_eq_zero_left h.symm
    rw [h']
    exact su2.neg_mem (conj_mem_su2 _ hX)
  have key : ∀ k : ℤ, cocycleOfValue ρ X (Multiplicative.ofAdd k) ∈ su2 := by
    intro k
    induction k using Int.induction_on with
    | zero => rw [ofAdd_zero, cocycleOfValue_one]; exact su2.zero_mem
    | succ k ih =>
      rw [ofAdd_add, cocycleOfValue_mul, cocycleOfValue_gen]
      exact su2.add_mem ih (conj_mem_su2 _ hX)
    | pred k ih =>
      rw [sub_eq_add_neg, ofAdd_add, cocycleOfValue_mul]
      exact su2.add_mem ih (conj_mem_su2 _ hinv)
  exact key (Multiplicative.toAdd n)

/-- For `X` in `su(2)`, `cocycleOfValue ρ X` is a crossed homomorphism into `su(2)`. -/
theorem cocycleOfValue_mem_cocycles {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) :
    cocycleOfValue ρ X ∈ cocycles ρ :=
  ⟨cocycleOfValue_mem_su2 ρ hX, cocycleOfValue_mul ρ X⟩

/-- A crossed homomorphism on `ℤ` that vanishes on the generator vanishes. -/
theorem cocycle_eq_zero_of_gen {f : Multiplicative ℤ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : f ∈ cocycles ρ) (h : f (Multiplicative.ofAdd 1) = 0) : f = 0 := by
  have hinv : f (Multiplicative.ofAdd (-1)) = 0 := by
    have h' := hf.2 (Multiplicative.ofAdd (-1)) (Multiplicative.ofAdd 1)
    rw [← ofAdd_add, neg_add_cancel, ofAdd_zero, cocycle_one ρ hf, h] at h'
    simpa using h'.symm
  have key : ∀ k : ℤ, f (Multiplicative.ofAdd k) = 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => rw [ofAdd_zero]; exact cocycle_one ρ hf
    | succ k ih =>
      rw [ofAdd_add, hf.2, h, ih]
      simp
    | pred k ih =>
      rw [sub_eq_add_neg, ofAdd_add, hf.2, hinv, ih]
      simp
  funext n
  exact key (Multiplicative.toAdd n)

/-- Evaluation at the generator identifies the crossed homomorphisms on `ℤ` with `su(2)`. -/
noncomputable def cocyclesEquiv : cocycles ρ ≃ₗ[ℝ] su2 :=
  LinearEquiv.ofBijective
    { toFun := fun f => ⟨f.1 (Multiplicative.ofAdd 1), f.2.1 _⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
    ⟨by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro f hf
      have h0 : f.1 (Multiplicative.ofAdd 1) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hf)
      have := cocycle_eq_zero_of_gen ρ f.2 h0
      exact Subtype.ext this,
    fun X => ⟨⟨cocycleOfValue ρ X.1, cocycleOfValue_mem_cocycles ρ X.2⟩,
      Subtype.ext (cocycleOfValue_gen ρ X.1)⟩⟩

/-- The crossed homomorphisms of `ℤ` into `su(2)` form a three-dimensional space. -/
theorem finrank_cocycles_int : Module.finrank ℝ (cocycles ρ) = 3 := by
  rw [(cocyclesEquiv ρ).finrank_eq, finrank_su2]

/-- For every representation of `ℤ` in `SU(2)`, `h¹ = h⁰`. -/
theorem h1_int : h1 ρ = h0 ρ := by
  have : Module.Finite ℝ su2 := Module.finite_of_finrank_pos (by rw [finrank_su2]; norm_num)
  have : Module.Finite ℝ (cocycles ρ) := Module.Finite.equiv (cocyclesEquiv ρ).symm
  have h := h1_add_three ρ
  rw [finrank_cocycles_int] at h
  omega

end SU2Rep

/-!
## Crossed homomorphisms on free groups

A crossed homomorphism of a free group into `su(2)` is determined by its values on the free
generators, and all values occur. So for a free group on `n` generators the space of crossed
homomorphisms has dimension `3 n`, and `h¹(ρ) + 3 = 3 n + h⁰(ρ)` for every representation `ρ` in
`SU(2)`.
-/

namespace SU2Rep

open Matrix

variable {ι : Type*} (ρ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ)

/-- The homomorphism from a free group to the semidirect product of the matrices by `SU(2)` with
prescribed matrix components on the generators and `SU(2)`-component `ρ`. -/
noncomputable def freeLiftHom (X : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    FreeGroup ι →* Multiplicative (Matrix (Fin 2) (Fin 2) ℂ) ⋊[conjAut]
      specialUnitaryGroup (Fin 2) ℂ :=
  FreeGroup.lift fun i => ⟨Multiplicative.ofAdd (X i), ρ (FreeGroup.of i)⟩

/-- The `SU(2)`-component of `freeLiftHom ρ X` is `ρ`. -/
theorem freeLiftHom_right (X : ι → Matrix (Fin 2) (Fin 2) ℂ) (w : FreeGroup ι) :
    (freeLiftHom ρ X w).right = ρ w := by
  have : SemidirectProduct.rightHom.comp (freeLiftHom ρ X) = ρ := by
    apply FreeGroup.ext_hom
    intro i
    simp [freeLiftHom]
  exact DFunLike.congr_fun this w

/-- The crossed homomorphism on a free group with prescribed values on the generators. -/
noncomputable def freeCocycle (X : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    FreeGroup ι → Matrix (Fin 2) (Fin 2) ℂ :=
  fun w => Multiplicative.toAdd (freeLiftHom ρ X w).left

/-- `freeCocycle ρ X` takes the value `X i` on the generator `i`. -/
theorem freeCocycle_of (X : ι → Matrix (Fin 2) (Fin 2) ℂ) (i : ι) :
    freeCocycle ρ X (FreeGroup.of i) = X i := by
  simp [freeCocycle, freeLiftHom]

/-- `freeCocycle ρ X` satisfies the crossed homomorphism identity. -/
theorem freeCocycle_mul (X : ι → Matrix (Fin 2) (Fin 2) ℂ) (v w : FreeGroup ι) :
    freeCocycle ρ X (v * w) = freeCocycle ρ X v + (ρ v).1 * freeCocycle ρ X w * (ρ v)⁻¹.1 := by
  simp only [freeCocycle, map_mul, SemidirectProduct.mul_left, toAdd_mul, freeLiftHom_right,
    conjAut_apply, toAdd_ofAdd]

/-- `freeCocycle ρ X` vanishes at the identity. -/
theorem freeCocycle_one (X : ι → Matrix (Fin 2) (Fin 2) ℂ) : freeCocycle ρ X 1 = 0 := by
  simp [freeCocycle]

/-- The value of a function satisfying the crossed homomorphism identity on an inverse. -/
theorem cocycle_inv {Γ : Type*} [Group Γ] (σ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    {f : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ g h : Γ, f (g * h) = f g + (σ g).1 * f h * (σ g)⁻¹.1) (g : Γ) :
    f g⁻¹ = -((σ g⁻¹).1 * f g * (σ g⁻¹)⁻¹.1) := by
  have h1 : f 1 = 0 := by
    have h := hf 1 1
    simp only [mul_one, map_one, inv_one, OneMemClass.coe_one, one_mul] at h
    exact left_eq_add.mp h
  have h := hf g⁻¹ g
  rw [inv_mul_cancel, h1] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- If all `X i` lie in `su(2)`, so do all values of `freeCocycle ρ X`. -/
theorem freeCocycle_mem_su2 {X : ι → Matrix (Fin 2) (Fin 2) ℂ} (hX : ∀ i, X i ∈ su2)
    (w : FreeGroup ι) : freeCocycle ρ X w ∈ su2 := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [freeCocycle_one]; exact su2.zero_mem
  | of i => rw [freeCocycle_of]; exact hX i
  | inv_of i ih =>
    rw [cocycle_inv ρ (freeCocycle_mul ρ X)]
    exact su2.neg_mem (conj_mem_su2 _ ih)
  | mul v w hv hw =>
    rw [freeCocycle_mul]
    exact su2.add_mem hv (conj_mem_su2 _ hw)

/-- For values in `su(2)`, `freeCocycle ρ X` is a crossed homomorphism into `su(2)`. -/
theorem freeCocycle_mem_cocycles {X : ι → Matrix (Fin 2) (Fin 2) ℂ} (hX : ∀ i, X i ∈ su2) :
    freeCocycle ρ X ∈ cocycles ρ :=
  ⟨freeCocycle_mem_su2 ρ hX, freeCocycle_mul ρ X⟩

/-- A crossed homomorphism on a free group that vanishes on the generators vanishes. -/
theorem cocycle_eq_zero_of_generators {f : FreeGroup ι → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : f ∈ cocycles ρ) (h : ∀ i, f (FreeGroup.of i) = 0) : f = 0 := by
  funext w
  induction w using FreeGroup.induction_on with
  | C1 => exact cocycle_one ρ hf
  | of i => exact h i
  | inv_of i ih =>
    rw [cocycle_inv ρ hf.2, ih]
    simp
  | mul v w hv hw =>
    rw [hf.2, hv, hw]
    simp

/-- Evaluation on the generators identifies the crossed homomorphisms on a free group with the
families of elements of `su(2)` indexed by the generators. -/
noncomputable def freeCocyclesEquiv : cocycles ρ ≃ₗ[ℝ] (ι → su2) :=
  LinearEquiv.ofBijective
    { toFun := fun f i => ⟨f.1 (FreeGroup.of i), f.2.1 _⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
    ⟨by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro f hf
      have h0 : ∀ i, f.1 (FreeGroup.of i) = 0 := fun i =>
        congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hf) i)
      exact Subtype.ext (cocycle_eq_zero_of_generators ρ f.2 h0),
    fun X => ⟨⟨freeCocycle ρ fun i => (X i).1, freeCocycle_mem_cocycles ρ fun i => (X i).2⟩,
      funext fun i => Subtype.ext (freeCocycle_of ρ (fun i => (X i).1) i)⟩⟩

/-- The crossed homomorphisms of a free group on finitely many generators into `su(2)` form a
space of dimension three times the number of generators. -/
theorem finrank_cocycles_free [Fintype ι] :
    Module.finrank ℝ (cocycles ρ) = 3 * Fintype.card ι := by
  rw [(freeCocyclesEquiv ρ).finrank_eq, Module.finrank_pi_fintype]
  simp [finrank_su2, mul_comm]

/-- For a representation of a free group on finitely many generators in `SU(2)`,
`h¹ + 3 = 3 n + h⁰`, where `n` is the number of generators. -/
theorem h1_add_three_free [Fintype ι] : h1 ρ + 3 = 3 * Fintype.card ι + h0 ρ := by
  have : Module.Finite ℝ su2 := Module.finite_of_finrank_pos (by rw [finrank_su2]; norm_num)
  have : Module.Finite ℝ (cocycles ρ) := Module.Finite.equiv (freeCocyclesEquiv ρ).symm
  rw [h1_add_three ρ, finrank_cocycles_free]

end SU2Rep

/-!
## Invariance of `h⁰` and `h¹`

The numbers `h⁰(ρ)` and `h¹(ρ)` do not change when `ρ` is conjugated by an element of `SU(2)` or
composed with an isomorphism of groups; `h⁰` does not change under composition with a surjective
homomorphism.
-/

namespace SU2Rep

open Matrix

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-- The dimension of the quotient of a subspace `Z` by its part in a subspace `B` is unchanged
when both are mapped by an injective linear map. -/
theorem finrank_quotient_submoduleOf_map {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] (φ : V →ₗ[ℝ] V') (hφ : Function.Injective φ)
    (Z B : Submodule ℝ V) :
    Module.finrank ℝ (↥(Z.map φ) ⧸ (B.map φ).submoduleOf (Z.map φ)) =
      Module.finrank ℝ (↥Z ⧸ B.submoduleOf Z) := by
  symm
  apply LinearEquiv.finrank_eq
  refine Submodule.Quotient.equiv _ _ (Submodule.equivMapOfInjective φ hφ Z) ?_
  ext ⟨y, hy⟩
  simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
    Subtype.exists]
  constructor
  · rintro ⟨x, hxZ, hxB, hx⟩
    have : φ x = y := congrArg Subtype.val hx
    exact ⟨x, hxB, this⟩
  · rintro ⟨x, hxB, rfl⟩
    obtain ⟨x', hx'Z, hx'⟩ := hy
    have : x' = x := hφ hx'
    subst this
    exact ⟨x', hx'Z, hxB, rfl⟩

/-- Conjugation by a matrix of `SU(2)`, as a linear automorphism of the space of matrices. -/
noncomputable def conjLinearEquiv (A : specialUnitaryGroup (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := A.1 * X * (A⁻¹).1
  invFun X := (A⁻¹).1 * X * A.1
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' c X := by rw [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
  left_inv X := by
    simp only [coe_inv, ← mul_assoc, star_mul_self, one_mul]
    simp only [mul_assoc, star_mul_self, mul_one]
  right_inv X := by
    simp only [coe_inv, ← mul_assoc, mul_star_self, one_mul]
    simp only [mul_assoc, mul_star_self, mul_one]

/-- The value of `conjLinearEquiv A` on `X` is `A X A⁻¹`. -/
theorem conjLinearEquiv_apply (A : specialUnitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    conjLinearEquiv A X = A.1 * X * (A⁻¹).1 := rfl

/-- Conjugation by a matrix of `SU(2)` maps `su(2)` onto itself. -/
theorem map_conjLinearEquiv_su2 (A : specialUnitaryGroup (Fin 2) ℂ) :
    su2.map (conjLinearEquiv A).toLinearMap = su2 := by
  apply le_antisymm
  · rintro _ ⟨X, hX, rfl⟩
    exact conj_mem_su2 A hX
  · intro X hX
    refine ⟨(A⁻¹).1 * X * A.1, ?_, (conjLinearEquiv A).right_inv X⟩
    have h := conj_mem_su2 A⁻¹ hX
    rwa [inv_inv] at h

/-- A matrix identity used for conjugate representations. -/
theorem conj_conj (A B : specialUnitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (A * B * A⁻¹).1 * (A.1 * X * (A⁻¹).1) * ((A * B * A⁻¹)⁻¹).1 =
      A.1 * (B.1 * X * (B⁻¹).1) * (A⁻¹).1 := by
  have h1 : (A * B * A⁻¹).1 = A.1 * B.1 * (A⁻¹).1 := rfl
  have h2 : ((A * B * A⁻¹)⁻¹).1 = A.1 * (B⁻¹).1 * (A⁻¹).1 := by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc]
    rfl
  have h3 : (A⁻¹).1 * A.1 = 1 := by
    rw [coe_inv]
    exact star_mul_self A
  rw [h1, h2]
  calc A.1 * B.1 * (A⁻¹).1 * (A.1 * X * (A⁻¹).1) * (A.1 * (B⁻¹).1 * (A⁻¹).1)
      = A.1 * B.1 * ((A⁻¹).1 * A.1) * X * ((A⁻¹).1 * A.1) * (B⁻¹).1 * (A⁻¹).1 := by
        simp only [mul_assoc]
    _ = A.1 * (B.1 * X * (B⁻¹).1) * (A⁻¹).1 := by
        rw [h3]
        simp only [mul_one, mul_assoc]

/-- The invariants of a conjugate representation are the conjugates of the invariants. -/
theorem invariants_conj (A : specialUnitaryGroup (Fin 2) ℂ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    invariants ((MulAut.conj A).toMonoidHom.comp ρ) =
      (invariants ρ).map (conjLinearEquiv A).toLinearMap := by
  ext Y
  constructor
  · rintro ⟨hY, hY'⟩
    refine ⟨(conjLinearEquiv A).symm Y, ⟨?_, fun g => ?_⟩, (conjLinearEquiv A).apply_symm_apply Y⟩
    · have h := conj_mem_su2 A⁻¹ hY
      rwa [inv_inv] at h
    · apply (conjLinearEquiv A).injective
      have h := hY' g
      rw [← (conjLinearEquiv A).apply_symm_apply Y] at h
      simp only [conjLinearEquiv_apply] at h ⊢
      rw [← conj_conj]
      exact h
  · rintro ⟨X, ⟨hX, hX'⟩, rfl⟩
    refine ⟨conj_mem_su2 A hX, fun g => ?_⟩
    change (A * ρ g * A⁻¹).1 * (A.1 * X * (A⁻¹).1) * ((A * ρ g * A⁻¹)⁻¹).1 = A.1 * X * (A⁻¹).1
    rw [conj_conj, hX' g]

/-- `h⁰` is unchanged when the representation is conjugated by an element of `SU(2)`. -/
theorem h0_conj (A : specialUnitaryGroup (Fin 2) ℂ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    h0 ((MulAut.conj A).toMonoidHom.comp ρ) = h0 ρ := by
  rw [h0, h0, invariants_conj]
  exact (Submodule.equivMapOfInjective _ (conjLinearEquiv A).injective _).finrank_eq.symm

/-- Conjugation by a matrix of `SU(2)` applied to every value of a function, as a linear
automorphism of the space of matrix-valued functions. -/
noncomputable def conjFunLinearEquiv (A : specialUnitaryGroup (Fin 2) ℂ) :
    (Γ → Matrix (Fin 2) (Fin 2) ℂ) ≃ₗ[ℝ] (Γ → Matrix (Fin 2) (Fin 2) ℂ) :=
  LinearEquiv.piCongrRight fun _ => conjLinearEquiv A

/-- The crossed homomorphisms of a conjugate representation are the conjugates of the crossed
homomorphisms. -/
theorem cocycles_conj (A : specialUnitaryGroup (Fin 2) ℂ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    cocycles ((MulAut.conj A).toMonoidHom.comp ρ) =
      (cocycles ρ).map (conjFunLinearEquiv A).toLinearMap := by
  ext f
  constructor
  · rintro ⟨hf, hf'⟩
    refine ⟨(conjFunLinearEquiv A).symm f, ⟨fun g => ?_, fun g h => ?_⟩,
      (conjFunLinearEquiv A).apply_symm_apply f⟩
    · have h := conj_mem_su2 A⁻¹ (hf g)
      rwa [inv_inv] at h
    · apply (conjLinearEquiv A).injective
      have e : ∀ k, conjLinearEquiv A ((conjFunLinearEquiv A).symm f k) = f k := fun k =>
        congrFun ((conjFunLinearEquiv A).apply_symm_apply f) k
      rw [map_add, e, e, conjLinearEquiv_apply, ← conj_conj]
      have e' : A.1 * (conjFunLinearEquiv A).symm f h * (A⁻¹).1 = f h := e h
      rw [e']
      exact hf' g h
  · rintro ⟨f, ⟨hf, hf'⟩, rfl⟩
    refine ⟨fun g => conj_mem_su2 A (hf g), fun g h => ?_⟩
    change A.1 * f (g * h) * (A⁻¹).1 =
      A.1 * f g * (A⁻¹).1 + (A * ρ g * A⁻¹).1 * (A.1 * f h * (A⁻¹).1) * ((A * ρ g * A⁻¹)⁻¹).1
    rw [conj_conj, hf' g h, mul_add, add_mul]

/-- The principal crossed homomorphisms of a conjugate representation are the conjugates of the
principal crossed homomorphisms. -/
theorem coboundaries_conj (A : specialUnitaryGroup (Fin 2) ℂ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    coboundaries ((MulAut.conj A).toMonoidHom.comp ρ) =
      (coboundaries ρ).map (conjFunLinearEquiv A).toLinearMap := by
  have key : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      coboundaryMap ((MulAut.conj A).toMonoidHom.comp ρ) (conjLinearEquiv A X) =
        conjFunLinearEquiv A (coboundaryMap ρ X) := by
    intro X
    funext g
    change (A * ρ g * A⁻¹).1 * (A.1 * X * (A⁻¹).1) * ((A * ρ g * A⁻¹)⁻¹).1 - A.1 * X * (A⁻¹).1 =
      A.1 * ((ρ g).1 * X * ((ρ g)⁻¹).1 - X) * (A⁻¹).1
    rw [conj_conj, mul_sub, sub_mul]
  ext f
  constructor
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨X, hX, rfl⟩ : Y ∈ su2.map (conjLinearEquiv A).toLinearMap := by
      rw [map_conjLinearEquiv_su2]; exact hY
    exact ⟨coboundaryMap ρ X, ⟨X, hX, rfl⟩, (key X).symm⟩
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨conjLinearEquiv A X, conj_mem_su2 A hX, key X⟩

/-- `h¹` is unchanged when the representation is conjugated by an element of `SU(2)`. -/
theorem h1_conj (A : specialUnitaryGroup (Fin 2) ℂ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    h1 ((MulAut.conj A).toMonoidHom.comp ρ) = h1 ρ := by
  rw [h1, h1, cocycles_conj, coboundaries_conj]
  exact finrank_quotient_submoduleOf_map _ (conjFunLinearEquiv A).injective _ _

/-- The invariants do not change under composition with a surjective homomorphism. -/
theorem invariants_comp_of_surjective (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (f : Γ' →* Γ)
    (hf : Function.Surjective f) : invariants (ρ.comp f) = invariants ρ := by
  ext X
  constructor
  · rintro ⟨hX, hX'⟩
    refine ⟨hX, fun g => ?_⟩
    obtain ⟨g', rfl⟩ := hf g
    exact hX' g'
  · rintro ⟨hX, hX'⟩
    exact ⟨hX, fun g' => hX' (f g')⟩

/-- `h⁰` does not change under composition with a surjective homomorphism. -/
theorem h0_comp_of_surjective (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (f : Γ' →* Γ)
    (hf : Function.Surjective f) : h0 (ρ.comp f) = h0 ρ := by
  rw [h0, h0, invariants_comp_of_surjective ρ f hf]

/-- Composition of functions with a group isomorphism, as a linear equivalence. -/
noncomputable def compEquivLinearEquiv (e : Γ' ≃* Γ) :
    (Γ → Matrix (Fin 2) (Fin 2) ℂ) ≃ₗ[ℝ] (Γ' → Matrix (Fin 2) (Fin 2) ℂ) :=
  LinearEquiv.funCongrLeft ℝ (Matrix (Fin 2) (Fin 2) ℂ) e.toEquiv

/-- The value of `compEquivLinearEquiv e f` at `g` is `f (e g)`. -/
theorem compEquivLinearEquiv_apply (e : Γ' ≃* Γ) (f : Γ → Matrix (Fin 2) (Fin 2) ℂ) (g : Γ') :
    compEquivLinearEquiv e f g = f (e g) := rfl

/-- The crossed homomorphisms for `ρ ∘ e`, `e` an isomorphism, are the crossed homomorphisms for
`ρ` composed with `e`. -/
theorem cocycles_comp_equiv (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (e : Γ' ≃* Γ) :
    cocycles (ρ.comp e.toMonoidHom) = (cocycles ρ).map (compEquivLinearEquiv e).toLinearMap := by
  ext f
  constructor
  · rintro ⟨hf, hf'⟩
    refine ⟨(compEquivLinearEquiv e).symm f, ⟨fun g => ?_, fun g h => ?_⟩,
      (compEquivLinearEquiv e).apply_symm_apply f⟩
    · exact hf (e.symm g)
    · have := hf' (e.symm g) (e.symm h)
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
        MulEquiv.apply_symm_apply] at this
      change f (e.symm (g * h)) = f (e.symm g) + (ρ g).1 * f (e.symm h) * (ρ g)⁻¹.1
      rw [map_mul]
      exact this
  · rintro ⟨f, ⟨hf, hf'⟩, rfl⟩
    refine ⟨fun g => hf (e g), fun g h => ?_⟩
    change f (e (g * h)) = f (e g) + (ρ (e g)).1 * f (e h) * (ρ (e g))⁻¹.1
    rw [map_mul, hf']

/-- The principal crossed homomorphisms for `ρ ∘ e`, `e` an isomorphism, are the principal
crossed homomorphisms for `ρ` composed with `e`. -/
theorem coboundaries_comp_equiv (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (e : Γ' ≃* Γ) :
    coboundaries (ρ.comp e.toMonoidHom) =
      (coboundaries ρ).map (compEquivLinearEquiv e).toLinearMap := by
  ext f
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨coboundaryMap ρ X, ⟨X, hX, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨X, hX, rfl⟩

/-- `h¹` does not change under composition with an isomorphism of groups. -/
theorem h1_comp_equiv (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (e : Γ' ≃* Γ) :
    h1 (ρ.comp e.toMonoidHom) = h1 ρ := by
  rw [h1, h1, cocycles_comp_equiv, coboundaries_comp_equiv]
  exact finrank_quotient_submoduleOf_map _ (compEquivLinearEquiv e).injective _ _

end SU2Rep

/-!
## Comparison with Mathlib's group cohomology

The action of `Γ` on `su(2)` through `ρ : Γ →* SU(2)` is a `Representation ℝ Γ su(2)`. The space
of invariants of `Canon.SU2Rep.Cohomology` is the image of Mathlib's `Representation.invariants`,
and `h¹(ρ)` is the dimension of Mathlib's first group cohomology `groupCohomology.H1` of this
representation (for groups in the universe of `ℝ`, where Mathlib defines it).
-/

namespace SU2Rep

open Matrix

variable {Γ : Type*} [Group Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)

/-- The adjoint action of `Γ` on `su(2)` through `ρ`: `g` acts by `X ↦ ρ(g) X ρ(g)⁻¹`. -/
noncomputable def adRep : Representation ℝ Γ su2 where
  toFun g := (conjLinearEquiv (ρ g)).toLinearMap.restrict fun _ hX => conj_mem_su2 (ρ g) hX
  map_one' := by
    refine LinearMap.ext fun X => Subtype.ext ?_
    change (ρ 1).1 * X.1 * ((ρ 1)⁻¹).1 = X.1
    simp
  map_mul' g h := by
    refine LinearMap.ext fun X => Subtype.ext ?_
    change (ρ (g * h)).1 * X.1 * ((ρ (g * h))⁻¹).1 =
      (ρ g).1 * ((ρ h).1 * X.1 * ((ρ h)⁻¹).1) * ((ρ g)⁻¹).1
    rw [map_mul, _root_.mul_inv_rev]
    simp only [Submonoid.coe_mul, mul_assoc]

/-- The matrix of `adRep ρ g X` is `ρ(g) X ρ(g)⁻¹`. -/
theorem coe_adRep_apply (g : Γ) (X : su2) :
    (adRep ρ g X : Matrix (Fin 2) (Fin 2) ℂ) = (ρ g).1 * X.1 * (ρ g)⁻¹.1 := rfl

/-- The invariants of `Ad ρ` are the invariants of the representation `adRep ρ`. -/
theorem invariants_eq_map_invariants :
    invariants ρ = (Representation.invariants (adRep ρ)).map su2.subtype := by
  ext X
  constructor
  · rintro ⟨hX, hX'⟩
    refine ⟨⟨X, hX⟩, fun g => Subtype.ext ?_, rfl⟩
    rw [coe_adRep_apply]
    exact hX' g
  · rintro ⟨⟨X, hX⟩, hinv, rfl⟩
    refine ⟨hX, fun g => ?_⟩
    have := congrArg Subtype.val (hinv g)
    rwa [coe_adRep_apply] at this

/-- `h⁰(ρ)` is the dimension of the invariants of the representation `adRep ρ`. -/
theorem h0_eq_finrank_invariants :
    h0 ρ = Module.finrank ℝ (Representation.invariants (adRep ρ)) := by
  rw [h0, invariants_eq_map_invariants]
  exact (Submodule.equivMapOfInjective _ su2.injective_subtype _).finrank_eq.symm

section
variable {Γ : Type} [Group Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)

/-- Composition of `su(2)`-valued functions with the inclusion of `su(2)` in the matrices. -/
noncomputable def inclFun (Γ : Type*) : (Γ → su2) →ₗ[ℝ] (Γ → Matrix (Fin 2) (Fin 2) ℂ) :=
  su2.subtype.compLeft Γ

/-- `inclFun Γ` is injective. -/
theorem inclFun_injective (Γ : Type*) : Function.Injective (inclFun Γ) := by
  intro f g h
  funext x
  exact Subtype.ext (congrFun h x)

/-- The crossed homomorphisms of `Canon.SU2Rep.Cohomology` are Mathlib's 1-cocycles of the
representation `adRep ρ`, read as matrix-valued functions. -/
theorem map_cocycles₁ :
    (groupCohomology.cocycles₁ (Rep.of (adRep ρ))).map (inclFun Γ) = cocycles ρ := by
  ext F
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hf' := (groupCohomology.mem_cocycles₁_iff (A := Rep.of (adRep ρ)) f).mp hf
    refine ⟨fun g => (f g).2, fun g h => ?_⟩
    have := congrArg Subtype.val (hf' g h)
    rw [add_comm] at this
    exact this
  · rintro ⟨hF, hF'⟩
    refine ⟨fun g => ⟨F g, hF g⟩, ?_, rfl⟩
    refine (groupCohomology.mem_cocycles₁_iff (A := Rep.of (adRep ρ)) _).mpr ?_
    intro g h
    apply Subtype.ext
    rw [add_comm]
    exact hF' g h

/-- The principal crossed homomorphisms of `Canon.SU2Rep.Cohomology` are Mathlib's 1-coboundaries
of the representation `adRep ρ`, read as matrix-valued functions. -/
theorem map_coboundaries₁ :
    (groupCohomology.coboundaries₁ (Rep.of (adRep ρ))).map (inclFun Γ) = coboundaries ρ := by
  ext F
  constructor
  · rintro ⟨_, ⟨X, rfl⟩, rfl⟩
    exact ⟨X.1, X.2, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨_, ⟨⟨X, hX⟩, rfl⟩, rfl⟩

/-- The dimension of Mathlib's first group cohomology is the dimension of the quotient of the
crossed homomorphisms by the principal ones. -/
theorem finrank_H1 (A : Rep ℝ Γ) :
    Module.finrank ℝ (groupCohomology.H1 A) =
      Module.finrank ℝ (↥(groupCohomology.cocycles₁ A) ⧸
        (groupCohomology.coboundaries₁ A).submoduleOf (groupCohomology.cocycles₁ A)) := by
  have hsurj : Function.Surjective (groupCohomology.H1π A).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hker : LinearMap.ker (groupCohomology.H1π A).hom =
      (groupCohomology.coboundaries₁ A).submoduleOf (groupCohomology.cocycles₁ A) := by
    ext x
    rw [LinearMap.mem_ker, groupCohomology.H1π_eq_zero_iff]
    rfl
  rw [← hker]
  exact ((groupCohomology.H1π A).hom.quotKerEquivOfSurjective hsurj).finrank_eq.symm

/-- `h¹(ρ)` is the dimension of the first group cohomology, in Mathlib's sense, of `Γ` with
coefficients in the representation `adRep ρ` on `su(2)`. -/
theorem h1_eq_finrank_H1 :
    h1 ρ = Module.finrank ℝ (groupCohomology.H1 (Rep.of (adRep ρ))) := by
  rw [finrank_H1, h1, ← map_cocycles₁, ← map_coboundaries₁]
  exact finrank_quotient_submoduleOf_map _ (inclFun_injective Γ) _ _

end

end SU2Rep

/-!
## Finitely generated groups

A crossed homomorphism is determined by its values on a generating set, so that for a group
with `n` generators the space of crossed homomorphisms has dimension at most `3 n` and
`-3 ≤ h¹ - h⁰ ≤ 3 n - 3`.
-/

namespace SU2Rep

open Matrix

variable {Γ : Type*} [Group Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)

/-- A crossed homomorphism that vanishes on a generating set of the group vanishes. -/
theorem cocycle_eq_zero_of_closure_eq_top {S : Set Γ} (hS : Subgroup.closure S = ⊤)
    {f : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hf : f ∈ cocycles ρ) (h : ∀ s ∈ S, f s = 0) : f = 0 := by
  funext g
  have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => exact cocycle_one ρ hf
  | mul x y _ _ hx hy =>
    rw [hf.2, hx, hy]
    simp
  | inv x _ hx =>
    rw [cocycle_inv ρ hf.2, hx]
    simp

/-- Evaluation of the crossed homomorphisms on a family of group elements, as a linear map. -/
noncomputable def cocyclesEval {ι : Type*} (s : ι → Γ) : cocycles ρ →ₗ[ℝ] (ι → su2) where
  toFun f i := ⟨f.1 (s i), f.2.1 _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of `cocyclesEval`. -/
theorem cocyclesEval_apply {ι : Type*} (s : ι → Γ) (f : cocycles ρ) (i : ι) :
    (cocyclesEval ρ s f i : Matrix (Fin 2) (Fin 2) ℂ) = f.1 (s i) := rfl

/-- A crossed homomorphism is determined by its values on a generating family. -/
theorem cocyclesEval_injective {ι : Type*} {s : ι → Γ}
    (hs : Subgroup.closure (Set.range s) = ⊤) : Function.Injective (cocyclesEval ρ s) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro f hf
  refine Subtype.ext (cocycle_eq_zero_of_closure_eq_top ρ hs f.2 ?_)
  rintro _ ⟨i, rfl⟩
  exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hf) i)

/-- `su(2)` is finite-dimensional. -/
theorem finite_su2 : Module.Finite ℝ su2 :=
  Module.finite_of_finrank_pos (by rw [finrank_su2]; norm_num)

/-- For a group generated by `n` elements the space of crossed homomorphisms into `su(2)` is
finite-dimensional. -/
theorem finite_cocycles_of_closure_eq_top {n : ℕ} {s : Fin n → Γ}
    (hs : Subgroup.closure (Set.range s) = ⊤) : Module.Finite ℝ (cocycles ρ) := by
  have := finite_su2
  exact Module.Finite.of_injective (cocyclesEval ρ s) (cocyclesEval_injective ρ hs)

/-- For a group generated by `n` elements the space of crossed homomorphisms into `su(2)` has
dimension at most `3 n`. -/
theorem finrank_cocycles_le_of_closure_eq_top {n : ℕ} {s : Fin n → Γ}
    (hs : Subgroup.closure (Set.range s) = ⊤) : Module.finrank ℝ (cocycles ρ) ≤ 3 * n := by
  have := finite_su2
  have h := LinearMap.finrank_le_finrank_of_injective (cocyclesEval_injective ρ hs)
  rw [Module.finrank_pi_fintype] at h
  simpa [finrank_su2, mul_comm] using h

/-- A finitely generated group is generated by a finite family. -/
theorem exists_fin_closure_eq_top [Group.FG Γ] :
    ∃ (n : ℕ) (s : Fin n → Γ), Subgroup.closure (Set.range s) = ⊤ := by
  obtain ⟨S, hS⟩ := Group.fg_def.mp (inferInstance : Group.FG Γ)
  refine ⟨S.card, fun i => (S.equivFin.symm i : Γ), ?_⟩
  have : Set.range (fun i => (S.equivFin.symm i : Γ)) = S := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (S.equivFin.symm i).2
    · intro hx
      exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩
  rw [this, hS]

/-- For a finitely generated group the space of crossed homomorphisms into `su(2)` is
finite-dimensional. -/
theorem finite_cocycles [Group.FG Γ] : Module.Finite ℝ (cocycles ρ) := by
  obtain ⟨n, s, hs⟩ := exists_fin_closure_eq_top (Γ := Γ)
  exact finite_cocycles_of_closure_eq_top ρ hs

/-- For a finitely generated group, `h¹ + 3 = dim Z¹ + h⁰`. -/
theorem h1_add_three_of_fg [Group.FG Γ] : h1 ρ + 3 = Module.finrank ℝ (cocycles ρ) + h0 ρ := by
  have := finite_cocycles ρ
  exact h1_add_three ρ

/-- For a group generated by `n` elements, `h¹ - h⁰ ≤ 3 n - 3`. -/
theorem h1_sub_h0_le_of_closure_eq_top {n : ℕ} {s : Fin n → Γ}
    (hs : Subgroup.closure (Set.range s) = ⊤) : (h1 ρ : ℤ) - (h0 ρ : ℤ) ≤ 3 * (n : ℤ) - 3 := by
  have := finite_cocycles_of_closure_eq_top ρ hs
  have h1 := h1_add_three ρ
  have h2 := finrank_cocycles_le_of_closure_eq_top ρ hs
  omega

/-- For every group, `-3 ≤ h¹ - h⁰`. -/
theorem neg_three_le_h1_sub_h0 : (-3 : ℤ) ≤ (h1 ρ : ℤ) - (h0 ρ : ℤ) := by
  rcases h0_eq_zero_or_one_or_three ρ with h | h | h <;> omega

end SU2Rep

/-!
## Crossed homomorphisms of a quotient of a free group

The crossed homomorphism of a free group with prescribed values on the generators depends
linearly on these values. A crossed homomorphism of a group `Γ` pulls back along a homomorphism
from a free group, and a crossed homomorphism of the free group that vanishes on the kernel of a
surjection onto `Γ` descends to `Γ`.
-/

namespace SU2Rep

open Matrix

variable {ι : Type*} (σ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ)

/-- Two functions on a free group that satisfy the crossed homomorphism identity and agree on
the generators are equal. -/
theorem eq_of_cocycle_identity_of_generators {f f' : FreeGroup ι → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ v w : FreeGroup ι, f (v * w) = f v + (σ v).1 * f w * (σ v)⁻¹.1)
    (hf' : ∀ v w : FreeGroup ι, f' (v * w) = f' v + (σ v).1 * f' w * (σ v)⁻¹.1)
    (h : ∀ i, f (FreeGroup.of i) = f' (FreeGroup.of i)) : f = f' := by
  have h1 : ∀ {k : FreeGroup ι → Matrix (Fin 2) (Fin 2) ℂ},
      (∀ v w : FreeGroup ι, k (v * w) = k v + (σ v).1 * k w * (σ v)⁻¹.1) → k 1 = 0 := by
    intro k hk
    have h := hk 1 1
    simp only [mul_one, map_one, inv_one, OneMemClass.coe_one, one_mul] at h
    exact left_eq_add.mp h
  funext w
  induction w using FreeGroup.induction_on with
  | C1 => rw [h1 hf, h1 hf']
  | of i => exact h i
  | inv_of i ih => rw [cocycle_inv σ hf, cocycle_inv σ hf', ih]
  | mul v w hv hw => rw [hf, hf', hv, hw]

/-- `freeCocycle σ X` is additive in the family `X` of values on the generators. -/
theorem freeCocycle_add (X Y : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    freeCocycle σ (X + Y) = freeCocycle σ X + freeCocycle σ Y := by
  apply eq_of_cocycle_identity_of_generators σ (freeCocycle_mul σ _)
  · intro v w
    simp only [Pi.add_apply, freeCocycle_mul σ _ v w, mul_add, add_mul]
    abel
  · intro i
    simp [freeCocycle_of]

/-- `freeCocycle σ X` is homogeneous in the family `X` of values on the generators. -/
theorem freeCocycle_smul (t : ℝ) (X : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    freeCocycle σ (t • X) = t • freeCocycle σ X := by
  apply eq_of_cocycle_identity_of_generators σ (freeCocycle_mul σ _)
  · intro v w
    simp only [Pi.smul_apply, freeCocycle_mul σ _ v w, smul_add, mul_smul_comm, smul_mul_assoc]
  · intro i
    simp [freeCocycle_of]

/-- The value at `w` of the crossed homomorphism of a free group with prescribed values on the
generators, as a linear map of these values. -/
noncomputable def freeCocycleLin (w : FreeGroup ι) :
    (ι → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := freeCocycle σ X w
  map_add' X Y := by rw [freeCocycle_add]; rfl
  map_smul' t X := by rw [freeCocycle_smul]; rfl

/-- The value of `freeCocycleLin`. -/
theorem freeCocycleLin_apply (w : FreeGroup ι) (X : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    freeCocycleLin σ w X = freeCocycle σ X w := rfl

variable {Γ : Type*} [Group Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)

/-- A function on `Γ` satisfying the crossed homomorphism identity, composed with a homomorphism
from a free group, is the crossed homomorphism of the free group with the same values on the
generators. -/
theorem comp_eq_freeCocycle (π : FreeGroup ι →* Γ) {f : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ g h : Γ, f (g * h) = f g + (ρ g).1 * f h * (ρ g)⁻¹.1) :
    f ∘ π = freeCocycle (ρ.comp π) fun i => f (π (FreeGroup.of i)) := by
  apply eq_of_cocycle_identity_of_generators (ρ.comp π) _ (freeCocycle_mul _ _)
  · intro i
    rw [freeCocycle_of]
    rfl
  · intro v w
    simp only [Function.comp_apply, map_mul, hf]
    rfl

/-- A crossed homomorphism of a free group that vanishes on the kernel of a surjective
homomorphism `π` to `Γ` descends to a crossed homomorphism of `Γ`. -/
theorem exists_mem_cocycles_comp_eq (π : FreeGroup ι →* Γ) (hπ : Function.Surjective π)
    {F : FreeGroup ι → Matrix (Fin 2) (Fin 2) ℂ} (hF : F ∈ cocycles (ρ.comp π))
    (hker : ∀ w : FreeGroup ι, π w = 1 → F w = 0) :
    ∃ f ∈ cocycles ρ, f ∘ π = F := by
  have hfib : ∀ v w : FreeGroup ι, π v = π w → F v = F w := by
    intro v w hvw
    have hw : w = v * (v⁻¹ * w) := by group
    have hk : π (v⁻¹ * w) = 1 := by rw [map_mul, map_inv, hvw, inv_mul_cancel]
    rw [hw, hF.2, hker _ hk]
    simp
  refine ⟨fun g => F (Function.surjInv hπ g), ⟨fun g => hF.1 _, fun g h => ?_⟩, ?_⟩
  · have e : F (Function.surjInv hπ (g * h)) =
        F (Function.surjInv hπ g * Function.surjInv hπ h) :=
      hfib _ _ (by rw [map_mul, Function.surjInv_eq hπ, Function.surjInv_eq hπ,
        Function.surjInv_eq hπ])
    change F (Function.surjInv hπ (g * h)) = _
    rw [e, hF.2]
    simp only [MonoidHom.comp_apply, Function.surjInv_eq hπ]
  · funext w
    exact hfib _ _ (Function.surjInv_eq hπ (π w))

end SU2Rep

/-!
## Groups whose representations are all central, and perfect groups

If every representation of a group in `SU(2)` takes only the values `1` and `-1`, the group has
no non-zero crossed homomorphism. A non-trivial representation of a perfect group has `h⁰ = 0`.
-/

namespace SU2Rep

open Matrix

variable {Γ : Type*} [Group Γ]

/-- If every representation of `Γ` in `SU(2)` takes only the values `1` and `-1`, then every
crossed homomorphism of `Γ` vanishes: a coordinate of a non-zero one would be a non-zero additive
real character `φ`, and `g ↦ diag(e ^ (i θ φ(g)), e ^ (-i θ φ(g)))` takes the value
`diag(i, -i)` for a suitable `θ`. -/
theorem cocycles_eq_bot_of_forall_central
    (h : ∀ (σ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (g : Γ), (σ g).1 = 1 ∨ (σ g).1 = -1)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : cocycles ρ = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  have hadd : ∀ g k : Γ, f (g * k) = f g + f k := fun g k => by
    rw [hf.2 g k]
    congr 1
    rcases h ρ g with hg | hg
    · rw [coe_inv, hg]
      simp
    · rw [coe_inv, hg]
      simp
  have h1 : f 1 = 0 := cocycle_one ρ hf
  funext g₀
  refine eq_zero_of_su2CoordLin_eq_zero (hf.1 g₀) fun c => ?_
  by_contra hne
  let φ : Γ →* Multiplicative ℝ :=
    { toFun := fun g => Multiplicative.ofAdd
        (Real.pi / 2 / su2CoordLin c (f g₀) * su2CoordLin c (f g))
      map_one' := by simp [h1]
      map_mul' := fun g k => by
        rw [hadd g k, map_add, mul_add]
        rfl }
  have hφ : (torusHom.comp φ) g₀ = diagI := by
    change torus (Real.pi / 2 / su2CoordLin c (f g₀) * su2CoordLin c (f g₀)) = diagI
    rw [div_mul_cancel₀ _ hne, torus_pi_div_two]
  have hcoe : (diagI : specialUnitaryGroup (Fin 2) ℂ).1 0 0 = Complex.I := by
    rw [coe_diagI]
    rfl
  rcases h (torusHom.comp φ) g₀ with h' | h'
  · rw [hφ] at h'
    have := congrArg Complex.im (congrFun (congrFun h' 0) 0)
    rw [hcoe] at this
    simp at this
  · rw [hφ] at h'
    have := congrArg Complex.im (congrFun (congrFun h' 0) 0)
    rw [hcoe] at this
    simp at this

/-- If every representation of `Γ` in `SU(2)` takes only the values `1` and `-1`, then `h¹`
vanishes. -/
theorem h1_eq_zero_of_forall_central
    (h : ∀ (σ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (g : Γ), (σ g).1 = 1 ∨ (σ g).1 = -1)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : h1 ρ = 0 :=
  h1_eq_zero_of_cocycles_le ρ (by rw [cocycles_eq_bot_of_forall_central h ρ]; exact bot_le)

/-- Conjugation by a central matrix (`1` or `-1`) of `SU(2)` is the identity. -/
theorem conj_eq_self_of_central {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (h : ∀ g : Γ, vecPart (ρ g).1 = 0) (g : Γ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (ρ g).1 * X * (ρ g)⁻¹.1 = X := by
  rw [conj_eq_iff, commute_iff_commute_vecPart, h g, zero_mul, mul_zero]

/-- A representation with central values has the crossed homomorphisms and the first cohomology
of the trivial representation: `h¹(ρ) = h¹(1)`. -/
theorem h1_eq_h1_one_of_central {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (h : ∀ g : Γ, vecPart (ρ g).1 = 0) :
    h1 ρ = h1 (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ) := by
  have hc : cocycles ρ = cocycles (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ) := by
    ext f
    simp only [mem_cocycles_iff, conj_eq_self_of_central h]
    simp
  have hb : coboundaries ρ = coboundaries (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ) := by
    ext f
    simp only [mem_coboundaries_iff, conj_eq_self_of_central h]
    simp
  rw [h1, h1, hc, hb]

/-- A non-trivial representation of a perfect group has `h⁰ = 0`: its image is not abelian. -/
theorem h0_eq_zero_of_commutator_eq_top (hΓ : commutator Γ = ⊤)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : ρ ≠ 1) : h0 ρ = 0 := by
  rw [h0_eq_zero_iff]
  by_contra hc
  push Not at hc
  apply hρ
  have hle : commutator Γ ≤ ρ.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g _ k _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Subtype.ext (hc g k)
  rw [hΓ, top_le_iff] at hle
  ext1 g
  have : g ∈ ρ.ker := hle ▸ Subgroup.mem_top g
  simpa using this

end SU2Rep

/-!
## Commutative groups and free abelian groups

For a representation `ρ` of a commutative group with a value `ρ(g₀)` that is not central, every
crossed homomorphism is an additive real character times the `su(2)`-part of `ρ(g₀)`, a generator
of the line of invariants, plus a principal crossed homomorphism. Hence `h¹ = n` at the
representations of `ℤⁿ` that are not central, while `h¹ = 3 n` at the trivial representation.
-/

namespace SU2Rep

open Matrix

/-- The trace of the square of a non-zero matrix of `su(2)` has non-zero real part. -/
theorem re_trace_mul_self_ne_zero {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W ∈ su2) (h0 : W ≠ 0) :
    ((W * W).trace).re ≠ 0 := by
  obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.mp hW
  rw [su2Mat_mul]
  have hn : a * a + b * b + c * c ≠ 0 := by
    intro h
    apply h0
    rw [su2Mat_eq_zero_iff]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  simp [su2Mat, Matrix.trace, Fin.sum_univ_two]
  intro h
  apply hn
  linarith

/-- If `W` commutes with the matrix `A` of `SU(2)`, the trace of `(A X A⁻¹ - X) W` vanishes. -/
theorem trace_conj_sub_mul_eq_zero (A : specialUnitaryGroup (Fin 2) ℂ)
    {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : A.1 * W = W * A.1) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ((A.1 * X * (A⁻¹).1 - X) * W).trace = 0 := by
  have hW' : (A⁻¹).1 * W = W * (A⁻¹).1 := by
    rw [coe_inv]
    calc star A.1 * W = star A.1 * W * (A.1 * star A.1) := by rw [mul_star_self, mul_one]
      _ = star A.1 * (W * A.1) * star A.1 := by simp only [mul_assoc]
      _ = star A.1 * (A.1 * W) * star A.1 := by rw [hW]
      _ = (star A.1 * A.1) * W * star A.1 := by simp only [mul_assoc]
      _ = W * star A.1 := by rw [star_mul_self, one_mul]
  rw [sub_mul, trace_sub, mul_assoc, hW', ← mul_assoc, trace_mul_cycle, ← mul_assoc,
    coe_inv, star_mul_self, one_mul, trace_mul_comm, sub_self]

/-- If `W` is a non-zero matrix of `su(2)` that commutes with the matrix `A` of `SU(2)`, then no
non-zero multiple of `W` has the form `X - A X A⁻¹`. -/
theorem eq_zero_of_smul_add_conj_sub_eq_zero (A : specialUnitaryGroup (Fin 2) ℂ)
    {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W ∈ su2) (h0 : W ≠ 0) (hAW : A.1 * W = W * A.1)
    {c : ℝ} {X : Matrix (Fin 2) (Fin 2) ℂ} (h : c • W + (A.1 * X * (A⁻¹).1 - X) = 0) : c = 0 := by
  have h1 := congrArg (fun M => (M * W).trace) h
  simp only [add_mul, trace_add, trace_conj_sub_mul_eq_zero A hAW X, add_zero, zero_mul,
    trace_zero, smul_mul_assoc, trace_smul] at h1
  have h2 := congrArg Complex.re h1
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.zero_re] at h2
  exact (mul_eq_zero.mp h2).resolve_right (re_trace_mul_self_ne_zero hW h0)


/-- For a matrix `A` of `SU(2)` that is not central, every matrix of `su(2)` is a multiple of the
`su(2)`-part of `A` plus a matrix `A V A⁻¹ - V` with `V` in `su(2)`. -/
theorem exists_eq_smul_vecPart_add_conj_sub (A : specialUnitaryGroup (Fin 2) ℂ)
    (hA : vecPart A.1 ≠ 0) {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y ∈ su2) :
    ∃ c : ℝ, ∃ V ∈ su2, Y = c • vecPart A.1 + (A.1 * V * (A⁻¹).1 - V) := by
  have hAW : A.1 * vecPart A.1 = vecPart A.1 * A.1 :=
    (commute_iff_commute_vecPart A (vecPart A.1)).mpr rfl
  let Λ : (ℝ × su2) →ₗ[ℝ] su2 :=
    { toFun := fun p => ⟨p.1 • vecPart A.1 + (A.1 * p.2.1 * (A⁻¹).1 - p.2.1),
        su2.add_mem (su2.smul_mem _ (vecPart_mem _))
          (su2.sub_mem (conj_mem_su2 A p.2.2) p.2.2)⟩
      map_add' := fun p q => by
        apply Subtype.ext
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul, mul_add, add_mul]
        abel
      map_smul' := fun t p => by
        apply Subtype.ext
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_eq_mul, mul_smul,
          RingHom.id_apply, smul_add, smul_sub, mul_smul_comm, smul_mul_assoc] }
  have hker : LinearMap.ker Λ ≤
      Submodule.span ℝ {((0 : ℝ), (⟨vecPart A.1, vecPart_mem _⟩ : su2))} := by
    intro p hp
    have hp' : p.1 • vecPart A.1 + (A.1 * p.2.1 * (A⁻¹).1 - p.2.1) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hp)
    have h1 : p.1 = 0 := eq_zero_of_smul_add_conj_sub_eq_zero A (vecPart_mem _) hA hAW hp'
    rw [h1, zero_smul, zero_add, sub_eq_zero, conj_eq_iff] at hp'
    obtain ⟨t, ht⟩ := exists_smul_vecPart_of_commute A hA p.2.2 hp'
    rw [Submodule.mem_span_singleton]
    refine ⟨t, ?_⟩
    apply Prod.ext
    · simp [h1]
    · apply Subtype.ext
      simp [ht]
  have hfin : Module.Finite ℝ su2 := finite_su2
  have hle : Module.finrank ℝ (LinearMap.ker Λ) ≤ 1 :=
    (Submodule.finrank_mono hker).trans (finrank_span_le_card _ |>.trans (by simp))
  have hsum := LinearMap.finrank_range_add_finrank_ker Λ
  rw [Module.finrank_prod, Module.finrank_self, finrank_su2] at hsum
  have hrange : LinearMap.range Λ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_su2]
    have := Submodule.finrank_le (LinearMap.range Λ)
    rw [finrank_su2] at this
    omega
  obtain ⟨p, hp⟩ := LinearMap.range_eq_top.mp hrange ⟨Y, hY⟩
  exact ⟨p.1, p.2.1, p.2.2, (congrArg Subtype.val hp).symm⟩


section Commutative

variable {Γ : Type*} [CommGroup Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)

/-- For a representation of a commutative group, the `su(2)`-part of a value commutes with all
values. -/
theorem apply_mul_vecPart_comm (g₀ g : Γ) :
    (ρ g).1 * vecPart (ρ g₀).1 = vecPart (ρ g₀).1 * (ρ g).1 := by
  have h : (ρ g₀).1 * (ρ g).1 = (ρ g).1 * (ρ g₀).1 := by
    have := congrArg Subtype.val (map_mul ρ g₀ g)
    have h' := congrArg Subtype.val (map_mul ρ g g₀)
    rw [mul_comm g g₀] at h'
    exact this.symm.trans h'
  exact ((commute_iff_commute_vecPart (ρ g₀) (ρ g).1).mp h).symm

/-- For a representation of a commutative group, conjugation by a value fixes the `su(2)`-part
of every value. -/
theorem conj_vecPart_eq (g₀ g : Γ) :
    (ρ g).1 * vecPart (ρ g₀).1 * (ρ g)⁻¹.1 = vecPart (ρ g₀).1 :=
  (conj_eq_iff (ρ g) _).mpr (apply_mul_vecPart_comm ρ g₀ g)

/-- An additive real character of a commutative group times the `su(2)`-part of a value of `ρ`
is a crossed homomorphism. -/
theorem smul_vecPart_mem_cocycles (g₀ : Γ) {χ : Γ → ℝ} (hχ : ∀ g h : Γ, χ (g * h) = χ g + χ h) :
    (fun g => χ g • vecPart (ρ g₀).1) ∈ cocycles ρ := by
  refine ⟨fun g => su2.smul_mem _ (vecPart_mem _), fun g h => ?_⟩
  change χ (g * h) • vecPart (ρ g₀).1 =
    χ g • vecPart (ρ g₀).1 + (ρ g).1 * (χ h • vecPart (ρ g₀).1) * (ρ g)⁻¹.1
  rw [mul_smul_comm, smul_mul_assoc, conj_vecPart_eq, hχ, add_smul]

/-- A crossed homomorphism of a commutative group, for a representation with a value `ρ(g₀)`
that is not central, is an additive real character times the `su(2)`-part of `ρ(g₀)` plus a
principal crossed homomorphism. -/
theorem exists_eq_smul_vecPart_add_coboundary {g₀ : Γ} (h₀ : vecPart (ρ g₀).1 ≠ 0)
    {f : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hf : f ∈ cocycles ρ) :
    ∃ χ : Γ → ℝ, (∀ g h : Γ, χ (g * h) = χ g + χ h) ∧ ∃ V ∈ su2,
      ∀ g : Γ, f g = χ g • vecPart (ρ g₀).1 + ((ρ g).1 * V * (ρ g)⁻¹.1 - V) := by
  set W := vecPart (ρ g₀).1 with hW
  obtain ⟨c₀, V, hV, hc₀⟩ := exists_eq_smul_vecPart_add_conj_sub (ρ g₀) h₀ (hf.1 g₀)
  -- the crossed homomorphism `f'` obtained by removing the principal part
  have hf' : (fun g => f g - ((ρ g).1 * V * (ρ g)⁻¹.1 - V)) ∈ cocycles ρ :=
    (cocycles ρ).sub_mem hf (coboundaries_le_cocycles ρ ((mem_coboundaries_iff ρ).mpr ⟨V, hV, rfl⟩))
  set f' : Γ → Matrix (Fin 2) (Fin 2) ℂ := fun g => f g - ((ρ g).1 * V * (ρ g)⁻¹.1 - V) with hf'def
  have hg₀ : f' g₀ = c₀ • W := by
    simp only [hf'def]
    rw [hc₀]
    abel
  -- every value of `f'` commutes with `ρ(g₀)`
  have hcomm : ∀ g : Γ, (ρ g₀).1 * f' g = f' g * (ρ g₀).1 := by
    intro g
    have h1 := hf'.2 g g₀
    have h2 := hf'.2 g₀ g
    rw [mul_comm g g₀, h2] at h1
    change f' g₀ + (ρ g₀).1 * f' g * (ρ g₀)⁻¹.1 = f' g + (ρ g).1 * f' g₀ * (ρ g)⁻¹.1 at h1
    rw [hg₀, mul_smul_comm, smul_mul_assoc, conj_vecPart_eq ρ g₀ g, add_comm, add_left_inj] at h1
    exact (conj_eq_iff (ρ g₀) _).mp h1
  have hmul : ∀ g : Γ, ∃ t : ℝ, f' g = t • W := fun g =>
    exists_smul_vecPart_of_commute (ρ g₀) h₀ (hf'.1 g) (hcomm g)
  choose χ hχ using hmul
  refine ⟨χ, fun g h => ?_, V, hV, fun g => ?_⟩
  · have h1 := hf'.2 g h
    change f' (g * h) = f' g + (ρ g).1 * f' h * (ρ g)⁻¹.1 at h1
    rw [hχ, hχ g, hχ h, mul_smul_comm, smul_mul_assoc, conj_vecPart_eq ρ g₀ g, ← add_smul] at h1
    have h2 : (χ (g * h) - (χ g + χ h)) • W = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 h₀
  · rw [← hχ g]
    simp only [hf'def]
    abel

/-- For a representation of a commutative group, a character times the `su(2)`-part of a value
that is not central is a principal crossed homomorphism only if the character vanishes. -/
theorem eq_zero_of_smul_vecPart_mem_coboundaries {g₀ : Γ} (h₀ : vecPart (ρ g₀).1 ≠ 0)
    {χ : Γ → ℝ} (h : (fun g => χ g • vecPart (ρ g₀).1) ∈ coboundaries ρ) (g : Γ) : χ g = 0 := by
  obtain ⟨X, -, hX⟩ := (mem_coboundaries_iff ρ).mp h
  have h1 := congrFun hX g
  refine eq_zero_of_smul_add_conj_sub_eq_zero (ρ g) (vecPart_mem _) h₀
    (apply_mul_vecPart_comm ρ g₀ g) (X := -X) ?_
  rw [h1]
  simp only [mul_neg, neg_mul, sub_neg_eq_add]
  abel

end Commutative


section FreeAbelian

variable {n : ℕ}

/-- A function on `ℤⁿ`, written multiplicatively, that turns products into sums is determined
by its values on the standard generators. -/
theorem apply_eq_sum_of_map_mul {M : Type*} [AddCommGroup M] [Module ℝ M]
    {F : Multiplicative (Fin n → ℤ) → M} (hF : ∀ g h, F (g * h) = F g + F h)
    (g : Multiplicative (Fin n → ℤ)) :
    F g = ∑ i, ((Multiplicative.toAdd g i : ℤ) : ℝ) •
      F (Multiplicative.ofAdd (Pi.single i 1)) := by
  let φ : (Fin n → ℤ) →+ M := AddMonoidHom.mk' (fun v => F (Multiplicative.ofAdd v))
    fun a b => hF _ _
  have h1 : ∀ v : Fin n → ℤ, φ v = ∑ i, ((v i : ℤ) : ℝ) • φ (Pi.single i 1) := by
    intro v
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (v i) : Fin n → ℤ) = v i • Pi.single i 1 := by
      rw [← Pi.single_smul]
      simp
    rw [this, map_zsmul, Int.cast_smul_eq_zsmul]
  exact h1 (Multiplicative.toAdd g)

/-- The standard generators generate `ℤⁿ`. -/
theorem closure_range_ofAdd_single :
    Subgroup.closure (Set.range fun i : Fin n =>
      (Multiplicative.ofAdd (Pi.single i 1) : Multiplicative (Fin n → ℤ))) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hg : g = ∏ i, (Multiplicative.ofAdd (Pi.single i 1) : Multiplicative (Fin n → ℤ)) ^
      (Multiplicative.toAdd g i) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    simp only [toAdd_zpow, toAdd_ofAdd]
    conv_lhs => rw [← Finset.univ_sum_single (Multiplicative.toAdd g)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul]
    simp
  rw [hg]
  exact Subgroup.prod_mem _ fun i _ =>
    Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _

variable (ρ : Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ)

/-- For a representation of `ℤⁿ` in `SU(2)` that is not central, `h¹ = n`: modulo the principal
ones, the crossed homomorphisms are the additive real characters times a generator of the line of
invariants. -/
theorem h1_freeAbelian_of_vecPart_ne_zero {g₀ : Multiplicative (Fin n → ℤ)}
    (h₀ : vecPart (ρ g₀).1 ≠ 0) : h1 ρ = n := by
  have hadd : ∀ (c : Fin n → ℝ) (g h : Multiplicative (Fin n → ℤ)),
      ∑ i, c i * ((Multiplicative.toAdd (g * h) i : ℤ) : ℝ) =
        ∑ i, c i * ((Multiplicative.toAdd g i : ℤ) : ℝ) +
          ∑ i, c i * ((Multiplicative.toAdd h i : ℤ) : ℝ) := by
    intro c g h
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toAdd_mul, Pi.add_apply, Int.cast_add, mul_add]
  let Φ : (Fin n → ℝ) →ₗ[ℝ] cocycles ρ :=
    { toFun := fun c => ⟨fun g => (∑ i, c i * ((Multiplicative.toAdd g i : ℤ) : ℝ)) •
          vecPart (ρ g₀).1, smul_vecPart_mem_cocycles ρ g₀ (hadd c)⟩
      map_add' := fun c d => by
        apply Subtype.ext
        funext g
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, add_smul, Submodule.coe_add]
      map_smul' := fun t c => by
        apply Subtype.ext
        funext g
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_smul,
          RingHom.id_apply, Submodule.coe_smul] }
  let Ψ : (Fin n → ℝ) →ₗ[ℝ] cocycles ρ ⧸ (coboundaries ρ).submoduleOf (cocycles ρ) :=
    ((coboundaries ρ).submoduleOf (cocycles ρ)).mkQ.comp Φ
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hc
    have hc' : (fun g : Multiplicative (Fin n → ℤ) =>
        (∑ i, c i * ((Multiplicative.toAdd g i : ℤ) : ℝ)) • vecPart (ρ g₀).1) ∈
          coboundaries ρ := hc
    rw [Submodule.mem_bot]
    funext j
    have := eq_zero_of_smul_vecPart_mem_coboundaries ρ h₀ hc'
      (Multiplicative.ofAdd (Pi.single j 1))
    simpa [Pi.single_apply] using this
  have hsurj : Function.Surjective Ψ := by
    intro y
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨χ, hχ, V, hV, hfχ⟩ := exists_eq_smul_vecPart_add_coboundary ρ h₀ f.2
    refine ⟨fun i => χ (Multiplicative.ofAdd (Pi.single i 1)), ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, eq_comm, Submodule.Quotient.eq]
    change (f - Φ _).1 ∈ coboundaries ρ
    rw [mem_coboundaries_iff]
    refine ⟨V, hV, ?_⟩
    funext g
    have h1 := apply_eq_sum_of_map_mul hχ g
    simp only [smul_eq_mul] at h1
    change f.1 g - (∑ i, χ (Multiplicative.ofAdd (Pi.single i 1)) *
      ((Multiplicative.toAdd g i : ℤ) : ℝ)) • vecPart (ρ g₀).1 = _
    rw [hfχ g, h1]
    simp only [mul_comm]
    abel
  rw [h1, ← (LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_pi]
  simp

/-- For the trivial representation of `ℤⁿ`, `h¹ = 3 n`: the crossed homomorphisms are the
additive maps to `su(2)`. -/
theorem h1_one_freeAbelian :
    h1 (1 : Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ) = 3 * n := by
  have hcoc : ∀ f : Multiplicative (Fin n → ℤ) → Matrix (Fin 2) (Fin 2) ℂ,
      f ∈ cocycles (1 : Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ) ↔
        (∀ g, f g ∈ su2) ∧ ∀ g h, f (g * h) = f g + f h := by
    intro f
    rw [mem_cocycles_iff]
    simp
  let E : cocycles (1 : Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ) →ₗ[ℝ]
      (Fin n → su2) :=
    { toFun := fun f i => ⟨f.1 (Multiplicative.ofAdd (Pi.single i 1)), f.2.1 _⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hinj : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro f hf
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext g
    have h1 := apply_eq_sum_of_map_mul ((hcoc f.1).mp f.2).2 g
    have h2 : ∀ i, f.1 (Multiplicative.ofAdd (Pi.single i 1)) = 0 := fun i =>
      congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hf) i)
    rw [h1]
    simp [h2]
  have hsurj : Function.Surjective E := by
    intro X
    refine ⟨⟨fun g => ∑ i, ((Multiplicative.toAdd g i : ℤ) : ℝ) • (X i).1,
      (hcoc _).mpr ⟨fun g => su2.sum_mem fun i _ => su2.smul_mem _ (X i).2, fun g h => ?_⟩⟩, ?_⟩
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [toAdd_mul, Pi.add_apply, Int.cast_add, add_smul]
    · funext j
      apply Subtype.ext
      change ∑ i, ((Multiplicative.toAdd (Multiplicative.ofAdd
        (Pi.single j 1 : Fin n → ℤ)) i : ℤ) : ℝ) • (X i).1 = (X j).1
      simp [Pi.single_apply]
  have e := LinearEquiv.ofBijective E ⟨hinj, hsurj⟩
  have hfin : Module.Finite ℝ su2 := finite_su2
  have : Module.Finite ℝ
      (cocycles (1 : Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ)) :=
    Module.Finite.equiv e.symm
  have h := h1_add_three (1 : Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ)
  rw [e.finrank_eq, Module.finrank_pi_fintype, h0_one] at h
  simp only [finrank_su2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

end FreeAbelian

end SU2Rep
