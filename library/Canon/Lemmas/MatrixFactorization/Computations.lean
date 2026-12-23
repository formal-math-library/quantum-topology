/-
Computations with graded matrix factorizations: cohomology, and tensor products on basis elements.
-/
import Canon.MatrixFactorization.CohomologyFunctor
import Canon.MatrixFactorization.Tensor
import Canon.MatrixFactorization.Restrict
import Canon.MatrixFactorization.Functors
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Computing with graded factorizations

* Cohomology. When no matrix entry of the differential has a constant term the reduced
  differential vanishes and the cohomology has the basis elements for a basis; when every reduced
  cocycle is a coboundary the cohomology vanishes. Both cases are worked out for factorizations
  with two basis elements. When the reduced differential pairs off some basis elements with
  others, the cohomology has the remaining basis elements for a basis.
* Restriction. The matrix entries of the reduced differential of a factorization regarded over a
  polynomial ring in fewer variables, the cohomology of a factorization with two basis
  elements over the polynomial ring in one variable, regarded over the rational numbers, and the
  cohomology of a factorization with zero differential over a polynomial ring without variables.
* Tensor products. The parity operator and the differential of a tensor product of two graded
  factorizations, evaluated on the elements of the product basis.
* Complexes. The homology of the image, under an additive functor to rational vector spaces, of a
  complex concentrated in one degree, and the cohomology of the complex of graded vector spaces
  that a factorization with zero differential, placed in cohomological degree `0`, gives.
* Weights. When a linear map `h` satisfies `d̄ h + h d̄ = W` for a diagonal map `W` with rational
  weights, the cohomology has the basis elements of weight `0` for a basis.
* Complexes of two factorizations. When the identity of one of the two is homotopic to zero, the
  complex of graded vector spaces that the complex gives has the cohomology of the other one.
-/

open TensorProduct

namespace MatrixFactorization

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- The matrix entries of the reduced differential are the constant terms of those of the
differential. -/
theorem dBar_single (M : GradedFactorization ι n w) (g h : M.Gen) :
    M.dBar (Finsupp.single g 1) h
      = MvPolynomial.constantCoeff (M.basis.repr (M.d (M.basis g)) h) :=
  reduce_single M.basis M.basis M.d g h

/-- If no matrix entry of the differential has a constant term, the reduced differential
vanishes. -/
theorem dBar_eq_zero (M : GradedFactorization ι n w)
    (h : ∀ g h, MvPolynomial.constantCoeff (M.basis.repr (M.d (M.basis g)) h) = 0) :
    M.dBar = 0 := by
  refine Finsupp.lhom_ext fun g r => ?_
  ext k
  have e : Finsupp.single g r = r • Finsupp.single g (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, Finsupp.smul_apply, dBar_single, h]
  simp

/-- When the reduced differential vanishes, the cohomology in parity `ε` and degree `j` is the
vector space with the basis elements of that parity and degree for a basis. -/
noncomputable def cohomologyEquivOfDBarEqZero (M : GradedFactorization ι n w) (h : M.dBar = 0)
    (ε : ZMod 2) (j : ℤ) :
    M.cohomology ε j ≃ₗ[ℚ] ({g // M.parity g = ε ∧ M.deg g = j} →₀ ℚ) := by
  have h1 : (LinearMap.range M.dBar).submoduleOf (LinearMap.ker M.dBar ⊓ M.homogeneousPart ε j)
      = ⊥ := by
    rw [h, LinearMap.range_zero, Submodule.submoduleOf, Submodule.comap_bot,
      Submodule.ker_subtype]
  have h2 : LinearMap.ker M.dBar ⊓ M.homogeneousPart ε j = M.homogeneousPart ε j := by
    rw [h, LinearMap.ker_zero, top_inf_eq]
  exact (Submodule.quotEquivOfEqBot _ h1).trans ((LinearEquiv.ofEq _ _ h2).trans
    (Finsupp.supportedEquivFinsupp {g | M.parity g = ε ∧ M.deg g = j}))

/-- When the reduced differential vanishes and the basis is finite, the dimension of the
cohomology in parity `ε` and degree `j` is the number of basis elements of that parity and
degree. -/
theorem finrank_cohomology_of_dBar_eq_zero (M : GradedFactorization ι n w) (h : M.dBar = 0)
    [Finite M.Gen] (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ (M.cohomology ε j) = Nat.card {g // M.parity g = ε ∧ M.deg g = j} := by
  classical
  let _ : Fintype {g // M.parity g = ε ∧ M.deg g = j} := Fintype.ofFinite _
  rw [LinearEquiv.finrank_eq (M.cohomologyEquivOfDBarEqZero h ε j), Module.finrank_finsupp_self,
    Nat.card_eq_fintype_card]

/-- If every cocycle of the reduced complex is a coboundary, the cohomology vanishes. -/
theorem subsingleton_cohomology (M : GradedFactorization ι n w)
    (h : LinearMap.ker M.dBar ≤ LinearMap.range M.dBar) (ε : ZMod 2) (j : ℤ) :
    Subsingleton (M.cohomology ε j) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := M.cohomologyClass_surjective ε j x
  obtain ⟨y, rfl⟩ := M.cohomologyClass_surjective ε j y
  rw [← sub_eq_zero, ← map_sub, cohomologyClass_eq_zero_iff]
  exact h (x - y).2.1

/-- If the differential takes the basis element `g` to `a` times the basis element `g'`, the
reduced differential takes `g` to the constant term of `a` times `g'`. -/
theorem dBar_single_of_d_basis (M : GradedFactorization ι n w) (g g' : M.Gen)
    (a : MvPolynomial ι ℚ) (h : M.d (M.basis g) = a • M.basis g') :
    M.dBar (Finsupp.single g 1) = MvPolynomial.constantCoeff a • Finsupp.single g' (1 : ℚ) := by
  classical
  ext k
  rw [dBar_single, h, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.smul_apply,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- The differential has no diagonal matrix entries, since it reverses parity. -/
theorem repr_d_basis_self (M : GradedFactorization ι n w) (g : M.Gen) :
    M.basis.repr (M.d (M.basis g)) g = 0 :=
  (M.d_graded g g).1 (fun h => absurd (left_eq_add.mp h) (by decide))

/-- In a factorization with exactly two basis elements `g₀ ≠ g₁`, the number of basis elements
of parity `ε` and degree `j`. -/
theorem card_gen_of_two (M : GradedFactorization ι n w) (g₀ g₁ : M.Gen) (hne : g₀ ≠ g₁)
    (hall : ∀ g, g = g₀ ∨ g = g₁) (ε : ZMod 2) (j : ℤ) :
    Nat.card {g // M.parity g = ε ∧ M.deg g = j}
      = (if M.parity g₀ = ε ∧ M.deg g₀ = j then 1 else 0)
        + (if M.parity g₁ = ε ∧ M.deg g₁ = j then 1 else 0) := by
  classical
  let _ : Fintype M.Gen := ⟨{g₀, g₁}, fun g => by
    rcases hall g with h | h <;> simp [h]⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  exact Finset.sum_pair hne

/-- In a factorization with exactly two basis elements `g₀ ≠ g₁` whose differential takes `g₀`
to `a` times `g₁` and `g₁` to `b` times `g₀`, with `a` and `b` without constant term, the
dimension of the cohomology in parity `ε` and degree `j` is the number of basis elements of that
parity and degree. -/
theorem finrank_cohomology_of_two (M : GradedFactorization ι n w) (g₀ g₁ : M.Gen) (hne : g₀ ≠ g₁)
    (hall : ∀ g, g = g₀ ∨ g = g₁) (a b : MvPolynomial ι ℚ)
    (h0 : M.d (M.basis g₀) = a • M.basis g₁) (h1 : M.d (M.basis g₁) = b • M.basis g₀)
    (ha : MvPolynomial.constantCoeff a = 0) (hb : MvPolynomial.constantCoeff b = 0)
    (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ (M.cohomology ε j)
      = (if M.parity g₀ = ε ∧ M.deg g₀ = j then 1 else 0)
        + (if M.parity g₁ = ε ∧ M.deg g₁ = j then 1 else 0) := by
  have hfin : Finite M.Gen := Finite.of_surjective (fun i : Bool => if i then g₀ else g₁)
    (fun g => by
      rcases hall g with h | h
      · exact ⟨true, by simp [h]⟩
      · exact ⟨false, by simp [h]⟩)
  have hd : M.dBar = 0 := by
    refine Finsupp.lhom_ext fun g r => ?_
    have e : Finsupp.single g r = r • Finsupp.single g (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul]
    rcases hall g with h | h
    · rw [h, dBar_single_of_d_basis M g₀ g₁ a h0, ha]
      simp
    · rw [h, dBar_single_of_d_basis M g₁ g₀ b h1, hb]
      simp
  rw [finrank_cohomology_of_dBar_eq_zero M hd, card_gen_of_two M g₀ g₁ hne hall]

/-- In a factorization with exactly two basis elements `g₀ ≠ g₁` whose differential takes `g₀`
to `a` times `g₁`, where `a` has a nonzero constant term, the cohomology vanishes. -/
theorem subsingleton_cohomology_of_two (M : GradedFactorization ι n w) (g₀ g₁ : M.Gen)
    (hne : g₀ ≠ g₁) (hall : ∀ g, g = g₀ ∨ g = g₁) (a : MvPolynomial ι ℚ)
    (h0 : M.d (M.basis g₀) = a • M.basis g₁) (ha : MvPolynomial.constantCoeff a ≠ 0)
    (ε : ZMod 2) (j : ℤ) : Subsingleton (M.cohomology ε j) := by
  classical
  apply subsingleton_cohomology
  have e0 := dBar_single_of_d_basis M g₀ g₁ a h0
  have e1 : M.dBar (Finsupp.single g₁ 1) g₁ = 0 := by
    rw [dBar_single, repr_d_basis_self, map_zero]
  have hx : ∀ x : M.Gen →₀ ℚ,
      x = x g₀ • Finsupp.single g₀ (1 : ℚ) + x g₁ • Finsupp.single g₁ (1 : ℚ) := by
    intro x
    ext g
    rcases hall g with h | h
    · simp [h, hne.symm]
    · simp [h, hne]
  intro x hxk
  have hk : M.dBar x g₁ = x g₀ * MvPolynomial.constantCoeff a := by
    conv_lhs => rw [hx x]
    rw [map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      e1, e0]
    simp
  have hx0 : x g₀ = 0 := by
    rw [LinearMap.mem_ker.mp hxk] at hk
    rcases mul_eq_zero.mp hk.symm with h | h
    · exact h
    · exact absurd h ha
  refine ⟨(x g₁ / MvPolynomial.constantCoeff a) • Finsupp.single g₀ (1 : ℚ), ?_⟩
  rw [map_smul, e0]
  conv_rhs => rw [hx x, hx0]
  rw [smul_smul, div_mul_cancel₀ _ ha]
  simp

section matching

variable (M : GradedFactorization ι n w) (A : Set M.Gen) (φ : M.Gen → M.Gen) (c : M.Gen → ℚ)

/-- The reduced differential on a multiple of a basis element. -/
theorem dBar_single_smul (g : M.Gen) (r : ℚ) :
    M.dBar (Finsupp.single g r) = r • M.dBar (Finsupp.single g 1) := by
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

variable {M A φ c}

/-- For a reduced differential that sends the basis elements in `A` to multiples of their
partners and the others to zero: the coordinate of `dBar x` at the partner of `a`. -/
theorem dBar_apply_partner (hφ : Set.InjOn φ A)
    (hA : ∀ a ∈ A, M.dBar (Finsupp.single a 1) = Finsupp.single (φ a) (c a))
    (hB : ∀ g ∉ A, M.dBar (Finsupp.single g 1) = 0) {a : M.Gen} (ha : a ∈ A)
    (x : M.Gen →₀ ℚ) : M.dBar x (φ a) = c a * x a := by
  classical
  have h : Finsupp.lapply (φ a) ∘ₗ M.dBar = c a • (Finsupp.lapply a : (M.Gen →₀ ℚ) →ₗ[ℚ] ℚ) := by
    refine Finsupp.lhom_ext fun g r => ?_
    simp only [LinearMap.comp_apply, Finsupp.lapply_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [dBar_single_smul]
    by_cases hg : g ∈ A
    · rw [hA g hg, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases hga : g = a
      · subst hga
        simp [mul_comm]
      · have : φ g ≠ φ a := fun e => hga (hφ hg ha e)
        simp [hga, this]
    · have hga : g ≠ a := fun e => hg (e ▸ ha)
      rw [hB g hg, smul_zero, Finsupp.zero_apply, Finsupp.single_apply, if_neg hga, mul_zero]
  exact LinearMap.congr_fun h x

/-- The coordinates of `dBar x` away from the partners vanish. -/
theorem dBar_apply_of_notMem_image
    (hA : ∀ a ∈ A, M.dBar (Finsupp.single a 1) = Finsupp.single (φ a) (c a))
    (hB : ∀ g ∉ A, M.dBar (Finsupp.single g 1) = 0) {g : M.Gen} (hg : g ∉ φ '' A)
    (x : M.Gen →₀ ℚ) : M.dBar x g = 0 := by
  classical
  have h : Finsupp.lapply g ∘ₗ M.dBar = (0 : (M.Gen →₀ ℚ) →ₗ[ℚ] ℚ) := by
    refine Finsupp.lhom_ext fun g' r => ?_
    simp only [LinearMap.comp_apply, Finsupp.lapply_apply, LinearMap.zero_apply]
    rw [dBar_single_smul]
    by_cases hg' : g' ∈ A
    · have : φ g' ≠ g := fun e => hg ⟨g', hg', e⟩
      rw [hA g' hg', Finsupp.smul_apply, Finsupp.single_apply, if_neg this, smul_zero]
    · rw [hB g' hg', smul_zero, Finsupp.zero_apply]
  exact LinearMap.congr_fun h x

/-- The kernel of such a reduced differential: the vectors without coordinates in `A`. -/
theorem mem_ker_dBar_iff (hφ : Set.InjOn φ A) (hc : ∀ a ∈ A, c a ≠ 0)
    (hA : ∀ a ∈ A, M.dBar (Finsupp.single a 1) = Finsupp.single (φ a) (c a))
    (hB : ∀ g ∉ A, M.dBar (Finsupp.single g 1) = 0) (x : M.Gen →₀ ℚ) :
    x ∈ LinearMap.ker M.dBar ↔ ∀ a ∈ A, x a = 0 := by
  constructor
  · intro hx a ha
    have h := dBar_apply_partner hφ hA hB ha x
    rw [LinearMap.mem_ker.1 hx, Finsupp.zero_apply] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (hc a ha)
  · intro hx
    rw [LinearMap.mem_ker, ← Finsupp.sum_single x, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun g hg => ?_
    by_cases hgA : g ∈ A
    · rw [hx g hgA, Finsupp.single_zero, map_zero]
    · rw [dBar_single_smul, hB g hgA, smul_zero]

/-- The image of such a reduced differential: the vectors with coordinates only at partners. -/
theorem mem_range_dBar_iff (hc : ∀ a ∈ A, c a ≠ 0)
    (hA : ∀ a ∈ A, M.dBar (Finsupp.single a 1) = Finsupp.single (φ a) (c a))
    (hB : ∀ g ∉ A, M.dBar (Finsupp.single g 1) = 0) (x : M.Gen →₀ ℚ) :
    x ∈ LinearMap.range M.dBar ↔ ∀ g ∉ φ '' A, x g = 0 := by
  constructor
  · rintro ⟨z, rfl⟩ g hg
    exact dBar_apply_of_notMem_image hA hB hg z
  · intro hx
    rw [← Finsupp.sum_single x, Finsupp.sum]
    refine Submodule.sum_mem _ fun g hg => ?_
    by_cases hgA : g ∈ φ '' A
    · obtain ⟨a, ha, rfl⟩ := hgA
      refine ⟨Finsupp.single a (x (φ a) / c a), ?_⟩
      rw [dBar_single_smul, hA a ha, Finsupp.smul_single, smul_eq_mul, div_mul_cancel₀ _ (hc a ha)]
    · rw [hx g hgA, Finsupp.single_zero]
      exact Submodule.zero_mem _

/-- The cohomology of a factorization whose reduced differential sends the basis elements in a
set `A` to nonzero multiples of pairwise different partners outside `A`, and all other basis
elements to zero: it has for a basis the basis elements of the given parity and degree that are
neither in `A` nor partners. -/
noncomputable def cohomologyEquivOfMatching (hφ : Set.InjOn φ A) (hc : ∀ a ∈ A, c a ≠ 0)
    (hA : ∀ a ∈ A, M.dBar (Finsupp.single a 1) = Finsupp.single (φ a) (c a))
    (hB : ∀ g ∉ A, M.dBar (Finsupp.single g 1) = 0) (ε : ZMod 2) (j : ℤ) :
    M.cohomology ε j ≃ₗ[ℚ]
      ({g // g ∉ A ∧ g ∉ φ '' A ∧ M.parity g = ε ∧ M.deg g = j} →₀ ℚ) := by
  classical
  let P : M.Gen → Prop := fun g => g ∉ A ∧ g ∉ φ '' A ∧ M.parity g = ε ∧ M.deg g = j
  let f : ↥(LinearMap.ker M.dBar ⊓ M.homogeneousPart ε j) →ₗ[ℚ] (Subtype P →₀ ℚ) :=
    (Finsupp.lsubtypeDomain (R := ℚ) (M := ℚ) {g | P g}) ∘ₗ Submodule.subtype _
  have hf : ∀ x, f x = Finsupp.subtypeDomain P x.1 := fun x => rfl
  have hsurj : Function.Surjective f := by
    intro y
    have hy : y.extendDomain ∈ LinearMap.ker M.dBar ⊓ M.homogeneousPart ε j := by
      refine Submodule.mem_inf.2 ⟨(mem_ker_dBar_iff hφ hc hA hB _).2 fun a ha => ?_, ?_⟩
      · by_contra h
        exact (Finsupp.support_extendDomain_subset y (Finsupp.mem_support_iff.2 h)).1 ha
      · rw [homogeneousPart, Finsupp.mem_supported]
        intro g hg
        exact (Finsupp.support_extendDomain_subset y hg).2.2
    exact ⟨⟨_, hy⟩, (hf _).trans (Finsupp.subtypeDomain_extendDomain y)⟩
  have hker : LinearMap.ker f
      = (LinearMap.range M.dBar).submoduleOf (LinearMap.ker M.dBar ⊓ M.homogeneousPart ε j) := by
    ext x
    rw [LinearMap.mem_ker, hf]
    show _ ↔ (x : M.Gen →₀ ℚ) ∈ LinearMap.range M.dBar
    rw [mem_range_dBar_iff hc hA hB]
    constructor
    · intro h g hg
      by_contra hne
      have hgA : g ∉ A := fun ha => hne ((mem_ker_dBar_iff hφ hc hA hB _).1 x.2.1 g ha)
      have hS : M.parity g = ε ∧ M.deg g = j :=
        (Finsupp.mem_supported ℚ _).1 x.2.2 (Finsupp.mem_support_iff.2 hne)
      have := DFunLike.congr_fun h ⟨g, hgA, hg, hS⟩
      exact hne this
    · intro h
      ext ⟨g, hg⟩
      exact h g hg.2.1
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)

end matching

/-- The cohomology of a factorization whose reduced differential pairs off the basis elements in
a set `A` with partners: its dimension is the number of basis elements of the given parity and
degree that are neither in `A` nor partners. -/
theorem finrank_cohomology_of_matching {M : GradedFactorization ι n w} {A : Set M.Gen}
    {φ : M.Gen → M.Gen} {c : M.Gen → ℚ} (hφ : Set.InjOn φ A) (hc : ∀ a ∈ A, c a ≠ 0)
    (hA : ∀ a ∈ A, M.dBar (Finsupp.single a 1) = Finsupp.single (φ a) (c a))
    (hB : ∀ g ∉ A, M.dBar (Finsupp.single g 1) = 0) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ (M.cohomology ε j)
      = Nat.card {g // g ∉ A ∧ g ∉ φ '' A ∧ M.parity g = ε ∧ M.deg g = j} := by
  rw [LinearEquiv.finrank_eq (cohomologyEquivOfMatching hφ hc hA hB ε j), Module.finrank,
    rank_finsupp_self, Nat.card]
  simp

/-- The matrix entries of the reduced differential of a factorization regarded over the
polynomial ring in the variables `κ`: the coefficients, at the monomials in the other variables,
of the matrix entries of the differential. -/
theorem dBar_restrict_single {κ : Type} (f : κ → ι) (hf : Function.Injective f)
    {w : MvPolynomial κ ℚ} (M : GradedFactorization ι n (MvPolynomial.rename f w)) (g g' : M.Gen)
    (m m' : {i // i ∉ Set.range f} →₀ ℕ) :
    (M.restrict f hf).dBar (Finsupp.single (g, m) 1) (g', m')
      = if m ≤ m' then MvPolynomial.coeff ((m' - m).mapDomain Subtype.val)
          (M.basis.repr (M.d (M.basis g)) g') else 0 := by
  refine (dBar_single (M.restrict f hf) (g, m) (g', m')).trans ?_
  show MvPolynomial.constantCoeff ((restrictBasis hf M.basis).repr
    (restrictLinearMap f M.d (restrictBasis hf M.basis (g, m))) (g', m')) = _
  rw [restrictBasis_repr_restrictLinearMap]
  split_ifs with h
  · rw [MvPolynomial.constantCoeff_eq, coeff_splitVariables, Finsupp.mapDomain_zero, add_zero]
  · exact map_zero _

/-- The number of elements with a property that at most one element has. -/
theorem natCard_subtype_eq_ite {α : Type} (P : α → Prop) [Decidable (∃ a, P a)]
    (h : ∀ a b, P a → P b → a = b) : Nat.card {a // P a} = if ∃ a, P a then 1 else 0 := by
  split_ifs with hex
  · obtain ⟨a, ha⟩ := hex
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun x y => Subtype.ext (h _ _ x.2 y.2)⟩, ⟨⟨a, ha⟩⟩⟩
  · have : IsEmpty {a // P a} := ⟨fun x => hex ⟨x.1, x.2⟩⟩
    exact Nat.card_of_isEmpty

/-- A factorization over the polynomial ring in one variable `x` with two basis elements, whose
differential takes the first to `c xᵏ` times the second, with `c ≠ 0`, and the second to zero,
regarded over the rational numbers: its cohomology has the basis `xⁱ` times the second basis
element, for `i < k`. -/
theorem finrank_cohomology_restrict_of_two {w : MvPolynomial Empty ℚ}
    (T : GradedFactorization Unit n (MvPolynomial.rename Empty.elim w))
    (hf : Function.Injective (Empty.elim : Empty → Unit)) (g₀ g₁ : T.Gen) (hne : g₀ ≠ g₁)
    (hall : ∀ g, g = g₀ ∨ g = g₁) (c : ℚ) (hc : c ≠ 0) (k : ℕ)
    (h0 : T.d (T.basis g₀) = (MvPolynomial.C c * MvPolynomial.X () ^ k) • T.basis g₁)
    (h1 : T.d (T.basis g₁) = 0) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((T.restrict Empty.elim hf).cohomology ε j)
      = if T.parity g₁ = ε ∧ ∃ i : ℕ, i < k ∧ j = T.deg g₁ + 2 * i then 1 else 0 := by
  classical
  let u : {i : Unit // i ∉ Set.range (Empty.elim : Empty → Unit)} := ⟨(), fun ⟨e, _⟩ => e.elim⟩
  have hu : ∀ m : {i : Unit // i ∉ Set.range (Empty.elim : Empty → Unit)} →₀ ℕ,
      m = Finsupp.single u (m u) := by
    intro m
    ext v
    have hv : v = u := Subtype.ext rfl
    rw [hv, Finsupp.single_eq_same]
  let A : Set (T.Gen × ({i : Unit // i ∉ Set.range (Empty.elim : Empty → Unit)} →₀ ℕ)) :=
    {x | x.1 = g₀}
  let φ : T.Gen × ({i : Unit // i ∉ Set.range (Empty.elim : Empty → Unit)} →₀ ℕ) →
      T.Gen × ({i : Unit // i ∉ Set.range (Empty.elim : Empty → Unit)} →₀ ℕ) :=
    fun x => (g₁, x.2 + Finsupp.single u k)
  have hφ : Set.InjOn φ A := by
    rintro ⟨g, m⟩ hx ⟨g', m'⟩ hy hxy
    have e1 : g = g' := (show g = g₀ from hx).trans (show g' = g₀ from hy).symm
    have e2 : m + Finsupp.single u k = m' + Finsupp.single u k := congrArg Prod.snd hxy
    rw [e1, add_right_cancel e2]
  have hA : ∀ x ∈ A, (T.restrict Empty.elim hf).dBar (Finsupp.single x 1)
      = Finsupp.single (φ x) c := by
    rintro ⟨g, m⟩ hx
    have hg : g = g₀ := hx
    subst hg
    refine Finsupp.ext ?_
    rintro ⟨g', m'⟩
    refine (dBar_restrict_single Empty.elim hf T g g' m m').trans ?_
    show _ = (Finsupp.single ((g₁, m + Finsupp.single u k) :
      T.Gen × ({i : Unit // i ∉ Set.range (Empty.elim : Empty → Unit)} →₀ ℕ)) c :
      T.Gen × ({i : Unit // i ∉ Set.range (Empty.elim : Empty → Unit)} →₀ ℕ) →₀ ℚ) (g', m')
    rw [h0, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply, Finsupp.single_apply]
    rw [hu m, hu m']
    by_cases hg' : g₁ = g'
    · subst hg'
      simp only [mul_one, if_true, Finsupp.single_le_single, ← Finsupp.single_tsub,
        Finsupp.mapDomain_single, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow,
        ← Finsupp.single_add, Prod.mk.injEq, true_and]
      generalize m u = e
      generalize m' u = e'
      have hv : (u : Unit) = () := rfl
      simp only [(Finsupp.single_injective u).eq_iff, hv, (Finsupp.single_injective ()).eq_iff]
      split_ifs with h1 h2 h3 h3 h3
      all_goals first | rfl | omega | simp
    · simp [hg']
  have hB : ∀ x ∉ A, (T.restrict Empty.elim hf).dBar (Finsupp.single x 1) = 0 := by
    rintro ⟨g, m⟩ hx
    have hg : g = g₁ := (hall g).resolve_left hx
    subst hg
    refine Finsupp.ext ?_
    rintro ⟨g', m'⟩
    refine (dBar_restrict_single Empty.elim hf T g g' m m').trans ?_
    rw [h1]
    simp only [map_zero, Finsupp.zero_apply, MvPolynomial.coeff_zero, ite_self]
    rfl
  have hdeg : ∀ m : {i : Unit // i ∉ Set.range (Empty.elim : Empty → Unit)} →₀ ℕ,
      Finsupp.degree m = m u := by
    intro m
    conv_lhs => rw [hu m]
    exact Finsupp.degree_single u (m u)
  rw [finrank_cohomology_of_matching hφ (fun _ _ => hc) hA hB ε j]
  show Nat.card {x : T.Gen × ({i : Unit // i ∉ Set.range (Empty.elim : Empty → Unit)} →₀ ℕ) //
    x ∉ A ∧ x ∉ φ '' A ∧ T.parity x.1 = ε ∧ T.deg x.1 + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ) = j} = _
  rw [natCard_subtype_eq_ite]
  · refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨⟨g, m⟩, hxA, hxφ, hp, hd⟩
      have hg : g = g₁ := (hall g).resolve_left hxA
      subst hg
      refine ⟨hp, m u, ?_, ?_⟩
      · by_contra hk
        refine hxφ ⟨(g₀, Finsupp.single u (m u - k)), rfl, ?_⟩
        show (g, Finsupp.single u (m u - k) + Finsupp.single u k) = (g, m)
        rw [← Finsupp.single_add, Nat.sub_add_cancel (not_lt.1 hk), ← hu m]
      · rw [← hd, hdeg]
    · rintro ⟨hp, i, hik, hj⟩
      refine ⟨(g₁, Finsupp.single u i), fun h => hne h.symm, ?_, hp, ?_⟩
      · rintro ⟨⟨g, m⟩, -, hy⟩
        have h2 : m + Finsupp.single u k = Finsupp.single u i := congrArg Prod.snd hy
        have h3 := DFunLike.congr_fun h2 u
        rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_same] at h3
        omega
      · rw [hdeg, Finsupp.single_eq_same, hj]
  · rintro ⟨g, m⟩ ⟨g', m'⟩ ⟨hxA, -, -, hd⟩ ⟨hyA, -, -, hd'⟩
    have hg : g = g₁ := (hall g).resolve_left hxA
    have hg' : g' = g₁ := (hall g').resolve_left hyA
    subst hg
    subst hg'
    rw [hdeg] at hd hd'
    have h4 : m u = m' u := by
      have : ((m u : ℕ) : ℤ) = m' u := by linarith
      exact_mod_cast this
    rw [hu m, hu m', h4]

/-- A factorization over a polynomial ring without variables whose differential kills the basis
elements, regarded over the rational numbers: the dimension of its cohomology in parity `ε` and
degree `j` is the number of basis elements of that parity and degree. -/
theorem finrank_cohomology_restrict_of_d_eq_zero {κ : Type} [IsEmpty ι] (f : κ → ι)
    (hf : Function.Injective f) {w : MvPolynomial κ ℚ}
    (T : GradedFactorization ι n (MvPolynomial.rename f w)) [Finite T.Gen]
    (hd : ∀ g, T.d (T.basis g) = 0) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((T.restrict f hf).cohomology ε j)
      = Nat.card {g : T.Gen // T.parity g = ε ∧ T.deg g = j} := by
  have hB : ∀ x : T.Gen × ({i : ι // i ∉ Set.range f} →₀ ℕ),
      (T.restrict f hf).dBar (Finsupp.single x 1) = 0 := by
    rintro ⟨g, m⟩
    refine Finsupp.ext ?_
    rintro ⟨g', m'⟩
    refine (dBar_restrict_single f hf T g g' m m').trans ?_
    rw [hd]
    simp only [map_zero, Finsupp.zero_apply, MvPolynomial.coeff_zero, ite_self]
    rfl
  have h0 : (T.restrict f hf).dBar = 0 := by
    refine Finsupp.lhom_ext fun x r => ?_
    have e : Finsupp.single x r = r • Finsupp.single x (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul]
    exact (congrArg (r • ·) (hB x)).trans (smul_zero r)
  have hfin : Finite (T.restrict f hf).Gen :=
    inferInstanceAs (Finite (T.Gen × ({i : ι // i ∉ Set.range f} →₀ ℕ)))
  rw [finrank_cohomology_of_dBar_eq_zero _ h0]
  have hm : ∀ m : {i : ι // i ∉ Set.range f} →₀ ℕ, m = 0 := fun m => Subsingleton.elim _ _
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.2.1, ?_⟩
      invFun := fun g => ⟨(g.1, 0), g.2.1, ?_⟩
      left_inv := ?_
      right_inv := fun g => rfl }
  · have h : T.deg x.1.1 + 2 * ((Finsupp.degree x.1.2 : ℕ) : ℤ) = j := x.2.2
    rw [hm x.1.2] at h
    simpa using h
  · show T.deg g.1
      + 2 * ((Finsupp.degree (0 : {i : ι // i ∉ Set.range f} →₀ ℕ) : ℕ) : ℤ) = j
    simp [g.2.2]
  · rintro ⟨⟨g, m⟩, h⟩
    refine Subtype.ext ?_
    show (g, (0 : {i : ι // i ∉ Set.range f} →₀ ℕ)) = (g, m)
    rw [hm m]

end GradedFactorization

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w₁ w₂ : MvPolynomial ι ℚ}

/-- The parity operator multiplies a basis element by the sign of its parity. -/
theorem sign_basis (M : GradedFactorization ι n w₁) (g : M.Gen) :
    M.sign (M.basis g) = paritySign (M.parity g) • M.basis g := by
  rw [sign, Module.Basis.constr_basis]

/-- The basis elements of a tensor product are the pure tensors of basis elements. -/
theorem tensor_basis (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂)
    (g : M.Gen) (h : N.Gen) :
    (M.tensor N).basis (g, h) = M.basis g ⊗ₜ[MvPolynomial ι ℚ] N.basis h :=
  Module.Basis.tensorProduct_apply M.basis N.basis g h

/-- The differential of a tensor product on a pure tensor of basis elements. -/
theorem tensor_d_basis (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂)
    (g : M.Gen) (h : N.Gen) :
    (M.tensor N).d ((M.tensor N).basis (g, h))
      = M.d (M.basis g) ⊗ₜ[MvPolynomial ι ℚ] N.basis h
        + paritySign (M.parity g) • (M.basis g ⊗ₜ[MvPolynomial ι ℚ] N.d (N.basis h)) := by
  have key : ∀ x : M.carrier ⊗[MvPolynomial ι ℚ] N.carrier,
      (M.tensor N).d x = TensorProduct.map M.d LinearMap.id x + TensorProduct.map M.sign N.d x :=
    fun _ => rfl
  rw [tensor_basis, key, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
    sign_basis, TensorProduct.smul_tmul']

/-- The differential of a tensor product on a pure tensor of basis elements, when the
differential of the first factor takes its basis element to a multiple of a basis element and the
differential of the second factor kills its basis element. -/
theorem tensor_d_basis_of_d_basis (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂)
    (g g' : M.Gen) (h : N.Gen) (a : MvPolynomial ι ℚ) (hM : M.d (M.basis g) = a • M.basis g')
    (hN : N.d (N.basis h) = 0) :
    (M.tensor N).d ((M.tensor N).basis (g, h)) = a • (M.tensor N).basis (g', h) := by
  rw [tensor_d_basis, hM, hN, TensorProduct.tmul_zero, smul_zero, add_zero, tensor_basis]
  exact (TensorProduct.smul_tmul' a (M.basis g') (N.basis h)).symm

end GradedFactorization

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- The potential of a graded factorization with a basis element has no constant term, so the
reduced differential squares to zero. -/
theorem dBar_dBar (M : GradedFactorization ι n w) (x : M.Gen →₀ ℚ) : M.dBar (M.dBar x) = 0 := by
  have key : M.dBar ∘ₗ M.dBar = 0 := by
    rw [dBar, ← reduce_comp]
    refine Finsupp.lhom_ext fun g r => ?_
    have e : M.basis.repr ((M.d ∘ₗ M.d) (M.basis g)) = Finsupp.single g w := by
      rw [LinearMap.comp_apply, M.d_sq, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
        smul_eq_mul, mul_one]
    have h := ((M.d_graded.comp M.d_graded) g g).2
    rw [e, Finsupp.single_eq_same] at h
    have hw : MvPolynomial.constantCoeff w = 0 :=
      constantCoeff_eq_zero_of_hasDegree h (by omega)
    rw [reduce, Finsupp.linearCombination_single, e, Finsupp.mapRange_single, hw,
      Finsupp.single_zero, smul_zero, LinearMap.zero_apply]
  exact LinearMap.congr_fun key x

/-- The multiplication of the coordinates of a vector by given numbers. -/
noncomputable def scale {G : Type} (c : G → ℚ) : (G →₀ ℚ) →ₗ[ℚ] (G →₀ ℚ) where
  toFun x := Finsupp.onFinset x.support (fun g => c g * x g) fun g hg => by
    rw [Finsupp.mem_support_iff]
    intro h0
    exact hg (by rw [h0, mul_zero])
  map_add' x y := by
    ext g
    simp [mul_add]
  map_smul' r x := by
    ext g
    simp [mul_left_comm]

/-- The coordinates of a vector after multiplication by given numbers. -/
theorem scale_apply {G : Type} (c : G → ℚ) (x : G →₀ ℚ) (g : G) : scale c x g = c g * x g :=
  rfl

section weights

variable (M : GradedFactorization ι n w) (h : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier)
  (W : M.Gen → ℚ)
  (hW : ∀ g, M.d (h (M.basis g)) + h (M.d (M.basis g))
    = (MvPolynomial.C (W g) : MvPolynomial ι ℚ) • M.basis g)

include hW in
/-- If `d h + h d` multiplies every basis element `g` by a number `W g`, the reduced maps satisfy
the same relation. -/
theorem dBar_reduce_add_reduce_dBar (x : M.Gen →₀ ℚ) :
    M.dBar (reduce M.basis M.basis h x) + reduce M.basis M.basis h (M.dBar x) = scale W x := by
  have key : M.dBar ∘ₗ reduce M.basis M.basis h + reduce M.basis M.basis h ∘ₗ M.dBar
      = scale W := by
    classical
    rw [dBar, ← reduce_comp, ← reduce_comp, ← reduce_add]
    refine Finsupp.lhom_ext fun g r => ?_
    ext g'
    have e : M.basis.repr ((M.d ∘ₗ h + h ∘ₗ M.d) (M.basis g))
        = Finsupp.single g (MvPolynomial.C (W g)) := by
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hW, map_smul,
        Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [reduce, Finsupp.linearCombination_single, e, Finsupp.mapRange_single,
      MvPolynomial.constantCoeff_C, Finsupp.smul_apply, scale_apply, Finsupp.single_apply,
      Finsupp.single_apply, smul_eq_mul]
    split_ifs with hg
    · rw [hg, mul_comm]
    · rw [mul_zero, mul_zero]
  exact LinearMap.congr_fun key x

include hW in
/-- The reduced differential commutes with the multiplication by the numbers `W g`. -/
theorem scale_dBar (x : M.Gen →₀ ℚ) : scale W (M.dBar x) = M.dBar (scale W x) := by
  rw [← dBar_reduce_add_reduce_dBar M h W hW x, ← dBar_reduce_add_reduce_dBar M h W hW (M.dBar x),
    map_add, dBar_dBar, dBar_dBar, map_zero, zero_add, add_zero]

/-- A vector whose coordinates vanish where `W` vanishes is the multiple by `W` of a vector. -/
theorem scale_scale_inv (x : M.Gen →₀ ℚ) (hx : ∀ g, W g = 0 → x g = 0) :
    scale W (scale (fun g => (W g)⁻¹) x) = x := by
  ext g
  rw [scale_apply, scale_apply]
  by_cases hg : W g = 0
  · rw [hx g hg, hg, mul_zero, mul_zero]
  · rw [← mul_assoc, mul_inv_cancel₀ hg, one_mul]

include hW in
/-- A cocycle whose coordinates vanish where `W` vanishes is a coboundary. -/
theorem mem_range_dBar_of_scale (x : M.Gen →₀ ℚ) (hx : ∀ g, W g = 0 → x g = 0)
    (hd : M.dBar x = 0) : x ∈ LinearMap.range M.dBar := by
  have hx' : ∀ g, W g = 0 → scale (fun g => (W g)⁻¹) x g = 0 := fun g hg => by
    rw [scale_apply, hx g hg, mul_zero]
  have h1 : M.dBar (scale (fun g => (W g)⁻¹) x) = 0 := by
    ext g
    have e1 : scale W (M.dBar (scale (fun g => (W g)⁻¹) x)) g = 0 := by
      rw [scale_dBar M h W hW, scale_scale_inv M W x hx, hd]
      rfl
    have e2 : M.dBar (scale (fun g => (W g)⁻¹) x) g
        = W g * M.dBar (scale (fun g => (W g)⁻¹) (scale (fun g => (W g)⁻¹) x)) g := by
      rw [← scale_apply, scale_dBar M h W hW, scale_scale_inv M W _ hx']
    rw [scale_apply] at e1
    rcases mul_eq_zero.1 e1 with hg | hg
    · rw [e2, hg, zero_mul]
      rfl
    · exact hg
  refine ⟨reduce M.basis M.basis h (scale (fun g => (W g)⁻¹) x), ?_⟩
  have h2 := dBar_reduce_add_reduce_dBar M h W hW (scale (fun g => (W g)⁻¹) x)
  rw [h1, map_zero, add_zero, scale_scale_inv M W x hx] at h2
  exact h2

/-- The reduced differential vanishes on the vectors supported where `W` vanishes, if the
differential kills the basis elements there. -/
theorem dBar_eq_zero_of_support (h0 : ∀ g, W g = 0 → M.d (M.basis g) = 0) (y : M.Gen →₀ ℚ)
    (hy : ∀ g, y g ≠ 0 → W g = 0) : M.dBar y = 0 := by
  have hd0 : ∀ g, W g = 0 → M.dBar (Finsupp.single g 1) = 0 := fun g hg => by
    ext g'
    rw [dBar_single, h0 g hg, map_zero, Finsupp.zero_apply, map_zero]
    rfl
  rw [← Finsupp.sum_single y, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun g hg => ?_
  rw [dBar_single_smul, hd0 g (hy g (Finsupp.mem_support_iff.1 hg)), smul_zero]

include hW in
/-- A coboundary has zero coordinates where `W` vanishes, if the differential kills the basis
elements there. -/
theorem dBar_apply_eq_zero (h0 : ∀ g, W g = 0 → M.d (M.basis g) = 0) (y : M.Gen →₀ ℚ)
    (g : M.Gen) (hg : W g = 0) : M.dBar y g = 0 := by
  classical
  have e : y = y.filter (fun g => W g = 0) + y.filter (fun g => ¬ W g = 0) :=
    (Finsupp.filter_add_filter_not y _).symm
  have h1 : M.dBar (y.filter (fun g => W g = 0)) = 0 :=
    dBar_eq_zero_of_support M W h0 _ fun g' hg' => by
      by_contra hne
      exact hg' (Finsupp.filter_apply_neg _ _ hne)
  have h2 : ∀ g', W g' = 0 → y.filter (fun g => ¬ W g = 0) g' = 0 := fun g' hg' =>
    Finsupp.filter_apply_neg _ _ (not_not.2 hg')
  rw [e, map_add, h1, zero_add, ← scale_scale_inv M W _ h2, ← scale_dBar M h W hW, scale_apply,
    hg, zero_mul]

include hW in
/-- The cohomology of a factorization with a map `h` for which `d h + h d` multiplies every basis
element `g` by a number `W g`, the differential killing the basis elements with `W g = 0`: it
has for a basis the basis elements of the given parity and degree with `W g = 0`. -/
noncomputable def cohomologyEquivOfScale (h0 : ∀ g, W g = 0 → M.d (M.basis g) = 0) (ε : ZMod 2)
    (j : ℤ) :
    M.cohomology ε j ≃ₗ[ℚ] ({g // W g = 0 ∧ M.parity g = ε ∧ M.deg g = j} →₀ ℚ) := by
  classical
  let P : M.Gen → Prop := fun g => W g = 0 ∧ M.parity g = ε ∧ M.deg g = j
  let f : ↥(LinearMap.ker M.dBar ⊓ M.homogeneousPart ε j) →ₗ[ℚ] (Subtype P →₀ ℚ) :=
    (Finsupp.lsubtypeDomain (R := ℚ) (M := ℚ) {g | P g}) ∘ₗ Submodule.subtype _
  have hf : ∀ x, f x = Finsupp.subtypeDomain P x.1 := fun x => rfl
  have hsurj : Function.Surjective f := by
    intro y
    have hy : y.extendDomain ∈ LinearMap.ker M.dBar ⊓ M.homogeneousPart ε j := by
      refine Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 (dBar_eq_zero_of_support M W h0 _
        fun g hg => ?_), ?_⟩
      · exact (Finsupp.support_extendDomain_subset y (Finsupp.mem_support_iff.2 hg)).1
      · rw [homogeneousPart, Finsupp.mem_supported]
        intro g hg
        exact (Finsupp.support_extendDomain_subset y hg).2
    exact ⟨⟨_, hy⟩, (hf _).trans (Finsupp.subtypeDomain_extendDomain y)⟩
  have hker : LinearMap.ker f
      = (LinearMap.range M.dBar).submoduleOf (LinearMap.ker M.dBar ⊓ M.homogeneousPart ε j) := by
    ext x
    rw [LinearMap.mem_ker, hf]
    show _ ↔ (x : M.Gen →₀ ℚ) ∈ LinearMap.range M.dBar
    constructor
    · intro hx
      refine mem_range_dBar_of_scale M h W hW _ (fun g hg => ?_) (LinearMap.mem_ker.1 x.2.1)
      by_contra hne
      have hS : M.parity g = ε ∧ M.deg g = j :=
        (Finsupp.mem_supported ℚ _).1 x.2.2 (Finsupp.mem_support_iff.2 hne)
      exact hne (DFunLike.congr_fun hx ⟨g, hg, hS⟩)
    · rintro ⟨y, hy⟩
      ext ⟨g, hg⟩
      show (x : M.Gen →₀ ℚ) g = 0
      rw [← hy]
      exact dBar_apply_eq_zero M h W hW h0 y g hg.1
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)

include hW in
/-- The dimension of the cohomology of a factorization with a map `h` for which `d h + h d`
multiplies every basis element `g` by a number `W g`, the differential killing the basis
elements with `W g = 0`: the number of basis elements of the given parity and degree with
`W g = 0`, if there are finitely many. -/
theorem finite_and_finrank_cohomology_of_scale (h0 : ∀ g, W g = 0 → M.d (M.basis g) = 0)
    (ε : ZMod 2) (j : ℤ) [Finite {g // W g = 0 ∧ M.parity g = ε ∧ M.deg g = j}] :
    Module.Finite ℚ (M.cohomology ε j) ∧
      Module.finrank ℚ (M.cohomology ε j)
        = Nat.card {g // W g = 0 ∧ M.parity g = ε ∧ M.deg g = j} := by
  refine ⟨Module.Finite.equiv (cohomologyEquivOfScale M h W hW h0 ε j).symm, ?_⟩
  rw [LinearEquiv.finrank_eq (cohomologyEquivOfScale M h W hW h0 ε j), Module.finrank,
    rank_finsupp_self, Nat.card]
  simp

end weights

end GradedFactorization

variable {ι κ : Type}

/-- When there are no variables `κ`, the monomials in the split form are the monomials. -/
theorem splitVariables_symm_monomial [IsEmpty κ] (f : κ → ι) (hf : Function.Injective f)
    (m : {i // i ∉ Set.range f} →₀ ℕ) :
    (splitVariables f hf).symm (MvPolynomial.monomial m 1)
      = MvPolynomial.monomial (m.mapDomain Subtype.val) 1 := by
  classical
  rw [AlgEquiv.symm_apply_eq]
  refine MvPolynomial.ext _ _ fun m' => MvPolynomial.ext _ _ fun a => ?_
  have ha : a = 0 := Subsingleton.elim _ _
  rw [coeff_splitVariables, ha, Finsupp.mapDomain_zero, add_zero, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial]
  by_cases h : m = m'
  · rw [if_pos h, if_pos (by rw [h]), MvPolynomial.coeff_one, if_pos rfl]
  · rw [if_neg h, if_neg fun e => h (Finsupp.mapDomain_injective Subtype.val_injective e),
      MvPolynomial.coeff_zero]

/-- The Euler vector field of one variable on a monomial. -/
theorem X_mul_pderiv_monomial (a : ι) (s : ι →₀ ℕ) :
    (MvPolynomial.X a : MvPolynomial ι ℚ) * MvPolynomial.pderiv a (MvPolynomial.monomial s 1)
      = (s a : MvPolynomial ι ℚ) * MvPolynomial.monomial s 1 := by
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, one_mul]
  rcases Nat.eq_zero_or_pos (s a) with h | h
  · rw [h, Nat.cast_zero, map_zero, Nat.cast_zero, zero_mul]
  · have hs : Finsupp.single a 1 + (s - Finsupp.single a 1) = s :=
      add_tsub_cancel_of_le (Finsupp.single_le_iff.2 h)
    rw [hs, ← map_natCast (MvPolynomial.C : ℚ →+* MvPolynomial ι ℚ), MvPolynomial.C_mul_monomial,
      mul_one]

section single

open CategoryTheory

variable {V : Type 1} [Category V] [Preadditive V] [Limits.HasZeroObject V]
  (F : V ⥤ ModuleCat ℚ) [F.Additive] (X : V)

/-- The homology in degree `0` of the image, under an additive functor to rational vector spaces,
of a complex concentrated in degree `0`. -/
theorem nonempty_homology_zero_map_single :
    Nonempty ((((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((HomologicalComplex.single V (ComplexShape.up ℤ) 0).obj X)).homology 0 : ModuleCat ℚ)
        ≃ₗ[ℚ] (F.obj X : ModuleCat ℚ)) :=
  ⟨((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℤ) 0).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app X) ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (F.obj X)).toLinearEquiv⟩

/-- The image, under an additive functor to rational vector spaces, of a complex concentrated in
degree `0` has no homology in the other degrees. -/
theorem subsingleton_homology_map_single (i : ℤ) (hi : i ≠ 0) :
    Subsingleton (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((HomologicalComplex.single V (ComplexShape.up ℤ) 0).obj X)).homology i : ModuleCat ℚ) := by
  have h1 : Limits.IsZero (((HomologicalComplex.single (ModuleCat ℚ) (ComplexShape.up ℤ) 0).obj
      (F.obj X)).homology i) :=
    (HomologicalComplex.exactAt_single_obj (ComplexShape.up ℤ) 0 (F.obj X) i hi).isZero_homology
  have h2 := Limits.IsZero.of_iso h1
    ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℤ) i).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app X))
  exact ModuleCat.subsingleton_of_isZero h2

end single

section zeroDifferential

open CategoryTheory

variable {ι κ : Type} [IsEmpty ι] (f : κ → ι) (hf : Function.Injective f) {n : ℕ}
  {w : MvPolynomial κ ℚ} {w₀ : MvPolynomial ι ℚ} (h : w₀ = MvPolynomial.rename f w)
  (C : GradedFactorization ι n w₀) [Finite C.Gen] (hd : ∀ g, C.d (C.basis g) = 0)
  (ε : ZMod 2) (j : ℤ)

include hd in
/-- A complex of graded factorizations that consists of a factorization with zero differential
over a polynomial ring without variables, placed in cohomological degree `0`: the cohomology of
the resulting complex of graded rational vector spaces, in the parity `ε` and the degree `j`, is
finite-dimensional; it vanishes away from cohomological degree `0`, and in degree `0` its
dimension is the number of basis elements of parity `ε` and degree `j`. -/
theorem finite_and_finrank_homology_map_single (K : CochainComplex (GradedFactorization κ n w) ℤ)
    (hK : K = ((ofEqFunctor h ⋙ restrictFunctor f hf n w).mapHomologicalComplex _).obj
      ((HomologicalComplex.single (GradedFactorization ι n w₀) _ 0).obj C))
    (L : CochainComplex (ModuleCat ℚ) ℤ)
    (hL : L = ((cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((toHmfAll κ n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (i : ℤ) :
    Module.Finite ℚ (L.homology i) ∧
    Module.finrank ℚ (L.homology i)
      = if i = 0 then Nat.card {g : C.Gen // C.parity g = ε ∧ C.deg g = j} else 0 := by
  subst hK
  have hK : L = ((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
          cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single (GradedFactorization ι n w₀) (ComplexShape.up ℤ) 0).obj
          C) := hL
  clear hL
  subst hK
  by_cases hi : i = 0
  · subst hi
    obtain ⟨e⟩ := nonempty_homology_zero_map_single
      (ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙ cohomologyFunctor ε j) C
    have hfin' : Finite (C.ofEq h).Gen := inferInstanceAs (Finite C.Gen)
    have hfin : Finite ((C.ofEq h).restrict f hf).Gen :=
      inferInstanceAs (Finite (C.Gen × ({i : ι // i ∉ Set.range f} →₀ ℕ)))
    have hF : Module.Finite ℚ (((C.ofEq h).restrict f hf).cohomology ε j) := inferInstance
    have e' : ((((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
        cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((HomologicalComplex.single (GradedFactorization ι n w₀) (ComplexShape.up ℤ) 0).obj
        C)).homology 0 : ModuleCat ℚ) ≃ₗ[ℚ] ((C.ofEq h).restrict f hf).cohomology ε j := e
    refine ⟨Module.Finite.equiv e'.symm, ?_⟩
    rw [if_pos rfl]
    refine (LinearEquiv.finrank_eq e').trans ?_
    exact GradedFactorization.finrank_cohomology_restrict_of_d_eq_zero f hf (C.ofEq h) hd ε j
  · have hs := subsingleton_homology_map_single
      (ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙ cohomologyFunctor ε j) C i hi
    exact ⟨inferInstance, by rw [if_neg hi]; exact Module.finrank_zero_of_subsingleton⟩

end zeroDifferential

section twoTerm

open CategoryTheory

/-- A complex of rational vector spaces whose terms next to the degree `i` are zero has the term
of degree `i` for homology in that degree. -/
theorem nonempty_homology_linearEquiv_of_isZero (K : CochainComplex (ModuleCat ℚ) ℤ) (i : ℤ)
    (hprev : Limits.IsZero (K.X (i - 1))) (hnext : Limits.IsZero (K.X (i + 1))) :
    Nonempty (K.homology i ≃ₗ[ℚ] K.X i) := by
  have hf : (K.sc i).f = 0 := by
    apply Limits.IsZero.eq_of_src
    show Limits.IsZero (K.X ((ComplexShape.up ℤ).prev i))
    rw [CochainComplex.prev]
    exact hprev
  have hg : (K.sc i).g = 0 := by
    apply Limits.IsZero.eq_of_tgt
    show Limits.IsZero (K.X ((ComplexShape.up ℤ).next i))
    rw [CochainComplex.next]
    exact hnext
  exact ⟨((ShortComplex.HomologyData.ofZeros (K.sc i) hf hg).left.homologyIso).toLinearEquiv⟩

/-- A complex of rational vector spaces has no homology in a degree in which its term is zero. -/
theorem subsingleton_homology_of_isZero (K : CochainComplex (ModuleCat ℚ) ℤ) (i : ℤ)
    (h : Limits.IsZero (K.X i)) : Subsingleton (K.homology i) := by
  have h1 : Limits.IsZero (K.homology i) :=
    (ShortComplex.exact_iff_isZero_homology _).1 ((K.sc i).exact_of_isZero_X₂ h)
  exact ModuleCat.subsingleton_of_isZero h1

variable {ι κ : Type} (f : κ → ι) (hf : Function.Injective f) {n : ℕ}
  {w : MvPolynomial κ ℚ} {w₀ : MvPolynomial ι ℚ} (h : w₀ = MvPolynomial.rename f w)

/-- A factorization whose identity is homotopic to zero, regarded over fewer variables, has no
cohomology. -/
theorem isZero_cohomologyFunctor_obj_of_homotopic (X : GradedFactorization ι n w₀)
    (hX : GradedFactorization.Homotopic (𝟙 X) 0) (ε : ZMod 2) (j : ℤ) :
    Limits.IsZero ((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
      cohomologyFunctor ε j).obj X) := by
  obtain ⟨hh, hgr, e⟩ := hX
  have h1 : GradedFactorization.Homotopic (𝟙 (X.ofEq h)) 0 := ⟨hh, hgr, e⟩
  have h2 := GradedFactorization.Homotopic.restrict f hf h1
  have h3 : (toHmfAll κ n w).map (𝟙 ((X.ofEq h).restrict f hf)) = (toHmfAll κ n w).map 0 :=
    (toHmfAll_map_eq_iff _ _).mpr h2
  have h4 : Limits.IsZero ((toHmfAll κ n w).obj ((X.ofEq h).restrict f hf)) := by
    rw [Limits.IsZero.iff_id_eq_zero, ← (toHmfAll κ n w).map_id, h3, Functor.map_zero]
  exact Functor.map_isZero (cohomologyFunctor ε j) h4

variable {X₀ X₁ : GradedFactorization ι n w₀} (φ : X₀ ⟶ X₁) {i₀ i₁ : ℤ}
  (hrel : (ComplexShape.up ℤ).Rel i₀ i₁) (ε : ZMod 2) (j : ℤ)

/-- A complex of two graded factorizations, the first of which has its identity homotopic to
zero, regarded over fewer variables: the cohomology of the resulting complex of graded rational
vector spaces, in the parity `ε` and the degree `j`, is the cohomology of the second
factorization, in the cohomological degree of that factorization. -/
theorem finite_and_finrank_homology_map_double_of_homotopic_left
    (h₀ : GradedFactorization.Homotopic (𝟙 X₀) 0)
    [Module.Finite ℚ (((X₁.ofEq h).restrict f hf).cohomology ε j)]
    (K : CochainComplex (GradedFactorization κ n w) ℤ)
    (hK : K = ((ofEqFunctor h ⋙ restrictFunctor f hf n w).mapHomologicalComplex _).obj
      (HomologicalComplex.double φ hrel))
    (L : CochainComplex (ModuleCat ℚ) ℤ)
    (hL : L = ((cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((toHmfAll κ n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (i : ℤ) :
    Module.Finite ℚ (L.homology i) ∧
    Module.finrank ℚ (L.homology i)
      = if i = i₁ then Module.finrank ℚ (((X₁.ofEq h).restrict f hf).cohomology ε j) else 0 := by
  subst hK
  have hK : L = ((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
      cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.double φ hrel) := hL
  clear hL
  subst hK
  have h01 : i₀ + 1 = i₁ := hrel
  have hne : i₀ ≠ i₁ := by omega
  have hZ0 := isZero_cohomologyFunctor_obj_of_homotopic f hf h X₀ h₀ ε j
  have hX0 : Limits.IsZero ((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
      cohomologyFunctor ε j).obj ((HomologicalComplex.double φ hrel).X i₀)) :=
    Limits.IsZero.of_iso hZ0 ((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
      cohomologyFunctor ε j).mapIso (HomologicalComplex.doubleXIso₀ φ hrel))
  have hXk : ∀ k : ℤ, k ≠ i₀ → k ≠ i₁ →
      Limits.IsZero ((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
        cohomologyFunctor ε j).obj ((HomologicalComplex.double φ hrel).X k)) := fun k hk0 hk1 =>
    Functor.map_isZero _ (HomologicalComplex.isZero_double_X φ hrel k hk0 hk1)
  by_cases hi : i = i₁
  · subst hi
    obtain ⟨e⟩ := nonempty_homology_linearEquiv_of_isZero
      (((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
        cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (HomologicalComplex.double φ hrel)) i
      (by rw [show i - 1 = i₀ by omega]; exact hX0) (hXk _ (by omega) (by omega))
    have e' : ((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
        cohomologyFunctor ε j).obj ((HomologicalComplex.double φ hrel).X i) : ModuleCat ℚ)
        ≃ₗ[ℚ] ((X₁.ofEq h).restrict f hf).cohomology ε j :=
      ((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
        cohomologyFunctor ε j).mapIso (HomologicalComplex.doubleXIso₁ φ hrel hne)).toLinearEquiv
    refine ⟨Module.Finite.equiv (e.trans e').symm, ?_⟩
    rw [if_pos rfl]
    exact LinearEquiv.finrank_eq (e.trans e')
  · have hs : Subsingleton ((((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
        cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (HomologicalComplex.double φ hrel)).homology i) := by
      apply subsingleton_homology_of_isZero
      by_cases hi0 : i = i₀
      · subst hi0
        exact hX0
      · exact hXk i hi0 hi
    exact ⟨inferInstance, by rw [if_neg hi]; exact Module.finrank_zero_of_subsingleton⟩

/-- A complex of two graded factorizations, the second of which has its identity homotopic to
zero, regarded over fewer variables: the cohomology of the resulting complex of graded rational
vector spaces, in the parity `ε` and the degree `j`, is the cohomology of the first
factorization, in the cohomological degree of that factorization. -/
theorem finite_and_finrank_homology_map_double_of_homotopic_right
    (h₁ : GradedFactorization.Homotopic (𝟙 X₁) 0)
    [Module.Finite ℚ (((X₀.ofEq h).restrict f hf).cohomology ε j)]
    (K : CochainComplex (GradedFactorization κ n w) ℤ)
    (hK : K = ((ofEqFunctor h ⋙ restrictFunctor f hf n w).mapHomologicalComplex _).obj
      (HomologicalComplex.double φ hrel))
    (L : CochainComplex (ModuleCat ℚ) ℤ)
    (hL : L = ((cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((toHmfAll κ n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (i : ℤ) :
    Module.Finite ℚ (L.homology i) ∧
    Module.finrank ℚ (L.homology i)
      = if i = i₀ then Module.finrank ℚ (((X₀.ofEq h).restrict f hf).cohomology ε j) else 0 := by
  subst hK
  have hK : L = ((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
      cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.double φ hrel) := hL
  clear hL
  subst hK
  have h01 : i₀ + 1 = i₁ := hrel
  have hne : i₀ ≠ i₁ := by omega
  have hZ1 := isZero_cohomologyFunctor_obj_of_homotopic f hf h X₁ h₁ ε j
  have hX1 : Limits.IsZero ((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
      cohomologyFunctor ε j).obj ((HomologicalComplex.double φ hrel).X i₁)) :=
    Limits.IsZero.of_iso hZ1 ((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
      cohomologyFunctor ε j).mapIso (HomologicalComplex.doubleXIso₁ φ hrel hne))
  have hXk : ∀ k : ℤ, k ≠ i₀ → k ≠ i₁ →
      Limits.IsZero ((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
        cohomologyFunctor ε j).obj ((HomologicalComplex.double φ hrel).X k)) := fun k hk0 hk1 =>
    Functor.map_isZero _ (HomologicalComplex.isZero_double_X φ hrel k hk0 hk1)
  by_cases hi : i = i₀
  · subst hi
    obtain ⟨e⟩ := nonempty_homology_linearEquiv_of_isZero
      (((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
        cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (HomologicalComplex.double φ hrel)) i
      (hXk _ (by omega) (by omega)) (by rw [h01]; exact hX1)
    have e' : ((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
        cohomologyFunctor ε j).obj ((HomologicalComplex.double φ hrel).X i) : ModuleCat ℚ)
        ≃ₗ[ℚ] ((X₀.ofEq h).restrict f hf).cohomology ε j :=
      ((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
        cohomologyFunctor ε j).mapIso (HomologicalComplex.doubleXIso₀ φ hrel)).toLinearEquiv
    refine ⟨Module.Finite.equiv (e.trans e').symm, ?_⟩
    rw [if_pos rfl]
    exact LinearEquiv.finrank_eq (e.trans e')
  · have hs : Subsingleton ((((ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
        cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (HomologicalComplex.double φ hrel)).homology i) := by
      apply subsingleton_homology_of_isZero
      by_cases hi1 : i = i₁
      · subst hi1
        exact hX1
      · exact hXk i hi hi1
    exact ⟨inferInstance, by rw [if_neg hi]; exact Module.finrank_zero_of_subsingleton⟩

/-- The statement `finite_and_finrank_homology_map_double_of_homotopic_left` for a complex given
together with its potential, as a pair which is equal to a complex of two factorizations; `r` is
the dimension of the cohomology of the second factorization. -/
theorem finite_and_finrank_homology_of_eq_double_left
    (P : Σ W : MvPolynomial ι ℚ, CochainComplex (GradedFactorization ι n W) ℤ)
    (hP : P = ⟨w₀, HomologicalComplex.double φ hrel⟩) (hw : P.1 = MvPolynomial.rename f w)
    (h₀ : GradedFactorization.Homotopic (𝟙 X₀) 0) (r : ℕ)
    (hr : ∀ h' : w₀ = MvPolynomial.rename f w,
      Module.Finite ℚ (((X₁.ofEq h').restrict f hf).cohomology ε j) ∧
      Module.finrank ℚ (((X₁.ofEq h').restrict f hf).cohomology ε j) = r)
    (K : CochainComplex (GradedFactorization κ n w) ℤ)
    (hK : K = ((ofEqFunctor hw ⋙ restrictFunctor f hf n w).mapHomologicalComplex _).obj P.2)
    (L : CochainComplex (ModuleCat ℚ) ℤ)
    (hL : L = ((cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((toHmfAll κ n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (i : ℤ) :
    Module.Finite ℚ (L.homology i) ∧
    Module.finrank ℚ (L.homology i) = if i = i₁ then r else 0 := by
  subst hP
  have hfin := (hr hw).1
  have key := finite_and_finrank_homology_map_double_of_homotopic_left f hf hw φ hrel ε j h₀
    K hK L hL i
  rw [(hr hw).2] at key
  exact key

/-- The statement `finite_and_finrank_homology_map_double_of_homotopic_right` for a complex given
together with its potential, as a pair which is equal to a complex of two factorizations; `r` is
the dimension of the cohomology of the first factorization. -/
theorem finite_and_finrank_homology_of_eq_double_right
    (P : Σ W : MvPolynomial ι ℚ, CochainComplex (GradedFactorization ι n W) ℤ)
    (hP : P = ⟨w₀, HomologicalComplex.double φ hrel⟩) (hw : P.1 = MvPolynomial.rename f w)
    (h₁ : GradedFactorization.Homotopic (𝟙 X₁) 0) (r : ℕ)
    (hr : ∀ h' : w₀ = MvPolynomial.rename f w,
      Module.Finite ℚ (((X₀.ofEq h').restrict f hf).cohomology ε j) ∧
      Module.finrank ℚ (((X₀.ofEq h').restrict f hf).cohomology ε j) = r)
    (K : CochainComplex (GradedFactorization κ n w) ℤ)
    (hK : K = ((ofEqFunctor hw ⋙ restrictFunctor f hf n w).mapHomologicalComplex _).obj P.2)
    (L : CochainComplex (ModuleCat ℚ) ℤ)
    (hL : L = ((cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((toHmfAll κ n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (i : ℤ) :
    Module.Finite ℚ (L.homology i) ∧
    Module.finrank ℚ (L.homology i) = if i = i₀ then r else 0 := by
  subst hP
  have hfin := (hr hw).1
  have key := finite_and_finrank_homology_map_double_of_homotopic_right f hf hw φ hrel ε j h₁
    K hK L hL i
  rw [(hr hw).2] at key
  exact key

end twoTerm

end MatrixFactorization
