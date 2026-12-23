import Canon.MatrixFactorization.Cohomology
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The graded homotopy category of factorizations with finite-dimensional cohomology

For a polynomial ring `ℚ[x_i : i ∈ ι]` whose variables have degrees `wt i`, and a potential `w`,
the category `hmf_w` of Khovanov and Rozansky, *Matrix factorizations and link homology*,
section 5, has for objects the graded factorizations of `w` with finite-dimensional cohomology
and for morphisms the homomorphisms of degree `0` modulo homotopy, a homotopy having degree
`-(n + 1)`.

The homomorphisms and the homotopy category of `Canon.MatrixFactorization.Basic` are those for
variables of degree `2`. Here the variables have any degrees, so the graded factorizations get a
second name, `Weighted`, under which they carry the category structure for these degrees.

## Main definitions

* `MatrixFactorization.Weighted.cohomology`: the cohomology of a graded factorization, that of
  its reduction modulo the variables.
* `MatrixFactorization.hmf`: the category `hmf_w`.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι : Type}

/-- The graded factorizations of `w` over `ℚ[x_i : i ∈ ι]`, the variable `x_i` of degree `wt i`,
under a second name: the objects of the category whose morphisms are the homomorphisms of
degree `0` for these degrees of the variables. -/
def Weighted (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ) : Type 1 :=
  GradedFactorization ι n w wt

namespace Weighted

variable {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}

/-- A graded factorization as an object of the category `Weighted`. -/
def of (M : GradedFactorization ι n w wt) : Weighted ι n w wt :=
  M

/-- The graded factorization that an object of the category `Weighted` is. -/
def fac (M : Weighted ι n w wt) : GradedFactorization ι n w wt :=
  M

/-- The homomorphisms `M → N` of graded factorizations, the variable `x_i` of degree `wt i`, as a
subgroup of the linear maps `M⁰ ⊕ M¹ → N⁰ ⊕ N¹`: those that take `M⁰` to `N⁰` and `M¹` to `N¹`,
have degree `0` and commute with the differentials. -/
def homs (M N : Weighted ι n w wt) :
    AddSubgroup (M.fac.carrier →ₗ[MvPolynomial ι ℚ] N.fac.carrier) where
  carrier := {f | IsGradedMap M.fac.basis M.fac.parity M.fac.deg N.fac.basis N.fac.parity
    N.fac.deg f 0 0 wt ∧ f ∘ₗ M.fac.d = N.fac.d ∘ₗ f}
  add_mem' hf hg := ⟨hf.1.add hg.1, by rw [LinearMap.add_comp, LinearMap.comp_add, hf.2, hg.2]⟩
  zero_mem' := ⟨IsGradedMap.zero 0 0, by simp⟩
  neg_mem' hf := ⟨hf.1.neg, by rw [LinearMap.neg_comp, LinearMap.comp_neg, hf.2]⟩

noncomputable instance : Category (Weighted ι n w wt) where
  Hom M N := homs M N
  id M := ⟨LinearMap.id, IsGradedMap.id, rfl⟩
  comp f g := ⟨g.1 ∘ₗ f.1, by simpa using f.2.1.comp g.2.1, by
    rw [LinearMap.comp_assoc, f.2.2, ← LinearMap.comp_assoc, g.2.2, LinearMap.comp_assoc]⟩

noncomputable instance : Preadditive (Weighted ι n w wt) where
  homGroup M N := inferInstanceAs (AddCommGroup (homs M N))
  add_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (LinearMap.add_comp _ _ _)

/-- Two homomorphisms `f, g : M → N` of graded factorizations are homotopic: `f - g = h d + d h`
for a linear map `h` that takes `M⁰` to `N¹` and `M¹` to `N⁰` and has degree `-(n + 1)`. -/
def Homotopic {M N : Weighted ι n w wt} (f g : M ⟶ N) : Prop :=
  ∃ h : M.fac.carrier →ₗ[MvPolynomial ι ℚ] N.fac.carrier,
    IsGradedMap M.fac.basis M.fac.parity M.fac.deg N.fac.basis N.fac.parity N.fac.deg h 1
        (-(n + 1)) wt ∧
      f.1 - g.1 = h ∘ₗ M.fac.d + N.fac.d ∘ₗ h

/-- Sums of homotopic homomorphisms are homotopic. -/
theorem Homotopic.add {M N : Weighted ι n w wt} {f f' g g' : M ⟶ N} (h : Homotopic f f')
    (h' : Homotopic g g') : Homotopic (f + g) (f' + g') := by
  obtain ⟨h, hh, e⟩ := h
  obtain ⟨h', hh', e'⟩ := h'
  refine ⟨h + h', hh.add hh', ?_⟩
  rw [LinearMap.add_comp, LinearMap.comp_add, add_add_add_comm, ← e, ← e']
  show (f.1 + g.1) - (f'.1 + g'.1) = _
  abel

/-- The homotopy relation on the homomorphisms of graded factorizations of `w`, the variable
`x_i` of degree `wt i`. -/
def homotopyRel (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ) :
    HomRel (Weighted ι n w wt) :=
  fun _ _ f g => Homotopic f g

instance : Congruence (homotopyRel ι n w wt) where
  equivalence := by
    refine ⟨fun f => ⟨0, IsGradedMap.zero _ _, by simp⟩, ?_, ?_⟩
    · rintro f g ⟨h, hh, e⟩
      refine ⟨-h, hh.neg, ?_⟩
      rw [LinearMap.neg_comp, LinearMap.comp_neg, ← neg_add, ← e, neg_sub]
    · rintro f g k ⟨h, hh, e⟩ ⟨h', hh', e'⟩
      refine ⟨h + h', hh.add hh', ?_⟩
      rw [LinearMap.add_comp, LinearMap.comp_add, add_add_add_comm, ← e, ← e',
        sub_add_sub_cancel]
  comp_left := by
    rintro L M N k f g ⟨h, hh, e⟩
    refine ⟨h ∘ₗ k.1, by simpa using k.2.1.comp hh, ?_⟩
    show f.1 ∘ₗ k.1 - g.1 ∘ₗ k.1 = _
    rw [← LinearMap.sub_comp, e, LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
      LinearMap.comp_assoc, k.2.2]
  comp_right := by
    rintro L M N f g k ⟨h, hh, e⟩
    refine ⟨k.1 ∘ₗ h, by simpa using hh.comp k.2.1, ?_⟩
    show k.1 ∘ₗ f.1 - k.1 ∘ₗ g.1 = _
    rw [← LinearMap.comp_sub, e, LinearMap.comp_add, ← LinearMap.comp_assoc,
      ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, k.2.2]

/-- The homotopy category of all graded factorizations of `w`, the variable `x_i` of degree
`wt i`: the morphisms are the homomorphisms of degree `0` modulo homotopy. -/
abbrev HomotopyCategory (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ) : Type 1 :=
  CategoryTheory.Quotient (homotopyRel ι n w wt)

noncomputable instance : Preadditive (HomotopyCategory ι n w wt) :=
  CategoryTheory.Quotient.preadditive (homotopyRel ι n w wt)
    (fun _ _ _ _ _ _ h h' => Homotopic.add h h')

/-- The differential that `d` induces on `M / 𝔪M`, for the ideal `𝔪` of the variables: `M / 𝔪M`
is the rational vector space with the basis elements of `M` for a basis, and the matrix of the
induced differential consists of the constant terms of the matrix of `d`. -/
noncomputable def dBar (M : Weighted ι n w wt) : (M.fac.Gen →₀ ℚ) →ₗ[ℚ] (M.fac.Gen →₀ ℚ) :=
  reduce M.fac.basis M.fac.basis M.fac.d

/-- The cohomology of a graded factorization `M`: that of the 2-periodic complex `M / 𝔪M` of
rational vector spaces, the cocycles of the induced differential modulo its coboundaries. -/
abbrev cohomology (M : Weighted ι n w wt) : Type :=
  ↥(LinearMap.ker M.dBar) ⧸ (LinearMap.range M.dBar).submoduleOf (LinearMap.ker M.dBar)

/-- The graded factorizations with finite-dimensional cohomology, as a property of the objects
of the homotopy category. -/
def finiteCohomology (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ) :
    ObjectProperty (HomotopyCategory ι n w wt) :=
  fun M => FiniteDimensional ℚ M.as.cohomology

end Weighted

/-- The category `hmf_w` of the potential `w` in the polynomial ring `ℚ[x_i : i ∈ ι]`, the
variable `x_i` of degree `wt i`. Its objects are the graded factorizations of `w` whose
cohomology is finite-dimensional over `ℚ`. Its morphisms are the homomorphisms of graded
factorizations, which have degree `0` and commute with the differentials, modulo homotopy: `f`
and `g` are homotopic when `f - g = h d + d h` for a map `h` of degree `-(n + 1)`.

See more: khovanov-rozansky-matrix-factorizations-i p.45
See more: khovanov-rozansky-matrix-factorizations-i p.81
Convention: the degrees `wt i` may be any integers, where the source takes positive ones, and `w` any polynomial; a nonzero graded factorization exists only when `w` is homogeneous of degree `2 (n + 1)`. The cohomology is that of the reduction modulo the variables. -/
abbrev hmf (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ) : Type 1 :=
  (Weighted.finiteCohomology ι n w wt).FullSubcategory

end MatrixFactorization
