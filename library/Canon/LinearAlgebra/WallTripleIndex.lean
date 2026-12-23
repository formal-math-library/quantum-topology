/-
Wall's triple index of three isotropic subspaces.
-/
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.Real.Basic

/-!
# Wall's triple index

Let `ω` be a bilinear form on a real vector space `W` and let `A`, `B`, `C` be subspaces of `W`
on each of which `ω` vanishes.  The quotient `U = (A ∩ (B + C)) / ((A ∩ B) + (A ∩ C))` carries a
bilinear form `ψ` with `ψ([a], [a']) = ω(a, b')` whenever `a' + b' + c' = 0` with `b'` in `B` and
`c'` in `C`, and Wall's triple index `σ(A, B, C)` is the signature of `ψ`.

The form `ψ` is built from the solutions of `a + b + c = 0`: on them `(a, b), (a', b') ↦ ω(a, b')`
is a bilinear form, every class of `U` is the class `[a]` of a solution, and the form does not
see the solutions with `[a] = 0`.

## Main definitions

* `LinearMap.BilinForm.WallQuotient A B C`: the quotient `U`.
* `LinearMap.BilinForm.wallSolutions A B C`: the pairs `(a, b)` with `a ∈ A`, `b ∈ B` and
  `a + b ∈ C`.
* `LinearMap.BilinForm.wallClass A B C`: the linear map `(a, b) ↦ [a]` from the solutions to `U`.
* `LinearMap.BilinForm.wallForm ω hA hB hC`: the form `ψ` on `U`.
* `LinearMap.BilinForm.wallTripleIndex ω hA hB hC`: Wall's triple index, an integer.
-/

noncomputable section

namespace LinearMap.BilinForm

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The quotient `U = (A ∩ (B + C)) / ((A ∩ B) + (A ∩ C))` attached to three subspaces `A`, `B`,
`C` of `W`. -/
abbrev WallQuotient (A B C : Submodule ℝ W) : Type _ :=
  ↥(A ⊓ (B ⊔ C)) ⧸ ((A ⊓ B) ⊔ (A ⊓ C)).submoduleOf (A ⊓ (B ⊔ C))

/-- The solutions of `a + b + c = 0` with `a ∈ A`, `b ∈ B` and `c ∈ C`: the subspace of `W × W`
of the pairs `(a, b)` with `a ∈ A`, `b ∈ B` and `a + b ∈ C`, the third vector being
`c = -(a + b)`. -/
def wallSolutions (A B C : Submodule ℝ W) : Submodule ℝ (W × W) :=
  A.prod B ⊓ C.comap (LinearMap.fst ℝ W W + LinearMap.snd ℝ W W)

theorem mem_wallSolutions {A B C : Submodule ℝ W} {p : W × W} :
    p ∈ wallSolutions A B C ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 ∈ C := by
  simp [wallSolutions, and_assoc]

/-- The first vector of a solution `(a, b)` lies in `A ∩ (B + C)`. -/
theorem fst_mem_of_mem_wallSolutions {A B C : Submodule ℝ W} {p : W × W}
    (hp : p ∈ wallSolutions A B C) : p.1 ∈ A ⊓ (B ⊔ C) := by
  obtain ⟨ha, hb, hc⟩ := mem_wallSolutions.1 hp
  refine ⟨ha, ?_⟩
  have h : p.1 = -p.2 + (p.1 + p.2) := by abel
  rw [h]
  exact Submodule.add_mem_sup (B.neg_mem hb) hc

/-- The linear map sending a solution `(a, b)` of `a + b + c = 0` to the class `[a]` in
`U = (A ∩ (B + C)) / ((A ∩ B) + (A ∩ C))`. -/
def wallClass (A B C : Submodule ℝ W) : wallSolutions A B C →ₗ[ℝ] WallQuotient A B C :=
  Submodule.mkQ _ ∘ₗ ((LinearMap.fst ℝ W W).domRestrict (wallSolutions A B C)).codRestrict
    (A ⊓ (B ⊔ C)) fun p => fst_mem_of_mem_wallSolutions p.2

theorem wallClass_apply {A B C : Submodule ℝ W} (p : wallSolutions A B C) :
    wallClass A B C p =
      Submodule.Quotient.mk ⟨(p : W × W).1, fst_mem_of_mem_wallSolutions p.2⟩ :=
  rfl

/-- Every class of `U` is the class `[a]` of a solution `(a, b)`. -/
theorem wallClass_surjective (A B C : Submodule ℝ W) : Function.Surjective (wallClass A B C) := by
  intro u
  induction u using Submodule.Quotient.induction_on with
  | H x =>
    obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.1 x.2.2
    refine ⟨⟨((x : W), -b), mem_wallSolutions.2 ⟨x.2.1, B.neg_mem hb, ?_⟩⟩, rfl⟩
    rw [← hbc]
    simpa using hc

/-- A solution `(a, b)` has class `[a] = 0` exactly when `a` lies in `(A ∩ B) + (A ∩ C)`. -/
theorem wallClass_eq_zero_iff {A B C : Submodule ℝ W} (p : wallSolutions A B C) :
    wallClass A B C p = 0 ↔ (p : W × W).1 ∈ (A ⊓ B) ⊔ (A ⊓ C) := by
  rw [wallClass_apply, Submodule.Quotient.mk_eq_zero]
  rfl

/-- The bilinear form `(a, b), (a', b') ↦ ω(a, b')` on the solutions of `a + b + c = 0`. -/
def wallSolutionForm (ω : LinearMap.BilinForm ℝ W) (A B C : Submodule ℝ W) :
    LinearMap.BilinForm ℝ (wallSolutions A B C) :=
  ω.compl₁₂ ((LinearMap.fst ℝ W W).domRestrict (wallSolutions A B C))
    ((LinearMap.snd ℝ W W).domRestrict (wallSolutions A B C))

theorem wallSolutionForm_apply (ω : LinearMap.BilinForm ℝ W) {A B C : Submodule ℝ W}
    (p q : wallSolutions A B C) :
    wallSolutionForm ω A B C p q = ω (p : W × W).1 (q : W × W).2 :=
  rfl

variable {ω : LinearMap.BilinForm ℝ W} {A B C : Submodule ℝ W}

/-- If `A`, `B`, `C` are isotropic, the form `ω(a, b')` vanishes when `[a] = 0`. -/
theorem wallSolutionForm_eq_zero_left (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0)
    {p : wallSolutions A B C} (hp : wallClass A B C p = 0) (q : wallSolutions A B C) :
    wallSolutionForm ω A B C p q = 0 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 ((wallClass_eq_zero_iff p).1 hp)
  obtain ⟨hqa, hqb, hqc⟩ := mem_wallSolutions.1 q.2
  have h₁ := hB x hx.2 _ hqb
  have h₂ := hC y hy.2 _ hqc
  have h₃ := hA y hy.1 _ hqa
  rw [map_add] at h₂
  rw [wallSolutionForm_apply, ← hxy, map_add, LinearMap.add_apply]
  linarith

/-- If `A`, `B`, `C` are isotropic, the form `ω(a, b')` vanishes when `[a'] = 0`. -/
theorem wallSolutionForm_eq_zero_right (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0)
    (p : wallSolutions A B C) {q : wallSolutions A B C} (hq : wallClass A B C q = 0) :
    wallSolutionForm ω A B C p q = 0 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 ((wallClass_eq_zero_iff q).1 hq)
  obtain ⟨hpa, hpb, hpc⟩ := mem_wallSolutions.1 p.2
  obtain ⟨hqa, hqb, hqc⟩ := mem_wallSolutions.1 q.2
  have e₁ := hC _ hpc _ hqc
  have e₂ := hC _ hpc y hy.2
  have e₃ := hA _ hpa x hx.1
  have e₅ := hB _ hpb x hx.2
  have e₆ := hB _ hpb _ hqb
  rw [← hxy] at e₁
  simp only [map_add, LinearMap.add_apply] at e₁ e₂
  rw [wallSolutionForm_apply]
  linarith

/-- The form `ψ` on `U = (A ∩ (B + C)) / ((A ∩ B) + (A ∩ C))` attached to three subspaces `A`,
`B`, `C` that are isotropic for the bilinear form `ω`: it is given by `ψ([a], [a']) = ω(a, b')`
for solutions `(a, b)` and `(a', b')` of `a + b + c = 0`. -/
def wallForm (ω : LinearMap.BilinForm ℝ W) {A B C : Submodule ℝ W}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0) (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) : LinearMap.BilinForm ℝ (WallQuotient A B C) :=
  ((wallSolutionForm ω A B C).liftQ₂ (LinearMap.ker (wallClass A B C))
    (LinearMap.ker (wallClass A B C))
    (fun _ hp => LinearMap.ext fun q => wallSolutionForm_eq_zero_left hA hB hC hp q)
    (fun _ hq => LinearMap.ext fun p => wallSolutionForm_eq_zero_right hA hB hC p hq)).compl₁₂
    ((wallClass A B C).quotKerEquivOfSurjective (wallClass_surjective A B C)).symm.toLinearMap
    ((wallClass A B C).quotKerEquivOfSurjective (wallClass_surjective A B C)).symm.toLinearMap

/-- The value of `ψ` on the classes of two solutions: `ψ([a], [a']) = ω(a, b')`. -/
@[simp]
theorem wallForm_wallClass (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0) (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) (p q : wallSolutions A B C) :
    wallForm ω hA hB hC (wallClass A B C p) (wallClass A B C q) =
      ω (p : W × W).1 (q : W × W).2 := by
  simp only [wallForm, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply]
  exact LinearMap.liftQ₂_mk _ _ _ _

/-- **Wall's triple index** `σ(A, B, C)` of three subspaces `A`, `B`, `C` of a real vector space
`W` that are isotropic for a bilinear form `ω` on `W`, that is, `ω` vanishes on `A × A`, on
`B × B` and on `C × C`.

On the quotient `U = (A ∩ (B + C)) / ((A ∩ B) + (A ∩ C))` there is the bilinear form `ψ` with
`ψ([a], [a']) = ω(a, b')`, where `a` and `a'` lie in `A ∩ (B + C)` and `b'` in `B`, `c'` in `C`
are chosen with `a' + b' + c' = 0`; it is symmetric when `ω` is antisymmetric.  The triple index
is the signature of `ψ`: the largest dimension of a subspace of `U` on which `ψ` is positive
definite minus the largest dimension of a subspace on which it is negative definite, which is
the number of positive minus the number of negative diagonal entries of a diagonalisation.

See more: standard textbooks
Convention: antisymmetry of `ω` is not assumed, and the signature is that of the quadratic form `u ↦ ψ(u, u)`, Mathlib's `sigPos - sigNeg`; it is zero when `U` has infinite dimension. -/
def wallTripleIndex (ω : LinearMap.BilinForm ℝ W) {A B C : Submodule ℝ W}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0) (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) : ℤ :=
  (sigPos (wallForm ω hA hB hC).toQuadraticMap : ℤ) -
    (sigNeg (wallForm ω hA hB hC).toQuadraticMap : ℤ)

end LinearMap.BilinForm
