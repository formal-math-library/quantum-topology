import Canon.Lemmas.Subfactor.InnerProductBimodule
import Canon.Subfactor.EvenPartAlgebra
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# The inner product of the bimodule of an inclusion

Let `N` be a subalgebra, closed under the involution, of a complex algebra `B` with an
involution. Then `N` is an algebra with an involution, definite when that of `B` is. If
`E : B → N` is a map of right modules over `N` that commutes with the involution (so that it is a
map of bimodules), and `b` is a finite family of elements of `B` with
`x = ∑ b j * E ((b j)⋆ * x)` for all `x`, then
`⟨x, y⟩ = E (x⋆ * y)` is an inner product with values in `N` on the `N`-`N`-bimodule `B`, with
the frame `b`. For a subfactor `N ≤ M` of finite index this is the inner product of the bimodule
`M` given by the conditional expectation and a Pimsner–Popa basis.

The involution of a subalgebra is given as a definition and its properties as theorems, not as
instances.

## Main definitions and results

* `Subfactor.starRingOfStarMem N hN`: the involution of a subalgebra closed under the involution.
* `Subfactor.starModule_of_starMem`, `Subfactor.isStarDefinite_of_starMem`: it is conjugate
  linear, and definite when that of the algebra is.
* `Subfactor.exists_bimodForm_inclusionBimodule`: the inner product `E (x⋆ * y)`.
* `Subfactor.isStarDefinite_continuousLinearMap`: the adjoint of bounded operators on a Hilbert
  space is definite.
-/

open CategoryTheory TensorProduct MulOpposite

universe u

namespace Subfactor

section Star

variable {B : Type u} [Ring B] [Algebra ℂ B] [StarRing B] (N : Subalgebra ℂ B)
  (hN : ∀ a ∈ N, star a ∈ N)

/-- The involution of a subalgebra that is closed under the involution of the algebra: the
restriction of the involution of the algebra. -/
abbrev starRingOfStarMem : StarRing N where
  star a := ⟨star (a : B), hN _ a.2⟩
  star_involutive a := Subtype.ext (star_star (a : B))
  star_mul a b := Subtype.ext (star_mul (a : B) (b : B))
  star_add a b := Subtype.ext (star_add (a : B) (b : B))

/-- The involution of a subalgebra is the restriction of the involution of the algebra. -/
theorem coe_star_of_starMem (a : N) :
    (((starRingOfStarMem N hN).star a : N) : B) = star (a : B) :=
  rfl

/-- The involution of a subalgebra closed under a conjugate linear involution is conjugate
linear. -/
theorem starModule_of_starMem [StarModule ℂ B] :
    @StarModule ℂ N _ (starRingOfStarMem N hN).toStar _ :=
  letI := starRingOfStarMem N hN
  ⟨fun c a => Subtype.ext (star_smul c (a : B))⟩

/-- The involution of a subalgebra closed under a definite involution is definite. -/
theorem isStarDefinite_of_starMem [IsStarDefinite B] :
    @IsStarDefinite N _ (starRingOfStarMem N hN).toStar :=
  letI := starRingOfStarMem N hN
  ⟨fun {ι} _ a h i => Subtype.ext (IsStarDefinite.eq_zero_of_sum_star_mul_self
    (fun i => (a i : B)) (by
      have h' := congrArg Subtype.val h
      rw [AddSubmonoidClass.coe_finsetSum] at h'
      exact h') i)⟩

variable {E : B →ₗ[ℂ] B} (hEN : ∀ x, E x ∈ N) (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)
  (hEstar : ∀ x, E (star x) = star (E x))
  {ι : Type} [Fintype ι] (b : ι → B) (hb : ∀ x, ∑ j, b j * E (star (b j) * x) = x)

include hEN hEr hEstar hb in
/-- **The inner product of the bimodule of an inclusion.** Let `N` be a subalgebra of `B` closed
under the involution, `E : B → N` a map of right modules over `N` that commutes with the involution,
and `b` a finite family with `x = ∑ b j * E ((b j)⋆ * x)` for all `x`. Then the
`N`-`N`-bimodule `B` carries the inner product `⟨x, y⟩ = E (x⋆ * y)` with values in `N`, and `b`
is a frame for it. -/
theorem exists_bimodForm_inclusionBimodule :
    letI := starRingOfStarMem N hN
    ∃ φ : BimodPairing (inclusionBimodule N).toModuleCat, ∀ x y : B,
      ((φ (inclusionBimodule.equiv N x) (inclusionBimodule.equiv N y) : N) : B) =
        E (star x * y) := by
  let _ := starRingOfStarMem N hN
  refine ⟨.mk
    (toFun := fun x y => ⟨E (star ((inclusionBimodule.equiv N).symm x) *
      (inclusionBimodule.equiv N).symm y), hEN _⟩)
    (map_add_right' := fun x y z => Subtype.ext ?_)
    (map_rsmul_right' := fun x y a => Subtype.ext ?_)
    (star_apply' := fun x y => Subtype.ext ?_)
    (map_lsmul_left' := fun a x y => Subtype.ext ?_)
    (exists_frame' := ⟨ι, inferInstance, fun j => inclusionBimodule.equiv N (b j), fun x => ?_⟩),
    fun x y => ?_⟩
  · simp [mul_add]
  · show E (star ((inclusionBimodule.equiv N).symm x) *
        (inclusionBimodule.equiv N).symm (((1 : N) ⊗ₜ[ℂ] op a) • y)) =
      E (star ((inclusionBimodule.equiv N).symm x) * (inclusionBimodule.equiv N).symm y) * (a : B)
    rw [inclusionBimodule.equiv_symm_smul, ← hEr _ a.2]
    simp [mul_assoc]
  · show star (E (star ((inclusionBimodule.equiv N).symm x) *
        (inclusionBimodule.equiv N).symm y)) =
      E (star ((inclusionBimodule.equiv N).symm y) * (inclusionBimodule.equiv N).symm x)
    rw [← hEstar, star_mul, star_star]
  · show E (star ((inclusionBimodule.equiv N).symm ((a ⊗ₜ[ℂ] (1 : Nᵐᵒᵖ)) • x)) *
        (inclusionBimodule.equiv N).symm y) =
      E (star ((inclusionBimodule.equiv N).symm x) *
        (inclusionBimodule.equiv N).symm ((star a ⊗ₜ[ℂ] (1 : Nᵐᵒᵖ)) • y))
    rw [inclusionBimodule.equiv_symm_smul, inclusionBimodule.equiv_symm_smul]
    simp [mul_assoc, coe_star_of_starMem]
  · obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv N).surjective x
    have h : ∀ j, ((1 : N) ⊗ₜ[ℂ] op (⟨E (star ((inclusionBimodule.equiv N).symm
        (inclusionBimodule.equiv N (b j))) * (inclusionBimodule.equiv N).symm
        (inclusionBimodule.equiv N m)), hEN _⟩ : N)) • inclusionBimodule.equiv N (b j) =
        inclusionBimodule.equiv N (b j * E (star (b j) * m)) := fun j => by
      rw [inclusionBimodule.smul_equiv]
      simp
    show ∑ j, ((1 : N) ⊗ₜ[ℂ] op (⟨E (star ((inclusionBimodule.equiv N).symm
        (inclusionBimodule.equiv N (b j))) * (inclusionBimodule.equiv N).symm
        (inclusionBimodule.equiv N m)), hEN _⟩ : N)) • inclusionBimodule.equiv N (b j) =
      inclusionBimodule.equiv N m
    rw [Finset.sum_congr rfl fun j _ => h j, ← map_sum, hb]
  · show E (star ((inclusionBimodule.equiv N).symm (inclusionBimodule.equiv N x)) *
      (inclusionBimodule.equiv N).symm (inclusionBimodule.equiv N y)) = E (star x * y)
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

include hEN hEr hEstar hb in
/-- Under the hypotheses of `Subfactor.exists_bimodForm_inclusionBimodule`, the bimodule of the
inclusion has an inner product with a finite frame. -/
theorem nonempty_bimodForm_inclusionBimodule :
    letI := starRingOfStarMem N hN
    Nonempty (BimodPairing (inclusionBimodule N).toModuleCat) :=
  letI := starRingOfStarMem N hN
  (exists_bimodForm_inclusionBimodule N hN hEN hEr hEstar b hb).nonempty

end Star

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The adjoint of bounded operators on a Hilbert space is definite: if `∑ (a i)⋆ (a i) = 0` then
every `a i` vanishes, since `∑ ‖a i v‖² = ⟨v, ∑ (a i)⋆ (a i) v⟩` for every vector `v`. -/
theorem isStarDefinite_continuousLinearMap : IsStarDefinite (H →L[ℂ] H) := by
  refine ⟨fun {ι} _ a h i => ?_⟩
  ext v
  have h1 : ∑ j, ‖a j v‖ ^ 2 = 0 := by
    have h2 : inner ℂ v ((∑ j, star (a j) * a j) v) = ((∑ j, ‖a j v‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_apply, inner_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [h, zero_apply, inner_zero_right] at h2
    exact_mod_cast h2.symm
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖a j v‖)).1 h1 i
    (Finset.mem_univ i)
  simpa using h3

/-- In the algebra of a von Neumann algebra `M` with the adjoint as involution, the elements
that lie in a von Neumann algebra `N` form a subalgebra closed under the involution. -/
theorem star_mem_comap (N M : VonNeumannAlgebra H) :
    letI := starRingOfStarMem M.toSubalgebra (fun _ ha => star_mem (s := M) ha)
    ∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
      star a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra :=
  fun a ha => star_mem (s := N) (show (a : H →L[ℂ] H) ∈ N from ha)

end Operators

end Subfactor
