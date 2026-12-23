import Canon.LinearAlgebraicGroup.Basic
import Canon.MatrixFactorization.Equivariant.Forms
import Mathlib.RingTheory.Adjoin.FG

/-!
# Affine algebraic monoids given by their regular functions

An algebra of functions on a monoid makes it an affine algebraic monoid if the monoid is an affine
algebraic set with these regular functions and the product is regular.

## Main definitions

* `MatrixFactorization.IsAlgebraicMonoid R`: the functions `R` make a monoid algebraic.

## Main results

* `MatrixFactorization.isAlgebraicMonoid_of_finite`: a finite monoid is algebraic.
* `MatrixFactorization.isAlgebraicMonoid_regularFunctions`: `GL n` is algebraic.
-/

open Matrix LinearAlgebraicGroup

namespace MatrixFactorization

/-- The functions `R` make the monoid `M` an affine algebraic monoid: the product is regular, the
functions are finitely generated, and evaluation is a bijection from the elements onto the
characters of `R`. -/
def IsAlgebraicMonoid {M : Type*} [Monoid M] (R : Subalgebra ℂ (M → ℂ)) : Prop :=
  (∀ a ∈ R, (fun p : M × M => a (p.1 * p.2)) ∈ prodRing R R) ∧ R.FG ∧
    Function.Bijective fun g => (Pi.evalAlgHom ℂ (fun _ : M => ℂ) g).comp R.val

/-- The functions `R` make the group `G` an affine algebraic group: its inversion is regular too. -/
def IsAlgebraicGroup {G : Type*} [Group G] (R : Subalgebra ℂ (G → ℂ)) : Prop :=
  IsAlgebraicMonoid R ∧ ∀ a ∈ R, (fun g => a g⁻¹) ∈ R

/-- A finite monoid with all functions is algebraic. -/
theorem isAlgebraicMonoid_of_finite {M : Type*} [Monoid M] [Finite M] :
    IsAlgebraicMonoid (⊤ : Subalgebra ℂ (M → ℂ)) := by
  classical
  have := Fintype.ofFinite M
  let e (g : M) : (⊤ : Subalgebra ℂ (M → ℂ)) := ⟨Pi.single g 1, trivial⟩
  refine ⟨fun a _ => ?_, Subalgebra.fg_of_noetherian _, fun g g' h => ?_, fun χ => ?_⟩
  · convert Subalgebra.sum_mem (prodRing ⊤ ⊤) (t := Finset.univ) fun (g : M) _ =>
      mul_mem (fst_mem_prodRing (R' := ⊤) (a := Pi.single g 1) Algebra.mem_top)
        (snd_mem_prodRing (R := ⊤) (b := fun h => a (g * h)) Algebra.mem_top) using 1
    funext p
    simp [Finset.sum_apply, Pi.single_apply]
  · have h1 : (Pi.single g 1 : M → ℂ) g = (Pi.single g 1 : M → ℂ) g' := DFunLike.congr_fun h (e g)
    by_contra hne
    simp [Ne.symm hne] at h1
  · have h (g : M) (a : (⊤ : Subalgebra ℂ (M → ℂ))) : χ a * χ (e g) = a.1 g * χ (e g) := by
      rw [← map_mul, ← smul_eq_mul (a.1 g), ← map_smul]
      refine congrArg χ (Subtype.ext (funext fun x => ?_))
      by_cases hx : x = g <;> simp [e, hx]
    have h1 : ∑ g, e g = 1 := Subtype.ext (funext fun x => by
      simp [e, Finset.sum_apply, Pi.single_apply])
    obtain ⟨g, hg⟩ : ∃ g, χ (e g) ≠ 0 := by
      by_contra! h0
      simpa [h0] using congrArg χ h1
    exact ⟨g, AlgHom.ext fun a => (mul_right_cancel₀ hg (h g a)).symm⟩

/-- `GL n` with its regular functions is algebraic. -/
theorem isAlgebraicMonoid_regularFunctions (n : ℕ) :
    IsAlgebraicMonoid (regularFunctions (Fin n) ℂ) := by
  set R := regularFunctions (Fin n) ℂ
  have he (i j : Fin n) : (fun g : GL (Fin n) ℂ => g.val i j) ∈ R :=
    Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)
  have hd : (fun g : GL (Fin n) ℂ => (g.val.det)⁻¹) ∈ R := Algebra.subset_adjoin (Or.inr rfl)
  refine ⟨fun a ha => ?_,
    Subalgebra.fg_def.2 ⟨_, (Set.finite_range _).union (Set.finite_singleton _), rfl⟩,
    fun g g' h => Units.ext (Matrix.ext fun i j => DFunLike.congr_fun h ⟨_, he i j⟩), fun χ => ?_⟩
  · induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨p, rfl⟩ | rfl
      · convert sum_mem (t := Finset.univ) fun k _ => mul_mem
          (fst_mem_prodRing (R' := R) (he p.1 k)) (snd_mem_prodRing (R := R) (he k p.2)) using 1
        funext q
        simp [Matrix.mul_apply]
      · convert mul_mem (fst_mem_prodRing (R' := R) hd) (snd_mem_prodRing (R := R) hd) using 1
        funext q
        simp [mul_comm]
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · let X : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => ⟨_, he i j⟩
    have hX : X.det * ⟨_, hd⟩ = 1 := Subtype.ext (funext fun g => by
      have h : (X.det : GL (Fin n) ℂ → ℂ) g = g.val.det :=
        AlgHom.map_det ((Pi.evalAlgHom ℂ (fun _ : GL (Fin n) ℂ => ℂ) g).comp R.val) X
      show (X.det : GL (Fin n) ℂ → ℂ) g * (g.val.det)⁻¹ = 1
      rw [h]
      exact mul_inv_cancel₀ ((g.val.isUnit_iff_isUnit_det).1 g.isUnit).ne_zero)
    have hM : (X.map χ).det * χ ⟨_, hd⟩ = 1 := by
      have := congrArg χ hX
      rwa [map_mul, AlgHom.map_det, map_one] at this
    refine ⟨GeneralLinearGroup.mkOfDetNeZero (X.map χ) (left_ne_zero_of_mul_eq_one hM),
      AlgHom.adjoin_ext ?_⟩
    rintro _ (⟨p, rfl⟩ | rfl)
    · rfl
    · exact (eq_inv_of_mul_eq_one_right hM).symm

end MatrixFactorization
