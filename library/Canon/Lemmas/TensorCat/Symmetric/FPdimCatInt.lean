/-
The Frobenius–Perron dimension of a symmetric fusion category is an integer.
-/
import Canon.Lemmas.NumberTheory.CyclotomicFermat
import Canon.Lemmas.TensorCat.Symmetric.CyclicPower
import Canon.Lemmas.TensorCat.Symmetric.IntegralFPdim
import Canon.Lemmas.TensorCat.SymmetricModular
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.Lemmas.ModularData.Integrality

/-!
# Symmetric fusion categories have integral dimension

A symmetric fusion category over an algebraically closed field `k` of characteristic zero is
pre-modular for the trivial twist.  For this twist the dimension `d` of every object is a
cyclotomic algebraic integer, and for every prime `p` the number `d ^ p + (p - 1) d` is `p`
times the dimension of the object of the invariants of the cyclic permutation of the `p`-th
tensor power (`TensorCat.exists_ribbonScalarDim_pow_add_eq`).  So `(d ^ p - d) / p` is an
algebraic integer for every prime `p`, which forces `d` to be a rational integer
(`maxCyclotomic.exists_int_eq_of_forall_prime_isIntegral`); and a pre-modular category whose
simple objects have integral dimensions has an integral Frobenius–Perron dimension
(`TensorCat.IsRibbon.exists_int_FPdimCat_eq`).

Deligne's theorem, that a symmetric fusion category is the category of representations of a
finite (super)group, gives the same conclusion; it is not used.

## Main statements

* `TensorCat.exists_int_FPdimCat_eq_of_symmetric`: the Frobenius–Perron dimension of a symmetric
  fusion category over an algebraically closed field of characteristic zero is an integer.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

/-- The Frobenius–Perron dimension of a symmetric fusion category over an algebraically closed
field of characteristic zero is an integer. -/
theorem exists_int_FPdimCat_eq_of_symmetric (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion k C]
    (hsym : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) :
    ∃ n : ℤ, FPdimCat k C = n := by
  classical
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := C)
  let _ : SymmetricCategory C := { symmetry := hsym }
  have hpre : IsPremodular k (Iso.refl (𝟭 C)) := isPremodular_refl_of_symmetric k inferInstance
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  -- the dimensions of the simple objects form a character of the fusion rule: they are integral
  have hχ : ∀ x y : SimpleClass C,
      ribbonScalarDim k (Iso.refl (𝟭 C)) x.out * ribbonScalarDim k (Iso.refl (𝟭 C)) y.out =
        ∑ z : SimpleClass C, (fusionCoeff k x.out y.out z.out : k) *
          ribbonScalarDim k (Iso.refl (𝟭 C)) z.out := fun x y => by
    have h := sMatrix_mul_sMatrix k _ hpre.2.1 (SimpleClass.unit k C) x y
    simp only [sMatrix_unit_left, ribbonScalarDim_unit_out k _ hpre.2.1, one_mul] at h
    exact h
  have hχ0 : (fun x : SimpleClass C => ribbonScalarDim k (Iso.refl (𝟭 C)) x.out) ≠ 0 := fun h0 =>
    ribbonScalarDim_ne_zero k _ (SimpleClass.unit k C).out (congrFun h0 _)
  have hd : ∀ a : SimpleClass C, IsIntegral ℤ (ribbonScalarDim k (Iso.refl (𝟭 C)) a.out) :=
    ModularData.isIntegral_of_mul_eq_sum hχ hχ0
  -- they are rational integers, by the cyclic permutations of the tensor powers
  refine hpre.2.exists_int_FPdimCat_eq fun a => ?_
  refine maxCyclotomic.exists_int_eq_of_forall_prime_isIntegral
    (hpre.ribbonScalarDim_mem_maxCyclotomic k a.out) (hd a) fun p hp => ?_
  obtain ⟨W, hW⟩ := exists_ribbonScalarDim_pow_add_eq k a.out p hp
  have hp0 : (p : k) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hq : (ribbonScalarDim k (Iso.refl (𝟭 C)) a.out ^ p -
      ribbonScalarDim k (Iso.refl (𝟭 C)) a.out) / (p : k) =
        ribbonScalarDim k (Iso.refl (𝟭 C)) W - ribbonScalarDim k (Iso.refl (𝟭 C)) a.out := by
    rw [div_eq_iff hp0]
    linear_combination hW
  rw [hq, ribbonScalarDim_eq_sum k _ W]
  exact (IsIntegral.sum _ fun w _ => (isIntegral_natCast _).mul (hd w)).sub (hd a)

end TensorCat
