import Canon.Lemmas.FSymbol.GrothendieckRing
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Integral Frobenius–Perron dimensions as a function on the classes of simple objects

Let `C` be a fusion category over an algebraically closed field.

* `TensorCat.FrobeniusPerron.FPdim_out_mul_out`: the Frobenius–Perron dimensions of the
  representatives of the classes of simple objects satisfy the fusion rule,
  `FPdim x * FPdim y = ∑ z, N x y z * FPdim z`.
* `TensorCat.FrobeniusPerron.exists_natDim_of_forall_int`: if the Frobenius–Perron dimension
  of every object is an integer, the dimensions of the simple objects are the values of a
  function on the classes with natural values that satisfies the fusion rule, is `1` at the
  unit class, vanishes nowhere and is invariant under the duality.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

namespace FrobeniusPerron

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- The Frobenius–Perron dimensions of the representatives of the classes of simple objects of
a fusion category satisfy the fusion rule. -/
theorem FPdim_out_mul_out [Fintype (SimpleClass C)] (x y : SimpleClass C) :
    FPdim x.out * FPdim y.out
      = ∑ z : SimpleClass C, (fusionCoeff k x.out y.out z.out : ℝ) * FPdim z.out := by
  classical
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨χ, hχ⟩ := exists_ringHom_eq_FPdim k (C := C)
  rw [← FPdim_tensor k, ← hχ,
    GrothendieckRing.mk_eq_sum_finrank_zsmul (k := k) (fun a : SimpleClass C => a.out)
      SimpleClass.homOrthogonal_out (fun Y hY => SimpleClass.exists_nonempty_iso_out Y hY)
      (x.out ⊗ y.out), map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_zsmul, hχ, zsmul_eq_mul, Int.cast_natCast]
  rfl

/-- In a fusion category in which the Frobenius–Perron dimension of every object is an
integer, the dimensions of the simple objects are the values of a function on the classes of
simple objects with natural values: it satisfies the fusion rule, is `1` at the unit class,
vanishes nowhere and is invariant under the duality. -/
theorem exists_natDim_of_forall_int [Fintype (SimpleClass C)]
    (hC : ∀ X : C, ∃ n : ℤ, FPdim X = n) :
    ∃ F : SimpleClass C → ℕ, (∀ y, (F y : ℝ) = FPdim y.out) ∧
      (∀ x y, F x * F y = ∑ z, fusionCoeff k x.out y.out z.out * F z) ∧
      F (SimpleClass.unit k C) = 1 ∧ (∀ x, F x ≠ 0) ∧
      ∀ x, F (SimpleClass.dual k x) = F x := by
  have hpos : ∀ y : SimpleClass C, 1 ≤ FPdim y.out := fun y =>
    one_le_FPdim k y.out (Simple.not_isZero _)
  choose m hm using fun y : SimpleClass C => hC y.out
  have hm1 : ∀ y, 1 ≤ m y := fun y => by
    have := hpos y
    rw [hm y] at this
    exact_mod_cast this
  have hF : ∀ y, (((m y).toNat : ℕ) : ℝ) = FPdim y.out := fun y => by
    have h2 : ((m y).toNat : ℤ) = m y := Int.toNat_of_nonneg (by have := hm1 y; omega)
    rw [hm y]
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h2
  have hinj : ∀ a b : ℕ, (a : ℝ) = b → a = b := fun a b h => by exact_mod_cast h
  refine ⟨fun y => (m y).toNat, hF, fun x y => ?_, ?_, fun x h0 => ?_, fun x => ?_⟩
  · apply hinj
    have := FPdim_out_mul_out k x y
    rw [← hF x, ← hF y] at this
    simp only [← hF] at this
    exact_mod_cast this
  · apply hinj
    obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
    rw [hF, FPdim_eq_of_iso e, FPdim_unit k, Nat.cast_one]
  · have := hm1 x
    have h0' : (m x).toNat = 0 := h0
    omega
  · apply hinj
    let _ := IsMultitensor.rigidCategory k C
    obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k x (x.outᘁ)
    rw [hF, hF, FPdim_eq_of_iso e]
    exact GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion k x.out (x.outᘁ)

end FrobeniusPerron

end TensorCat
