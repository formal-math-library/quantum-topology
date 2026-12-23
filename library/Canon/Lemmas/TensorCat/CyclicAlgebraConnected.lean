/-
The cyclic algebra of an object of prime order is connected.
-/
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.DrinfeldCenter.PointedBoson
import Canon.Lemmas.TensorCat.CyclicAlgebra

/-!
# The cyclic algebra of an object of prime order is connected

Let `z` be an object of a fusion category, not isomorphic to the unit object, whose tensor
power of a prime exponent `m + 1` is trivial, so that `z` is invertible. The underlying object
of the cyclic algebra of `z` is the sum of the powers `z^{⊗i}`, `i ≤ m`. The unit object maps
to the summand `z^{⊗i}` only for `i = 0`: a non-zero morphism of simple objects is an
isomorphism, and if `z^{⊗i}` were trivial for some `0 < i < m + 1` then `z` would be trivial,
because the exponents of the trivial powers are closed under sums and differences and `i` is
prime to `m + 1`. So the morphisms from the unit object to the algebra are the multiples of
its unit.

## Main results

* `TensorCat.nonempty_iso_unit_of_tensorPow_iso_unit`: an object with trivial tensor powers of
  a prime exponent `l` and of an exponent `0 < i < l` is trivial.
* `TensorCat.CyclicAlgebra.finrank_unit_hom_obj`: the cyclic algebra is connected.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidRep FrobeniusSchur

namespace TensorCat

section Order

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- If two tensor powers of `z` are trivial, so is the power of the sum of the exponents. -/
theorem nonempty_tensorPow_add_iso_unit {z : C} {a b : ℕ}
    (ha : Nonempty (tensorPow z a ≅ 𝟙_ C)) (hb : Nonempty (tensorPow z b ≅ 𝟙_ C)) :
    Nonempty (tensorPow z (b + a) ≅ 𝟙_ C) := by
  obtain ⟨e⟩ := nonempty_tensorPow_add_iso z a b
  obtain ⟨ea⟩ := ha
  obtain ⟨eb⟩ := hb
  exact ⟨e ≪≫ (ea ⊗ᵢ eb) ≪≫ λ_ _⟩

/-- If the tensor powers of `z` of exponents `b + a` and `a` are trivial, so is the power of
exponent `b`. -/
theorem nonempty_tensorPow_iso_unit_of_add {z : C} {a b : ℕ}
    (hab : Nonempty (tensorPow z (b + a) ≅ 𝟙_ C)) (ha : Nonempty (tensorPow z a ≅ 𝟙_ C)) :
    Nonempty (tensorPow z b ≅ 𝟙_ C) := by
  obtain ⟨e⟩ := nonempty_tensorPow_add_iso z a b
  obtain ⟨eab⟩ := hab
  obtain ⟨ea⟩ := ha
  exact ⟨(λ_ _).symm ≪≫ whiskerRightIso ea.symm _ ≪≫ e.symm ≪≫ eab⟩

/-- If a tensor power of `z` is trivial, so are the powers of the multiples of the exponent. -/
theorem nonempty_tensorPow_mul_iso_unit_of_nonempty {z : C} {a : ℕ}
    (ha : Nonempty (tensorPow z a ≅ 𝟙_ C)) :
    ∀ n : ℕ, Nonempty (tensorPow z (a * n) ≅ 𝟙_ C)
  | 0 => ⟨Iso.refl _⟩
  | n + 1 => nonempty_tensorPow_add_iso_unit ha (nonempty_tensorPow_mul_iso_unit_of_nonempty ha n)

/-- If the tensor powers of `z` of a prime exponent `l` and of an exponent `0 < i < l` are
trivial, then `z` is isomorphic to the unit object. -/
theorem nonempty_iso_unit_of_tensorPow_iso_unit {z : C} {l i : ℕ} (hl : l.Prime) (hi : 0 < i)
    (hil : i < l) (hzl : Nonempty (tensorPow z l ≅ 𝟙_ C))
    (hzi : Nonempty (tensorPow z i ≅ 𝟙_ C)) : Nonempty (z ≅ 𝟙_ C) := by
  have hcop : Nat.Coprime i l :=
    Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 (Nat.not_dvd_of_pos_of_lt hi hil))
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hl.one_lt
  have h1 : i * a = 1 + l * (i * a / l) := by
    have := Nat.div_add_mod (i * a) l
    omega
  have h2 := nonempty_tensorPow_mul_iso_unit_of_nonempty hzi a
  rw [h1] at h2
  obtain ⟨e⟩ := nonempty_tensorPow_iso_unit_of_add h2
    (nonempty_tensorPow_mul_iso_unit_of_nonempty hzl (i * a / l))
  exact ⟨(ρ_ z).symm ≪≫ e⟩

end Order

namespace CyclicAlgebra

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C] [HasFiniteBiproducts C]

/-- The cyclic algebra of an object `z` of prime order `m + 1` that is not isomorphic to the
unit object is connected: the unit object maps to the summand `z^{⊗i}` only
for `i = 0`, because a non-zero morphism of simple objects is an isomorphism and `z^{⊗i}` is
not trivial for `0 < i < m + 1`. -/
theorem finrank_unit_hom_obj (z : C) (m : ℕ) (hm : (m + 1).Prime)
    (φ : tensorPow z (m + 1) ≅ 𝟙_ C) (hz : IsEmpty (z ≅ 𝟙_ C)) :
    Module.finrank k (𝟙_ C ⟶ obj z m) = 1 := by
  have hzinv : IsInvertible z :=
    (exists_exactPairing_isIso_iff z).2 ⟨tensorPow z m, ⟨φ⟩, ⟨tensorPowShift z m ≪≫ φ⟩⟩
  have hs : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have key : ∀ i : Fin (m + 1), i ≠ 0 → ∀ f : 𝟙_ C ⟶ tensorPow z i, f = 0 := by
    intro i hi f
    by_contra hf
    have : Simple (tensorPow z i) := (hzinv.tensorPow k i).simple k
    have := IsLocallyFinite.hasKernels k C
    have : IsIso f := isIso_of_hom_simple hf
    exact hz.false (nonempty_iso_unit_of_tensorPow_iso_unit hm
      (Nat.pos_of_ne_zero fun h => hi (Fin.ext h)) i.2 ⟨φ⟩ ⟨(asIso f).symm⟩).some
  have hη : unit z m ≠ 0 := by
    intro h
    have h1 : unit z m ≫ proj z m 0 = 𝟙 _ := incl_proj_self z m 0
    rw [h, zero_comp] at h1
    exact id_nonzero (𝟙_ C) h1.symm
  rw [finrank_eq_one_iff_of_nonzero' (unit z m) hη]
  intro f
  obtain ⟨c, hc⟩ := (IsFusion.unit_end (k := k) (C := C)).2 (f ≫ proj z m 0)
  refine ⟨c, ?_⟩
  have hf : f = ∑ i, (f ≫ proj z m i) ≫ incl z m i := by
    conv_lhs => rw [← Category.comp_id f, ← sum_proj_incl z m, Preadditive.comp_sum]
    simp only [Category.assoc]
  rw [hf, Finset.sum_eq_single 0]
  · have hc' : f ≫ proj z m 0 = c • (1 : End (𝟙_ C)) :=
      hc.symm.trans (Algebra.algebraMap_eq_smul_one c)
    refine ((congrArg (fun g : 𝟙_ C ⟶ 𝟙_ C => g ≫ unit z m) hc').trans ?_).symm
    exact (Linear.smul_comp _ _ _ c (𝟙 (𝟙_ C)) (unit z m)).trans
      (congrArg (c • ·) (Category.id_comp _))
  · intro i _ hi
    rw [key i hi (f ≫ proj z m i), zero_comp]
  · simp

end CyclicAlgebra

end TensorCat
