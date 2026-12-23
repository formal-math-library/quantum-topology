import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.TensorCat.Condensation.CenterFactorization
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.Lemmas.TensorCat.WittGroup.CondensationFPdim
import Canon.Lemmas.TensorCat.WittGroup.SmallModels

/-!
# A category with a Lagrangian algebra is a Drinfeld centre

Let `A` be a connected étale algebra of a braided fusion category `C` with trivial Müger centre
over an algebraically closed field of characteristic zero.

* `TensorCat.ProjMod.one_le_FPdim`: `FPdim A` is at least `1`.
* `TensorCat.ProjMod.FPdimCat_drinfeldCenter_mul_FPdim_sq`: the centre of the category of
  modules has dimension `(FPdim C / FPdim A) ^ 2`.
* `TensorCat.ProjMod.isBraidedEquivalent_drinfeldCenter`: if `FPdim A ^ 2 = FPdim C`, the
  central functor is a braided equivalence of `C` with this centre
  (Davydov–Müger–Nikshych–Ostrik 2013, Proposition 4.8).
* `TensorCat.exists_isBraidedEquivalent_drinfeldCenter_of_FPdim_sq_eq`: then `C` is the centre
  of a fusion category with objects in the universe above that of the morphisms.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

namespace ProjMod

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFusion k C] {A : C} [MonObj A] [IsCommMonObj A]

omit [IsAlgClosed k] [IsCommMonObj A] [MonObj A] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- A connected algebra of a fusion category has Frobenius–Perron dimension at least `1`. -/
theorem one_le_FPdim (hA : Module.finrank k (𝟙_ C ⟶ A) = 1) : 1 ≤ FPdim A :=
  FrobeniusPerron.one_le_FPdim k A fun h0 => by
    have : Subsingleton (𝟙_ C ⟶ A) := ⟨fun f g => h0.eq_of_tgt f g⟩
    rw [Module.finrank_zero_of_subsingleton] at hA
    exact zero_ne_one hA

/-- The dimension of the Drinfeld centre of the category of modules over a condensable algebra
times the square of that of the algebra is the square of the dimension of the category. -/
theorem FPdimCat_drinfeldCenter_mul_FPdim_sq [IsFusion k (ProjMod A)]
    [IsFusion k (DrinfeldCenter (ProjMod A))] :
    FPdimCat k (DrinfeldCenter (ProjMod A)) * FPdim A ^ 2 = FPdimCat k C ^ 2 := by
  rw [DrinfeldCenter.FPdimCat_eq_sq k, ← mul_pow, FPdimCat_mul_FPdim k]

/-- **A category with a Lagrangian algebra is a Drinfeld centre.**  Let `A` be a condensable
algebra of a braided fusion category `C` with trivial Müger centre with
`FPdim A ^ 2 = FPdim C`.  Then the central functor is a braided equivalence of `C` with the
Drinfeld centre of the fusion category of `A`-modules. -/
theorem isBraidedEquivalent_drinfeldCenter [CharZero k] (hM : HasTrivialMugerCenter C)
    (hA : IsCondensable k A) (hL : FPdim A ^ 2 = FPdimCat k C) :
    IsFusion k (ProjMod A) ∧ IsBraidedEquivalent k C (DrinfeldCenter (ProjMod A)) := by
  have hP : IsFusion k (ProjMod A) := isFusion k hA
  obtain ⟨hZ, -⟩ := isFusion_drinfeldCenter k hA
  have := central_full hM hA.2.2
  have := central_faithful_of_finrank_eq_one hA.2.2
  have hpos : 0 < FPdim A := lt_of_lt_of_le one_pos (one_le_FPdim k hA.2.2)
  have hd : FPdimCat k (DrinfeldCenter (ProjMod A)) = FPdimCat k C := by
    have h := FPdimCat_drinfeldCenter_mul_FPdim_sq k (C := C) (A := A)
    rw [← hL, sq (FPdim A ^ 2)] at h
    rw [← hL]
    exact mul_right_cancel₀ (pow_pos hpos 2).ne' h
  have := essSurj_of_FPdimCat_le k (central A) hd.le
  have hE : (central A).IsEquivalence := { }
  exact ⟨hP, central A, inferInstance, IsTensorFunctor.of_isEquivalence _, hE⟩

end ProjMod

/-- A braided fusion category with trivial Müger centre and a condensable algebra `A` with
`FPdim A ^ 2 = FPdim C` is braided equivalent to the Drinfeld centre of a fusion category whose
objects form a type in the universe above that of the morphisms. -/
theorem exists_isBraidedEquivalent_drinfeldCenter_of_FPdim_sq_eq (k : Type w) [Field k]
    [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] (hM : HasTrivialMugerCenter C)
    {A : C} [MonObj A] (hA : IsCondensable k A) (hL : FPdim A ^ 2 = FPdimCat k C) :
    ∃ (D : Type (v + 1)) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear k D)
      (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear k D),
      IsFusion k D ∧ IsBraidedEquivalent k C (DrinfeldCenter D) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : IsCommMonObj A := hA.1
  obtain ⟨hP, h⟩ := ProjMod.isBraidedEquivalent_drinfeldCenter k hM hA hL
  exact exists_small_isBraidedEquivalent_drinfeldCenter k C h

end TensorCat
