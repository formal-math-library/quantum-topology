/-
The Frobenius–Perron dimensions of a fusion category with the Ising fusion rules.
-/
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.IsingDimension
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.TensorCat.Ising

/-!
# Fusion categories with the Ising fusion rules: dimensions

Let `C` be a fusion category with the Ising fusion rules (`TensorCat.IsIsing C`): simple objects
`𝟙`, `δ`, `X` with `δ ⊗ δ ≅ 𝟙` and `X ⊗ X ≅ 𝟙 ⊕ δ`.

* `TensorCat.IsIsing.exists_simpleClass_equiv`: `FPdim δ = 1`, `FPdim X = √2`, and the classes
  of `𝟙`, `δ`, `X` are the three classes of simple objects, without repetition.
* `TensorCat.IsIsing.rank_eq_three`, `TensorCat.IsIsing.FPdimCat_eq_four`,
  `TensorCat.IsIsing.not_isPointed_of_isFusion`: the rank is `3`, the Frobenius–Perron dimension
  is `1 + 1 + 2 = 4`, and the category is not pointed.
* `TensorCat.isIsing_iff_FPdimCat_eq_four`: a fusion category over an algebraically closed field
  has the Ising fusion rules exactly when its Frobenius–Perron dimension is `4` and it is not
  pointed (Drinfeld, Gelaki, Nikshych and Ostrik, Definition B.1 and Proposition B.3).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory FrobeniusPerron

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k in
/-- In a fusion category with the Ising fusion rules, the invertible simple object `δ` has
Frobenius–Perron dimension `1`, the simple object `X` with `X ⊗ X ≅ 𝟙 ⊕ δ` has dimension `√2`,
and the classes of `𝟙`, `δ`, `X`, in this order, are the three classes of simple objects. -/
theorem IsIsing.exists_simpleClass_equiv (h : IsIsing C) :
    ∃ (δ X : C) (_ : Simple (𝟙_ C)) (_ : Simple δ) (_ : Simple X) (e : Fin 3 ≃ SimpleClass C),
      FPdim δ = 1 ∧ FPdim X = Real.sqrt 2 ∧ e 0 = SimpleClass.mk (𝟙_ C) ∧
      e 1 = SimpleClass.mk δ ∧ e 2 = SimpleClass.mk X := by
  obtain ⟨h1, δ, X, hδ, hX, hδ1, hall, ⟨d⟩, -, -, b, ⟨hb⟩, ⟨i⟩⟩ := h
  have hdδ : FPdim δ = 1 := by
    have hsq : FPdim δ * FPdim δ = 1 := by
      rw [← FPdim_tensor k, FPdim_eq_of_iso d, FPdim_unit k]
    nlinarith [FPdim_nonneg δ]
  have hpt : FPdim b.pt = 2 := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    subst ha
    have hse := FPdim_shortExact k (ShortComplex.shortExact_of_binaryBicone b hb)
    change FPdim b.pt = FPdim (𝟙_ C) + FPdim δ at hse
    rw [hse, FPdim_unit k, hdδ]
    norm_num
  have hdX : FPdim X = Real.sqrt 2 := by
    have hsq : FPdim X * FPdim X = 2 := by
      rw [← FPdim_tensor k, FPdim_eq_of_iso i, hpt]
    rw [← hsq, Real.sqrt_mul_self (FPdim_nonneg X)]
  have hne : FPdim X ≠ 1 := by
    intro h1'
    have h2 : FPdim X * FPdim X = 2 := by
      rw [hdX, Real.mul_self_sqrt (by norm_num)]
    rw [h1'] at h2
    norm_num at h2
  have hX1 : IsEmpty (X ≅ 𝟙_ C) := ⟨fun j => hne (by rw [FPdim_eq_of_iso j, FPdim_unit k])⟩
  have hXδ : IsEmpty (X ≅ δ) := ⟨fun j => hne (by rw [FPdim_eq_of_iso j, hdδ])⟩
  have hinj : Function.Injective
      (![SimpleClass.mk (𝟙_ C), SimpleClass.mk δ, SimpleClass.mk X] : Fin 3 → SimpleClass C) := by
    intro a c hac
    fin_cases a <;> fin_cases c <;> first
      | rfl
      | (exfalso
         simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
           Matrix.cons_val_one, Matrix.cons_val] at hac
         rw [SimpleClass.mk_eq_mk_iff] at hac
         obtain ⟨j⟩ := hac
         first
           | exact hδ1.false j
           | exact hδ1.false j.symm
           | exact hX1.false j
           | exact hX1.false j.symm
           | exact hXδ.false j
           | exact hXδ.false j.symm)
  have hsurj : Function.Surjective
      (![SimpleClass.mk (𝟙_ C), SimpleClass.mk δ, SimpleClass.mk X] : Fin 3 → SimpleClass C) := by
    intro a
    obtain ⟨⟨Y, hY⟩, rfl⟩ := Quotient.exists_rep a
    rcases hall Y hY with hY1 | hY1 | hY1
    · exact ⟨0, Quotient.sound ⟨hY1.some.symm⟩⟩
    · exact ⟨1, Quotient.sound ⟨hY1.some.symm⟩⟩
    · exact ⟨2, Quotient.sound ⟨hY1.some.symm⟩⟩
  exact ⟨δ, X, h1, hδ, hX, Equiv.ofBijective _ ⟨hinj, hsurj⟩, hdδ, hdX, rfl, rfl, rfl⟩

include k in
/-- A fusion category with the Ising fusion rules has three classes of simple objects. -/
theorem IsIsing.rank_eq_three (h : IsIsing C) : rank C = 3 := by
  obtain ⟨δ, X, _, _, _, e, -⟩ := h.exists_simpleClass_equiv k
  rw [rank, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A fusion category with the Ising fusion rules has Frobenius–Perron dimension
`1 + 1 + 2 = 4`. -/
theorem IsIsing.FPdimCat_eq_four [IsAlgClosed k] (h : IsIsing C) : FPdimCat k C = 4 := by
  obtain ⟨δ, X, _, _, _, e, hdδ, hdX, h0, h1, h2⟩ := h.exists_simpleClass_equiv k
  have hout : ∀ (Y : C) [Simple Y], FPdim (SimpleClass.mk Y).out = FPdim Y := fun Y _ => by
    obtain ⟨j⟩ := SimpleClass.nonempty_out_mk_iso Y
    exact FPdim_eq_of_iso j
  rw [FPdimCat, ← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fin.sum_univ_three, h0, h1,
    h2, hout, hout, hout, FPdim_unit k, hdδ, hdX, Real.sq_sqrt (by norm_num)]
  norm_num

include k in
/-- A fusion category with the Ising fusion rules is not pointed: its simple object of
Frobenius–Perron dimension `√2` is not invertible. -/
theorem IsIsing.not_isPointed_of_isFusion (h : IsIsing C) : ¬ IsPointed C := by
  obtain ⟨δ, X, _, _, hX, e, -, hdX, -⟩ := h.exists_simpleClass_equiv k
  intro hp
  have h1 := (isPointed_iff_forall_simple_FPdim_eq_one k).1 hp X hX
  have h2 : FPdim X * FPdim X = 2 := by
    rw [hdX, Real.mul_self_sqrt (by norm_num)]
  rw [h1] at h2
  norm_num at h2

/-- **The Ising fusion rules and the dimension.** A fusion category over an algebraically
closed field has the Ising fusion rules exactly when its Frobenius–Perron dimension is `4` and
it is not pointed (Drinfeld, Gelaki, Nikshych and Ostrik, Definition B.1 and
Proposition B.3). -/
theorem isIsing_iff_FPdimCat_eq_four [IsAlgClosed k] :
    IsIsing C ↔ FPdimCat k C = 4 ∧ ¬ IsPointed C :=
  ⟨fun h => ⟨h.FPdimCat_eq_four k, h.not_isPointed_of_isFusion k⟩, fun h =>
    exists_ising_rules_of_FPdimCat_eq_four k h.1 h.2⟩

end TensorCat
