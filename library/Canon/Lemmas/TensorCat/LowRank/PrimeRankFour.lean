import Canon.Lemmas.LowRank.TwoLabels
import Canon.Lemmas.TensorCat.CentralizerRank
import Canon.Lemmas.TensorCat.LowRank.PrimeRank
import Canon.Lemmas.TensorCat.PremodularData
import Canon.Lemmas.TensorCat.SimpleClassDual

/-!
# Modular categories of rank four: a criterion for primality

The number of classes of simple objects of a modular subcategory of a modular category of rank
`4` is `1`, `2` or `4`.  A modular subcategory with two classes has a simple object `X`, not
the unit object, with `X ⊗ X` the sum of the unit object and `m` copies of `X`; its dimension
`d` then satisfies `d ^ 2 = 1 + m * d`, and if `m = 0` its twist is a square root of `-1`.  So
a modular category of rank `4` in which no simple object has these properties is prime.

* `TensorCat.IsModularSubcategory.exists_simple_of_card_eq_two`: the simple object of a modular
  subcategory with two classes;
* `TensorCat.IsModular.isPrimeModular_of_rank_eq_four`: the criterion.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- **A modular subcategory with two classes of simple objects.**  In a pre-modular category
over an algebraically closed field, a modular subcategory with exactly two classes of simple
objects contains a simple object `X`, not isomorphic to the unit object, whose dimension `d`
satisfies `d ^ 2 = 1 + m * d` for a natural number `m`, and whose twist is a square root of
`-1` if `m = 0`. -/
theorem IsModularSubcategory.exists_simple_of_card_eq_two {θ : 𝟭 C ≅ 𝟭 C}
    (hC : IsPremodular k θ) {P : ObjectProperty C} (hP : IsModularSubcategory k θ P)
    (h2 : Nat.card {a : SimpleClass C // P a.out} = 2) :
    ∃ X : C, Simple X ∧ IsEmpty (X ≅ 𝟙_ C) ∧ P X ∧ ∃ m : ℕ,
      ribbonScalarDim k θ X ^ 2 = 1 + m * ribbonScalarDim k θ X ∧
        (m = 0 → twistScalar k θ X ^ 2 = -1) := by
  classical
  have hF : IsFusion k C := hC.1
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨hthick, hdualP, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ P).1 hP
  have hcl := IsThickMonoidal.isFusionClosed_out k (fun X _ =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end k X).2) P
  have hpd := hC.2.isPremodularData k
  obtain ⟨Kf, hKf⟩ : ∃ Kf : Finset (SimpleClass C), ∀ a, a ∈ Kf ↔ P a.out :=
    ⟨Finset.univ.filter fun a => P a.out, fun a => by simp⟩
  have hdet := (isModularSubcategory_iff_isUnit_det k θ P hdualP hC Kf hKf).mp hP
  have hcard : Kf.card = 2 := by
    rw [← h2, Nat.card_congr (Equiv.subtypeEquivRight hKf).symm, Nat.card_eq_fintype_card,
      Fintype.card_coe]
  have hone : SimpleClass.unit k C ∈ Kf := (hKf _).mpr hcl.one_mem
  obtain ⟨y, hy, hKeq⟩ : ∃ y, y ≠ SimpleClass.unit k C ∧ Kf = {SimpleClass.unit k C, y} := by
    obtain ⟨a, b, hab, hK⟩ := Finset.card_eq_two.mp hcard
    rw [hK, Finset.mem_insert, Finset.mem_singleton] at hone
    rcases hone with h1 | h1
    · exact ⟨b, fun h => hab (h1.symm.trans h.symm), by rw [hK, h1]⟩
    · exact ⟨a, fun h => hab (h.trans h1), by rw [hK, h1, Finset.pair_comm]⟩
  subst hKeq
  have hyP : P y.out := (hKf y).mp (by simp)
  have hmem : ∀ z : SimpleClass C, P z.out → z = SimpleClass.unit k C ∨ z = y := fun z hz => by
    simpa using (hKf z).mpr hz
  have hdual : SimpleClass.dual k y = y := by
    rcases hmem _ (hcl.dual_mem y hyP) with h1 | h1
    · exfalso
      apply hy
      rw [← SimpleClass.dual_involutive k y, h1, SimpleClass.dual_unit]
    · exact h1
  obtain ⟨hdim, htw⟩ := hpd.dim_sq_and_twist_sq_of_isUnit_det hy hdual
    (fun z hz => hmem z (hcl.mul_mem y y z hyP hyP hz)) hdet
  refine ⟨y.out, inferInstance, ⟨fun e => hy ?_⟩, hyP, _, hdim, htw⟩
  obtain ⟨e1⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  exact SimpleClass.eq_of_nonempty_out_iso ⟨e ≪≫ e1.symm⟩

/-- **A criterion for the primality of a modular category of rank four.**  Let `C` be a modular
category over an algebraically closed field with four classes of simple objects.  If no simple
object `X` other than the unit object has a dimension `d` with `d ^ 2 = 1 + m * d` for a
natural number `m`, unless `m = 0` and the square of the twist of `X` is not `-1`, then `C` is
prime. -/
theorem IsModular.isPrimeModular_of_rank_eq_four {θ : 𝟭 C ≅ 𝟭 C} (hC : IsModular k θ)
    (h4 : rank C = 4)
    (h : ∀ X : C, Simple X → IsEmpty (X ≅ 𝟙_ C) → ∀ m : ℕ,
      ribbonScalarDim k θ X ^ 2 = 1 + m * ribbonScalarDim k θ X →
        m = 0 ∧ twistScalar k θ X ^ 2 ≠ -1) :
    IsPrimeModular k θ := by
  have hF : IsFusion k C := hC.1.1
  refine hC.isPrimeModular_of_forall_card k
    (fun X _ => IsLocallyFinite.bijective_algebraMap_end k X) (by omega) fun P hP hdvd => ?_
  rw [h4] at hdvd ⊢
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  have hne2 : Nat.card {a : SimpleClass C // P a.out} ≠ 2 := by
    intro h2
    obtain ⟨X, hX, hX1, -, m, hdim, htw⟩ := hP.exists_simple_of_card_eq_two k hC.1 h2
    obtain ⟨hm, hne⟩ := h X hX hX1 m hdim
    exact hne (htw hm)
  interval_cases hn : Nat.card {a : SimpleClass C // P a.out} <;> simp_all
