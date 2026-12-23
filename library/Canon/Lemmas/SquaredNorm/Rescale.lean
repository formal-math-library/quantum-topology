/-
Rescaling the second pairing of a two-sided dual, and invariance of the product of the two
dimensions.
-/
import Canon.Lemmas.SquaredNorm.Main
import Canon.Lemmas.Semisimple.Completeness
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Rescaling and invariance

Let `Y` be a two-sided dual of a split object `X`, with pairings `(X, Y)` and `(Y, X)`. The right
and left traces `d₊`, `d₋` of `𝟙 X` depend on the pairings, but their product does not:
`SquaredNorm.rightTrace_mul_leftTrace_eq_of_iso` says that it is the same for any two-sided dual
of any object isomorphic to `X`.

Multiplying the evaluation of the second pairing by a nonzero scalar `c` and its coevaluation by
`c⁻¹` (`SquaredNorm.rescale`) multiplies `d₊` by `c` and `d₋` by `c⁻¹`. Over an algebraically
closed field this makes the two traces equal, which reduces families of split objects with
two-sided duals to normalised frames: by
`SquaredNorm.exists_monic_aeval_rightTrace_mul_leftTrace` each product `d₊ d₋` is a root of a
monic integer polynomial whose complex roots are nonnegative real numbers.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace SquaredNorm

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The exact pairing `(Y, X)` with evaluation multiplied by the nonzero scalar `c` and
coevaluation multiplied by `c⁻¹`. -/
@[instance_reducible]
def rescale (c : k) (hc : c ≠ 0) (Y X : C) [ExactPairing Y X] : ExactPairing Y X where
  coevaluation' := c⁻¹ • η_ Y X
  evaluation' := c • ε_ Y X
  coevaluation_evaluation' := by
    rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact ExactPairing.coevaluation_evaluation Y X
  evaluation_coevaluation' := by
    rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact ExactPairing.evaluation_coevaluation Y X

section

variable (X Y : C) [p : ExactPairing X Y] [q : ExactPairing Y X]

/-- The right trace for the rescaled second pairing. -/
theorem rightTrace_rescale (c : k) (hc : c ≠ 0) (f : X ⟶ X) :
    @Pivotal.rightTrace C _ _ X Y p (rescale c hc Y X) f = c • Pivotal.rightTrace X Y f := by
  unfold Pivotal.rightTrace
  change η_ X Y ≫ f ▷ Y ≫ (c • ε_ Y X) = _
  rw [Linear.comp_smul, Linear.comp_smul]

/-- The left trace for the rescaled second pairing. -/
theorem leftTrace_rescale (c : k) (hc : c ≠ 0) (f : X ⟶ X) :
    @Pivotal.leftTrace C _ _ X Y p (rescale c hc Y X) f = c⁻¹ • Pivotal.leftTrace X Y f := by
  unfold Pivotal.leftTrace
  change (c⁻¹ • η_ Y X) ≫ Y ◁ f ≫ ε_ X Y = _
  rw [Linear.smul_comp]

end

section invariance

variable {X Y X₂ Y₂ : C} [ExactPairing X Y] [ExactPairing Y X] [ExactPairing X₂ Y₂]
  [ExactPairing Y₂ X₂]

/-- **Invariance of the product of the two dimensions.** For a split object `X`, with split
unit, the product of the scalars of the right and the left trace of the identity is the same
for any two-sided dual of any object isomorphic to `X`. -/
theorem rightTrace_mul_leftTrace_eq_of_iso (hX : IsSplit k X) (h1 : IsSplit k (𝟙_ C))
    (e : X ≅ X₂) :
    coeff k (Pivotal.rightTrace X₂ Y₂ (𝟙 X₂)) * coeff k (Pivotal.leftTrace X₂ Y₂ (𝟙 X₂)) =
      coeff k (Pivotal.rightTrace X Y (𝟙 X)) * coeff k (Pivotal.leftTrace X Y (𝟙 X)) := by
  obtain ⟨c, hc⟩ := hX.exists_smul (twist X Y X₂ Y₂ e.hom ≫ e.inv)
  have ht : twist X Y X₂ Y₂ e.hom = c • e.hom := by
    calc twist X Y X₂ Y₂ e.hom = (twist X Y X₂ Y₂ e.hom ≫ e.inv) ≫ e.hom := by simp
      _ = c • e.hom := by rw [hc, Linear.smul_comp, Category.id_comp]
  have h2 : twist X Y X₂ Y₂ e.hom ≫ twist X₂ Y₂ X Y e.inv = 𝟙 X := by
    rw [← twist_comp, e.hom_inv_id, twist_id]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [ht, zero_smul, Limits.zero_comp] at h2
    exact hX.id_ne_zero h2.symm
  have ht' : e.hom ≫ twist X₂ Y₂ X Y e.inv = c⁻¹ • 𝟙 X := by
    rw [ht, Linear.smul_comp] at h2
    rw [← h2, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hr : Pivotal.rightTrace X₂ Y₂ (𝟙 X₂) = c⁻¹ • Pivotal.rightTrace X Y (𝟙 X) := by
    rw [← e.inv_hom_id, rightTrace_comp X Y X₂ Y₂ e.hom e.inv, ht', Pivotal.rightTrace_smul]
  have hl : Pivotal.leftTrace X₂ Y₂ (𝟙 X₂) = c • Pivotal.leftTrace X Y (𝟙 X) := by
    rw [← e.inv_hom_id, leftTrace_comp X Y X₂ Y₂ e.hom e.inv, hc, Pivotal.leftTrace_smul]
  rw [hr, hl, h1.coeff_smul, h1.coeff_smul]
  field_simp

end invariance

section invertible

/-- **An invertible object has squared norm one.** For a two-sided dual `Y` of `X` with
`X ⊗ Y ≅ 𝟙`, and split unit, the product of the scalars of the right and the left trace of
the identity of `X` is `1`. -/
theorem rightTrace_mul_leftTrace_eq_one_of_iso_unit {X Y : C} [ExactPairing X Y]
    [ExactPairing Y X] (h1 : IsSplit k (𝟙_ C)) (u : X ⊗ Y ≅ 𝟙_ C) :
    coeff k (Pivotal.rightTrace X Y (𝟙 X)) * coeff k (Pivotal.leftTrace X Y (𝟙 X)) = 1 := by
  obtain ⟨a, ha⟩ := h1.exists_smul (η_ X Y ≫ u.hom)
  obtain ⟨b, hb⟩ := h1.exists_smul (u.inv ≫ ε_ Y X)
  obtain ⟨d, hd⟩ := h1.exists_smul (Pivotal.leftTrace X Y (𝟙 X))
  have hη : η_ X Y = a • u.inv := by
    calc η_ X Y = (η_ X Y ≫ u.hom) ≫ u.inv := by simp
      _ = a • u.inv := by rw [ha, Linear.smul_comp, Category.id_comp]
  have hε : ε_ Y X = b • u.hom := by
    calc ε_ Y X = u.hom ≫ u.inv ≫ ε_ Y X := by simp
      _ = b • u.hom := by rw [hb, Linear.comp_smul, Category.comp_id]
  have hr : Pivotal.rightTrace X Y (𝟙 X) = (a * b) • 𝟙 (𝟙_ C) := by
    unfold Pivotal.rightTrace
    rw [id_whiskerRight, Category.id_comp, hη, hε, Linear.smul_comp, Linear.comp_smul,
      u.inv_hom_id, smul_smul]
  have hεη : ε_ Y X ≫ η_ X Y = (a * b) • 𝟙 (X ⊗ Y) := by
    rw [hη, hε, Linear.smul_comp, Linear.comp_smul, u.hom_inv_id, smul_smul, mul_comm]
  have hl : η_ Y X ≫ ε_ X Y = d • 𝟙 (𝟙_ C) := by
    rw [← hd]
    unfold Pivotal.leftTrace
    rw [whiskerLeft_id, Category.id_comp]
  have hY : 𝟙 (𝟙_ C ⊗ Y) ≠ 0 := by
    intro h0
    have hY0 : 𝟙 Y = 0 := by
      have : (λ_ Y).inv ≫ 𝟙 (𝟙_ C ⊗ Y) ≫ (λ_ Y).hom = 𝟙 Y := by simp
      rw [← this, h0, Limits.zero_comp, Limits.comp_zero]
    have hXY : 𝟙 (X ⊗ Y) = 0 := by
      rw [← whiskerLeft_id, hY0, MonoidalPreadditive.whiskerLeft_zero]
    apply h1.id_ne_zero
    rw [← u.inv_hom_id, ← Category.id_comp u.hom, hXY, Limits.zero_comp, Limits.comp_zero]
  have key : ((a * b) * d) • 𝟙 (𝟙_ C ⊗ Y) = 𝟙 (𝟙_ C ⊗ Y) := by
    calc ((a * b) * d) • 𝟙 (𝟙_ C ⊗ Y)
        = η_ Y X ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ (ε_ Y X ≫ η_ X Y) ≫ (α_ Y X Y).inv ≫
            ε_ X Y ▷ Y := by
          rw [hεη, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp,
            Linear.comp_smul, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id_assoc,
            ← comp_whiskerRight, hl, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
            smul_smul]
      _ = (η_ Y X ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ ε_ Y X) ≫
            (Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y) := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = 𝟙 (𝟙_ C ⊗ Y) := by
          rw [ExactPairing.evaluation_coevaluation, ExactPairing.coevaluation_evaluation]
          simp
  have hprod : (a * b) * d = 1 := by
    by_contra hne
    apply hY
    have h2 : ((a * b) * d - 1) • 𝟙 (𝟙_ C ⊗ Y) = 0 := by rw [sub_smul, key, one_smul, sub_self]
    exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)
  rw [h1.coeff_eq hr, h1.coeff_eq hd]
  exact hprod

end invertible

section decomposition

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → C} {V : C}

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A direct sum decomposition of `V` into members of the family `X`, listed one summand at a
time, gives a decomposition grouped by the member. -/
theorem Decomp.nonempty_of_decomposition (D : CategoryTheory.Semisimple.Decomposition X V) :
    Nonempty (Decomp X V) := by
  classical
  let E : ∀ i, {j : Fin D.n // D.idx j = i} ≃ Fin (Fintype.card {j : Fin D.n // D.idx j = i}) :=
    fun i => Fintype.equivFin _
  refine ⟨⟨fun i => Fintype.card {j : Fin D.n // D.idx j = i},
    fun i a => D.incl i ((E i).symm a), fun i a => D.proj i ((E i).symm a), ?_, ?_⟩⟩
  · intro i a b
    rw [D.incl_proj]
    simp
  · rw [← D.sum_proj_incl]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (E i).symm.sum_comp fun t => D.proj i t ≫ D.incl i t

end decomposition

section main

variable {I : Type*} [Fintype I] [DecidableEq I] [IsAlgClosed k] [CharZero k]
  {X Y : I → C} [p : ∀ i, ExactPairing (X i) (Y i)] [q : ∀ i, ExactPairing (Y i) (X i)]

/-- Let `X i` be a finite family of split, pairwise disjoint objects of a linear monoidal
category over an algebraically closed field of characteristic zero, with split two-sided duals
`Y i` and split unit, such that every object is a direct sum of copies of the `X i` and the two
traces of each `𝟙 (X i)` are not zero. Then for each `i` the product of the scalars of the two
traces is a root of a monic integer polynomial whose complex roots are nonnegative real
numbers. -/
theorem exists_monic_aeval_rightTrace_mul_leftTrace (hX : IsFrame k X)
    (hY : ∀ i, IsSplit k (Y i)) (h1 : IsSplit k (𝟙_ C))
    (hr : ∀ i, Pivotal.rightTrace (X i) (Y i) (𝟙 (X i)) ≠ 0)
    (hl : ∀ i, Pivotal.leftTrace (X i) (Y i) (𝟙 (X i)) ≠ 0)
    (hD : ∀ V : C, Nonempty (Decomp X V)) (i : I) :
    ∃ P : Polynomial ℤ, P.Monic ∧
      Polynomial.aeval (coeff k (Pivotal.rightTrace (X i) (Y i) (𝟙 (X i))) *
        coeff k (Pivotal.leftTrace (X i) (Y i) (𝟙 (X i)))) P = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z P = 0 → ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  have hdp : ∀ i, coeff k (Pivotal.rightTrace (X i) (Y i) (𝟙 (X i))) ≠ 0 := fun i h0 =>
    hr i ((h1.coeff_eq_zero_iff _).mp h0)
  have hdm : ∀ i, coeff k (Pivotal.leftTrace (X i) (Y i) (𝟙 (X i))) ≠ 0 := fun i h0 =>
    hl i ((h1.coeff_eq_zero_iff _).mp h0)
  have hsq : ∀ i, ∃ c : k, c ^ 2 = coeff k (Pivotal.leftTrace (X i) (Y i) (𝟙 (X i))) /
      coeff k (Pivotal.rightTrace (X i) (Y i) (𝟙 (X i))) := fun i =>
    IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  choose c hc using hsq
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h0
    have := hc i
    rw [h0, zero_pow (by norm_num)] at this
    exact div_ne_zero (hdm i) (hdp i) this.symm
  have hN : @IsNormalizedFrame k _ C _ _ _ _ I X Y p
      (fun i => rescale (c i) (hc0 i) (Y i) (X i))
      (fun i => c i * coeff k (Pivotal.rightTrace (X i) (Y i) (𝟙 (X i)))) := by
    refine @IsNormalizedFrame.mk k _ C _ _ _ _ I X Y p
      (fun i => rescale (c i) (hc0 i) (Y i) (X i)) _ hX hY h1 ?_ ?_ ?_
    · intro i
      rw [rightTrace_rescale, mul_smul, ← h1.eq_smul]
    · intro i
      rw [leftTrace_rescale]
      conv_lhs => rw [h1.eq_smul (Pivotal.leftTrace (X i) (Y i) (𝟙 (X i))), smul_smul]
      congr 1
      have h2 := hc i
      have h3 := hdp i
      have h4 := hc0 i
      rw [eq_div_iff h3] at h2
      field_simp
      rw [← h2]
    · intro i
      exact mul_ne_zero (hc0 i) (hdp i)
  have key := @IsNormalizedFrame.exists_monic_aeval_sq k _ C _ _ _ _ _ _ I _ _ X Y p
    (fun i => rescale (c i) (hc0 i) (Y i) (X i)) _ hN _ hD i
  have h5 : coeff k (Pivotal.rightTrace (X i) (Y i) (𝟙 (X i))) *
      coeff k (Pivotal.leftTrace (X i) (Y i) (𝟙 (X i))) =
      (c i * coeff k (Pivotal.rightTrace (X i) (Y i) (𝟙 (X i)))) ^ 2 := by
    have h2 := hc i
    have h3 := hdp i
    rw [eq_div_iff h3] at h2
    rw [← h2]
    ring
  rw [h5]
  exact key

end main

end SquaredNorm
