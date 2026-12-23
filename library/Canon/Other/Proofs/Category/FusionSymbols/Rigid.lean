import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Category.FusionSymbols
import Canon.Other.Proofs.Lemmas.Category.GradedVect

/-!
# Duals and fusion categories from 6j-symbols

If each simple object `x` of a system of 6j-symbols has a dual, that is an object `y` with the unit
occurring in both products and a scalar inverting the two 6j-symbols of the triples `x, y, x` and
`y, x, y` at the unit, the category that the system defines is rigid; with finitely many simple
objects it is then a fusion category.
-/

namespace Canon

open CategoryTheory MonoidalCategory GradedVect

universe v u

namespace FusionSymbols

section CommRing

variable {k : Type v} [CommRing k] {L : Type u} (S : FusionSymbols k L)

/-- Whether `y` can be a dual of the simple object `x`: the unit occurs in `x ⊗ y` and in `y ⊗ x`,
and one scalar inverts both zigzag coefficients. -/
def IsDualPair (x y : L) : Prop :=
  S.unit ∈ S.fusion x y ∧ S.unit ∈ S.fusion y x ∧
    ∃ c : k, S.F x y x x S.unit S.unit * c = 1 ∧ S.Finv y x y y S.unit S.unit * c = 1

variable {S} {X Y : GradedVect k L} (e : X.Index ≃ Y.Index)
  (he : ∀ s, S.IsDualPair (X.degree s) (Y.degree (e s)))

open scoped Classical in
/-- The coevaluation of two bases in dual degrees. -/
noncomputable def coev : (single S.unit : GradedVect k L) ⟶ S.tensor X Y :=
  have _ := he
  homMk (fun _ b => if b.1.2 = e b.1.1 ∧ b.2.1 = S.unit then 1 else 0)
    fun _ _ h => if_neg fun hb => h hb.2.symm

open scoped Classical in
/-- The evaluation of two bases in dual degrees, scaled by the inverse of the zigzag
coefficient. -/
noncomputable def ev : S.tensor Y X ⟶ (single S.unit : GradedVect k L) :=
  homMk (fun a _ => if a.1.1 = e a.1.2 ∧ a.2.1 = S.unit then (he a.1.2).2.2.choose else 0)
    fun _ _ h => if_neg fun ha => h ha.2

open scoped Classical in
theorem associatorHom_ev (m : (S.tensor (S.tensor X Y) X).Index)
    (c : (S.tensor X (single S.unit)).Index) :
    matrix (S.associatorHom X Y X ≫ S.tensorMap (𝟙 X) (ev e he)) m c =
      if m.1.1.1.1 = c.1.1 ∧ m.1.1.1.2 = e m.1.2 ∧ m.2.1 = c.2.1 then
        S.F (X.degree m.1.1.1.1) (Y.degree m.1.1.1.2) (X.degree m.1.2) m.2.1 m.1.1.2.1 S.unit *
          (he m.1.2).2.2.choose
      else 0 := by
  simp only [matrix_comp, Matrix.mul_apply, associatorHom, tensorMap, ev, matrix_homMk,
    matrix_id_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
    ((S.sum_right_collapse m.1.1.1.1 m.1.1.1.2 m.1.2 m.2.1
      (fun q => if q = S.unit then
        if m.1.1.1.1 = c.1.1 ∧ m.1.1.1.2 = e m.1.2 ∧ m.2.1 = c.2.1 then
          S.F (X.degree m.1.1.1.1) (Y.degree m.1.1.1.2) (X.degree m.1.2) m.2.1 m.1.1.2.1 q *
            (he m.1.2).2.2.choose
        else 0 else 0)
      fun q hq => by
        rw [S.F_eq_zero _ _ _ _ _ _ (fun h => hq h.2.2.2), zero_mul, ite_self, ite_self]).trans ?_)
  · simp only [ite_mul, mul_ite, one_mul, mul_zero, zero_mul, ← ite_and]
    refine if_ctx_congr ?_ ?_ fun _ => rfl
    · constructor <;> intro h <;> grind
    · intro h
      grind
  · rw [Finset.sum_ite_eq']
    split_ifs with h₁ h₂ <;> try rfl
    rw [S.F_eq_zero _ _ _ _ _ _ (fun h => h₁ h.2.2.1), zero_mul]

open scoped Classical in
theorem evaluation_coevaluation :
    S.tensorMap (coev e he) (𝟙 X) ≫ S.associatorHom X Y X ≫ S.tensorMap (𝟙 X) (ev e he) =
      S.leftUnitorHom X ≫ S.rightUnitorInv X := by
  ext a c
  have ha := a.2.2
  have hc := c.2.2
  simp only [S.unit_fusion, Finset.mem_singleton] at ha
  simp only [S.fusion_unit, Finset.mem_singleton] at hc
  rw [matrix_comp, Matrix.mul_apply]
  simp only [associatorHom_ev]
  simp only [tensorMap, coev, leftUnitorHom, rightUnitorInv, matrix_homMk,
    matrix_comp, Matrix.mul_apply, matrix_id_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_)
    ((S.sum_left_collapse c.1.1 (e a.1.2) a.1.2 a.2.1
      (fun p => if p = S.unit then
        if c.1.1 = a.1.2 then
          S.F (X.degree c.1.1) (Y.degree (e a.1.2)) (X.degree a.1.2) a.2.1 p S.unit *
            (he a.1.2).2.2.choose
        else 0 else 0)
      fun p hp => by
        rw [S.F_eq_zero _ _ _ _ _ _ (fun h => hp h.2.1), zero_mul, ite_self, ite_self]).trans ?_)
  · simp only [← ite_and]
    have hinj : ∀ x y, e x = e y → x = y := fun _ _ h => e.injective h
    refine if_ctx_congr ?_ ?_ fun _ => rfl
    · constructor <;> intro h <;> grind
    · intro h
      grind
  · rw [Finset.sum_ite_eq']
    by_cases h : c.1.1 = a.1.2
    · obtain ⟨hu, -, hc'⟩ := he a.1.2
      rw [if_pos h, if_pos (h ▸ hu), if_pos h, ha, h]
      exact hc'.choose_spec.1
    · rw [if_neg h, ite_self, if_neg h]

open scoped Classical in
theorem associatorInv_ev (m : (S.tensor Y (S.tensor X Y)).Index)
    (c : (S.tensor (single S.unit) Y).Index) :
    matrix (S.associatorInv Y X Y ≫ S.tensorMap (ev e he) (𝟙 Y)) m c =
      if m.1.1 = e m.1.2.1.1 ∧ m.1.2.1.2 = c.1.2 ∧ m.2.1 = c.2.1 ∧
          S.unit ∈ S.fusion (Y.degree m.1.1) (X.degree m.1.2.1.1) ∧
          m.2.1 ∈ S.fusion S.unit (Y.degree m.1.2.1.2) then
        S.Finv (Y.degree m.1.1) (X.degree m.1.2.1.1) (Y.degree m.1.2.1.2) m.2.1 m.1.2.2.1 S.unit *
          (he m.1.2.1.1).2.2.choose
      else 0 := by
  simp only [matrix_comp, Matrix.mul_apply, associatorInv, tensorMap, ev, matrix_homMk,
    matrix_id_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
    ((S.sum_left_collapse m.1.1 m.1.2.1.1 m.1.2.1.2 m.2.1
      (fun p => if p = S.unit then
        if m.1.1 = e m.1.2.1.1 ∧ m.1.2.1.2 = c.1.2 ∧ m.2.1 = c.2.1 ∧
            m.2.1 ∈ S.fusion S.unit (Y.degree m.1.2.1.2) then
          S.Finv (Y.degree m.1.1) (X.degree m.1.2.1.1) (Y.degree m.1.2.1.2) m.2.1 m.1.2.2.1 p *
            (he m.1.2.1.1).2.2.choose
        else 0 else 0)
      fun p hp => by
        by_cases h : p = S.unit
        · subst h
          rw [if_pos rfl, if_neg fun h => hp h.2.2.2]
        · rw [if_neg h]).trans ?_)
  · simp only [ite_mul, mul_ite, mul_one, mul_zero, zero_mul, ← ite_and]
    refine if_ctx_congr ?_ ?_ fun _ => rfl
    · constructor <;> intro h <;> grind
    · intro h
      grind
  · rw [Finset.sum_ite_eq', ← ite_and]
    exact if_congr (by grind) rfl rfl

open scoped Classical in
theorem coevaluation_evaluation :
    S.tensorMap (𝟙 Y) (coev e he) ≫ S.associatorInv Y X Y ≫ S.tensorMap (ev e he) (𝟙 Y) =
      S.rightUnitorHom Y ≫ S.leftUnitorInv Y := by
  ext a c
  have ha := a.2.2
  have hc := c.2.2
  simp only [S.fusion_unit, Finset.mem_singleton] at ha
  simp only [S.unit_fusion, Finset.mem_singleton] at hc
  rw [matrix_comp, Matrix.mul_apply]
  simp only [associatorInv_ev]
  simp only [tensorMap, coev, rightUnitorHom, leftUnitorInv, matrix_homMk,
    matrix_comp, Matrix.mul_apply, matrix_id_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_)
    ((S.sum_right_collapse a.1.1 (e.symm a.1.1) a.1.1 a.2.1
      (fun q => if q = S.unit then
        if c.1.2 = a.1.1 ∧ S.unit ∈ S.fusion (Y.degree a.1.1) (X.degree (e.symm a.1.1)) ∧
            a.2.1 ∈ S.fusion (Y.degree a.1.1) q ∧ a.2.1 ∈ S.fusion S.unit (Y.degree a.1.1) then
          S.Finv (Y.degree a.1.1) (X.degree (e.symm a.1.1)) (Y.degree a.1.1) a.2.1 q S.unit *
            (he (e.symm a.1.1)).2.2.choose
        else 0 else 0)
      fun q hq => by
        by_cases h : q = S.unit
        · rw [if_pos h, if_neg fun h' => hq h'.2.2.1]
        · rw [if_neg h]).trans ?_)
  · simp only [← ite_and]
    refine if_ctx_congr ?_ ?_ fun _ => rfl
    · constructor <;> intro h <;> grind [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · intro h
      grind [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  · rw [Finset.sum_ite_eq']
    obtain ⟨hu, hu', hc'⟩ := he (e.symm a.1.1)
    rw [e.apply_symm_apply] at hu hu'
    by_cases h : c.1.2 = a.1.1
    · rw [if_pos hu, if_pos ⟨h, hu', by simp [S.fusion_unit, ha], by simp [S.unit_fusion, ha]⟩,
        if_pos h, ha]
      convert hc'.choose_spec.2 using 3 <;> simp
    · rw [if_neg h]
      simp [h]

/-- An exact pairing of two based spaces in dual degrees. -/
@[instance_reducible]
noncomputable def exactPairing : @ExactPairing S.Cat _ _ X Y where
  coevaluation' := coev e he
  evaluation' := ev e he
  coevaluation_evaluation' := coevaluation_evaluation e he
  evaluation_coevaluation' := evaluation_coevaluation e he

variable (S)

/-- The based space on the same basis with all degrees replaced by dual ones. -/
abbrev dualObj (d : L → L) (X : GradedVect k L) : GradedVect k L :=
  ⟨X.Index, d ∘ X.degree⟩

/-- The category of a system of 6j-symbols in which every simple object has duals on both sides is
rigid. The duals have the same bases, in dual degrees. -/
@[instance_reducible]
noncomputable def rigidCategory (d : L → L) (hr : ∀ x, S.IsDualPair x (d x))
    (hl : ∀ x, S.IsDualPair (d x) x) : RigidCategory S.Cat where
  rightDual X :=
    { rightDual := dualObj d X
      exact := exactPairing (X := (X : GradedVect k L)) (Y := dualObj d X) (Equiv.refl _)
        fun _ => hr _ }
  leftDual X :=
    { leftDual := dualObj d X
      exact := exactPairing (X := dualObj d X) (Y := (X : GradedVect k L)) (Equiv.refl _)
        fun _ => hl _ }

open scoped Classical in
/-- The inverse associativity matrix is determined by being a right inverse. -/
theorem Finv_eq_of_sum {x y z w : L} (G : L → L → k)
    (hG : ∀ p p', p ∈ S.fusion x y → w ∈ S.fusion p z → p' ∈ S.fusion x y → w ∈ S.fusion p' z →
      ∑ q ∈ S.fusion y z, S.F x y z w p q * G q p' = if p = p' then 1 else 0)
    {q p : L} (hq : q ∈ S.fusion y z) (hwq : w ∈ S.fusion x q) (hp : p ∈ S.fusion x y)
    (hwp : w ∈ S.fusion p z) : S.Finv x y z w q p = G q p := by
  have h₁ : ∑ a ∈ S.fusion x y, S.Finv x y z w q a * ∑ b ∈ S.fusion y z, S.F x y z w a b * G b p =
      S.Finv x y z w q p := by
    rw [Finset.sum_eq_single p (fun a ha hap => ?_) fun h => absurd hp h,
      hG p p hp hwp hp hwp, if_pos rfl, mul_one]
    by_cases hwa : w ∈ S.fusion a z
    · rw [hG a p ha hwa hp hwp, if_neg hap, mul_zero]
    · rw [Finset.sum_eq_zero fun b _ => by
        rw [S.F_eq_zero _ _ _ _ _ _ (fun h => hwa h.2.1), zero_mul], mul_zero]
  have h₂ : ∑ a ∈ S.fusion x y, S.Finv x y z w q a * ∑ b ∈ S.fusion y z, S.F x y z w a b * G b p =
      G q p := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rw [Finset.sum_eq_single q (fun b hb hbq => ?_) fun h => absurd hq h,
      S.sum_Finv_mul_F hq hwq hq hwq, if_pos rfl, one_mul]
    by_cases hwb : w ∈ S.fusion x b
    · rw [S.sum_Finv_mul_F hq hwq hb hwb, if_neg (Ne.symm hbq), zero_mul]
    · rw [Finset.sum_eq_zero fun a _ => by
        rw [S.F_eq_zero _ _ _ _ _ _ (fun h => hwb h.2.2.2), mul_zero], zero_mul]
  exact h₁.symm.trans h₂

end CommRing

section Field

variable {k : Type v} [Field k] {L : Type u} (S : FusionSymbols k L)

/-- With finitely many simple objects, the category of a system of 6j-symbols with duals is a
fusion category. -/
theorem isFusionCategory [Finite L] [RigidCategory S.Cat] : IsFusionCategory k S.Cat where
  isSemisimpleObject := GradedVect.isSemisimpleCategory.isSemisimpleObject
  finiteDimensional_hom X Y := GradedVect.finite_hom X Y
  finite_simpleClass := Finite.of_surjective _ GradedVect.bijective_simpleClassSingle.surjective
  finrank_end_unit :=
    (GradedVect.isSplittingFamily_single (k := k)).finrank_end_eq_one S.unit

end Field

end FusionSymbols

end Canon
