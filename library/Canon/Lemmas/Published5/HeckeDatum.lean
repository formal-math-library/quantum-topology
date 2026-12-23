/-
The determinant of a Hecke datum.
-/
import Canon.Lemmas.Published5.HeckeTowerObjects
import Canon.Published5.KazhdanWenzl.HeckeDatum

/-!
# The determinant of a Hecke datum

Let `H` be a Hecke datum of rank `d` on an object `X`.

* `Published5.KazhdanWenzl.HeckeDatum.codet_comp_det`: the projection of `X^{⊗d}` onto the quantum
  determinant is the path idempotent of the standard tableau with one column.
* `Published5.KazhdanWenzl.HeckeDatum.nonempty_obj_column_iso`: the object of the column with `d`
  cells is the unit object.
* `Published5.KazhdanWenzl.HeckeDatum.exists_det_eq_smul`, `twist_eq`: two Hecke data with the same
  action of the Hecke algebras have the same determinant, up to a scalar, and the same twist.
-/

namespace Published5.KazhdanWenzl.HeckeDatum

open CategoryTheory MonoidalCategory BraidRep FrobeniusSchur HeckeAlgebraB.Seminormal

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {q : k} {hq : IsGeneric q}
  {d : ℕ} {X : C} (H : HeckeDatum hq d X)

/-- A generator of the Hecke algebra acts on the path idempotent of the column as `-1`. -/
theorem T_mul_pathIdempotent_column (hq : IsGeneric q) (i : Fin (d - 1)) :
    HeckeAlgebraB.T (q - 1) q i * pathIdempotent hq (YoungDiagram.Std.column d) =
      -pathIdempotent hq (YoungDiagram.Std.column d) := by
  obtain ⟨t, rfl⟩ := exists_unit_eq hq
  rw [pathIdempotent_eq_matUnit ((isGeneric_iff_admissible t).1 hq)]
  exact HeckeAlgebraB.ContentRep.T_mul_signIdem _ i

/-- The Hecke algebra acts on the determinant through the character by which it acts on the path
idempotent of the column. -/
theorem exists_hom_comp (x : HeckeAlgebraB k (q - 1) q d) :
    ∃ c : k, H.det ≫ H.hom d x = c • H.det ∧ H.hom d x ≫ H.codet = c • H.codet ∧
      x * pathIdempotent hq (YoungDiagram.Std.column d) =
        c • pathIdempotent hq (YoungDiagram.Std.column d) := by
  induction x using HeckeAlgebraB.induction_on with
  | scalar c =>
    exact ⟨c, by rw [H.hom_algebraMap]; simp, by rw [H.hom_algebraMap]; simp,
      by rw [Algebra.smul_def]⟩
  | gen i =>
    exact ⟨-1, by rw [H.det_comp_hom_T]; simp, by rw [H.hom_T_comp_codet]; simp,
      by rw [T_mul_pathIdempotent_column]; simp⟩
  | add x y hx hy =>
    obtain ⟨a, h1, h2, h3⟩ := hx
    obtain ⟨b, h4, h5, h6⟩ := hy
    exact ⟨a + b, by rw [map_add, add_smul, ← h1, ← h4]; exact Preadditive.comp_add _ _ _ _ _ _,
      by rw [map_add, add_smul, ← h2, ← h5]; exact Preadditive.add_comp _ _ _ _ _ _,
      by rw [add_mul, h3, h6, add_smul]⟩
  | mul x y hx hy =>
    obtain ⟨a, h1, h2, h3⟩ := hx
    obtain ⟨b, h4, h5, h6⟩ := hy
    refine ⟨a * b, ?_, ?_, ?_⟩
    · rw [H.hom_mul, ← Category.assoc, h4, Linear.smul_comp, h1, smul_smul, mul_comm]
    · rw [H.hom_mul, Category.assoc, h2, Linear.comp_smul, h5, smul_smul]
    · rw [mul_assoc, h6, mul_smul_comm, h3, smul_smul, mul_comm]

/-- The path idempotent of the column fixes the determinant. -/
theorem hom_pathIdempotent_column :
    H.det ≫ H.hom d (pathIdempotent hq (YoungDiagram.Std.column d)) = H.det ∧
      H.hom d (pathIdempotent hq (YoungDiagram.Std.column d)) ≫ H.codet = H.codet := by
  obtain ⟨c, h1, h2, h3⟩ := H.exists_hom_comp (pathIdempotent hq (YoungDiagram.Std.column d))
  have h0 : pathIdempotent hq (YoungDiagram.Std.column d) ≠ 0 := by
    intro h
    have h4 : YoungDiagram.colLen (YoungDiagram.Std.column d).shape 0 ≤ d := by
      by_contra h5
      have h6 := YoungDiagram.Std.mem_shape_column.1
        (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 h5))
      exact lt_irrefl _ h6.2
    refine not_lt.2 h4 ((H.hom_pathIdempotent_eq_zero_iff _).1 ?_)
    rw [h, map_zero]
  rw [pathIdempotent_mul_self] at h3
  have hc : c = 1 := by
    have h5 : (c - 1) • pathIdempotent hq (YoungDiagram.Std.column d) = 0 := by
      rw [sub_smul, one_smul, ← h3, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h5).resolve_right h0)
  rw [hc, one_smul] at h1 h2
  exact ⟨h1, h2⟩

/-- The determinant is not zero. -/
theorem det_ne_zero : H.det ≠ 0 := by
  intro h
  have h1 := H.det_comp_codet
  rw [h, Limits.zero_comp] at h1
  have h2 : H.hom 0 (pathIdempotent hq default) = 0 :=
    (Category.comp_id _).symm.trans ((congrArg _ h1.symm).trans Limits.comp_zero)
  obtain ⟨j, -⟩ := YoungDiagram.Std.mem_shape.1
    (YoungDiagram.mem_iff_lt_colLen.2 ((H.hom_pathIdempotent_eq_zero_iff _).1 h2))
  exact j.elim0

/-- **The projection onto the determinant** is the path idempotent of the standard tableau with one
column. -/
theorem codet_comp_det :
    H.codet ≫ H.det = H.hom d (pathIdempotent hq (YoungDiagram.Std.column d)) := by
  obtain ⟨h1, h2⟩ := H.hom_pathIdempotent_column
  obtain ⟨x, hx⟩ := H.surjective d (H.codet ≫ H.det)
  obtain ⟨c, hc⟩ := exists_pathIdempotent_mul_mul_eq_smul hq (YoungDiagram.Std.column d) x
  have h3 := congrArg (H.hom d) hc
  rw [H.hom_mul, H.hom_mul, hx, map_smul, Category.assoc, h1, ← Category.assoc, h2] at h3
  have h4 : H.det = c • H.det := by
    have h5 : H.det ≫ H.codet ≫ H.det = c • H.det := (congrArg (H.det ≫ ·) h3).trans
      ((Linear.comp_smul _ _ _ _ _ _).trans (congrArg (c • ·) h1))
    rwa [← Category.assoc, H.det_comp_codet, Category.id_comp] at h5
  have hc' : c = 1 := by
    have h5 : (c - 1) • H.det = 0 := by rw [sub_smul, one_smul, ← h4, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h5).resolve_right H.det_ne_zero)
  rw [h3, hc', one_smul]

/-- The object of the column with `d` cells is the unit object. -/
theorem nonempty_obj_column_iso [IsIdempotentComplete C] :
    Nonempty (H.obj (YoungDiagram.Std.column d).shape ≅ 𝟙_ C) :=
  H.nonempty_obj_iso (YoungDiagram.Std.column d).card_shape _ ⟨H.det, H.codet, H.det_comp_codet⟩
    H.codet_comp_det

/-- Two Hecke data with the same action of the Hecke algebras have the same determinant, up to a
scalar. -/
theorem exists_det_eq_smul (H' : HeckeDatum hq d X) (h : H'.toHeckeTower = H.toHeckeTower) :
    ∃ c : k, c ≠ 0 ∧ H'.det = c • H.det ∧ H.codet = c • H'.codet := by
  have h1 : H'.codet ≫ H'.det = H.codet ≫ H.det := by
    rw [codet_comp_det, codet_comp_det, h]
  obtain ⟨c, hc⟩ := H.exists_eq_smul_id_of_le_one (Nat.zero_le 1) (H'.det ≫ H.codet)
  have h2 : H'.det ≫ H.codet = c • 𝟙 (𝟙_ C) := hc
  have h3 : H'.det = c • H.det := by
    have h4 := congrArg (H'.det ≫ ·) h1
    simpa [← Category.assoc, H'.det_comp_codet, h2] using h4
  refine ⟨c, ?_, h3, ?_⟩
  · rintro rfl
    exact H'.det_ne_zero (by rw [h3, zero_smul])
  · have h4 := congrArg (· ≫ H.codet) h1
    simpa [H.det_comp_codet, h2] using h4.symm

/-- The twist, as the scalar by which `X` is moved across the determinant. -/
theorem twist_smul_id : ((ρ_ X).inv ≫ X ◁ H.det) ≫
    H.hom (d + 1) (HeckeAlgebraB.braidElt (q - 1) q d) ≫ (tensorPowShift X d).inv ≫
      H.codet ▷ X ≫ (λ_ X).hom = H.twist • 𝟙 X := by
  have key : ∀ {P Q : C} (e : P ⊗ X ≅ Q) (a : 𝟙_ C ⟶ P) (b : P ⟶ 𝟙_ C) (f : X ⊗ P ⟶ Q) (z : k),
      a ≫ b = 𝟙 _ → ((ρ_ X).inv ≫ X ◁ a) ≫ f = z • ((λ_ X).inv ≫ a ▷ X ≫ e.hom) →
        ((ρ_ X).inv ≫ X ◁ a) ≫ f ≫ e.inv ≫ b ▷ X ≫ (λ_ X).hom = z • 𝟙 X := by
    intro P Q e a b f z h h'
    rw [← Category.assoc, h', Linear.smul_comp]
    simp only [Category.assoc, e.hom_inv_id_assoc, ← comp_whiskerRight_assoc, h]
    simp
  exact key (tensorPowShift X d) _ _ _ _ H.det_comp_codet H.det_comp_hom_braidElt

/-- Two Hecke data with the same action of the Hecke algebras have the same twist. -/
theorem twist_eq (H' : HeckeDatum hq d X)
    (h : H'.toHeckeTower = H.toHeckeTower) : H'.twist = H.twist := by
  obtain ⟨c, -, h1, h2⟩ := H.exists_det_eq_smul H' h
  have key : ∀ {P Q : C} (g : Q ⟶ P ⊗ X) (a : 𝟙_ C ⟶ P) (b : P ⟶ 𝟙_ C) (f : X ⊗ P ⟶ Q),
      ((ρ_ X).inv ≫ X ◁ (c • a)) ≫ f ≫ g ≫ b ▷ X ≫ (λ_ X).hom =
        ((ρ_ X).inv ≫ X ◁ a) ≫ f ≫ g ≫ (c • b) ▷ X ≫ (λ_ X).hom := by
    intro P Q g a b f
    simp [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]
  have h3 := H'.twist_smul_id
  rw [h, h1] at h3
  have h4 := H.twist_smul_id
  rw [h2] at h4
  have h5 : (H'.twist - H.twist) • 𝟙 X = 0 := by
    rw [sub_smul, ← h3, ← h4, sub_eq_zero]
    exact key _ _ _ _
  exact sub_eq_zero.1 ((smul_eq_zero.1 h5).resolve_right
    (H.id_ne_zero (one_le_two.trans H.two_le)))

end Published5.KazhdanWenzl.HeckeDatum
