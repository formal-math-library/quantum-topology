import Canon.HigherFusion.FusionTwo.Classification.Unit
import Canon.Lemmas.HigherFusion.FusionTwo.ScalarGrayMonoid
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum

/-!
# Strict functors carry the braiding of endomorphisms of units

The functor induced by a strict functor on endomorphisms of units carries each braiding to the
braiding of the images.  For scalar models this says that it preserves the bicharacter, so that
it cannot go from a bicharacter to its inverse.

## Main definitions

* `ShortProofs.HigherFusion.pullbackFunctor`: the strict functor from the pullback of a
  bicharacter along an additive map to the bicharacter.

## Main statements

* `ShortProofs.HigherFusion.endMap_map_braiding`: the braiding is carried to the braiding.
* `ShortProofs.HigherFusion.endMap_bicharacter`: a strict functor of scalar models preserves the
  bicharacter.
* `ShortProofs.HigherFusion.endMap_map_braiding_double`: a computed braiding that is not
  symmetric.
* `ShortProofs.HigherFusion.isEmpty_functor_inverse`: no strict functor reverses it.
-/

universe w u v

open CategoryTheory Bicategory MonoidalCategory HigherFusion

namespace ShortProofs.HigherFusion

section General

variable {k : Type w} [Field k] {ι : Type} {D E : LinearGrayCat.{w, u} k ι}

/-- The induced functor carries the braiding to the braiding of the images. -/
theorem endMap_map_braiding (Φ : LinearGrayCat.Functor D E) (i : ι) (z z' : D.EndUnit i) :
    (Φ.endMap i).map (β_ z z').hom =
      eqToHom (Φ.endMap_comp i z z') ≫ (β_ ((Φ.endMap i).obj z) ((Φ.endMap i).obj z')).hom ≫
        eqToHom (Φ.endMap_comp i z' z).symm := by
  have h : eqToHom (Φ.endMap_comp i z z').symm ≫ (Φ.endMap i).map (β_ z z').hom =
      (β_ ((Φ.endMap i).obj z) ((Φ.endMap i).obj z')).hom ≫
        eqToHom (Φ.endMap_comp i z' z).symm :=
    Functor.LaxBraided.braided (F := Φ.endMap i) z z'
  rw [← h, eqToHom_trans_assoc, eqToHom_refl]
  exact (Category.id_comp _).symm

end General

section Scalar

variable {K : Type v} [Field K] {M A : Type v} [Monoid M] [AddCommMonoid A]
  {c : A → A → Kˣ} {hl : ∀ a a' b, c (a + a') b = c a b * c a' b}
  {hr : ∀ a b b', c a (b + b') = c a b * c a b'}

/-- In a scalar model the braiding of two endomorphisms of the unit is the inverse of the
bicharacter at their degrees, swapped. -/
theorem braiding_hom_val (z z' : (ScalarTwoCat.gray K M A c hl hr).EndUnit 0) :
    ScalarTwoCat.Cell.val (β_ z z').hom = ((c z'.val z.val)⁻¹ : Kˣ) := by
  have e : ∀ {a b a' b' : ScalarTwoCat K M A} {p q : a ⟶ b} {p' q' : a' ⟶ b'}
      {η : p ⟶ q} {θ : p' ⟶ q'}, a = a' → b = b' → p.val = p'.val → q.val = q'.val →
      HEq η θ → η.val = θ.val := by
    intro a b a' b' p q p' q' η θ ha hb hp hq hh
    subst ha hb
    obtain rfl := ScalarTwoCat.Arrow.ext hp
    obtain rfl := ScalarTwoCat.Arrow.ext hq
    rw [eq_of_heq hh]
  exact e (a := ⟨1⟩) (b := ⟨1⟩) (p := z ≫ z') (q := z' ≫ z)
    (congrArg ScalarTwoCat.mk (mul_one 1).symm) (congrArg ScalarTwoCat.mk (mul_one 1).symm)
    rfl rfl (((ScalarTwoCat.gray K M A c hl hr).grayMonoid 0).endUnitBraiding_inv z' z)

variable {N B : Type v} [Monoid N] [AddCommMonoid B] {c' : B → B → Kˣ}
  {hl' : ∀ a a' b, c' (a + a') b = c' a b * c' a' b}
  {hr' : ∀ a b b', c' a (b + b') = c' a b * c' a b'}

/-- A strict functor between scalar models preserves the bicharacter on endomorphisms of the
unit. -/
theorem endMap_bicharacter
    (Φ : LinearGrayCat.Functor (ScalarTwoCat.gray K M A c hl hr)
      (ScalarTwoCat.gray K N B c' hl' hr'))
    (z z' : (ScalarTwoCat.gray K M A c hl hr).EndUnit 0) :
    c' ((Φ.endMap 0).obj z).val ((Φ.endMap 0).obj z').val = c z.val z'.val := by
  have hc : z' ≫ z = z ≫ z' := ScalarTwoCat.Arrow.ext (add_comm _ _)
  let r : K := (((c z.val z'.val)⁻¹ : Kˣ) : K)
  have hβ : (β_ z' z).hom = r • eqToHom hc := ScalarTwoCat.cell_ext (by
    change ScalarTwoCat.Cell.val (β_ z' z).hom = r * _
    erw [braiding_hom_val, ScalarTwoCat.eqToHom_val, mul_one])
  have h := congrArg ScalarTwoCat.Cell.val (endMap_map_braiding Φ 0 z' z)
  rw [hβ, Functor.map_smul, eqToHom_map] at h
  erw [ScalarTwoCat.smul_val, ScalarTwoCat.eqToHom_val, ScalarTwoCat.comp_val,
    ScalarTwoCat.comp_val, ScalarTwoCat.eqToHom_val, ScalarTwoCat.eqToHom_val,
    braiding_hom_val, mul_one, one_mul, mul_one] at h
  exact inv_injective (Units.ext h.symm)

end Scalar

section Pullback

variable (K : Type v) [Field K] (M : Type v) [Monoid M] {A B : Type v} [AddCommMonoid A]
  [AddCommMonoid B] (c : B → B → Kˣ) (hl : ∀ a a' b, c (a + a') b = c a b * c a' b)
  (hr : ∀ a b b', c a (b + b') = c a b * c a b') (φ : A →+ B)

/-- An additive map of degrees, as a strict 2-functor of scalar 2-categories. -/
def degreeFun : LinearTwoFun (ScalarTwoCat.twoCat K M A) (ScalarTwoCat.twoCat K M B)
    (fun x => ⟨x.pt⟩) where
  map _ _ := ScalarTwoCat.translate (O' := M) (A' := B) (fun o => o) φ (RingHom.id K)
  linear _ _ := ⟨{ map_add := rfl }, { map_smul := fun _ _ => rfl }⟩
  map_id _ := ScalarTwoCat.Arrow.ext (map_zero φ)
  map_comp _ _ := ScalarTwoCat.Arrow.ext (map_add φ _ _)
  map_whiskerLeft _ _ _ _ := ScalarTwoCat.cell_ext (by
    erw [ScalarTwoCat.comp_val, ScalarTwoCat.comp_val, ScalarTwoCat.eqToHom_val,
      ScalarTwoCat.eqToHom_val, one_mul, mul_one]
    rfl)
  map_whiskerRight _ _ := ScalarTwoCat.cell_ext (by
    erw [ScalarTwoCat.comp_val, ScalarTwoCat.comp_val, ScalarTwoCat.eqToHom_val,
      ScalarTwoCat.eqToHom_val, one_mul, mul_one]
    rfl)

/-- An additive map of degrees is a strict functor from the pullback of a bicharacter. -/
def pullbackFunctor : LinearGrayCat.Functor
    (ScalarTwoCat.gray K M A (fun a b => c (φ a) (φ b))
      (fun a a' b => by rw [map_add, hl]) fun a b b' => by rw [map_add, hr])
    (ScalarTwoCat.gray K M B c hl hr) where
  obj _ _ x := ⟨x.pt⟩
  fn _ _ := degreeFun K M φ
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left _ _ _ := ScalarTwoCat.functor_heq rfl rfl (fun _ => rfl) fun _ => rfl
  fn_right _ _ _ := ScalarTwoCat.functor_heq rfl rfl (fun _ => rfl) fun _ => rfl
  fn_interchange _ _ := ScalarTwoCat.cell_heq rfl rfl (map_add φ _ _) (map_add φ _ _) rfl

end Pullback

section Lines

/-- The bicharacter `q ^ (m * n)` of the natural numbers is additive on the left. -/
theorem pow_mul_add_left (q : ℚˣ) (a a' b : ℕ) :
    q ^ ((a + a') * b) = q ^ (a * b) * q ^ (a' * b) := by
  rw [add_mul, pow_add]

/-- The bicharacter `q ^ (m * n)` of the natural numbers is additive on the right. -/
theorem pow_mul_add_right (q : ℚˣ) (a b b' : ℕ) :
    q ^ (a * (b + b')) = q ^ (a * b) * q ^ (a * b') := by
  rw [mul_add, pow_add]

/-- Lines graded by the natural numbers with interchange `q ^ (m * n)`. -/
abbrev lines (q : ℚˣ) : LinearGrayCat.{0, 0} ℚ (Fin 1) :=
  ScalarTwoCat.gray ℚ PUnit ℕ (fun m n => q ^ (m * n)) (pow_mul_add_left q) (pow_mul_add_right q)

/-- The generator of the endomorphisms of the unit of lines. -/
abbrev lineGen (q : ℚˣ) : (lines q).EndUnit 0 :=
  (⟨1, rfl⟩ : ScalarTwoCat.Arrow (k := ℚ) (A := ℕ) ⟨(1 : PUnit)⟩ ⟨(1 : PUnit)⟩)

/-- Doubling the degrees carries the braiding `1/16` of the generator, which is not symmetric, to
the braiding of the element of degree two of lines with interchange `2 ^ (m * n)`. -/
theorem endMap_map_braiding_double :
    let Φ := pullbackFunctor ℚ PUnit.{1} (fun m n : ℕ => Units.mk0 (2 : ℚ) two_ne_zero ^ (m * n))
      (pow_mul_add_left _) (pow_mul_add_right _) (nsmulAddMonoidHom (α := ℕ) 2)
    ∀ z, z.val = 1 →
      ScalarTwoCat.Cell.val ((Φ.endMap 0).map (β_ z z).hom) = (1 / 16 : ℚ) ∧
      ScalarTwoCat.Cell.val (β_ ((Φ.endMap 0).obj z) ((Φ.endMap 0).obj z)).hom = (1 / 16 : ℚ) ∧
      (β_ z z).hom ≫ (β_ z z).hom ≠ 𝟙 (z ⊗ z) := by
  intro Φ z hz
  have h₁ : ScalarTwoCat.Cell.val (β_ z z).hom = (1 / 16 : ℚ) := by
    rw [braiding_hom_val, hz]
    norm_num
  have h₂ : ScalarTwoCat.Cell.val
      (β_ ((Φ.endMap 0).obj z) ((Φ.endMap 0).obj z)).hom = (1 / 16 : ℚ) := by
    rw [braiding_hom_val]
    change (((Units.mk0 (2 : ℚ) two_ne_zero ^ ((2 * z.val) * (2 * z.val)))⁻¹ : ℚˣ) : ℚ) = _
    rw [hz]
    norm_num
  refine ⟨?_, h₂, fun h => ?_⟩
  · exact h₁
  · have h' := congrArg ScalarTwoCat.Cell.val h
    erw [ScalarTwoCat.comp_val, ScalarTwoCat.id_val, h₁] at h'
    norm_num at h'

/-- No strict functor reverses the braiding: none goes from lines with interchange
`2 ^ (m * n)` to lines with the inverse interchange. -/
theorem isEmpty_functor_inverse :
    IsEmpty (LinearGrayCat.Functor (lines (Units.mk0 2 two_ne_zero))
      (lines (Units.mk0 2 two_ne_zero)⁻¹)) := by
  refine ⟨fun Φ => ?_⟩
  have h : (((Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ ^
      (((Φ.endMap 0).obj (lineGen _)).val * ((Φ.endMap 0).obj (lineGen _)).val) : ℚˣ) : ℚ) =
      ((Units.mk0 (2 : ℚ) two_ne_zero ^ (1 * 1) : ℚˣ) : ℚ) :=
    congrArg Units.val (endMap_bicharacter Φ (lineGen _) (lineGen _))
  rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] at h
  norm_num at h
  have : ((2 : ℚ)⁻¹) ^ (((Φ.endMap 0).obj (lineGen _)).val *
      ((Φ.endMap 0).obj (lineGen _)).val) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  norm_num at this
  linarith

/-- A strict endofunctor of lines with interchange `2 ^ (m * n)` fixes the generator. -/
theorem endMap_lineGen_val
    (Φ : LinearGrayCat.Functor (lines (Units.mk0 2 two_ne_zero))
      (lines (Units.mk0 2 two_ne_zero))) :
    ((Φ.endMap 0).obj (lineGen _)).val = 1 := by
  have h := congrArg Units.val (endMap_bicharacter Φ (lineGen _) (lineGen _))
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at h
  have h' : ((Φ.endMap 0).obj (lineGen _)).val * ((Φ.endMap 0).obj (lineGen _)).val = 1 := by
    exact_mod_cast pow_right_injective₀ (two_pos : (0 : ℚ) < 2) (by norm_num) h
  exact Nat.eq_one_of_mul_eq_one_right h'

end Lines

end ShortProofs.HigherFusion
