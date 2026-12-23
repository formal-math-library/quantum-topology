import Canon.Lemmas.ModifiedTrace.BraidClosure
import Canon.Lemmas.QuiverSeries.Bridge.Model
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Mathlib.Algebra.Field.ZMod

/-!
# The trefoil is not the unknot

The closure of three crossings of two strands is a trefoil, the closure of one strand an unknot; any
number of full turns of a strand gives them any framing. A ribbon category over the field with `11`
elements, in which the value of the trefoil is zero and that of the unknot is not, tells them apart
for all framings.
-/

open CategoryTheory MonoidalCategory SLnSkein TensorCat

noncomputable section

namespace TangleB.FT

universe w v u

section Value

variable {K : Type w} [Field K] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {X : C} {z a c : K}

/-- The value of a trefoil on an object with the relation `β - β⁻¹ = z`. -/
theorem ribbonTrace_three_crossings (hθ : IsTwist θ)
    (hβ : (β_ X X).hom - (β_ X X).inv = z • 𝟙 (X ⊗ X)) (ha : θ.hom.app X = a • 𝟙 X)
    (hc : ribbonDim θ X = c • 𝟙 (𝟙_ C)) (b : K) :
    ribbonTrace θ ((b • 𝟙 X) ▷ X ≫ (β_ X X).hom ≫ (β_ X X).hom ≫ (β_ X X).hom) =
      (b * ((1 + z ^ 2) * a * c + z * c ^ 2)) • 𝟙 (𝟙_ C) := by
  have h2 : (β_ X X).hom ≫ (β_ X X).hom = 𝟙 _ + z • (β_ X X).hom := by
    rw [sub_eq_iff_eq_add] at hβ
    nth_rewrite 2 [hβ]
    rw [Preadditive.comp_add, Linear.comp_smul, Category.comp_id, Iso.hom_inv_id, add_comm]
  have h3 : (β_ X X).hom ≫ (β_ X X).hom ≫ (β_ X X).hom = (1 + z ^ 2) • (β_ X X).hom + z • 𝟙 _ := by
    rw [h2, Preadditive.comp_add, Linear.comp_smul, h2, Category.comp_id, smul_add, smul_smul,
      add_smul, one_smul, pow_two]
    abel
  have hb : ribbonTrace θ (β_ X X).hom = (a * c) • 𝟙 (𝟙_ C) := by
    rw [ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ]
    refine (congrArg (ribbonTrace θ) (ModifiedTrace.rightPartialTrace_braiding θ X)).trans ?_
    rw [ha, ribbonTrace_smul, mul_smul]
    exact congrArg (a • ·) hc
  have h1 : ribbonTrace θ (𝟙 (X ⊗ X)) = (c * c) • 𝟙 (𝟙_ C) := by
    refine (ribbonDim_tensor hθ X X).trans ?_
    rw [hc]
    exact (Linear.smul_comp _ _ _ _ _ _).trans (by
      rw [Linear.comp_smul, Category.comp_id, smul_smul])
  rw [h3, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
    ribbonTrace_smul, ribbonTrace_add, ribbonTrace_smul, ribbonTrace_smul, hb, h1]
  simp only [smul_smul, ← add_smul]
  congr 1
  ring

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]
  [RightRigidCategory C] in
/-- The powers of a scalar automorphism are scalars. -/
theorem exists_zpow_hom_eq_smul {φ : Aut X} (ha : a ≠ 0) (hφ : φ.hom = a • 𝟙 X) (m : ℤ) :
    ∃ b : K, b ≠ 0 ∧ (φ ^ m).hom = b • 𝟙 X := by
  have hinv : φ.inv = a⁻¹ • 𝟙 X := by
    have h : φ.hom ≫ φ.inv = 𝟙 X := φ.hom_inv_id
    rw [hφ, Linear.smul_comp, Category.id_comp] at h
    rw [← h, smul_smul, inv_mul_cancel₀ ha, one_smul]
  induction m with
  | zero => exact ⟨1, one_ne_zero, (one_smul K _).symm⟩
  | succ m ih =>
    obtain ⟨b, hb, h⟩ := ih
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [zpow_add_one]
    show φ.hom ≫ (φ ^ (m : ℤ)).hom = _
    rw [hφ, h, Linear.smul_comp, Category.id_comp, smul_smul]
  | pred m ih =>
    obtain ⟨b, hb, h⟩ := ih
    refine ⟨a⁻¹ * b, mul_ne_zero (inv_ne_zero ha) hb, ?_⟩
    rw [zpow_sub_one]
    show φ.inv ≫ (φ ^ (-(m : ℤ))).hom = _
    rw [hinv, h, Linear.smul_comp, Category.id_comp, smul_smul]

end Value

/-- A strand with `m` full turns. -/
def turnedStrand (m : ℤ) : of [true] ⟶ of [true] :=
  ((show Aut (of [true]) from FT.twist.app (of [true])) ^ m).hom

/-- **The trefoil is not the unknot.** The closure of three crossings of two strands is not the
closure of a strand, for any numbers of full turns of the strands. -/
theorem trefoil_ne_unknot (m n : ℤ) :
    ribbonTrace FT.twist (turnedStrand m ▷ of [true] ≫ (β_ (of [true]) (of [true])).hom ≫
      (β_ (of [true]) (of [true])).hom ≫ (β_ (of [true]) (of [true])).hom) ≠
        ribbonTrace FT.twist (turnedStrand n) := by
  let v : (ZMod 11)ˣ := ⟨4, 3, by decide, by decide⟩
  have hq : (qParam 3 v : ZMod 11) = 4 := by
    rw [qParam, Units.val_pow_eq_pow_val]
    decide
  have hq' : ((qParam 3 v)⁻¹ : (ZMod 11)ˣ) = (3 : ZMod 11) := by
    rw [qParam, ← inv_pow, Units.val_pow_eq_pow_val]
    decide
  have h2 : (4 : ZMod 11) ^ 2 ≠ 1 := by decide
  have h3 : (4 : ZMod 11) ^ 3 = 9 := by decide
  have h43 : (4 : ZMod 11) * 3 = 1 := by decide
  have h95 : (9 : ZMod 11) * 5 = 1 := by decide
  have e1 : (9 - 5 : ZMod 11) = 4 := by decide
  have e2 : (4 - 3 : ZMod 11) = 1 := by decide
  have h9 : (9 : ZMod 11) ≠ 0 := by decide
  have h4 : (4 : ZMod 11) ≠ 0 := by decide
  have h0 : ((1 + 1 ^ 2) * 9 * 4 + 1 * 4 ^ 2 : ZMod 11) = 0 := by decide
  have hp : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let _ : RigidCategory (HeckeCat (ZMod 11) 3 v) :=
    BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨F, iF, hF, hX⟩ := exists_isRibbonFunctor (HeckeCat.twist (ZMod 11) 3 v)
    (HeckeCat.isRibbon_twist v) (HeckeCat.strand v true)
  have hβ := HeckeCat.braiding_sub_inv (R := ZMod 11) (n := 3) v true
  have ha := HeckeCat.twist_gen_eq (R := ZMod 11) (n := 3) v (by decide) true
  have hc := HeckeCat.ribbonDim_strand (K := ZMod 11) (n := 3) v (by decide) (by rwa [hq])
  rw [Units.val_pow_eq_pow_val, hq, h3] at ha hc
  rw [hq, hq', e2] at hβ
  rw [inv_eq_of_mul_eq_one_right h95, inv_eq_of_mul_eq_one_right h43, e1, e2, div_one] at hc
  rw [← hX] at hβ ha hc
  have hturn : ∀ m : ℤ, ∃ b : ZMod 11, b ≠ 0 ∧
      F.map (turnedStrand m) = b • 𝟙 (F.obj (of [true])) := fun m => by
    obtain ⟨b, hb, h⟩ := exists_zpow_hom_eq_smul
      (φ := (show Aut (F.obj (of [true])) from (HeckeCat.twist (ZMod 11) 3 v).app _)) h9 ha m
    refine ⟨b, hb, Eq.trans ?_ h⟩
    have e : F.mapAut (of [true]) (FT.twist.app (of [true])) =
        (HeckeCat.twist (ZMod 11) 3 v).app (F.obj (of [true])) := Iso.ext (hF.2.2 _)
    exact congrArg Iso.hom ((map_zpow (F.mapAut (of [true])) _ m).trans (congrArg (· ^ m) e))
  obtain ⟨b, hb, hm⟩ := hturn m
  obtain ⟨b', hb', hn⟩ := hturn n
  intro h
  have key := (ribbonTrace_map F hF.2.2 _).trans ((congrArg (fun x => Functor.LaxMonoidal.ε F ≫
    F.map x ≫ Functor.OplaxMonoidal.η F) h).trans (ribbonTrace_map F hF.2.2 _).symm)
  have hmap : F.map (turnedStrand m ▷ of [true] ≫ (β_ (of [true]) (of [true])).hom ≫
      (β_ (of [true]) (of [true])).hom ≫ (β_ (of [true]) (of [true])).hom) =
      (Functor.Monoidal.μIso F (of [true]) (of [true])).inv ≫ (F.map (turnedStrand m) ▷ _ ≫
        (β_ _ _).hom ≫ (β_ _ _).hom ≫ (β_ (F.obj (of [true])) (F.obj (of [true]))).hom) ≫
          (Functor.Monoidal.μIso F (of [true]) (of [true])).hom := by
    simp [Functor.map_comp, Functor.map_braiding]
  rw [hmap, ribbonTrace_conj, hm, hn, ribbonTrace_three_crossings hF.2.1.1 hβ ha hc,
    ribbonTrace_smul, h0, mul_zero, zero_smul] at key
  have key' : (0 : 𝟙_ (HeckeCat (ZMod 11) 3 v) ⟶ 𝟙_ _) = (b' * 4) • 𝟙 _ :=
    key.trans ((congrArg (b' • ·) hc).trans (smul_smul _ _ _))
  have e : (0 : ZMod 11) = (b' * 4) * (𝟙 (𝟙_ (RMat (ZMod 11))) : 𝟙_ (RMat (ZMod 11)) ⟶ _)
      PUnit.unit PUnit.unit := congrArg (fun f => f.1.1 PUnit.unit PUnit.unit) key'
  rw [RMat.id_apply, if_pos (by rfl), mul_one] at e
  exact mul_ne_zero hb' h4 e.symm

end TangleB.FT
