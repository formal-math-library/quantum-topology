import Canon.Lemmas.QuiverSeries.RibbonSkein.Webs

/-!
# Closure and quarter turn of webs of symmetric powers

The partial trace of a negative web over the second cable is a scalar, and the cup state of a
negative web followed by a crossing with the dual cable is a multiple of that of the positive web
followed by the opposite crossing.
-/

open CategoryTheory MonoidalCategory BraidedCategory BraidRep

namespace QuiverSeries.RibbonSkein

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] {K : Type w} [Field K]
  [Linear K C] [MonoidalLinear K C] {θ : 𝟭 C ≅ 𝟭 C} {X : C} {q a : K}

variable (q a) in
/-- The twist of the symmetric power of degree `n`. -/
def twistFactor (n : ℕ) : K := a ^ n * q ^ (n * (n - 1))

variable (hX : IsHeckeObject θ X q a)
include hX

omit [MonoidalPreadditive C] [MonoidalLinear K C] in
/-- The twists of the symmetric powers are invertible. -/
theorem IsHeckeObject.twistFactor_ne_zero (n : ℕ) : twistFactor q a n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hX.a_ne_zero) (pow_ne_zero _ hX.q_ne_zero)

/-- A merging followed by the splitting, closed over the second factor. -/
theorem IsHeckeObject.ribbonPartialTrace_mergeMap_splitMap {i k n : ℕ} (h : i + k = n)
    (V : SymPowerData X q n) (B : SymPowerData X q i) (A : SymPowerData X q k) :
    ribbonPartialTrace θ A.obj (mergeMap h V B A ≫ splitMap h V B A) =
      symTrace q a i k • 𝟙 B.obj := by
  set S := powSplit X h
  have hms : mergeMap h V B A ≫ splitMap h V B A = B.incl ▷ A.obj ≫ (tensorPow X i ◁ A.incl ≫
      (S.hom ≫ symPow X q n ≫ S.inv) ≫ tensorPow X i ◁ A.proj) ≫ B.proj ▷ A.obj := by
    simp only [mergeMap, splitMap, S, MonoidalCategory.tensorHom_def (f := B.incl),
      MonoidalCategory.tensorHom_def' (f := B.proj), Category.assoc]
    rw [reassoc_of% V.proj_incl]
  have he : symPow X q n ≫ symAt X q n i k = symPow X q n := by
    rw [← V.proj_incl, Category.assoc, hX.incl_sym V (by omega)]
  have habs : (S.hom ≫ symPow X q n ≫ S.inv) ≫ tensorPow X i ◁ symPow X q k =
      S.hom ≫ symPow X q n ≫ S.inv := by
    rw [← cancel_mono S.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [powSplit_inv_symPow_right, he]
  rw [hms, ribbonPartialTrace_comp_left, ribbonPartialTrace_comp_right,
    ribbonPartialTrace_cyclic, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, A.proj_incl,
    habs, ribbonPartialTrace_symPow hX, Linear.smul_comp, Linear.comp_smul, B.symPow_proj,
    B.incl_proj]

/-- The closure of two cables whose facing strands cross negatively. -/
theorem IsHeckeObject.ribbonPartialTrace_crossWeb {j k i : ℕ} (h : k + i = j)
    (V : SymPowerData X q j) (A : SymPowerData X q k) (B : SymPowerData X q i) :
    ribbonPartialTrace θ V.obj (crossWeb h V A B (β_ B.obj B.obj).inv) =
      (symTrace q a i k / twistFactor q a i) • 𝟙 V.obj := by
  have h' : i + k = j := (add_comm i k).trans h
  have hcw : crossWeb h V A B (β_ B.obj B.obj).inv =
      splitMap h V A B ▷ V.obj ≫ ((A.obj ⊗ B.obj) ◁ splitMap h' V B A ≫
        (innerPart A.obj B.obj B.obj A.obj (β_ B.obj B.obj).inv ≫
          (A.obj ⊗ B.obj) ◁ mergeMap h' V B A)) ≫ mergeMap h V A B ▷ V.obj := by
    simp only [crossWeb, MonoidalCategory.tensorHom_def (f := splitMap h V A B),
      MonoidalCategory.tensorHom_def' (f := mergeMap h V A B), Category.assoc]
  have hin : (α_ (A.obj ⊗ B.obj) B.obj A.obj).hom ≫
      (innerPart A.obj B.obj B.obj A.obj (β_ B.obj B.obj).inv ≫
        (A.obj ⊗ B.obj) ◁ (mergeMap h' V B A ≫ splitMap h' V B A)) ≫
          (α_ (A.obj ⊗ B.obj) B.obj A.obj).inv =
      ((α_ A.obj B.obj B.obj).hom ≫ A.obj ◁ (β_ B.obj B.obj).inv ≫
          (α_ A.obj B.obj B.obj).inv) ▷ A.obj ≫
        ((α_ (A.obj ⊗ B.obj) B.obj A.obj).hom ≫
          (A.obj ⊗ B.obj) ◁ (mergeMap h' V B A ≫ splitMap h' V B A) ≫
            (α_ (A.obj ⊗ B.obj) B.obj A.obj).inv) := by
    dsimp only [innerPart]
    monoidal
  rw [hcw, ribbonPartialTrace_comp_left, ribbonPartialTrace_comp_right, ribbonPartialTrace_cyclic,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ribbonPartialTrace_tensor hX.isRibbon.1, hin, ribbonPartialTrace_comp_left,
    ribbonPartialTrace_whiskerLeft, hX.ribbonPartialTrace_mergeMap_splitMap h',
    MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.comp_smul,
    Category.comp_id, ribbonPartialTrace_smul, ribbonPartialTrace_whiskerLeft,
    ribbonPartialTrace_braiding_inv hX.isRibbon.1 (hX.twistFactor_ne_zero i) (hX.twist_obj B)
      (hX.twist_dual B)]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, hX.splitMap_mergeMap, smul_smul, div_eq_mul_inv]

/-- **The closure of a negative web.** -/
theorem IsHeckeObject.ribbonPartialTrace_negWeb [IsIdempotentComplete C] {j : ℕ}
    (V : SymPowerData X q j) {i : ℕ} (hi : i ≤ j) :
    ribbonPartialTrace θ V.obj (negWeb V i) =
      (symTrace q a i (j - i) / twistFactor q a i) • 𝟙 V.obj := by
  obtain ⟨A⟩ := hX.nonempty_symPowerData (j - i)
  obtain ⟨B⟩ := hX.nonempty_symPowerData i
  rw [← hX.crossWeb_braiding_inv (show j - i + i = j by omega) V A B,
    hX.ribbonPartialTrace_crossWeb]

/-- **The quarter turn of a web.** -/
theorem IsHeckeObject.cupState_negWeb_turn [IsIdempotentComplete C] {j : ℕ}
    (V : SymPowerData X q j) {i : ℕ} (hi : i ≤ j) :
    cupState V.obj (V.objᘁ : C) (negWeb V i) ≫ V.obj ◁ (β_ (V.objᘁ : C) V.obj).inv =
      (twistFactor q a j / twistFactor q a i) ^ 2 •
        (cupState V.obj (V.objᘁ : C) (posWeb V i) ≫ V.obj ◁ (β_ V.obj (V.objᘁ : C)).hom) := by
  obtain ⟨A⟩ := hX.nonempty_symPowerData (j - i)
  obtain ⟨B⟩ := hX.nonempty_symPowerData i
  have h : j - i + i = j := by omega
  rw [← hX.crossWeb_braiding_inv h V A B, ← hX.crossWeb_braiding h V A B]
  dsimp only [crossWeb]
  set κj := twistFactor q a j with hκj
  set κk := twistFactor q a (j - i) with hκk
  set κi := twistFactor q a i with hκi
  have hθ := hX.isRibbon.1
  have hk0 : κk ≠ 0 := hX.twistFactor_ne_zero _
  have hi0 : κi ≠ 0 := hX.twistFactor_ne_zero _
  have hA : θ.hom.app A.obj = κk • 𝟙 A.obj := hX.twist_obj A
  have hA' : θ.hom.app (A.objᘁ : C) = κk • 𝟙 (A.objᘁ : C) := hX.twist_dual A
  have hB : θ.hom.app B.obj = κi • 𝟙 B.obj := hX.twist_obj B
  have hB' : θ.hom.app (B.objᘁ : C) = κi • 𝟙 (B.objᘁ : C) := hX.twist_dual B
  have hV : θ.hom.app V.obj = κj • 𝟙 V.obj := hX.twist_obj V
  have hV' : θ.hom.app (V.objᘁ : C) = κj • 𝟙 (V.objᘁ : C) := hX.twist_dual V
  have hcup : η_ A.obj (A.objᘁ : C) ≫ (β_ (A.objᘁ : C) A.obj).inv =
      (κk * κk) • (η_ A.obj (A.objᘁ : C) ≫ (β_ A.obj (A.objᘁ : C)).hom) := by
    have hm := comp_monodromy_eq_smul hθ hA hA'
      (s := (1 : K)) (by rw [hθ.app_unit, one_smul]) hk0 hk0 (η_ A.obj (A.objᘁ : C))
    rw [← cancel_mono (β_ (A.objᘁ : C) A.obj).hom, Linear.smul_comp, Category.assoc,
      Category.assoc, hm, smul_smul, Iso.inv_hom_id, Category.comp_id,
      mul_one_div, div_self (mul_ne_zero hk0 hk0), one_smul]
  rw [cupState_innerPart_turn (R' := (B.objᘁ : C)) (Q' := (A.objᘁ : C))
    (splitMap h V A B) (splitMap _ V B A) (mergeMap h V A B) (mergeMap _ V B A) hcup
    (monodromy_comp_eq_smul hθ hA' hB' hV' hk0 hi0 _)
    (monodromy_comp_eq_smul hθ hB hA hV hi0 hk0 _)]
  congr 1
  field_simp

end QuiverSeries.RibbonSkein
