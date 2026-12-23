/-
The Hecke objects of the models of odd rank.
-/
import Canon.Lemmas.CategoryTheory.KaroubiLinear
import Canon.Lemmas.CategoryTheory.KaroubiRibbon
import Canon.Lemmas.QuiverSeries.RibbonSkein.HeckeObject
import Canon.Lemmas.QuiverSeries.SkeinModel.Category

/-!
# The strand of a model as a Hecke object

For an odd rank `n` the strand of the Karoubi envelope of `SLnSkein.HeckeCat K n v` has Hecke
crossings with parameter `q = qParam n v` and twist `q ^ n`, and the endomorphisms of the unit
have the linear form of their one entry.

## Main results

* `SLnSkein.HeckeCat.ribbonDim_strand`: the loop of a strand.
* `SLnSkein.HeckeCat.isHeckeObject_envelopeStrand`: the Hecke object.
* `SLnSkein.HeckeCat.unitEntry`: the linear form.
-/

open CategoryTheory MonoidalCategory Idempotents

noncomputable section

namespace SLnSkein.HeckeCat

universe u

variable {K : Type u} [Field K] {n : ℕ} (v : Kˣ)

/-- The loop of a strand. -/
theorem ribbonDim_strand (hn : Odd n) (hq : (qParam n v : K) ^ 2 ≠ 1) :
    TensorCat.ribbonDim (twist K n v) (strand v true) =
      ((((qParam n v ^ n : Kˣ) : K) - ((qParam n v ^ n : Kˣ) : K)⁻¹) /
        ((qParam n v : K) - (qParam n v : K)⁻¹)) • 𝟙 (𝟙_ (HeckeCat K n v)) := by
  have hne : (qParam n v : K) - (qParam n v : K)⁻¹ ≠ 0 := fun h => hq (by
    rw [pow_two]
    nth_rewrite 1 [sub_eq_zero.1 h]
    exact inv_mul_cancel₀ (Units.ne_zero _))
  set a : K := ((qParam n v ^ n : Kˣ) : K)
  set d : K := (qParam n v : K) - (qParam n v : K)⁻¹
  let A := cup (R := K) (n := n) v true
  let B := (β_ (strand (R := K) (n := n) v true) (strand v false)).hom
  let E := cap (R := K) (n := n) v true
  have hz : d • (a • (A ≫ B ≫ E)) = (a - a⁻¹) • 𝟙 _ := by
    have h := circle_mul (R := K) v hn true
    rw [twist_gen_eq v hn, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val] at h
    refine Eq.trans (congrArg _ ?_) h
    show _ = A ≫ B ≫ (a • 𝟙 (strand (R := K) (n := n) v false)) ▷ strand v true ≫ E
    simp [MonoidalLinear.smul_whiskerRight]
  have he : TensorCat.ribbonDim (twist K n v) (strand v true) = a • (A ≫ B ≫ E) := by
    rw [TensorCat.ribbonDim, TensorCat.ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp,
      twist_gen_eq v hn]
    show A ≫ (a • 𝟙 (strand (R := K) (n := n) v true)) ▷ strand v false ≫ B ≫ E = _
    simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      Linear.comp_smul]
    exact congrArg (a • A ≫ ·) (Category.id_comp _)
  rw [he, div_eq_inv_mul, ← smul_smul]
  exact (inv_smul_smul₀ hne _).symm.trans (congrArg (d⁻¹ • ·) hz)

attribute [local instance] Karoubi.monoidalCategoryStruct Karoubi.monoidalCategory
  Karoubi.braidedCategory Karoubi.rightRigidCategory Karoubi.linear

variable (n) in
/-- The strand in the Karoubi envelope. -/
abbrev envelopeStrand : Karoubi (HeckeCat K n v) :=
  (toKaroubi (HeckeCat K n v)).obj (strand v true)

variable (n) in
/-- The ribbon structure of the Karoubi envelope. -/
abbrev envelopeTwist : 𝟭 (Karoubi (HeckeCat K n v)) ≅ 𝟭 (Karoubi (HeckeCat K n v)) :=
  Karoubi.natIsoId (twist K n v)

/-- **The strand has Hecke crossings.** -/
theorem isHeckeObject_envelopeStrand (hn : Odd n) (hq : ∀ m, 0 < m → (qParam n v : K) ^ m ≠ 1) :
    QuiverSeries.RibbonSkein.IsHeckeObject (envelopeTwist n v) (envelopeStrand n v)
      (qParam n v : K) ((qParam n v ^ n : Kˣ) : K) where
  isRibbon := Karoubi.isRibbon_natIsoId (isRibbon_twist v)
  q_pow_ne_one := hq
  q_ne_zero := Units.ne_zero _
  a_ne_zero := Units.ne_zero _
  skein := by
    apply Karoubi.Hom.ext
    have h := braiding_sub_inv (R := K) (n := n) v true
    rw [Units.val_inv_eq_inv_val] at h
    refine Eq.trans ?_ (h.trans ?_)
    · refine (map_sub (Karoubi.inclusionHom (envelopeStrand n v ⊗ envelopeStrand n v)
        (envelopeStrand n v ⊗ envelopeStrand n v)) _ _).trans ?_
      show (𝟙 (strand v true) ⊗ₘ 𝟙 (strand v true)) ≫ (β_ _ _).hom -
        (𝟙 (strand v true) ⊗ₘ 𝟙 (strand v true)) ≫ (β_ _ _).inv = _
      simp
      rfl
    · show _ = _ • (𝟙 (strand v true) ⊗ₘ 𝟙 (strand v true))
      rw [id_tensorHom_id]
      rfl
  twist := by
    apply Karoubi.Hom.ext
    have h := twist_gen_eq (R := K) v hn true
    simpa [Karoubi.smul_f] using h
  loop := by
    apply Karoubi.Hom.ext
    have h := ribbonDim_strand v hn (hq 2 two_pos)
    rw [TensorCat.ribbonDim, TensorCat.ribbonTrace_eq_braiding_comp_evaluation] at h ⊢
    set X := strand (R := K) (n := n) v true
    refine Eq.trans ?_ (h.trans rfl)
    show (η_ X Xᘁ ≫ (𝟙 X ⊗ₘ (𝟙 X)ᘁ)) ≫ ((𝟙 X ≫ 𝟙 X ≫ (twist K n v).hom.app X) ⊗ₘ (𝟙 X)ᘁ) ≫
      ((𝟙 X ⊗ₘ (𝟙 X)ᘁ) ≫ (β_ X (Xᘁ : HeckeCat K n v)).hom) ≫
        ((𝟙 X)ᘁ ⊗ₘ 𝟙 X) ≫ ε_ X (Xᘁ : HeckeCat K n v) = _
    simp [rightAdjointMate_id]

variable (n) in
/-- The entry of an endomorphism of the unit of the envelope. -/
def unitEntry :
    (𝟙_ (Karoubi (HeckeCat K n v)) ⟶ 𝟙_ (Karoubi (HeckeCat K n v))) →ₗ[K] K where
  toFun f := f.f.1.1 PUnit.unit PUnit.unit
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The entry of the identity is one. -/
theorem unitEntry_id : unitEntry n v (𝟙 (𝟙_ (Karoubi (HeckeCat K n v)))) = 1 := by
  show (𝟙 (𝟙_ (RMat K)) : 𝟙_ (RMat K) ⟶ _) PUnit.unit PUnit.unit = 1
  rw [RMat.id_apply, if_pos (by rfl)]

end SLnSkein.HeckeCat
