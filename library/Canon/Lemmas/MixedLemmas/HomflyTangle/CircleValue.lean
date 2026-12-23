/-
The crossing relation and the value of a kink determine the value of a circle beside a strand.
-/
import Canon.Lemmas.Homfly.SkeinCategory.Circle
import Canon.Lemmas.Homfly.SkeinCategory.HeckeSurjective
import Canon.Lemmas.Homfly.SkeinCategory.TangleFunctor
import Canon.Lemmas.Pivotal.CyclicTrace
import Canon.Lemmas.Pivotal.Linear
import Canon.Lemmas.TensorCat.DualKink

/-!
# The value of a circle beside a strand

Closing the second strand of the relation `x⁻¹ L₊ - x L₋ = z L₀` gives a positive kink, a negative
kink and a circle beside a strand.  If a positive kink is `x v⁻¹` and a circle is `δ`, then `z δ`
and `v⁻¹ - v` are equal on a strand.

## Main results

* `MixedLemmas.smul_id_of_crossing`: for an object of a ribbon category.
* `MixedLemmas.smul_id_upPoint`: for the upward point of the framed HOMFLY-PT skein category.
-/

open CategoryTheory MonoidalCategory Homfly TangleB

noncomputable section

namespace MixedLemmas

section Ribbon

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The crossing relation, closed on the right. -/
theorem smul_id_of_crossing (hθ : TensorCat.IsRibbon θ) {X : C} {x v : kˣ} {z δ : k}
    (hX : (↑x⁻¹ : k) • (β_ X X).hom - (x : k) • (β_ X X).inv = z • 𝟙 (X ⊗ X))
    (hk : θ.hom.app X = ((x : k) * (↑v⁻¹ : k)) • 𝟙 X)
    (hd : TensorCat.ribbonDim θ X = δ • 𝟙 (𝟙_ C)) :
    (z * δ) • 𝟙 X = ((↑v⁻¹ : k) - v) • 𝟙 X := by
  let _ := TensorCat.twistedPairing θ X
  have hk' : θ.inv.app X = ((v : k) * (↑x⁻¹ : k)) • 𝟙 X := by
    have h := θ.hom_inv_id_app X
    rw [hk, Linear.smul_comp] at h
    have h' := congrArg (((v : k) * (↑x⁻¹ : k)) • ·) h
    simp only [smul_smul] at h'
    rw [show (v : k) * ↑x⁻¹ * (x * ↑v⁻¹) = 1 by
      rw [mul_mul_mul_comm, mul_comm (v : k) x, mul_mul_mul_comm]; simp, one_smul] at h'
    exact (Category.id_comp _).symm.trans h'
  have hi : Pivotal.rightPartialTrace X (Xᘁ : C) (𝟙 (X ⊗ X)) = δ • 𝟙 X := by
    rw [Pivotal.rightPartialTrace_id, ← TensorCat.ribbonTrace_eq_rightTrace]
    change (ρ_ X).inv ≫ X ◁ TensorCat.ribbonDim θ X ≫ (ρ_ X).hom = _
    rw [hd]
    simp
  have h := congrArg (Pivotal.rightPartialTrace X (Xᘁ : C)) hX
  rw [sub_eq_add_neg, ← neg_smul, Pivotal.rightPartialTrace_add, Pivotal.rightPartialTrace_smul,
    Pivotal.rightPartialTrace_smul, Pivotal.rightPartialTrace_smul, hi,
    hθ.rightPartialTrace_braiding_inv_self X,
    Pivotal.rightPartialTrace_braiding_self X (Xᘁ : C) (θ.app X), hk', Iso.app_hom, hk, smul_smul,
    smul_smul, smul_smul, ← add_smul] at h
  rw [← h]
  congr 1
  simp [mul_comm]
  ring

end Ribbon

section Skein

universe w

variable {k : Type w} [Field k] (x v : kˣ) (z δ : k)

/-- The value of a circle beside a strand in the framed HOMFLY-PT skein category. -/
theorem smul_id_upPoint : (z * δ) • 𝟙 (SkeinCategory.obj x v z δ [false]) =
    ((↑v⁻¹ : k) - v) • 𝟙 (SkeinCategory.obj x v z δ [false]) := by
  refine smul_id_of_crossing (SkeinCategory.isRibbon_skeinTwist x v z δ)
    (SkeinCategory.crossing_point x v z δ) (SkeinCategory.map_kink x v z δ) ?_
  have h := TensorCat.ribbonDim_map (SkeinCategory.tangleFunctor x v z δ) (θ := FT.twist)
    (θ' := SkeinCategory.twist x v z δ) (fun _ => rfl) (FT.of [false])
  rw [← circle_eq_ribbonDim] at h
  refine h.trans ?_
  rw [SkeinCategory.map_circle]
  erw [Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  exact congrArg (_ • ·) (Category.id_comp _)

end Skein

end MixedLemmas

end
