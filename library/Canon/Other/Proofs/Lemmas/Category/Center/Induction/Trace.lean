import Canon.Other.Proofs.Category.QuantumDimension
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Retract
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Trace
import Canon.Other.Proofs.Lemmas.Category.Fusion.SphericalFusion

/-!
# Traces on induced objects

The trace of an endomorphism of an induced object is the weighted sum of the dimensions of the
family times the trace of the compression of the endomorphism to the object induced from.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace Canon.DrinfeldCenter

universe w v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [HasScalarEnd_o k (𝟙_ C)]

/-- The trace of a conjugation at `W` is the dimension of `W` times the trace. -/
theorem endScalar_catTrace_conjBraiding {Y : DrinfeldCenter C} (g : Y.1 ⟶ Y.1) (W : C) :
    endScalar k (catTrace (conjBraiding g W)) = qdim k W * endScalar k (catTrace g) := by
  have hc : W ◁ catTrace g = (ρ_ W).hom ≫ (λ_ W).inv ≫ catTrace g ▷ W ≫
      (λ_ W).hom ≫ (ρ_ W).inv := by
    obtain ⟨c, hc⟩ : ∃ c : k, catTrace g = c • 𝟙 (𝟙_ C) := ⟨_, (endScalar_smul_id _).symm⟩
    simp [hc]
  rw [conjBraiding, catTrace_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← id_tensorHom, catTrace_tensor _ _ hc, endScalar_comp, catTrace_id, qdim]
  exact mul_comm _ _

variable {ι : Type w} [Fintype ι] {s : ι → C}

/-- The trace of an average. -/
theorem endScalar_catTrace_average (δ : ι → k) {Y : DrinfeldCenter C} (g : Y.1 ⟶ Y.1) :
    endScalar k (catTrace (average s (fun j => PivotalCategory.pivotalIso (s j)) δ g)) =
      (∑ j, δ j * qdim k (s j)) * endScalar k (catTrace g) := by
  simp only [average, loopVia_pivotalIso]
  rw [endScalar_catTrace_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [catTrace_smul, ← catTrace_tensor_eq, endScalar_smul, endScalar_catTrace_conjBraiding,
    mul_assoc]

variable {h : IsSplittingFamily k s} {u : ι} {e : s u ≅ 𝟙_ C} {δ : ι → k} {X : C}
  {Y : DrinfeldCenter C} {i : X ⟶ Y.1} {p : Y.1 ⟶ X}

/-- The trace of an endomorphism of an induced object. -/
theorem IsInduced.endScalar_catTrace
    (H : IsInduced h e (fun j => PivotalCategory.pivotalIso (s j)) δ X Y i p) (f : Y ⟶ Y) :
    endScalar k (catTrace f.f) =
      (∑ j, δ j * qdim k (s j)) * endScalar k (catTrace (i ≫ f.f ≫ p)) := by
  conv_lhs => rw [← H.average_incl_comp f]
  rw [endScalar_catTrace_average, catTrace_comp_comm, Category.assoc]

end Canon.DrinfeldCenter
