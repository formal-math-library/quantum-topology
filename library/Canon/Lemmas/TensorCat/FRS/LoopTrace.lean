/-
Induction multiplicities as traces of loops around an axis.
-/
import Canon.Lemmas.FrobeniusSchur.AxisTurn
import Canon.Lemmas.TensorCat.FRS.AxisLoop

/-!
# Induction multiplicities as traces of loops around an axis

For an algebra `A` with a symmetric separability datum in a ribbon category, with
`g = μ ≫ D` the Frobenius morphism of the copairing:

* `TensorCat.inductionMultiplicity_dual_right`: `Z(U, Wᘁ)` is the trace on `U ⟶ A ⊗ W` of the
  loop of `A` around the axis `W` through `g`.
* `TensorCat.inductionMultiplicity_dual_left`: `Z(Wᘁ, V)` is the trace on `V ⟶ W ⊗ A` of the
  mirror loop.
* `TensorCat.inductionMultiplicity_congr`: the multiplicities depend on the two objects up to
  isomorphism.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj BraidedCategory

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The crossing past `U ⊗ V` is natural in both objects. -/
theorem oppositeCrossing_naturality (A : C) {U U' V V' : C} (f : U ⟶ U') (g : V ⟶ V') :
    A ◁ (f ⊗ₘ g) ≫ oppositeCrossing A U' V' = oppositeCrossing A U V ≫ (f ⊗ₘ g) ▷ A := by
  dsimp only [oppositeCrossing]
  rw [MonoidalCategory.tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ A ◁ f ▷ V ⊗≫ ((A ⊗ U') ◁ g ≫ (β_ A U').hom ▷ V') ⊗≫
        U' ◁ (β_ V' A).inv ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ f ≫ (β_ A U').hom) ▷ V ⊗≫ U' ◁ (A ◁ g ≫ (β_ V' A).inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ A U).hom ▷ V ⊗≫ (f ▷ (A ⊗ V) ≫ U' ◁ (β_ V A).inv) ⊗≫ U' ◁ g ▷ A ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_right, braiding_inv_naturality_right]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

variable (k : Type w) [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C] {A : C} [MonObj A]

/-- The trace of the averaging depends on the two objects up to isomorphism. -/
theorem trace_averageMap_congr (b : 𝟙_ C ⟶ A ⊗ A) {U U' V V' : C} (e : U ≅ U') (e' : V ≅ V') :
    LinearMap.trace k (U ⊗ V ⟶ A) (averageMap k (oppositeCrossing A U V) b) =
      LinearMap.trace k (U' ⊗ V' ⟶ A) (averageMap k (oppositeCrossing A U' V') b) := by
  rw [← LinearMap.trace_conj' (averageMap k (oppositeCrossing A U V) b)
    (Linear.homCongr k (e ⊗ᵢ e') (Iso.refl A))]
  congr 1
  ext f
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Linear.homCongr_apply, Linear.homCongr_symm_apply, Iso.refl_hom, Iso.refl_inv,
    Category.comp_id]
  change (e ⊗ᵢ e').inv ≫ average (oppositeCrossing A U V) b ((e ⊗ᵢ e').hom ≫ f) =
    average (oppositeCrossing A U' V') b f
  rw [average_comp b (e ⊗ᵢ e').hom (oppositeCrossing_naturality A e.hom e'.hom),
    Iso.inv_hom_id_assoc]

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (S : SymmetricSeparability θ A)

/-- `Z(U, Wᘁ)` as the trace of a loop around an axis on the right. -/
theorem inductionMultiplicity_dual_right (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) (U W : C) :
    (inductionMultiplicity k true false A U (Wᘁ : C) : k) =
      LinearMap.trace k (U ⟶ A ⊗ W) (Linear.rightComp k U
        (@Pivotal.rightAxisLoop C _ _ _ W A A Aᘁ _ (twistedPairing θ A)
          (μ[A] ≫ copairingComul S.copairing))) := by
  let _ := twistedPairing θ A
  let _ := twistedPairing θ W
  let e : (U ⟶ A ⊗ W) ≃ₗ[k] (U ⊗ (Wᘁ : C) ⟶ A) :=
    { (tensorRightHomEquiv U (Wᘁ : C) W A).symm with
      map_add' := fun f g => by
        simp [tensorRightHomEquiv, MonoidalPreadditive.add_whiskerRight]
      map_smul' := fun r f => by simp [tensorRightHomEquiv] }
  have he : ∀ g, e g = g ▷ (Wᘁ : C) ≫
      ((α_ A W (Wᘁ : C)).hom ≫ A ◁ ε_ (Wᘁ : C) W ≫ (ρ_ A).hom) := fun g => rfl
  have hcurl : Pivotal.rightPartialTrace A Aᘁ (β_ A A).hom = θ.hom.app A :=
    Pivotal.rightPartialTrace_braiding_self A Aᘁ (θ.app A)
  rw [inductionMultiplicity_eq_trace_averageMap k U (Wᘁ : C) S.copairing_mul S.central,
    ← LinearMap.trace_conj' (Linear.rightComp k U _) e]
  congr 1
  refine LinearMap.ext fun f => ?_
  obtain ⟨g, rfl⟩ := e.surjective f
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, Linear.rightComp_apply]
  change average _ _ (e g) = e (g ≫ _)
  have hg := oppositeCrossing_naturality A g (𝟙 (Wᘁ : C))
  rw [tensorHom_id] at hg
  rw [he, he, average_comp _ _ hg, average_evaluation_right W S.symm_copairing,
    ← rightAxisLoop_mul_copairingComul W Aᘁ hcurl, comp_whiskerRight_assoc]

/-- `Z(Wᘁ, V)` as the trace of a loop around an axis on the left. -/
theorem inductionMultiplicity_dual_left (hθ : IsRibbon θ)
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) (W V : C) :
    (inductionMultiplicity k true false A (Wᘁ : C) V : k) =
      LinearMap.trace k (V ⟶ W ⊗ A) (Linear.rightComp k V
        (@Pivotal.leftAxisLoop C _ _ _ W A A Aᘁ _ (twistedPairing θ A)
          (μ[A] ≫ copairingComul S.copairing))) := by
  let _ := twistedPairing θ A
  let e : (V ⟶ W ⊗ A) ≃ₗ[k] ((Wᘁ : C) ⊗ V ⟶ A) :=
    { (tensorLeftHomEquiv V W (Wᘁ : C) A).symm with
      map_add' := fun f g => by
        simp [tensorLeftHomEquiv, MonoidalPreadditive.whiskerLeft_add]
      map_smul' := fun r f => by simp [tensorLeftHomEquiv] }
  have he : ∀ g, e g = (Wᘁ : C) ◁ g ≫
      ((α_ (Wᘁ : C) W A).inv ≫ ε_ W (Wᘁ : C) ▷ A ≫ (λ_ A).hom) := fun g => rfl
  have hcurl : Pivotal.leftPartialTrace A Aᘁ (β_ A A).hom = θ.hom.app A :=
    hθ.leftPartialTrace_braiding_self A
  rw [inductionMultiplicity_eq_trace_averageMap k (Wᘁ : C) V S.copairing_mul S.central,
    ← LinearMap.trace_conj' (Linear.rightComp k V _) e]
  congr 1
  refine LinearMap.ext fun f => ?_
  obtain ⟨g, rfl⟩ := e.surjective f
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, Linear.rightComp_apply]
  change average _ _ (e g) = e (g ≫ _)
  have hg := oppositeCrossing_naturality A (𝟙 (Wᘁ : C)) g
  rw [id_tensorHom] at hg
  rw [he, he, average_comp _ _ hg, average_evaluation_left W S.central S.symm_copairing',
    ← leftAxisLoop_mul_copairingComul W Aᘁ hcurl S.central,
    MonoidalCategory.whiskerLeft_comp_assoc]

omit [RightRigidCategory C] in
include S in
/-- The induction multiplicities depend on the two objects up to isomorphism. -/
theorem inductionMultiplicity_congr (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {U U' V V' : C}
    (e : U ≅ U') (e' : V ≅ V') :
    (inductionMultiplicity k true false A U V : k) = inductionMultiplicity k true false A U' V' := by
  rw [inductionMultiplicity_eq_trace_averageMap k U V S.copairing_mul S.central,
    inductionMultiplicity_eq_trace_averageMap k U' V' S.copairing_mul S.central]
  exact trace_averageMap_congr k S.copairing e e'

end TensorCat
