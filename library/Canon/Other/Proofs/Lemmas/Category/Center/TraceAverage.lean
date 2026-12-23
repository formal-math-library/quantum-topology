import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Lemmas.Category.Center.Projector
import Canon.Other.Proofs.Category.Center.Rigid

/-!
# The quantum trace of an average

A spectator on the right slides out of the loops of the averaging map by the naturality of its
half-braiding. Hence the left quantum trace of an average is the left quantum trace of the averaged
morphism times the sum of the products of the two dimensions of the members.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.DrinfeldCenter

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A spectator slides out of a closed loop. -/
theorem loopVia_conjBraiding_whiskerRight {D : C} (ψ : D ≅ ((Dᘁ)ᘁ : C))
    {X Y : DrinfeldCenter C} (R : DrinfeldCenter C) (f : X.1 ⟶ Y.1) :
    loopVia ψ (conjBraiding (X := X ⊗ R) (Y := Y ⊗ R) (f ▷ R.1) D) =
      loopVia ψ (conjBraiding f D) ▷ R.1 := by
  have h1 : (R.2.β (𝟙_ C)).hom = (ρ_ R.1).hom ≫ (λ_ R.1).inv := halfBraiding_unit R.2
  have hcup : R.1 ◁ η_ D (Dᘁ : C) ⊗≫ (R.2.β D).hom ▷ (Dᘁ : C) =
      𝟙 _ ⊗≫ η_ D (Dᘁ : C) ▷ R.1 ⊗≫ D ◁ (R.2.β (Dᘁ : C)).inv ⊗≫ 𝟙 _ := by
    have h := R.2.naturality (η_ D (Dᘁ : C))
    rw [R.2.monoidal, h1] at h
    calc
      _ = (R.1 ◁ η_ D (Dᘁ : C) ≫ (α_ R.1 D (Dᘁ : C)).inv ≫ (R.2.β D).hom ▷ (Dᘁ : C) ≫
        (α_ D R.1 (Dᘁ : C)).hom ≫
          D ◁ (R.2.β (Dᘁ : C)).hom ≫
            (α_ D (Dᘁ : C) R.1).inv) ⊗≫ D ◁ (R.2.β (Dᘁ : C)).inv ⊗≫ 𝟙 _ := by
        symm
        calc
          _ = R.1 ◁ η_ D (Dᘁ : C) ⊗≫ (R.2.β D).hom ▷ (Dᘁ : C) ⊗≫
              D ◁ ((R.2.β (Dᘁ : C)).hom ≫ (R.2.β (Dᘁ : C)).inv) ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [Iso.hom_inv_id]; monoidal
      _ = _ := by rw [h]; monoidal
  have hcap : (R.2.β D).inv ▷ (Dᘁ : C) ⊗≫ R.1 ◁ evalVia ψ =
      𝟙 _ ⊗≫ D ◁ (R.2.β (Dᘁ : C)).hom ⊗≫ evalVia ψ ▷ R.1 ⊗≫ 𝟙 _ := by
    have h := R.2.naturality (evalVia ψ)
    rw [R.2.monoidal, h1] at h
    calc
      _ = (R.2.β D).inv ▷ (Dᘁ : C) ⊗≫ (R.1 ◁ evalVia ψ ≫ (ρ_ R.1).hom ≫ (λ_ R.1).inv) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((R.2.β D).inv ≫ (R.2.β D).hom) ▷ (Dᘁ : C) ⊗≫ D ◁ (R.2.β (Dᘁ : C)).hom ⊗≫
          evalVia ψ ▷ R.1 ⊗≫ 𝟙 _ := by
        rw [h]; monoidal
      _ = _ := by rw [Iso.inv_hom_id]; monoidal
  have hK : conjBraiding (X := X ⊗ R) (Y := Y ⊗ R) (f ▷ R.1) D =
      𝟙 ((X.1 ⊗ R.1) ⊗ D) ⊗≫ X.1 ◁ (R.2.β D).hom ⊗≫ conjBraiding f D ▷ R.1 ⊗≫
        Y.1 ◁ (R.2.β D).inv ⊗≫ 𝟙 ((Y.1 ⊗ R.1) ⊗ D) := by
    change _ ≫ D ◁ (f ▷ R.1) ≫ _ = _
    simp only [tensor_β, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
      conjBraiding]
    monoidal
  rw [hK]
  generalize conjBraiding f D = K
  change @loopVia C _ _ _ (X.1 ⊗ R.1) (Y.1 ⊗ R.1) D ψ _ = loopVia ψ K ▷ R.1
  calc
    _ = 𝟙 _ ⊗≫ X.1 ◁ (R.1 ◁ η_ D (Dᘁ : C) ⊗≫ (R.2.β D).hom ▷ (Dᘁ : C)) ⊗≫ K ▷ (R.1 ⊗ (Dᘁ : C)) ⊗≫
        Y.1 ◁ ((R.2.β D).inv ▷ (Dᘁ : C) ⊗≫ R.1 ◁ evalVia ψ) ⊗≫ 𝟙 _ := by
      dsimp only [loopVia]; monoidal
    _ = 𝟙 _ ⊗≫ X.1 ◁ η_ D (Dᘁ : C) ▷ R.1 ⊗≫
        ((X.1 ⊗ D) ◁ (R.2.β (Dᘁ : C)).inv ≫ K ▷ (R.1 ⊗ (Dᘁ : C))) ⊗≫
        (Y.1 ⊗ D) ◁ (R.2.β (Dᘁ : C)).hom ⊗≫ Y.1 ◁ evalVia ψ ▷ R.1 ⊗≫ 𝟙 _ := by
      rw [hcup, hcap]; monoidal
    _ = 𝟙 _ ⊗≫ X.1 ◁ η_ D (Dᘁ : C) ▷ R.1 ⊗≫ K ▷ ((Dᘁ : C) ⊗ R.1) ⊗≫
        (Y.1 ⊗ D) ◁ ((R.2.β (Dᘁ : C)).inv ≫ (R.2.β (Dᘁ : C)).hom) ⊗≫ Y.1 ◁ evalVia ψ ▷
          R.1 ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [Iso.inv_hom_id]; dsimp only [loopVia]; monoidal

variable {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {ι : Type w} [Fintype ι] {s : ι → C} {ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)}
  {δ : ι → k}

/-- Averaging commutes with a spectator on the right. -/
theorem average_whiskerRight {X Y : DrinfeldCenter C} (R : DrinfeldCenter C) (f : X.1 ⟶ Y.1) :
    average s ψ δ (X := X ⊗ R) (Y := Y ⊗ R) (f ▷ R.1) = average s ψ δ f ▷ R.1 := by
  simp only [average, loopVia_conjBraiding_whiskerRight, sum_whiskerRight,
    MonoidalLinear.smul_whiskerRight]
  rfl

variable [LeftRigidCategory C]

/-- The left quantum trace of an average. -/
theorem leftQuantumTrace_average [HasScalarEnd_o k (𝟙_ C)] (e : ι → k)
    (he : ∀ i, leftQuantumTrace (ψ i).hom = e i • 𝟙 (𝟙_ C)) (X : DrinfeldCenter C)
    (m : X.1 ⟶ ((X.1)ᘁ)ᘁ) :
    leftQuantumTrace (average s ψ δ (X := X) (Y := (Xᘁ)ᘁ) m) =
      (∑ i, δ i * e i) • leftQuantumTrace m := by
  obtain ⟨c, hc⟩ : ∃ c : k, leftQuantumTrace m = c • 𝟙 (𝟙_ C) :=
    ⟨_, (endScalar_smul_id _).symm⟩
  let η' : 𝟙_ (DrinfeldCenter C) ⟶ X ⊗ Xᘁ := η_ X Xᘁ
  let ε' : (Xᘁ)ᘁ ⊗ Xᘁ ⟶ 𝟙_ (DrinfeldCenter C) := ε_ Xᘁ (Xᘁ)ᘁ
  have h1 : average s ψ δ (η'.f ≫ m ▷ ((X.1)ᘁ : C) ≫ ε'.f) =
      η'.f ≫ average s ψ δ (X := X ⊗ Xᘁ) (Y := (Xᘁ)ᘁ ⊗ Xᘁ) (m ▷ ((X.1)ᘁ : C)) ≫ ε'.f :=
    average_comp s ψ δ η' _ ε'
  have h2 : average s ψ δ (c • 𝟙 (𝟙_ (DrinfeldCenter C))).f =
      (∑ i, δ i * e i) • (c • 𝟙 (𝟙_ (DrinfeldCenter C))).f :=
    average_hom s ψ δ e he _
  have h3 : η'.f ≫ m ▷ ((X.1)ᘁ : C) ≫ ε'.f = (c • 𝟙 (𝟙_ (DrinfeldCenter C))).f := hc
  have h4 : average s ψ δ (X := X ⊗ Xᘁ) (Y := (Xᘁ)ᘁ ⊗ Xᘁ) (m ▷ ((X.1)ᘁ : C)) =
      average s ψ δ (X := X) (Y := (Xᘁ)ᘁ) m ▷ ((X.1)ᘁ : C) :=
    average_whiskerRight (X := X) (Y := (Xᘁ)ᘁ) Xᘁ m
  calc
    _ = η'.f ≫ (average s ψ δ (X := X) (Y := (Xᘁ)ᘁ) m ▷ ((X.1)ᘁ : C)) ≫ ε'.f := rfl
    _ = average s ψ δ (η'.f ≫ m ▷ ((X.1)ᘁ : C) ≫ ε'.f) :=
      ((congrArg (fun g => η'.f ≫ g ≫ ε'.f) h4).symm.trans h1.symm)
    _ = (∑ i, δ i * e i) • (c • 𝟙 (𝟙_ (DrinfeldCenter C))).f :=
      (congrArg (average s ψ δ (X := 𝟙_ (DrinfeldCenter C)) (Y := 𝟙_ (DrinfeldCenter C))) h3).trans
        h2
    _ = _ := congrArg _ hc.symm

end Canon.DrinfeldCenter
