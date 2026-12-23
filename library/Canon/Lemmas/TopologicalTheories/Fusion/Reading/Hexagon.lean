/-
The two sides of the first hexagon law from readings of their cells.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Basic

/-!
# The first hexagon law from readings

The two pastings of the first hexagon law of a central homomorphism agree as soon as their cells
read as cells, along isomorphisms that make the three associators identities, for which the two
shorter pastings agree.

* `FarTopology.Fusion.core_hexagonJoined_eq_hexagonSplit`: the statement over plain cells.
-/

universe w v u

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {Q : Type u} [Bicategory.{w, v} Q]

set_option maxHeartbeats 400000 in
-- The two pastings have some thirty factors, whose types are unified step by step.
/-- **The first hexagon law from readings.** -/
theorem core_hexagonJoined_eq_hexagonSplit {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₈ r₁ r₂ r₃ r₄ : Q}
    {F₁ F₁' : o₀ ⟶ o₁} {F₂ F₂' : o₁ ⟶ o₂} {F₃ F₃' : o₂ ⟶ o₃} {F₄ F₄' : o₃ ⟶ o₄}
    {F₅ F₅' : o₄ ⟶ o₅} {Ga Ga' : o₂ ⟶ o₆} {Gb Gb' : o₆ ⟶ o₈} {Gc Gc' : o₈ ⟶ o₅}
    {T₁ : o₀ ⟶ o₀} {T₃ : r₂ ⟶ r₂} {T' : r₁ ⟶ r₁}
    {P P' : o₀ ⟶ r₃} {R R' : r₃ ⟶ o₆} {hbd hbd' : r₃ ⟶ r₄} {R₂ R₂' : r₄ ⟶ o₈}
    {T₂ : o₀ ⟶ r₂} {S S' : r₂ ⟶ r₄} {o₉ o₁₀ o₁₁ : Q} {T₄ T₄' : r₂ ⟶ o₉}
    {T₅ T₅' : o₉ ⟶ o₅} {N N' : o₁ ⟶ o₁₀} {R₃ R₃' : o₁₀ ⟶ o₃} {Nh Nh' : o₀ ⟶ r₁}
    {Sba Sba' : r₁ ⟶ o₁₀} {Qc Qc' : r₁ ⟶ o₁₁} {R₄ R₄' : o₁₁ ⟶ o₄} {N₂ N₂' : o₁₁ ⟶ o₉}
    {Nh₂ Nh₂' : r₁ ⟶ r₂}
    (e₁ : F₁ ≅ F₁') (e₂ : F₂ ≅ F₂') (e₃ : F₃ ≅ F₃') (e₄ : F₄ ≅ F₄') (e₅ : F₅ ≅ F₅')
    (ea : Ga ≅ Ga') (eb : Gb ≅ Gb') (ec : Gc ≅ Gc') (eT₁ : T₁ ≅ 𝟙 o₀) (eT₃ : T₃ ≅ 𝟙 r₂)
    (eT' : T' ≅ 𝟙 r₁) (eP : P ≅ P') (eR : R ≅ R') (eh : hbd ≅ hbd') (eR₂ : R₂ ≅ R₂')
    (eT₂ : T₂ ≅ Nh' ≫ Nh₂') (eS : S ≅ S') (eT₄ : T₄ ≅ T₄') (eT₅ : T₅ ≅ T₅') (eN : N ≅ N')
    (eR₃ : R₃ ≅ R₃') (eNh : Nh ≅ Nh') (eSba : Sba ≅ Sba') (eQ : Qc ≅ Qc') (eR₄ : R₄ ≅ R₄')
    (eN₂ : N₂ ≅ N₂') (eNh₂ : Nh₂ ≅ Nh₂')
    (hex : F₃ ≫ F₄ ≫ F₅ ≅ Ga ≫ Gb ≫ Gc) (hex' : F₃' ≫ F₄' ≫ F₅' ≅ Ga' ≫ Gb' ≫ Gc')
    (ω₁ : F₁ ≫ F₂ ≫ Ga ≅ T₁ ≫ P ≫ R) (ω₁' : F₁' ≫ F₂' ≫ Ga' ≅ P' ≫ R')
    (u₁ : hbd ≫ R₂ ≅ R ≫ Gb) (u₁' : hbd' ≫ R₂' ≅ R' ≫ Gb')
    (sq : P ≫ hbd ≅ T₂ ≫ S) (κ : (Nh' ≫ Nh₂') ≫ S' ≅ P' ≫ hbd')
    (ω₂ : S ≫ R₂ ≫ Gc ≅ T₃ ≫ T₄ ≫ T₅) (ω₂' : S' ≫ R₂' ≫ Gc' ≅ T₄' ≫ T₅')
    (nat₁ : N ≫ R₃ ≅ F₂ ≫ F₃) (nat₁' : N' ≫ R₃' ≅ F₂' ≫ F₃')
    (t₁ : F₁ ≫ N ≅ Nh ≫ Sba) (u₂' : Nh' ≫ Sba' ≅ F₁' ≫ N')
    (ω₃ : Sba ≫ R₃ ≫ F₄ ≅ T' ≫ Qc ≫ R₄) (ω₃' : Sba' ≫ R₃' ≫ F₄' ≅ Qc' ≫ R₄')
    (nat₂ : N₂ ≫ T₅ ≅ R₄ ≫ F₅) (nat₂' : N₂' ≫ T₅' ≅ R₄' ≫ F₅')
    (t₂ : Qc ≫ N₂ ≅ Nh₂ ≫ T₄) (u₃' : Nh₂' ≫ T₄' ≅ Qc' ≫ N₂')
    (mono : T₁ ≫ T₂ ≫ T₃ ≅ Nh ≫ T' ≫ Nh₂)
    (h_hex : Reads hex.hom (readComp e₃ (readComp e₄ e₅)) (readComp ea (readComp eb ec)) hex'.hom)
    (h_ω₁ : Reads ω₁.hom (readComp e₁ (readComp e₂ ea)) (readComp eT₁ (readComp eP eR))
      (ω₁'.hom ≫ (λ_ (P' ≫ R')).inv))
    (h_u₁ : Reads u₁.hom (readComp eh eR₂) (readComp eR eb) u₁'.hom)
    (h_sq : Reads sq.hom (readComp eP eh) (readComp eT₂ eS) κ.inv)
    (h_ω₂ : Reads ω₂.hom (readComp eS (readComp eR₂ ec)) (readComp eT₃ (readComp eT₄ eT₅))
      (ω₂'.hom ≫ (λ_ (T₄' ≫ T₅')).inv))
    (h_nat₁ : Reads nat₁.hom (readComp eN eR₃) (readComp e₂ e₃) nat₁'.hom)
    (h_t₁ : Reads t₁.hom (readComp e₁ eN) (readComp eNh eSba) u₂'.inv)
    (h_ω₃ : Reads ω₃.hom (readComp eSba (readComp eR₃ e₄)) (readComp eT' (readComp eQ eR₄))
      (ω₃'.hom ≫ (λ_ (Qc' ≫ R₄')).inv))
    (h_nat₂ : Reads nat₂.hom (readComp eN₂ eT₅) (readComp eR₄ e₅) nat₂'.hom)
    (h_t₂ : Reads t₂.hom (readComp eQ eN₂) (readComp eNh₂ eT₄) u₃'.inv)
    (h_mono : Reads mono.hom (readComp eT₁ (readComp eT₂ eT₃))
      (readComp eNh (readComp eT' eNh₂))
      (𝟙 (𝟙 o₀ ≫ (Nh' ≫ Nh₂') ≫ 𝟙 r₂) ⊗≫ 𝟙 (Nh' ≫ 𝟙 r₁ ≫ Nh₂')))
    (h' : 𝟙 (F₁' ≫ F₂' ≫ F₃' ≫ F₄' ≫ F₅') ⊗≫ F₁' ◁ F₂' ◁ hex'.hom ⊗≫
        ω₁'.hom ▷ (Gb' ≫ Gc') ⊗≫ P' ◁ (u₁'.inv ▷ Gc') ⊗≫ κ.inv ▷ (R₂' ≫ Gc') ⊗≫
        (Nh' ≫ Nh₂') ◁ ω₂'.hom ⊗≫ 𝟙 (Nh' ≫ Nh₂' ≫ T₄' ≫ T₅') =
      𝟙 (F₁' ≫ F₂' ≫ F₃' ≫ F₄' ≫ F₅') ⊗≫ (F₁' ◁ nat₁'.inv) ▷ (F₄' ≫ F₅') ⊗≫
        u₂'.inv ▷ (R₃' ≫ F₄' ≫ F₅') ⊗≫ Nh' ◁ (ω₃'.hom ▷ F₅') ⊗≫
        (Nh' ≫ Qc') ◁ nat₂'.inv ⊗≫ (Nh' ◁ u₃'.inv) ▷ T₅' ⊗≫
        𝟙 (Nh' ≫ Nh₂' ≫ T₄' ≫ T₅')) :
    F₁ ◁ F₂ ◁ hex.hom ≫ F₁ ◁ (α_ F₂ Ga (Gb ≫ Gc)).inv ≫
        (α_ F₁ (F₂ ≫ Ga) (Gb ≫ Gc)).inv ≫ ω₁.hom ▷ (Gb ≫ Gc) ≫
        (α_ T₁ (P ≫ R) (Gb ≫ Gc)).hom ≫ T₁ ◁ (α_ P R (Gb ≫ Gc)).hom ≫
        T₁ ◁ P ◁ (α_ R Gb Gc).inv ≫ T₁ ◁ P ◁ (u₁.inv ▷ Gc) ≫
        T₁ ◁ P ◁ (α_ hbd R₂ Gc).hom ≫ T₁ ◁ (α_ P hbd (R₂ ≫ Gc)).inv ≫
        T₁ ◁ (sq.hom ▷ (R₂ ≫ Gc)) ≫ T₁ ◁ (α_ T₂ S (R₂ ≫ Gc)).hom ≫ T₁ ◁ T₂ ◁ ω₂.hom =
      F₁ ◁ (α_ F₂ F₃ (F₄ ≫ F₅)).inv ≫ F₁ ◁ (nat₁.inv ▷ (F₄ ≫ F₅)) ≫
        F₁ ◁ (α_ N R₃ (F₄ ≫ F₅)).hom ≫ (α_ F₁ N (R₃ ≫ F₄ ≫ F₅)).inv ≫
        t₁.hom ▷ (R₃ ≫ F₄ ≫ F₅) ≫ (α_ Nh Sba (R₃ ≫ F₄ ≫ F₅)).hom ≫
        Nh ◁ Sba ◁ (α_ R₃ F₄ F₅).inv ≫ Nh ◁ (α_ Sba (R₃ ≫ F₄) F₅).inv ≫
        Nh ◁ (ω₃.hom ▷ F₅) ≫ Nh ◁ (α_ T' (Qc ≫ R₄) F₅).hom ≫
        Nh ◁ T' ◁ (α_ Qc R₄ F₅).hom ≫ Nh ◁ T' ◁ Qc ◁ nat₂.inv ≫
        Nh ◁ T' ◁ (α_ Qc N₂ T₅).inv ≫ Nh ◁ T' ◁ (t₂.hom ▷ T₅) ≫
        Nh ◁ T' ◁ (α_ Nh₂ T₄ T₅).hom ≫ Nh ◁ (α_ T' Nh₂ (T₄ ≫ T₅)).inv ≫
        (α_ Nh (T' ≫ Nh₂) (T₄ ≫ T₅)).inv ≫ mono.inv ▷ (T₄ ≫ T₅) ≫
        (α_ T₁ (T₂ ≫ T₃) (T₄ ≫ T₅)).hom ≫ T₁ ◁ (α_ T₂ T₃ (T₄ ≫ T₅)).hom := by
  have hm : Reads mono.inv (readComp eNh (readComp eT' eNh₂))
      (readComp eT₁ (readComp eT₂ eT₃))
      (𝟙 (Nh' ≫ 𝟙 r₁ ≫ Nh₂') ⊗≫ 𝟙 (𝟙 o₀ ≫ (Nh' ≫ Nh₂') ≫ 𝟙 r₂)) := by
    let c : 𝟙 o₀ ≫ (Nh' ≫ Nh₂') ≫ 𝟙 r₂ ≅ Nh' ≫ 𝟙 r₁ ≫ Nh₂' :=
      Iso.refl (𝟙 o₀ ≫ (Nh' ≫ Nh₂') ≫ 𝟙 r₂) ≪⊗≫ Iso.refl _
    refine (Reads.inv (η' := c) (h_mono.of_eq rfl ?_)).of_eq rfl ?_ <;>
      simp only [c, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom,
        Iso.refl_inv] <;> bicategory
  refine Reads.eq
    (h_hex.whiskerLeft.whiskerLeft.comp <| Reads.associator_inv.whiskerLeft.comp <|
      Reads.associator_inv.comp <| h_ω₁.whiskerRight.comp <| Reads.associator.comp <|
      Reads.associator.whiskerLeft.comp <| Reads.associator_inv.whiskerLeft.whiskerLeft.comp <|
      (Reads.inv h_u₁).whiskerRight.whiskerLeft.whiskerLeft.comp <|
      Reads.associator.whiskerLeft.whiskerLeft.comp <| Reads.associator_inv.whiskerLeft.comp <|
      h_sq.whiskerRight.whiskerLeft.comp <| Reads.associator.whiskerLeft.comp <|
      h_ω₂.whiskerLeft.whiskerLeft)
    (Reads.associator_inv.whiskerLeft.comp <| (Reads.inv h_nat₁).whiskerRight.whiskerLeft.comp <|
      Reads.associator.whiskerLeft.comp <| Reads.associator_inv.comp <|
      h_t₁.whiskerRight.comp <| Reads.associator.comp <|
      Reads.associator_inv.whiskerLeft.whiskerLeft.comp <|
      Reads.associator_inv.whiskerLeft.comp <| h_ω₃.whiskerRight.whiskerLeft.comp <|
      Reads.associator.whiskerLeft.comp <| Reads.associator.whiskerLeft.whiskerLeft.comp <|
      (Reads.inv h_nat₂).whiskerLeft.whiskerLeft.whiskerLeft.comp <|
      Reads.associator_inv.whiskerLeft.whiskerLeft.comp <|
      h_t₂.whiskerRight.whiskerLeft.whiskerLeft.comp <|
      Reads.associator.whiskerLeft.whiskerLeft.comp <| Reads.associator_inv.whiskerLeft.comp <|
      Reads.associator_inv.comp <| hm.whiskerRight.comp <| Reads.associator.comp <|
      Reads.associator.whiskerLeft) ?_
  calc
    _ = 𝟙 (F₁' ≫ F₂' ≫ F₃' ≫ F₄' ≫ F₅') ⊗≫ (𝟙 (F₁' ≫ F₂' ≫ F₃' ≫ F₄' ≫ F₅') ⊗≫
          F₁' ◁ F₂' ◁ hex'.hom ⊗≫ ω₁'.hom ▷ (Gb' ≫ Gc') ⊗≫ P' ◁ (u₁'.inv ▷ Gc') ⊗≫
          κ.inv ▷ (R₂' ≫ Gc') ⊗≫ (Nh' ≫ Nh₂') ◁ ω₂'.hom ⊗≫
          𝟙 (Nh' ≫ Nh₂' ≫ T₄' ≫ T₅')) ⊗≫
          𝟙 (𝟙 o₀ ≫ (Nh' ≫ Nh₂') ≫ 𝟙 r₂ ≫ T₄' ≫ T₅') := by bicategory
    _ = _ := by rw [h']; bicategory

end FarTopology.Fusion
