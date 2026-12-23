/-
The pasting of the cell of a braiding, read.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The pasting of the cell of a braiding, read

When the associators read as identities and the monoidality cells as coherences, the pasting of
the cell of a braiding reads as its naturality square.

* `FarTopology.Fusion.readDrop`: dropping identities.
* `FarTopology.Fusion.core_braidPasting`: the reading.
-/

universe w v u

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {Q : Type u} [Bicategory.{w, v} Q]

/-- Two 1-morphisms between identities read as their composite. -/
abbrev readDrop {a b c : Q} (f : a ⟶ b) (g : b ⟶ c) :
    𝟙 a ≫ f ≫ 𝟙 b ≫ g ≫ 𝟙 c ≅ f ≫ g :=
  λ_ _ ≪≫ whiskerLeftIso f (λ_ _ ≪≫ ρ_ g)

/-- Dropping identities commutes with reading the two factors. -/
theorem core_readDrop {o p q : Q} {A₀ : o ⟶ o} {T : o ⟶ p}
    {Bi : p ⟶ p} {V : p ⟶ q} {A₃ : q ⟶ q} {t t' : o ⟶ p} {r r' : p ⟶ q} (a₀ : A₀ ≅ 𝟙 o)
    (e : T ≅ t) (i : t ≅ t') (bi : Bi ≅ 𝟙 p) (v : V ≅ r) (j : r ≅ r') (a₃ : A₃ ≅ 𝟙 q) :
    readComp a₀ (readComp (e ≪≫ i) (readComp bi (readComp (v ≪≫ j) a₃))) ≪≫ readDrop t' r' =
      (readComp a₀ (readComp e (readComp bi (readComp v a₃))) ≪≫ readDrop t r) ≪≫
        readComp i j := by
  ext
  simp only [readComp, readDrop, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ a₀.hom ▷ (T ≫ Bi ≫ V ≫ A₃) ⊗≫ e.hom ▷ (Bi ≫ V ≫ A₃) ⊗≫
          i.hom ▷ (Bi ≫ V ≫ A₃) ⊗≫ t' ◁ bi.hom ▷ (V ≫ A₃) ⊗≫ t' ◁ v.hom ▷ A₃ ⊗≫
          t' ◁ (j.hom ▷ A₃ ≫ r' ◁ a₃.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ a₀.hom ▷ (T ≫ Bi ≫ V ≫ A₃) ⊗≫ e.hom ▷ (Bi ≫ V ≫ A₃) ⊗≫
          (i.hom ▷ (Bi ≫ V ≫ A₃) ≫ t' ◁ (bi.hom ▷ (V ≫ A₃) ≫ 𝟙 p ◁ v.hom ▷ A₃ ≫
            (λ_ (r ≫ A₃)).hom ≫ r ◁ a₃.hom)) ⊗≫ t' ◁ j.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Left unitors read as left unitors. -/
theorem Reads.leftUnitor {a b : Q} {f f' : a ⟶ b} {ef : f ≅ f'} :
    Reads (λ_ f).hom (readComp (Iso.refl (𝟙 a)) ef) ef (λ_ f').hom := by
  simp [Reads, readComp]

/-- Inverse left unitors read as inverse left unitors. -/
theorem Reads.leftUnitor_inv {a b : Q} {f f' : a ⟶ b} {ef : f ≅ f'} :
    Reads (λ_ f).inv ef (readComp (Iso.refl (𝟙 a)) ef) (λ_ f').inv :=
  Reads.inv Reads.leftUnitor

/-- A pasting of two monoidality cells, two cancellations and a naturality square reads as the
square. -/
theorem core_braidPasting {o₀ o₁ o₂ o₃ o₄ o₅ : Q} {A₀ : o₀ ⟶ o₀} {E : o₀ ⟶ o₂}
    {C₁ : o₂ ⟶ o₂} {Ci : o₂ ⟶ o₂} {U : o₀ ⟶ o₁} {A₁ : o₁ ⟶ o₁} {T₂ : o₁ ⟶ o₂} {T₃ : o₂ ⟶ o₅}
    {A₂ : o₅ ⟶ o₅} {T₄ : o₀ ⟶ o₃} {Bi Bx : o₃ ⟶ o₃} {E' : o₃ ⟶ o₅} {V₁ : o₃ ⟶ o₄}
    {A₃ : o₄ ⟶ o₄} {V₂ : o₄ ⟶ o₅} {p : o₀ ⟶ o₁} {q : o₁ ⟶ o₂} {r : o₂ ⟶ o₅} {t : o₀ ⟶ o₃}
    {r' : o₃ ⟶ o₄} {s' : o₄ ⟶ o₅}
    (a₀ : A₀ ≅ 𝟙 o₀) (eE : E ≅ p ≫ q) (c₁ : C₁ ≅ 𝟙 o₂) (ci : Ci ≅ 𝟙 o₂) (eU : U ≅ p)
    (a₁ : A₁ ≅ 𝟙 o₁) (e₂ : T₂ ≅ q) (e₃ : T₃ ≅ r) (a₂ : A₂ ≅ 𝟙 o₅) (e₄ : T₄ ≅ t) (bi : Bi ≅ 𝟙 o₃)
    (bx : Bx ≅ 𝟙 o₃) (eE' : E' ≅ r' ≫ s') (v₁ : V₁ ≅ r') (a₃ : A₃ ≅ 𝟙 o₄) (v₂ : V₂ ≅ s')
    (R₁ : A₀ ≫ E ≫ C₁ ≅ U ≫ A₁ ≫ T₂) (u₁ : 𝟙 o₂ ≅ C₁ ≫ Ci) (N : T₄ ≫ E' ≅ E ≫ T₃)
    (ε : Bi ≫ Bx ≅ 𝟙 o₃) (R₂ : Bx ≫ E' ≫ A₂ ≅ V₁ ≫ A₃ ≫ V₂)
    (κ : (p ≫ q) ≫ r ≅ t ≫ r' ≫ s')
    (hR₁ : Reads R₁.hom (readComp a₀ (readComp eE c₁)) (readComp eU (readComp a₁ e₂))
      (λ_ _ ≪≫ ρ_ _ ≪≫ whiskerLeftIso p (λ_ q).symm).hom)
    (hu₁ : Reads u₁.hom (Iso.refl _) (readComp c₁ ci) (λ_ (𝟙 o₂)).symm.hom)
    (hN : Reads N.hom (readComp e₄ eE') (readComp eE e₃) κ.symm.hom)
    (hε : Reads ε.hom (readComp bi bx) (Iso.refl _) (λ_ (𝟙 o₃)).hom)
    (hR₂ : Reads R₂.hom (readComp bx (readComp eE' a₂)) (readComp v₁ (readComp a₃ v₂))
      (λ_ _ ≪≫ ρ_ _ ≪≫ whiskerLeftIso r' (λ_ s').symm).hom) :
    Reads (show U ≫ A₁ ≫ T₂ ≫ Ci ≫ T₃ ≫ A₂ ≅ (A₀ ≫ T₄ ≫ Bi ≫ V₁ ≫ A₃) ≫ V₂ from
      Iso.refl _ ≪⊗≫
        whiskerRightIso R₁.symm (Ci ≫ T₃ ≫ A₂) ≪⊗≫
        whiskerLeftIso (A₀ ≫ E) (whiskerRightIso u₁.symm (T₃ ≫ A₂)) ≪⊗≫
        whiskerLeftIso A₀ (whiskerRightIso N.symm A₂) ≪⊗≫
        whiskerLeftIso (A₀ ≫ T₄) (whiskerRightIso ε.symm (E' ≫ A₂)) ≪⊗≫
        whiskerLeftIso (A₀ ≫ T₄ ≫ Bi) R₂ ≪⊗≫ Iso.refl _).hom
      (readComp eU (readComp a₁ (readComp e₂ (readComp ci (readComp e₃ a₂))) ≪≫ readDrop q r))
      (readComp (readComp a₀ (readComp e₄ (readComp bi (readComp v₁ a₃))) ≪≫ readDrop t r') v₂)
      ((α_ p q r).inv ≫ κ.hom ≫ (α_ t r' s').inv) := by
  have h : Reads (show U ≫ A₁ ≫ T₂ ≫ Ci ≫ T₃ ≫ A₂ ≅ (A₀ ≫ T₄ ≫ Bi ≫ V₁ ≫ A₃) ≫ V₂ from
      Iso.refl _ ≪⊗≫
        whiskerRightIso R₁.symm (Ci ≫ T₃ ≫ A₂) ≪⊗≫
        whiskerLeftIso (A₀ ≫ E) (whiskerRightIso u₁.symm (T₃ ≫ A₂)) ≪⊗≫
        whiskerLeftIso A₀ (whiskerRightIso N.symm A₂) ≪⊗≫
        whiskerLeftIso (A₀ ≫ T₄) (whiskerRightIso ε.symm (E' ≫ A₂)) ≪⊗≫
        whiskerLeftIso (A₀ ≫ T₄ ≫ Bi) R₂ ≪⊗≫ Iso.refl _).hom
      (readComp eU (readComp a₁ (readComp e₂ (readComp ci (readComp e₃ a₂)))))
      (readComp (readComp a₀ (readComp e₄ (readComp bi (readComp v₁ a₃)))) v₂)
      (𝟙 _ ⊗≫ κ.hom ⊗≫ 𝟙 _) := by
    simp only [bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id,
      Category.assoc]
    apply Reads.of_eq
    case e => rfl
    case h =>
      repeat' first
        | with_reducible exact Reads.inv hR₁
        | with_reducible exact Reads.inv hu₁
        | with_reducible exact Reads.inv hN
        | with_reducible exact Reads.inv hε
        | with_reducible exact hR₂
        | with_reducible exact Reads.associator
        | with_reducible exact Reads.associator_inv
        | with_reducible exact Reads.leftUnitor
        | with_reducible exact Reads.leftUnitor_inv
        | with_reducible exact Reads.id
        | with_reducible apply Reads.comp
        | with_reducible apply Reads.whiskerLeft
        | with_reducible apply Reads.whiskerRight
    case e' =>
      simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Iso.trans_hom, Iso.symm_hom,
        whiskerLeftIso_hom]
      bicategory
  have hs : ∀ {a b c : Q} {f f' f'' : a ⟶ b} {g g' : b ⟶ c} (e : f ≅ f') (d : f' ≅ f'')
      (e' : g ≅ g'), (readComp (e ≪≫ d) e').hom = (readComp e e').hom ≫ d.hom ▷ g' :=
    fun e d e' => by simp [readComp, whisker_exchange]
  have ht : ∀ {a b c : Q} {f f' : a ⟶ b} {g g' g'' : b ⟶ c} (e : f ≅ f') (e' : g ≅ g')
      (d : g' ≅ g''), (readComp e (e' ≪≫ d)).hom = (readComp e e').hom ≫ f' ◁ d.hom :=
    fun e e' d => by simp [readComp]
  unfold Reads at h ⊢
  rw [hs, ht, ← Category.assoc, h, Category.assoc, Category.assoc]
  congr 1
  simp only [readDrop, Iso.trans_hom, whiskerLeftIso_hom]
  bicategory

end FarTopology.Fusion
