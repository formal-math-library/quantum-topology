/-
Readings of composites.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Basic
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ActionSquares

/-!
# Readings of composites

Readings follow one another, pseudofunctors keep them, and the unitors between two composites with
identities compare pasted squares.

* `FarTopology.Fusion.Reads.trans`, `FarTopology.Fusion.Reads.transComp`: successive readings.
* `FarTopology.Fusion.Reads.mapSquare`: the image of a read square.
* `FarTopology.Fusion.core_cellMonoidal`: pasted squares padded with identity squares.
-/

universe w₃ v₃ u₃ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a b c : Q}

/-- The unitors from a composite with identities around it to one with an identity inside. -/
abbrev passTensorCell {o p r : Q} (χ₁ : o ⟶ p) (χ₂ : p ⟶ r) :
    𝟙 o ≫ (χ₁ ≫ χ₂) ≫ 𝟙 r ⟶ χ₁ ≫ 𝟙 p ≫ χ₂ :=
  (λ_ ((χ₁ ≫ χ₂) ≫ 𝟙 r)).hom ≫ (ρ_ (χ₁ ≫ χ₂)).hom ≫ χ₁ ◁ (λ_ χ₂).inv

/-- The unitors, as an isomorphism. -/
abbrev passTensorCellIso {o p r : Q} (χ₁ : o ⟶ p) (χ₂ : p ⟶ r) :
    𝟙 o ≫ (χ₁ ≫ χ₂) ≫ 𝟙 r ≅ χ₁ ≫ 𝟙 p ≫ χ₂ :=
  λ_ ((χ₁ ≫ χ₂) ≫ 𝟙 r) ≪≫ ρ_ (χ₁ ≫ χ₂) ≪≫ whiskerLeftIso χ₁ (λ_ χ₂).symm

/-- Two pasted squares padded with identity squares. -/
theorem core_cellMonoidal {o o' p p' r r' : Q} {af : o ⟶ o'} {af' : p ⟶ p'} {af'' : r ⟶ r'}
    {χ₁ : o ⟶ p} {χ₁' : o' ⟶ p'} {χ₂ : p ⟶ r} {χ₂' : p' ⟶ r'}
    (P₁ : af ≫ χ₁' ≅ χ₁ ≫ af') (P₂ : af' ≫ χ₂' ≅ χ₂ ≫ af'')
    (P : af ≫ χ₁' ≫ χ₂' ≅ (χ₁ ≫ χ₂) ≫ af'') (hP : P.hom = (pasteNat P₁ P₂).hom) :
    af ◁ passTensorCell χ₁' χ₂' ≫ (pasteNat P₁ (pasteNat (idNat af') P₂)).hom =
      (pasteNat (idNat af) (pasteNat P (idNat af''))).hom ≫ passTensorCell χ₁ χ₂ ▷ af'' := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    idNat, passTensorCell, hP]
  bicategory

/-- An isomorphism reads as an identity along itself. -/
theorem core_readsSelf {o p : Q} {f g h : o ⟶ p} (i : f ≅ g) (r : g ≅ h) :
    Reads i.hom (i ≪≫ r) r (𝟙 h) := by
  simp [Reads]

/-- An inverse reads as an identity along itself. -/
theorem core_readsSelf_inv {o p : Q} {f g h : o ⟶ p} (i : f ≅ g) (r : g ≅ h) :
    Reads i.inv r (i ≪≫ r) (𝟙 h) := by
  simp [Reads]

/-- A reading between two readings of identities. -/
theorem Reads.sandwich {o p q r : Q} {f f₀ f' : o ⟶ p} {g g' : p ⟶ r} {u u' : o ⟶ q}
    {v v₀ v' : q ⟶ r} {η : f₀ ⟶ f} {θ : f ≫ g ⟶ u ≫ v} {ξ : v ⟶ v₀} {e₀ : f₀ ≅ f'}
    {ef : f ≅ f'} {ep : g ≅ g'} {eq : u ≅ u'} {ev : v ≅ v'} {ev₀ : v₀ ≅ v'}
    {θ' : f' ≫ g' ⟶ u' ≫ v'} (h₁ : Reads η e₀ ef (𝟙 f'))
    (h : Reads θ (readComp ef ep) (readComp eq ev) θ') (h₂ : Reads ξ ev ev₀ (𝟙 v')) :
    Reads (η ▷ g ≫ θ ≫ u ◁ ξ) (readComp e₀ ep) (readComp eq ev₀) θ' :=
  (h₁.whiskerRight.comp (h.comp h₂.whiskerLeft)).of_eq rfl (by simp)

/-- Readings of composites follow one another. -/
theorem readComp_trans {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c} (e : f ≅ f') (e₂ : f' ≅ f'')
    (d : g ≅ g') (d₂ : g' ≅ g'') :
    readComp (e ≪≫ e₂) (d ≪≫ d₂) = readComp e d ≪≫ readComp e₂ d₂ :=
  Iso.ext (by simp [readComp, whisker_exchange_assoc])

/-- A reading of a reading is a reading. -/
theorem Reads.trans {f g f' g' f'' g'' : a ⟶ b} {η : f ⟶ g} {ef : f ≅ f'} {eg : g ≅ g'}
    {η' : f' ⟶ g'} {ef' : f' ≅ f''} {eg' : g' ≅ g''} {η'' : f'' ⟶ g''} (h : Reads η ef eg η')
    (h' : Reads η' ef' eg' η'') : Reads η (ef ≪≫ ef') (eg ≪≫ eg') η'' := by
  unfold Reads at *
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, h, Category.assoc, h', Category.assoc]

/-- A composite of two readings of composites. -/
theorem Reads.transComp {o p q r : Q} {f₁ f₁' f₁'' : o ⟶ p} {f₂ f₂' f₂'' : p ⟶ r}
    {g₁ g₁' g₁'' : o ⟶ q} {g₂ g₂' g₂'' : q ⟶ r} {η : f₁ ≫ f₂ ⟶ g₁ ≫ g₂}
    {e₁ : f₁ ≅ f₁'} {e₂ : f₂ ≅ f₂'} {d₁ : g₁ ≅ g₁'} {d₂ : g₂ ≅ g₂'}
    {η' : f₁' ≫ f₂' ⟶ g₁' ≫ g₂'} {e₁' : f₁' ≅ f₁''} {e₂' : f₂' ≅ f₂''} {d₁' : g₁' ≅ g₁''}
    {d₂' : g₂' ≅ g₂''} {η'' : f₁'' ≫ f₂'' ⟶ g₁'' ≫ g₂''}
    (h : Reads η (readComp e₁ e₂) (readComp d₁ d₂) η')
    (h' : Reads η' (readComp e₁' e₂') (readComp d₁' d₂') η'') :
    Reads η (readComp (e₁ ≪≫ e₁') (e₂ ≪≫ e₂')) (readComp (d₁ ≪≫ d₁') (d₂ ≪≫ d₂')) η'' := by
  rw [readComp_trans, readComp_trans]
  exact h.trans h'

variable {R : Type u₃} [Bicategory.{w₃, v₃} R]

/-- The image of a read square reads as the image. -/
theorem Reads.mapSquare (F : Q ⥤ᵖ R) {o p q r : Q} {f₁ f₁' : o ⟶ p} {f₂ f₂' : p ⟶ r}
    {g₁ g₁' : o ⟶ q} {g₂ g₂' : q ⟶ r} {n : f₁ ≫ f₂ ≅ g₁ ≫ g₂} {n' : f₁' ≫ f₂' ≅ g₁' ≫ g₂'}
    {e₁ : f₁ ≅ f₁'} {e₂ : f₂ ≅ f₂'} {d₁ : g₁ ≅ g₁'} {d₂ : g₂ ≅ g₂'}
    (h : Reads n.hom (readComp e₁ e₂) (readComp d₁ d₂) n'.hom) :
    Reads (F.mapSquare n).hom (readComp (F.map₂Iso e₁) (F.map₂Iso e₂))
      (readComp (F.map₂Iso d₁) (F.map₂Iso d₂)) (F.mapSquare n').hom := by
  have he : ∀ {o p r : Q} {u u' : o ⟶ p} {v v' : p ⟶ r} (e : u ≅ u') (d : v ≅ v'),
      (F.mapComp u v).hom ≫ F.map₂ e.hom ▷ F.map v ≫ F.map u' ◁ F.map₂ d.hom =
        F.map₂ (e.hom ▷ v ≫ u' ◁ d.hom) ≫ (F.mapComp u' v').hom := by
    intro o p r u u' v v' e d
    simp
  unfold Reads at *
  simp only [readComp, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    PrelaxFunctor.map₂Iso_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h ⊢
  rw [he d₁ d₂, ← PrelaxFunctor.map₂_comp_assoc, h, Iso.inv_comp_eq, reassoc_of% he e₁ e₂,
    Iso.hom_inv_id_assoc]
  simp only [PrelaxFunctor.map₂_comp, Category.assoc]

end FarTopology.Fusion

end
