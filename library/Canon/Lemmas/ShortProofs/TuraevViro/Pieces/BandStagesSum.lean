/-
The bands of the circles of two disjoint parts.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStagesUnion

/-!
# Stages of bands in both parts of a disjoint union

When the circles are those of two parts and the stages are the disjoint unions of the stages of
the parts, the maps of all bands are the unions of those of the parts.

## Main results

* `TuraevViro.Excision.BandStages.family_spaceUnion_both`: **the bands of two parts at once.**
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped TensorProduct

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace TuraevViro.Excision.BandStages

open ShortProofs.TuraevViro (IsDisjointUnion)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  {n m₁ m₂ : ℕ} {ι₀ κ₁ κ₂ J J₁ J₂ : Type} [DecidableEq J] [DecidableEq J₁] [DecidableEq J₂]
  {α I : J → Type} {word : ∀ j, I j → List (α j)} {L : ∀ j, List (α j)}
  {Pl : ∀ j, MergePlan (word j) (L j)} {f₁ : J₁ → J} {f₂ : J₂ → J}
  (B₁ : BandStages m₁ κ₁ fun j => Pl (f₁ j)) (B₂ : BandStages m₂ κ₂ fun j => Pl (f₂ j))
  (B : BandStages n ι₀ Pl) {i₁ : Fin m₁ → Fin n} {i₂ : Fin m₂ → Fin n} {p₁ : κ₁ → ι₀}
  {p₂ : κ₂ → ι₀} {e : Finset J₁ → Finset J₂ → Finset J}
  (hnot₁ : ∀ {S j}, j ∉ S → f₁ j ∉ e S ∅) (hnot₂ : ∀ {S T j}, j ∉ T → f₂ j ∉ e S T)
  (he₁ : ∀ S j, e (insert j S) ∅ = insert (f₁ j) (e S ∅))
  (he₂ : ∀ S T j, e S (insert j T) = insert (f₂ j) (e S T))
  (hl₁ : ∀ j, p₁ (B₁.left j) = B.left (f₁ j)) (hr₁ : ∀ j, p₁ (B₁.right j) = B.right (f₁ j))
  (hl₂ : ∀ j, p₂ (B₂.left j) = B.left (f₂ j)) (hr₂ : ∀ j, p₂ (B₂.right j) = B.right (f₂ j))
  (hside₁ : ∀ j x, B.side (f₁ j) x = Prod.map i₁ i₁ (B₁.side j x))
  (hside₂ : ∀ j x, B.side (f₂ j) x = Prod.map i₂ i₂ (B₂.side j x))
  {j₁ : ∀ S T, B₁.Disc S → B.Disc (e S T)} {j₂ : ∀ S T, B₂.Disc T → B.Disc (e S T)}
  (hd₁ : ∀ S T, B.disc (e S T) ∘ j₁ S T = p₁ ∘ B₁.disc S)
  (hd₂ : ∀ S T, B.disc (e S T) ∘ j₂ S T = p₂ ∘ B₂.disc T)
  (Y : ι₀ → Center C) (π : ∀ j, Y (B.right j) ⊗ Y (B.left j) ⟶ 𝟙_ (Center C))

include hnot₁ hnot₂ he₁ he₂ hside₁ hside₂ in
/-- **The bands of two parts at once.** -/
theorem family_spaceUnion_both
    (hU : ∀ S T, IsDisjointUnion (B.closure (e S T)) (B₁.closure S) (B₂.closure T) i₁ i₂
      (j₁ S T) (j₂ S T))
    (z : B.States k Y ∅) (x : B₁.States k (Y ∘ p₁) ∅) (y : B₂.States k (Y ∘ p₂) ∅)
    (hz : B.family k r Y π (e ∅ ∅) z = (hU ∅ ∅).spaceUnion k (Y ∘ B.disc (e ∅ ∅))
      (spaceCast k _ (congrArg (Y ∘ ·) (hd₁ ∅ ∅)).symm x ⊗ₜ
        spaceCast k _ (congrArg (Y ∘ ·) (hd₂ ∅ ∅)).symm y))
    (S : Finset J₁) (T : Finset J₂) :
    (hU S T).spaceUnion k (Y ∘ B.disc (e S T))
      (spaceCast k _ (congrArg (Y ∘ ·) (hd₁ S T)).symm
          (B₁.family k r (Y ∘ p₁) (fun j => castPairing (congrArg Y (hl₁ j)) (congrArg Y (hr₁ j))
            (π (f₁ j))) S x) ⊗ₜ
        spaceCast k _ (congrArg (Y ∘ ·) (hd₂ S T)).symm
          (B₂.family k r (Y ∘ p₂) (fun j => castPairing (congrArg Y (hl₂ j)) (congrArg Y (hr₂ j))
            (π (f₂ j))) T y)) = B.family k r Y π (e S T) z := by
  have h₁ := B₁.family_spaceUnion k r B (S₂ := B₂.closure ∅) (g := p₂ ∘ B₂.disc ∅)
    (e := fun S => e S ∅) hnot₁ he₁ hl₁ hr₁ hside₁ (fun S => hd₁ S ∅) (fun S => hd₂ S ∅) Y π y
    (fun S => hU S ∅) z x hz S
  exact B₂.family_spaceUnion_right k r B (S₂ := B₁.closure S) (g := p₁ ∘ B₁.disc S)
    (e := fun T => e S T) hnot₂ (he₂ S) hl₂ hr₂ hside₂ (fun T => hd₂ S T) (fun T => hd₁ S T) Y π
    (B₁.family k r (Y ∘ p₁) (fun j => castPairing (congrArg Y (hl₁ j)) (congrArg Y (hr₁ j))
      (π (f₁ j))) S x)
    (fun T => hU S T) z y h₁.symm T

end TuraevViro.Excision.BandStages

end
