/-
The braiding on the spaces of fixed string nets.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidNets
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeIso

/-!
# The braiding on fixed string nets

For a decomposition with two edges to one branch on either side of its neighbour, the
identifications of the fixed string nets of the two tree spheres with the morphisms of the Drinfeld
centre differ by its braiding.

## Main results

* `treeNetEquiv_braid`: the braiding between the two identifications.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {b c a : TreeShape} {K L U : D} {base : F → D} {Y : F → Option (Center C)}
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)

/-- **The identifications of fixed nets with morphisms of the centre differ by the braiding.** -/
theorem treeNetEquiv_braid {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
    {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {ι₁ : D₁ → D} {o₁ : Orientation M₁} {baseB : F → D}
    {base₁ base₁' : F₁ → D₁} {Y₁ : F₁ → Option (Center C)} {f₁ : F₁}
    {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {ι₂ : D₂ → D} {o₂ : Orientation M₂} {base₂ : F₂ → D₂}
    {Y₂ : F₂ → Option (Center C)} {f₂ : F₂}
    (hc₁ : EraseCompatible M M₁ ι₁ L o o₁ baseB base₁)
    (hn₁ : Y₁ (hc₁.1.faceMap (M.face L)) = none) (hY₁ : ∀ f, Y₁ (hc₁.1.faceMap f) = Y f)
    (h₁ : IsTreeSphere M₁ base₁' Y₁ f₁ (spike b (spike c a)))
    (hf₁ : hc₁.1.faceMap (M.face L) = f₁) (hK : ι₁ (base₁' f₁) = K)
    (hB : ∀ f, M.face (base f) = M.face (baseB f))
    (hBY : ∀ f, Y f ≠ none → base f = baseB f)
    (hoff : ∀ f, f ≠ M.face L → f ≠ M.face (M.flip L) → base f = baseB f)
    (hb' : ∀ f, M₁.face (base₁ f) = M₁.face (base₁' f))
    (hbY' : ∀ f, Y₁ f ≠ none → base₁ f = base₁' f)
    (hc₂ : EraseCompatible M M₂ ι₂ (M.flip K) o o₂ base base₂)
    (hn₂ : Y₂ (hc₂.1.faceMap (M.face (M.flip K))) = none)
    (hY₂ : ∀ f, Y₂ (hc₂.1.faceMap f) = Y f)
    (h₂ : IsTreeSphere M₂ base₂ Y₂ f₂ (spike c (spike b a)))
    (hf₂ : hc₂.1.faceMap (M.face (M.flip K)) = f₂)
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) K = b.len (a.len 0 + 1) + 1)
    (hL : b.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) K) = M.flip L)
    (hm : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (M.flip K) = c.len 2 + 2)
    (hU : (M.rot⁻¹ * M.flip) (M.flip K) = U)
    (hU' : c.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) U) = M.flip U)
    (hl : (M.rot⁻¹ * M.flip) (M.flip U) = L) :
    let z : D → Center C := fun i => treeColour (Y (M.face (M.flip i)))
    let B := b.block (⇑(M.rot⁻¹ * M.flip)) z ((M.rot⁻¹ * M.flip) K)
    let S := c.block (⇑(M.rot⁻¹ * M.flip)) z ((M.rot⁻¹ * M.flip) U)
    let A := a.block (⇑(M.rot⁻¹ * M.flip)) z ((M.rot⁻¹ * M.flip) (M.flip L))
    ∃ (e₁ : treeBlock M₁ base₁' Y₁ f₁ (spike b (spike c a)) = B ⊗ (S ⊗ A))
      (e₂ : S ⊗ (B ⊗ A) = treeBlock M₂ base₂ Y₂ f₂ (spike c (spike b a))),
      ∀ (x : fixedNets k M o base Y) (y₁ : fixedNets k M₁ o₁ base₁' Y₁)
        (y₂ : fixedNets k M₂ o₂ base₂ Y₂),
        y₁.1 = extendedRebase k o₁ hb' hbY' (extendedEraseEdgeNet k hc₁ hn₁
            (extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₁ f)))
              (extendedRebase k o hB hBY x.1))) →
        y₂.1 = extendedEraseEdgeNet k hc₂ hn₂
            (extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₂ f))) x.1) →
        treeNetEquiv k o₂ h₂ hdim y₂ = treeNetEquiv k o₁ h₁ hdim y₁ ≫
          (eqToHom e₁ ≫ (α_ B S A).inv ≫ (β_ B S).hom ▷ A ≫ (α_ S B A).hom ≫ eqToHom e₂ :
              treeBlock M₁ base₁' Y₁ f₁ (spike b (spike c a)) ⟶
                treeBlock M₂ base₂ Y₂ f₂ (spike c (spike b a))) := by
  intro z B S A
  obtain ⟨e₁, e₂, h⟩ := evalTree_braid k hc₁ hn₁ hY₁ h₁ hf₁ hK hB hBY hoff hb' hbY' hc₂ hn₂ hY₂ h₂
    hf₂ hn hL hm hU hU' hl
  refine ⟨e₁, e₂, fun x y₁ y₂ hy₁ hy₂ => DrinfeldCenter.hom_ext ?_⟩
  show evalTree k o₂ h₂ y₂.1 = evalTree k o₁ h₁ y₁.1 ≫
    (eqToHom e₁ ≫ (α_ B S A).inv ≫ (β_ B S).hom ▷ A ≫ (α_ S B A).hom ≫ eqToHom e₂).f
  rw [hy₁, hy₂]
  exact h x.1

end ShortProofs.TuraevViroExtended
