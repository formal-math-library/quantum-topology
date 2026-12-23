/-
The braiding on the values of string nets.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidTree
import Canon.Lemmas.StringNet.ExtendedEdgeNet
import Canon.Lemmas.StringNet.ExtendedFunctorial

/-!
# The braiding on string nets

For a decomposition with two edges to one branch on either side of its neighbour, the isomorphisms
with the spaces of the two tree spheres followed by the evaluations differ by the braiding of the
Drinfeld centre, on every string net.

## Main results

* `evalTree_braid`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {b c a : TreeShape} {K L U : D} {base : F → D}
  {Y : F → Option (Center C)}

/-- **The evaluations of string nets on the two trees differ by the braiding.** -/
theorem evalTree_braid {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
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
      ∀ x : extendedSpace k C M o base Y,
        evalTree k o₂ h₂ (extendedEraseEdgeNet k hc₂ hn₂
            (extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₂ f))) x)) =
          evalTree k o₁ h₁ (extendedRebase k o₁ hb' hbY' (extendedEraseEdgeNet k hc₁ hn₁
              (extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₁ f)))
                (extendedRebase k o hB hBY x)))) ≫
            (eqToHom e₁ ≫ (α_ B S A).inv ≫ (β_ B S).hom ▷ A ≫ (α_ S B A).hom ≫ eqToHom e₂).f := by
  intro z B S A
  obtain ⟨e₁, e₂, -⟩ := evalGraph_braid (o := o) (X := fun _ => 𝟙_ C)
    (ψ := fun f => (0 : discSource (Y f) ⟶ boundaryWord M o base (fun _ => 𝟙_ C) f))
    hc₁ hn₁ hY₁ h₁ hf₁ hK hB hBY hoff hb' hbY' hc₂ hn₂ hY₂ h₂ hf₂ hn hL hm hU hU' hl
  refine ⟨e₁, e₂, fun x => ?_⟩
  let g : (treeBlock M₁ base₁' Y₁ f₁ (spike b (spike c a))).1 ⟶
      (treeBlock M₂ base₂ Y₂ f₂ (spike c (spike b a))).1 :=
    (eqToHom e₁ ≫ (α_ B S A).inv ≫ (β_ B S).hom ▷ A ≫ (α_ S B A).hom ≫ eqToHom e₂).f
  refine LinearMap.congr_fun
    (f := evalTree k o₂ h₂ ∘ₗ extendedEraseEdgeNet k hc₂ hn₂ ∘ₗ
      extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₂ f))))
    (g := Linear.rightComp k _ g ∘ₗ evalTree k o₁ h₁ ∘ₗ
      (extendedRebase k o₁ hb' hbY').toLinearMap ∘ₗ extendedEraseEdgeNet k hc₁ hn₁ ∘ₗ
        extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₁ f))) ∘ₗ
          (extendedRebase k o hB hBY).toLinearMap)
    (extendedHom_ext fun X ψ => ?_) x
  obtain ⟨e₁', e₂', h⟩ := evalGraph_braid (o := o) (X := X) (ψ := ψ)
    hc₁ hn₁ hY₁ h₁ hf₁ hK hB hBY hoff hb' hbY' hc₂ hn₂ hY₂ h₂ hf₂ hn hL hm hU hU' hl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, extendedRebase_mk, extendedPrecomp_mk,
    extendedEraseEdgeNet_mk, evalTree_mk, Linear.rightComp_apply]
  exact h

end ShortProofs.TuraevViroExtended
