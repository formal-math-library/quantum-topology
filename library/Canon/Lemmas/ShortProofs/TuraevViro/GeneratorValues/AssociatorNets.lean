/-
The associator on the values of string nets.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorTree
import Canon.Lemmas.StringNet.ExtendedEdgeNet
import Canon.Lemmas.StringNet.ExtendedFunctorial

/-!
# The associator on string nets

For a decomposition with two trees that differ by a slide, the isomorphisms with the spaces of the
two tree spheres followed by the evaluations differ by the associator of the Drinfeld centre, on
every string net.

## Main results

* `evalTree_associator`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {a r c : TreeShape} {L P Q : D} {base : F → D} {Y : F → Option (Center C)}

/-- **The evaluations of string nets on the two trees differ by the associator.** -/
theorem evalTree_associator {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
    {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {ι₁ : D₁ → D} {o₁ : Orientation M₁} {base₁ : F₁ → D₁}
    {Y₁ : F₁ → Option (Center C)} {f₁ : F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {ι₂ : D₂ → D}
    {o₂ : Orientation M₂} {baseB : F → D} {base₂ base₂' : F₂ → D₂}
    {Y₂ : F₂ → Option (Center C)} {f₂ : F₂}
    (hc₁ : EraseCompatible M M₁ ι₁ (M.flip L) o o₁ base base₁)
    (hn₁ : Y₁ (hc₁.1.faceMap (M.face (M.flip L))) = none)
    (hY₁ : ∀ f, Y₁ (hc₁.1.faceMap f) = Y f)
    (h₁ : IsTreeSphere M₁ base₁ Y₁ f₁ (spike (spike a r) c))
    (hf₁ : hc₁.1.faceMap (M.face (M.flip L)) = f₁)
    (hc₂ : EraseCompatible M M₂ ι₂ Q o o₂ baseB base₂)
    (hn₂ : Y₂ (hc₂.1.faceMap (M.face Q)) = none) (hY₂ : ∀ f, Y₂ (hc₂.1.faceMap f) = Y f)
    (h₂ : IsTreeSphere M₂ base₂' Y₂ f₂ (spike a (spike r c)))
    (hf₂ : hc₂.1.faceMap (M.face Q) = f₂) (hL : ι₂ (base₂' f₂) = L)
    (hB : ∀ f, M.face (base f) = M.face (baseB f))
    (hBY : ∀ f, Y f ≠ none → base f = baseB f)
    (hoff : ∀ f, f ≠ M.face Q → f ≠ M.face (M.flip Q) → base f = baseB f)
    (hb' : ∀ f, M₂.face (base₂ f) = M₂.face (base₂' f))
    (hbY' : ∀ f, Y₂ f ≠ none → base₂ f = base₂' f)
    (hΔ : walk M (M.flip L) = [M.flip L, P, Q])
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L = a.len (r.len (c.len 0 + 1) + 1) + 1)
    (hQ : a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) = M.flip Q)
    (hP : r.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip Q)) = M.flip P) :
    ∃ (e₁ : treeBlock M₁ base₁ Y₁ f₁ (spike (spike a r) c) =
        (a.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
            ((M.rot⁻¹ * M.flip) L) ⊗
          r.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
            ((M.rot⁻¹ * M.flip) (M.flip Q))) ⊗
          c.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
            ((M.rot⁻¹ * M.flip) (M.flip P)))
      (e₂ : a.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
            ((M.rot⁻¹ * M.flip) L) ⊗
          (r.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
            ((M.rot⁻¹ * M.flip) (M.flip Q)) ⊗
          c.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
            ((M.rot⁻¹ * M.flip) (M.flip P))) =
        treeBlock M₂ base₂' Y₂ f₂ (spike a (spike r c))),
      ∀ x : extendedSpace k C M o base Y,
        evalTree k o₂ h₂ (extendedRebase k o₂ hb' hbY' (extendedEraseEdgeNet k hc₂ hn₂
            (extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₂ f)))
              (extendedRebase k o hB hBY x)))) =
          evalTree k o₁ h₁ (extendedEraseEdgeNet k hc₁ hn₁
              (extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₁ f))) x)) ≫
            (eqToHom e₁ ≫ (α_ _ _ _).hom ≫ eqToHom e₂).f := by
  obtain ⟨e₁, e₂, -⟩ := evalGraph_associator (o := o) (X := fun _ => 𝟙_ C)
    (ψ := fun f => (0 : discSource (Y f) ⟶ boundaryWord M o base (fun _ => 𝟙_ C) f))
    hc₁ hn₁ hY₁ h₁ hf₁ hc₂ hn₂ hY₂ h₂ hf₂ hL hB hBY hoff hb' hbY' hΔ hn hQ hP
  refine ⟨e₁, e₂, fun x => ?_⟩
  set g := (eqToHom e₁ ≫ (α_ _ _ _).hom ≫ eqToHom e₂).f
  refine LinearMap.congr_fun
    (f := evalTree k o₂ h₂ ∘ₗ (extendedRebase k o₂ hb' hbY').toLinearMap ∘ₗ
      extendedEraseEdgeNet k hc₂ hn₂ ∘ₗ
        extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₂ f))) ∘ₗ
          (extendedRebase k o hB hBY).toLinearMap)
    (g := Linear.rightComp k _ g ∘ₗ evalTree k o₁ h₁ ∘ₗ extendedEraseEdgeNet k hc₁ hn₁ ∘ₗ
      extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₁ f))))
    (extendedHom_ext fun X ψ => ?_) x
  obtain ⟨e₁', e₂', h⟩ := evalGraph_associator (o := o) (X := X) (ψ := ψ)
    hc₁ hn₁ hY₁ h₁ hf₁ hc₂ hn₂ hY₂ h₂ hf₂ hL hB hBY hoff hb' hbY' hΔ hn hQ hP
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, extendedRebase_mk, extendedPrecomp_mk,
    extendedEraseEdgeNet_mk, evalTree_mk, Linear.rightComp_apply]
  exact h

end ShortProofs.TuraevViroExtended
