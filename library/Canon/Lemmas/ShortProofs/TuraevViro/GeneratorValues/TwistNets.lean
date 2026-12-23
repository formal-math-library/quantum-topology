/-
The twist on the values of string nets.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistTree
import Canon.Lemmas.StringNet.ExtendedEdgeNet
import Canon.Lemmas.StringNet.ExtendedFunctorial

/-!
# The twist on string nets

For a decomposition with two edges around one branch, one wound once more around it than the
other, the isomorphisms with the spaces of the two tree spheres followed by the evaluations differ
by the inverse twist of the branch, on every string net.

## Main results

* `evalTree_twist`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {a r : TreeShape} {L Q : D} {base : F → D} {Y : F → Option (Center C)}

/-- **The evaluations of string nets on the two trees differ by the inverse twist.** -/
theorem evalTree_twist
    (hθ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality))
    {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
    {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {ι₁ : D₁ → D} {o₁ : Orientation M₁} {baseB : F → D}
    {base₁ : F₁ → D₁} {Y₁ : F₁ → Option (Center C)} {f₁ : F₁}
    {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {ι₂ : D₂ → D} {o₂ : Orientation M₂}
    {base₂ base₂' : F₂ → D₂} {Y₂ : F₂ → Option (Center C)} {f₂ : F₂}
    (hc₁ : EraseCompatible M M₁ ι₁ (M.flip Q) o o₁ baseB base₁)
    (hn₁ : Y₁ (hc₁.1.faceMap (M.face (M.flip Q))) = none)
    (hY₁ : ∀ f, Y₁ (hc₁.1.faceMap f) = Y f) (h₁ : IsTreeSphere M₁ base₁ Y₁ f₁ (spike a r))
    (hf₁ : hc₁.1.faceMap (M.face (M.flip Q)) = f₁)
    (hB : ∀ f, M.face (base f) = M.face (baseB f))
    (hBY : ∀ f, Y f ≠ none → base f = baseB f)
    (hoff : ∀ f, f ≠ M.face L → f ≠ M.face (M.flip L) → base f = baseB f)
    (hc₂ : EraseCompatible M M₂ ι₂ L o o₂ base base₂)
    (hn₂ : Y₂ (hc₂.1.faceMap (M.face L)) = none) (hY₂ : ∀ f, Y₂ (hc₂.1.faceMap f) = Y f)
    (h₂ : IsTreeSphere M₂ base₂' Y₂ f₂ (spike a r))
    (hf₂ : hc₂.1.faceMap (M.face L) = f₂) (hQ' : ι₂ (base₂' f₂) = Q)
    (hb' : ∀ f, M₂.face (base₂ f) = M₂.face (base₂' f))
    (hbY' : ∀ f, Y₂ f ≠ none → base₂ f = base₂' f)
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L = a.len 1 + 1)
    (hQ : a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) = M.flip Q)
    (hm : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (M.flip L) = r.len 1 + 1)
    (hP : r.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip L)) = Q) :
    let A : DrinfeldCenter C := a.block (⇑(M.rot⁻¹ * M.flip))
      (fun i => treeColour (Y (M.face (M.flip i)))) ((M.rot⁻¹ * M.flip) L)
    let R : DrinfeldCenter C := r.block (⇑(M.rot⁻¹ * M.flip))
      (fun i => treeColour (Y (M.face (M.flip i)))) ((M.rot⁻¹ * M.flip) (M.flip L))
    ∃ (e₁ : treeObject M₁ base₁ Y₁ f₁ (spike a r) = A ⊗ R)
      (e₂ : A ⊗ R = treeObject M₂ base₂' Y₂ f₂ (spike a r)),
      ∀ x : extendedSpace k C M o base Y,
        evalTree k o₂ h₂ (extendedRebase k o₂ hb' hbY' (extendedEraseEdgeNet k hc₂ hn₂
            (extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₂ f))) x))) =
          evalTree k o₁ h₁ (extendedEraseEdgeNet k hc₁ hn₁
              (extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₁ f)))
                (extendedRebase k o hB hBY x))) ≫
            (DrinfeldCenter.forget C).map (eqToHom e₁ ≫
              (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app A ▷ R ≫
                eqToHom e₂) := by
  intro A R
  obtain ⟨e₁, e₂, -⟩ := evalGraph_twist (o := o) (X := fun _ => 𝟙_ C)
    (ψ := fun f => (0 : discSource (Y f) ⟶ boundaryWord M o base (fun _ => 𝟙_ C) f))
    hθ hc₁ hn₁ hY₁ h₁ hf₁ hB hBY hoff hc₂ hn₂ hY₂ h₂ hf₂ hQ' hb' hbY' hn hQ hm hP
  refine ⟨e₁, e₂, fun x => ?_⟩
  let g : (treeBlock M₁ base₁ Y₁ f₁ (spike a r)).1 ⟶
      (treeBlock M₂ base₂' Y₂ f₂ (spike a r)).1 :=
    (DrinfeldCenter.forget C).map (eqToHom e₁ ≫
      (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app A ▷ R ≫
        eqToHom e₂)
  refine LinearMap.congr_fun
    (f := evalTree k o₂ h₂ ∘ₗ (extendedRebase k o₂ hb' hbY').toLinearMap ∘ₗ
      extendedEraseEdgeNet k hc₂ hn₂ ∘ₗ
        extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₂ f))))
    (g := Linear.rightComp k _ g ∘ₗ evalTree k o₁ h₁ ∘ₗ extendedEraseEdgeNet k hc₁ hn₁ ∘ₗ
      extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₁ f))) ∘ₗ
        (extendedRebase k o hB hBY).toLinearMap)
    (extendedHom_ext fun X ψ => ?_) x
  obtain ⟨e₁', e₂', h⟩ := evalGraph_twist (o := o) (X := X) (ψ := ψ)
    hθ hc₁ hn₁ hY₁ h₁ hf₁ hB hBY hoff hc₂ hn₂ hY₂ h₂ hf₂ hQ' hb' hbY' hn hQ hm hP
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, extendedRebase_mk, extendedPrecomp_mk,
    extendedEraseEdgeNet_mk, evalTree_mk, Linear.rightComp_apply]
  exact h

end ShortProofs.TuraevViroExtended
