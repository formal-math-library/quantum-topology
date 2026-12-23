/-
The twist on the spaces of fixed string nets.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistNets
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeIso

/-!
# The twist on fixed string nets

For a decomposition with two trees that differ by winding an edge once more around a branch, the
identifications of the fixed string nets with the morphisms of the Drinfeld centre differ by the
inverse twist of the branch.

## Main results

* `treeNetEquiv_twist`: the twist between the two identifications.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {a r : TreeShape} {L Q : D} {base : F → D} {Y : F → Option (Center C)}
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)

/-- **The identifications of fixed nets with morphisms of the centre differ by the inverse
twist.** -/
theorem treeNetEquiv_twist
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
      ∀ (x : fixedNets k M o base Y) (y₁ : fixedNets k M₁ o₁ base₁ Y₁)
        (y₂ : fixedNets k M₂ o₂ base₂' Y₂),
        y₁.1 = extendedEraseEdgeNet k hc₁ hn₁
            (extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₁ f)))
              (extendedRebase k o hB hBY x.1)) →
        y₂.1 = extendedRebase k o₂ hb' hbY' (extendedEraseEdgeNet k hc₂ hn₂
            (extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₂ f))) x.1)) →
        treeNetEquiv k o₂ h₂ hdim y₂ = treeNetEquiv k o₁ h₁ hdim y₁ ≫ eqToHom e₁ ≫
          (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app A ▷ R ≫
            eqToHom e₂ := by
  intro A R
  obtain ⟨e₁, e₂, h⟩ := evalTree_twist k hθ hc₁ hn₁ hY₁ h₁ hf₁ hB hBY hoff hc₂ hn₂ hY₂ h₂ hf₂ hQ'
    hb' hbY' hn hQ hm hP
  refine ⟨e₁, e₂, fun x y₁ y₂ hy₁ hy₂ => DrinfeldCenter.hom_ext ?_⟩
  show evalTree k o₂ h₂ y₂.1 = evalTree k o₁ h₁ y₁.1 ≫
    (DrinfeldCenter.forget C).map (eqToHom e₁ ≫
      (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app A ▷ R ≫
        eqToHom e₂)
  rw [hy₁, hy₂]
  exact h x.1

end ShortProofs.TuraevViroExtended
