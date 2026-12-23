/-
The braiding on the evaluations of the configuration of the three arcs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidConfiguration
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidNets

/-!
# The value of the braiding

On the decomposition of the pair of pants by the three arcs of the braiding with single edges,
every string net has two evaluations on tree spheres, one with the arc `e₀` erased and one with
the arc `e₂` erased.  They differ by the braiding of the colours of the right and the left circle.

## Main results

* `IsBraidMap.isTreeSphere_zero`, `IsBraidMap.isTreeSphere_two`: the two tree spheres.
* `IsBraidMap.evalTree_braid`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {base : F → D} {Y : F → Option (Center C)} {p e₀ e₁ e₂ l r : D}

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {ι₁ : D₁ → D} {o₁ : Orientation M₁} {baseB : F → D}
  {base₁ base₁' : F₁ → D₁} {Y₁ : F₁ → Option (Center C)}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {ι₂ : D₂ → D} {o₂ : Orientation M₂} {base₂ : F₂ → D₂}
  {Y₂ : F₂ → Option (Center C)}

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- **The tree sphere left by erasing `e₀`**: the circles right, left, outer, seen from `e₂`. -/
theorem IsBraidMap.isTreeSphere_zero (h : IsBraidMap M p e₀ e₁ e₂ l r)
    (hc : EraseCompatible M M₁ ι₁ e₀ o o₁ baseB base₁) (hb : ∀ f, M₁.face (base₁' f) = f)
    (hn : Y₁ (hc.1.faceMap (M.face e₀)) = none)
    (hK : ι₁ (base₁' (hc.1.faceMap (M.face e₀))) = e₂) :
    IsTreeSphere M₁ base₁' Y₁ (hc.1.faceMap (M.face e₀))
      (spike (leaf nil) (spike (leaf nil) (leaf nil))) := by
  obtain ⟨hw₁, hw₂, hleaves, hends⟩ := h.words
  obtain ⟨-, -, -, -, s5, -, -, s8, -⟩ := h.steps
  obtain ⟨hd, hcov, hnd, hfar⟩ := h.sphereData
  exact isTreeSphere_uncrossed h.period_root hw₁ h.period_back s5 hw₂ s8 trivial trivial trivial
    hd hcov hnd hfar hc hb hn rfl hK

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- **The tree sphere left by erasing `e₂`**: the circles left, right, outer, seen from `e₁`. -/
theorem IsBraidMap.isTreeSphere_two (h : IsBraidMap M p e₀ e₁ e₂ l r)
    (hc : EraseCompatible M M₂ ι₂ (M.flip e₂) o o₂ base base₂)
    (hn : Y₂ (hc.1.faceMap (M.face (M.flip e₂))) = none) :
    IsTreeSphere M₂ base₂ Y₂ (hc.1.faceMap (M.face (M.flip e₂)))
      (spike (leaf nil) (spike (leaf nil) (leaf nil))) := by
  obtain ⟨hw₁, hw₂, -⟩ := h.words
  obtain ⟨-, -, -, -, s5, -, -, s8, -⟩ := h.steps
  obtain ⟨hd, hcov, hnd, hfar⟩ := h.sphereData
  exact isTreeSphere_crossed h.period_root hw₁ h.period_back s5 hw₂ s8 trivial trivial trivial
    hd hcov hnd hfar hc hn rfl

/-- **The two evaluations differ by the braiding.**  With `B`, `S`, `A` the colours of the right,
the left and the outer circle, the tree sphere left by erasing `e₀` has the block `B ⊗ (S ⊗ A)`,
the one left by erasing `e₂` the block `S ⊗ (B ⊗ A)`, and the evaluations differ by `β_ B S`. -/
theorem IsBraidMap.evalTree_braid (h : IsBraidMap M p e₀ e₁ e₂ l r)
    (hc₁ : EraseCompatible M M₁ ι₁ e₀ o o₁ baseB base₁)
    (hn₁ : Y₁ (hc₁.1.faceMap (M.face e₀)) = none) (hY₁ : ∀ f, Y₁ (hc₁.1.faceMap f) = Y f)
    (hB : ∀ f, M.face (base f) = M.face (baseB f))
    (hBY : ∀ f, Y f ≠ none → base f = baseB f)
    (hoff : ∀ f, f ≠ M.face e₀ → f ≠ M.face (M.flip e₀) → base f = baseB f)
    (hb₁ : ∀ f, M₁.face (base₁ f) = M₁.face (base₁' f))
    (hbY₁ : ∀ f, Y₁ f ≠ none → base₁ f = base₁' f)
    (hK : ι₁ (base₁' (hc₁.1.faceMap (M.face e₀))) = e₂)
    (h₁ : IsTreeSphere M₁ base₁' Y₁ (hc₁.1.faceMap (M.face e₀))
      (spike (leaf nil) (spike (leaf nil) (leaf nil))))
    (hc₂ : EraseCompatible M M₂ ι₂ (M.flip e₂) o o₂ base base₂)
    (hn₂ : Y₂ (hc₂.1.faceMap (M.face (M.flip e₂))) = none)
    (hY₂ : ∀ f, Y₂ (hc₂.1.faceMap f) = Y f)
    (h₂ : IsTreeSphere M₂ base₂ Y₂ (hc₂.1.faceMap (M.face (M.flip e₂)))
      (spike (leaf nil) (spike (leaf nil) (leaf nil)))) :
    let B := treeColour (Y (M.face (M.flip r))) ⊗ 𝟙_ (Center C)
    let S := treeColour (Y (M.face (M.flip l))) ⊗ 𝟙_ (Center C)
    let A := treeColour (Y (M.face (M.flip p))) ⊗ 𝟙_ (Center C)
    ∃ (q₁ : treeBlock M₁ base₁' Y₁ (hc₁.1.faceMap (M.face e₀))
        (spike (leaf nil) (spike (leaf nil) (leaf nil))) = B ⊗ (S ⊗ A))
      (q₂ : S ⊗ (B ⊗ A) = treeBlock M₂ base₂ Y₂ (hc₂.1.faceMap (M.face (M.flip e₂)))
        (spike (leaf nil) (spike (leaf nil) (leaf nil)))),
      ∀ x : extendedSpace k C M o base Y,
        evalTree k o₂ h₂ (extendedEraseEdgeNet k hc₂ hn₂
            (extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₂ f))) x)) =
          evalTree k o₁ h₁ (extendedRebase k o₁ hb₁ hbY₁ (extendedEraseEdgeNet k hc₁ hn₁
              (extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₁ f)))
                (extendedRebase k o hB hBY x)))) ≫
            (eqToHom q₁ ≫ (α_ B S A).inv ≫ (β_ B S).hom ▷ A ≫ (α_ S B A).hom ≫ eqToHom q₂).f := by
  intro B S A
  obtain ⟨hw₁, hw₂, -⟩ := h.words
  obtain ⟨s1, -, s3, -, s5, s6, -, s8, -⟩ := h.steps
  obtain ⟨e₁', e₂', he⟩ := ShortProofs.TuraevViroExtended.evalTree_braid k hc₁ hn₁ hY₁ h₁ rfl hK
    hB hBY hoff hb₁ hbY₁ hc₂ hn₂ hY₂ h₂ rfl h.period_root hw₁ h.period_back s5 hw₂ s8
  have kB : (leaf nil).block (⇑(M.rot⁻¹ * M.flip))
      (fun i => treeColour (Y (M.face (M.flip i)))) ((M.rot⁻¹ * M.flip) e₂) = B := by
    rw [s1]
    rfl
  have kS : (leaf nil).block (⇑(M.rot⁻¹ * M.flip))
      (fun i => treeColour (Y (M.face (M.flip i)))) ((M.rot⁻¹ * M.flip) e₁) = S := by
    rw [s6]
    rfl
  have kA : (leaf nil).block (⇑(M.rot⁻¹ * M.flip))
      (fun i => treeColour (Y (M.face (M.flip i)))) ((M.rot⁻¹ * M.flip) (M.flip e₀)) = A := by
    rw [s3]
    rfl
  revert e₁' e₂' he
  rw [kB, kS, kA]
  intro q₁ q₂ he
  exact ⟨q₁, q₂, he⟩

end ShortProofs.TuraevViroExtended
