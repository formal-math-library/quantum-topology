/-
The twist on the states of tree spheres.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.StateNets
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistCentre
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.NetNaturality

/-!
# The twist on states

A state of a decomposition with an edge and the same edge wound once more around a branch gives,
by the two erasures, a state of either tree sphere.  The morphisms of the Drinfeld centre of these
two states differ by the inverse twist of the branch.

## Main results

* `stateTreeEquiv_twist`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape TuraevViro.Excision
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {a c : TreeShape} {L Q : D} {base : F → D}
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)

/-- **The states of the two tree spheres differ by the inverse twist.** -/
theorem stateTreeEquiv_twist
    (hθ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality))
    {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
    {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {ι₁ : D₁ → D} {o₁ : Orientation M₁} {baseB : F → D}
    {base₁ : F₁ → D₁} {Y₁ : F₁ → Option (Center C)} {f₁ : F₁}
    {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {ι₂ : D₂ → D} {o₂ : Orientation M₂}
    {base₂ base₂' : F₂ → D₂} {Y₂ : F₂ → Option (Center C)} {f₂ : F₂}
    (hc₁ : EraseCompatible M M₁ ι₁ (M.flip Q) o o₁ baseB base₁)
    (hn₁ : Y₁ (hc₁.1.faceMap (M.face (M.flip Q))) = none)
    (h₁ : IsTreeSphere M₁ base₁ (leftDualColours Y₁) f₁ (spike a c))
    (hf₁ : hc₁.1.faceMap (M.face (M.flip Q)) = f₁)
    (hc₂ : EraseCompatible M M₂ ι₂ L o o₂ base base₂)
    (hn₂ : Y₂ (hc₂.1.faceMap (M.face L)) = none)
    (hcol : (fun f => Y₂ (hc₂.1.faceMap f)) = fun f => Y₁ (hc₁.1.faceMap f))
    (h₂ : IsTreeSphere M₂ base₂' (leftDualColours Y₂) f₂ (spike a c))
    (hf₂ : hc₂.1.faceMap (M.face L) = f₂) (hQ' : ι₂ (base₂' f₂) = Q)
    (hBY : ∀ f, Y₁ (hc₁.1.faceMap f) ≠ none → base f = baseB f)
    (hoff : ∀ f, f ≠ M.face L → f ≠ M.face (M.flip L) → base f = baseB f)
    (hbY' : ∀ f, Y₂ f ≠ none → base₂ f = base₂' f)
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L = a.len 1 + 1)
    (hQ : a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) = M.flip Q)
    (hm : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (M.flip L) = c.len 1 + 1)
    (hP : c.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip L)) = Q) :
    let z : D → Center C := fun i =>
      treeColour (leftDualColours Y₂ (hc₂.1.faceMap (M.face (M.flip i))))
    let A : DrinfeldCenter C := a.block (⇑(M.rot⁻¹ * M.flip)) z ((M.rot⁻¹ * M.flip) L)
    let R : DrinfeldCenter C := c.block (⇑(M.rot⁻¹ * M.flip)) z ((M.rot⁻¹ * M.flip) (M.flip L))
    ∃ (e₁ : treeObject M₁ base₁ (leftDualColours Y₁) f₁ (spike a c) = A ⊗ R)
      (e₂ : A ⊗ R = treeObject M₂ base₂' (leftDualColours Y₂) f₂ (spike a c)),
      ∀ (x : LinearMap.range (TuraevViro.cylinderOperator k M o ⟨base, hc₂.face_base⟩
            (fun f => Y₂ (hc₂.1.faceMap f)) r))
        (z₁ : LinearMap.range (TuraevViro.cylinderOperator k M₁ o₁ ⟨base₁, h₁.face_base⟩ Y₁ r))
        (z₂ : LinearMap.range (TuraevViro.cylinderOperator k M₂ o₂ ⟨base₂', h₂.face_base⟩ Y₂ r)),
        z₁.1 = eraseEdgeState k hc₁ Y₁ hn₁ r
          (rebaseState k o (fun f => Y₁ (hc₁.1.faceMap f))
            (base := ⟨base, hc₂.face_base⟩) (base' := ⟨baseB, hc₁.face_base⟩) hBY r
            (hcol ▸ x.1)) →
        z₂.1 = rebaseState k o₂ Y₂ (base' := ⟨base₂', h₂.face_base⟩) hbY' r
          (eraseEdgeState k hc₂ Y₂ hn₂ r x.1) →
        stateTreeEquiv k o₂ r (base := ⟨base₂', h₂.face_base⟩) h₂ hdim z₂ =
          stateTreeEquiv k o₁ r (base := ⟨base₁, h₁.face_base⟩) h₁ hdim z₁ ≫ eqToHom e₁ ≫
            (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app A ▷ R ≫
              eqToHom e₂ := by
  intro z A R
  have hY₁ : ∀ f, leftDualColours Y₁ (hc₁.1.faceMap f) =
      leftDualColours (fun f => Y₂ (hc₂.1.faceMap f)) f :=
    fun f => congrArg (fun W => leftDualColours W f) hcol.symm
  have hB : ∀ f, M.face (base f) = M.face (baseB f) :=
    fun f => (hc₂.face_base f).trans (hc₁.face_base f).symm
  have hb' : ∀ f, M₂.face (base₂ f) = M₂.face (base₂' f) :=
    fun f => (hc₂.2.2.2.2.1 f).trans (h₂.face_base f).symm
  have hBY₂ : ∀ f, leftDualColours (fun f => Y₂ (hc₂.1.faceMap f)) f ≠ none → base f = baseB f :=
    fun f hf => base_eq_of_leftDualColours_ne_none (base := ⟨base, hc₂.face_base⟩)
      (base' := ⟨baseB, hc₁.face_base⟩) (fun f => Y₂ (hc₂.1.faceMap f))
      (fun f hf => hBY f (congrFun hcol f ▸ hf)) f hf
  obtain ⟨e₁, e₂, h⟩ := treeNetEquiv_twist k (hdim := hdim) (Y := leftDualColours fun f =>
    Y₂ (hc₂.1.faceMap f)) hθ hc₁ (leftDualColours_faceMap_face hc₁ Y₁ hn₁) hY₁ h₁ hf₁ hB hBY₂ hoff
    hc₂ (leftDualColours_faceMap_face hc₂ Y₂ hn₂) (fun _ => rfl) h₂ hf₂ hQ' hb'
    (base_eq_of_leftDualColours_ne_none (base := ⟨base₂, hc₂.2.2.2.2.1⟩)
      (base' := ⟨base₂', h₂.face_base⟩) Y₂ hbY') hn hQ hm hP
  refine ⟨e₁, e₂, fun x z₁ z₂ hz₁ hz₂ => ?_⟩
  refine h
    ⟨_, stateNetEquiv_mem_fixedNets k M o ⟨base, hc₂.face_base⟩
      (fun f => Y₂ (hc₂.1.faceMap f)) r hdim x.2⟩
    ⟨_, stateNetEquiv_mem_fixedNets k M₁ o₁ ⟨base₁, h₁.face_base⟩ Y₁ r hdim z₁.2⟩
    ⟨_, stateNetEquiv_mem_fixedNets k M₂ o₂ ⟨base₂', h₂.face_base⟩ Y₂ r hdim z₂.2⟩ ?_ ?_
  · refine (congrArg (stateNetEquiv k M₁ o₁ ⟨base₁, h₁.face_base⟩ Y₁ r) hz₁).trans ?_
    rw [stateNetEquiv_eraseEdgeState, stateNetEquiv_rebaseState,
      stateNetEquiv_cast k M o ⟨base, hc₂.face_base⟩ _ r hcol]
    refine congrArg _ ?_
    exact LinearMap.congr_fun (extendedRebase_comp_extendedPrecomp k hB hBY₂
      (base_eq_of_leftDualColours_ne_none (base := ⟨base, hc₂.face_base⟩)
        (base' := ⟨baseB, hc₁.face_base⟩) (fun f => Y₁ (hc₁.1.faceMap f)) hBY)
      (fun f => eqToHom (congrArg discSource (hY₁ f))) (fun f _ _ => rfl)
      (fun f => by rw [← hY₁ f])) _
  · refine (congrArg (stateNetEquiv k M₂ o₂ ⟨base₂', h₂.face_base⟩ Y₂ r) hz₂).trans ?_
    rw [stateNetEquiv_rebaseState, stateNetEquiv_eraseEdgeState]
    exact congrArg _ (congrArg _ (LinearMap.congr_fun extendedPrecomp_id _).symm)

end ShortProofs.TuraevViroExtended
