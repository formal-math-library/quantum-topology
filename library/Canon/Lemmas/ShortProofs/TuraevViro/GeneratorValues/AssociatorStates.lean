/-
The associator on the states of tree spheres.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorCentre
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.StateNets
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.NetNaturality

/-!
# The associator on states

A state of a decomposition with two trees that differ by a slide gives, by the two erasures, a
state of either tree sphere.  The morphisms of the Drinfeld centre of these two states differ by
its associator.

## Main results

* `stateTreeEquiv_associator`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape TuraevViro.Excision

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {a s c : TreeShape} {L P Q : D} {base : F → D}
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)

/-- **The states of the two tree spheres differ by the associator.** -/
theorem stateTreeEquiv_associator {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
    {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {ι₁ : D₁ → D} {o₁ : Orientation M₁} {base₁ : F₁ → D₁}
    {Y₁ : F₁ → Option (Center C)} {f₁ : F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {ι₂ : D₂ → D}
    {o₂ : Orientation M₂} {baseB : F → D} {base₂ base₂' : F₂ → D₂}
    {Y₂ : F₂ → Option (Center C)} {f₂ : F₂}
    (hc₁ : EraseCompatible M M₁ ι₁ (M.flip L) o o₁ base base₁)
    (hn₁ : Y₁ (hc₁.1.faceMap (M.face (M.flip L))) = none)
    (h₁ : IsTreeSphere M₁ base₁ (leftDualColours Y₁) f₁ (spike (spike a s) c))
    (hf₁ : hc₁.1.faceMap (M.face (M.flip L)) = f₁)
    (hc₂ : EraseCompatible M M₂ ι₂ Q o o₂ baseB base₂)
    (hn₂ : Y₂ (hc₂.1.faceMap (M.face Q)) = none)
    (hcol : (fun f => Y₁ (hc₁.1.faceMap f)) = fun f => Y₂ (hc₂.1.faceMap f))
    (h₂ : IsTreeSphere M₂ base₂' (leftDualColours Y₂) f₂ (spike a (spike s c)))
    (hf₂ : hc₂.1.faceMap (M.face Q) = f₂) (hL : ι₂ (base₂' f₂) = L)
    (hBY : ∀ f, Y₂ (hc₂.1.faceMap f) ≠ none → base f = baseB f)
    (hoff : ∀ f, f ≠ M.face Q → f ≠ M.face (M.flip Q) → base f = baseB f)
    (hbY' : ∀ f, Y₂ f ≠ none → base₂ f = base₂' f)
    (hΔ : walk M (M.flip L) = [M.flip L, P, Q])
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L = a.len (s.len (c.len 0 + 1) + 1) + 1)
    (hQ : a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) = M.flip Q)
    (hP : s.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip Q)) = M.flip P) :
    let z : D → Center C := fun i =>
      treeColour (leftDualColours Y₁ (hc₁.1.faceMap (M.face (M.flip i))))
    ∃ (e₁ : treeBlock M₁ base₁ (leftDualColours Y₁) f₁ (spike (spike a s) c) =
        (a.block (⇑(M.rot⁻¹ * M.flip)) z ((M.rot⁻¹ * M.flip) L) ⊗
          s.block (⇑(M.rot⁻¹ * M.flip)) z ((M.rot⁻¹ * M.flip) (M.flip Q))) ⊗
          c.block (⇑(M.rot⁻¹ * M.flip)) z ((M.rot⁻¹ * M.flip) (M.flip P)))
      (e₂ : a.block (⇑(M.rot⁻¹ * M.flip)) z ((M.rot⁻¹ * M.flip) L) ⊗
          (s.block (⇑(M.rot⁻¹ * M.flip)) z ((M.rot⁻¹ * M.flip) (M.flip Q)) ⊗
          c.block (⇑(M.rot⁻¹ * M.flip)) z ((M.rot⁻¹ * M.flip) (M.flip P))) =
        treeBlock M₂ base₂' (leftDualColours Y₂) f₂ (spike a (spike s c))),
      ∀ (x : LinearMap.range (TuraevViro.cylinderOperator k M o ⟨base, hc₁.face_base⟩
            (fun f => Y₁ (hc₁.1.faceMap f)) r))
        (z₁ : LinearMap.range (TuraevViro.cylinderOperator k M₁ o₁ ⟨base₁, hc₁.2.2.2.2.1⟩ Y₁ r))
        (z₂ : LinearMap.range (TuraevViro.cylinderOperator k M₂ o₂ ⟨base₂', h₂.face_base⟩ Y₂ r)),
        z₁.1 = eraseEdgeState k hc₁ Y₁ hn₁ r x.1 →
        z₂.1 = rebaseState k o₂ Y₂ (base' := ⟨base₂', h₂.face_base⟩) hbY' r
          (eraseEdgeState k hc₂ Y₂ hn₂ r
            (rebaseState k o (fun f => Y₂ (hc₂.1.faceMap f))
              (base := ⟨base, hc₁.face_base⟩) (base' := ⟨baseB, hc₂.face_base⟩) hBY r
              (hcol ▸ x.1))) →
        stateTreeEquiv k o₂ r (base := ⟨base₂', h₂.face_base⟩) h₂ hdim z₂ =
          stateTreeEquiv k o₁ r (base := ⟨base₁, hc₁.2.2.2.2.1⟩) h₁ hdim z₁ ≫
            (eqToHom e₁ ≫ (α_ _ _ _).hom ≫ eqToHom e₂ :
              treeBlock M₁ base₁ (leftDualColours Y₁) f₁ (spike (spike a s) c) ⟶
                treeBlock M₂ base₂' (leftDualColours Y₂) f₂ (spike a (spike s c))) := by
  intro z
  have hY₂ : ∀ f, leftDualColours Y₂ (hc₂.1.faceMap f) =
      leftDualColours (fun f => Y₁ (hc₁.1.faceMap f)) f :=
    fun f => congrArg (fun W => leftDualColours W f) hcol.symm
  have hB : ∀ f, M.face (base f) = M.face (baseB f) :=
    fun f => (hc₁.face_base f).trans (hc₂.face_base f).symm
  have hb' : ∀ f, M₂.face (base₂ f) = M₂.face (base₂' f) :=
    fun f => (hc₂.2.2.2.2.1 f).trans (h₂.face_base f).symm
  have hBY₁ : ∀ f, leftDualColours (fun f => Y₁ (hc₁.1.faceMap f)) f ≠ none → base f = baseB f :=
    fun f hf => base_eq_of_leftDualColours_ne_none (base := ⟨base, hc₁.face_base⟩)
      (base' := ⟨baseB, hc₂.face_base⟩) (fun f => Y₁ (hc₁.1.faceMap f))
      (fun f hf => hBY f (congrFun hcol f ▸ hf)) f hf
  obtain ⟨e₁, e₂, h⟩ := treeNetEquiv_associator k (hdim := hdim) (Y := leftDualColours fun f =>
    Y₁ (hc₁.1.faceMap f)) hc₁ (leftDualColours_faceMap_face hc₁ Y₁ hn₁) (fun _ => rfl) h₁ hf₁
    hc₂ (leftDualColours_faceMap_face hc₂ Y₂ hn₂) hY₂ h₂ hf₂ hL hB hBY₁ hoff hb'
    (base_eq_of_leftDualColours_ne_none (base := ⟨base₂, hc₂.2.2.2.2.1⟩)
      (base' := ⟨base₂', h₂.face_base⟩) Y₂ hbY') hΔ hn hQ hP
  refine ⟨e₁, e₂, fun x z₁ z₂ hz₁ hz₂ => ?_⟩
  refine h
    ⟨_, stateNetEquiv_mem_fixedNets k M o ⟨base, hc₁.face_base⟩
      (fun f => Y₁ (hc₁.1.faceMap f)) r hdim x.2⟩
    ⟨_, stateNetEquiv_mem_fixedNets k M₁ o₁ ⟨base₁, hc₁.2.2.2.2.1⟩ Y₁ r hdim z₁.2⟩
    ⟨_, stateNetEquiv_mem_fixedNets k M₂ o₂ ⟨base₂', h₂.face_base⟩ Y₂ r hdim z₂.2⟩ ?_ ?_
  · refine (congrArg (stateNetEquiv k M₁ o₁ ⟨base₁, hc₁.2.2.2.2.1⟩ Y₁ r) hz₁).trans ?_
    exact (stateNetEquiv_eraseEdgeState r hc₁ Y₁ hn₁ x.1).trans
      (congrArg _ (LinearMap.congr_fun extendedPrecomp_id _).symm)
  · refine (congrArg (stateNetEquiv k M₂ o₂ ⟨base₂', h₂.face_base⟩ Y₂ r) hz₂).trans ?_
    rw [stateNetEquiv_rebaseState, stateNetEquiv_eraseEdgeState, stateNetEquiv_rebaseState,
      stateNetEquiv_cast k M o ⟨base, hc₁.face_base⟩ _ r hcol]
    refine congrArg _ (congrArg _ ?_)
    exact LinearMap.congr_fun (extendedRebase_comp_extendedPrecomp k hB hBY₁
      (base_eq_of_leftDualColours_ne_none (base := ⟨base, hc₁.face_base⟩)
        (base' := ⟨baseB, hc₂.face_base⟩) (fun f => Y₂ (hc₂.1.faceMap f)) hBY)
      (fun f => eqToHom (congrArg discSource (hY₂ f))) (fun f _ _ => rfl)
      (fun f => by rw [← hY₂ f])) _

end ShortProofs.TuraevViroExtended
