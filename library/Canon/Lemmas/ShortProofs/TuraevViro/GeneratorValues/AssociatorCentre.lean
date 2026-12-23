/-
The associator on the spaces of fixed string nets.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorNets
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeIso
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.VertexReduction
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.NetTransfer

/-!
# The associator on fixed string nets

For a decomposition with two trees that differ by a slide, both erasures keep the fixed string
nets, and the identifications of these with the morphisms of the Drinfeld centre differ by its
associator.

## Main results

* `extendedEraseEdgeNet_mem_fixedNets`, `extendedRebase_mem_fixedNets`: the moves keep fixed nets.
* `treeNetEquiv_associator`: the associator between the two identifications.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {a r c : TreeShape} {L P Q : D} {base : F → D} {Y : F → Option (Center C)}

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- An equality of boundary values is a morphism of boundary values. -/
theorem isDiscHom_eqToHom {y' y : Option (Center C)} (h : y' = y) :
    IsDiscHom y' y (eqToHom (congrArg discSource h)) := by
  subst h
  exact isDiscHom_id y'

omit [IsAlgClosed k] [IsSpherical C] in
/-- Other first sides keep fixed nets. -/
theorem extendedRebase_mem_fixedNets {base' : F → D}
    (h : ∀ f, M.face (base f) = M.face (base' f)) (hY : ∀ f, Y f ≠ none → base f = base' f)
    {x : extendedSpace k C M o base Y} (hx : x ∈ fixedNets k M o base Y) :
    extendedRebase k o h hY x ∈ fixedNets k M o base' Y := by
  rw [← map_fixedNets_of_equiv k (extendedRebase k o h hY) (Equiv.refl V) fun p X =>
    TuraevViro.Excision.extendedRebase_comp_loops k o h hY (loopAt p X)]
  exact ⟨x, hx, rfl⟩

omit [IsAlgClosed k] [IsSpherical C] in
/-- The erasure of an edge between ordinary 2-cells keeps fixed nets. -/
theorem extendedEraseEdgeNet_mem_fixedNets {D' V' E' F' : Type t} [Finite D']
    {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} {o' : Orientation M'}
    {base' : F' → D'} {Y' : F' → Option (Center C)}
    (hc : EraseCompatible M M' ι d o o' base base')
    (hn : Y' (hc.1.faceMap (M.face d)) = none)
    {x : extendedSpace k C M o base (fun f => Y' (hc.1.faceMap f))}
    (hx : x ∈ fixedNets k M o base fun f => Y' (hc.1.faceMap f)) :
    extendedEraseEdgeNet k hc hn x ∈ fixedNets k M' o' base' Y' := by
  classical
  refine (mem_fixedNets k M' o' base' Y').2 fun p => ?_
  have h := comp_extendedPlaquette_eq_extendedPlaquette_comp k (extendedEraseEdgeNet k hc hn)
    (hc.1.vertEquiv p) p fun X => by
      refine (extendedEraseEdgeNet_comp_extendedLoops k hc hn
        (loopAt (hc.1.vertEquiv p) X)).trans ?_
      congr 2
      funext v
      by_cases hv : v = p
      · subst hv
        rw [loopAt_of_eq rfl, loopAt_of_eq rfl]
      · rw [loopAt_of_ne (fun h => hv (hc.1.vertEquiv.injective h)), loopAt_of_ne hv]
  exact (LinearMap.congr_fun h x).symm.trans
    (congrArg _ ((mem_fixedNets k M o base _).1 hx _))

variable (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)

/-- **The identifications of fixed nets with morphisms of the centre differ by its associator.** -/
theorem treeNetEquiv_associator {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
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
      ∀ (x : fixedNets k M o base Y) (y₁ : fixedNets k M₁ o₁ base₁ Y₁)
        (y₂ : fixedNets k M₂ o₂ base₂' Y₂),
        y₁.1 = extendedEraseEdgeNet k hc₁ hn₁
            (extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₁ f))) x.1) →
        y₂.1 = extendedRebase k o₂ hb' hbY' (extendedEraseEdgeNet k hc₂ hn₂
            (extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₂ f)))
              (extendedRebase k o hB hBY x.1))) →
        treeNetEquiv k o₂ h₂ hdim y₂ = treeNetEquiv k o₁ h₁ hdim y₁ ≫
          (eqToHom e₁ ≫ (α_ _ _ _).hom ≫ eqToHom e₂ :
            treeBlock M₁ base₁ Y₁ f₁ (spike (spike a r) c) ⟶
              treeBlock M₂ base₂' Y₂ f₂ (spike a (spike r c))) := by
  obtain ⟨e₁, e₂, h⟩ := evalTree_associator k hc₁ hn₁ hY₁ h₁ hf₁ hc₂ hn₂ hY₂ h₂ hf₂ hL hB hBY hoff
    hb' hbY' hΔ hn hQ hP
  refine ⟨e₁, e₂, fun x y₁ y₂ hy₁ hy₂ => DrinfeldCenter.hom_ext ?_⟩
  show evalTree k o₂ h₂ y₂.1 = evalTree k o₁ h₁ y₁.1 ≫
    (eqToHom e₁ ≫ (α_ _ _ _).hom ≫ eqToHom e₂).f
  rw [hy₁, hy₂]
  exact h x.1

end ShortProofs.TuraevViroExtended
