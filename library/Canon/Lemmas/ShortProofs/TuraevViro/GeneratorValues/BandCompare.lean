/-
States with the same functionals of a band have the same evaluation.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandSeparates
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeRelabel

/-!
# States compared by the functionals of a band

Two decompositions into one cell around a band of the same shape are isomorphic.  States on which
all functionals of the band agree correspond along the isomorphism, so their evaluations on tree
spheres are equal.

## Main results

* `IsBandIn.state_eq_of_bandFunctional_eq`: the states correspond.
* `IsBandIn.evalTree_eq_of_bandFunctional_eq`: their evaluations are equal.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (CellRelabel leftDualColours)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' Rm : Type t} [Finite D] [Finite D'] [Finite Rm]
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {R : CellRelabel M M'}
  {o : Orientation M} {o' : Orientation M'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}
  {ι : Type*} [Fintype ι] {S : BandShape C Rm ι} {Γ : Set E} {Γ' : Set E'} {j : Rm → D}
  {j' : Rm → D'} {disc : ι → F} {disc' : ι → F'}
  (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
  (hY : ∀ f, Y f = Y' (R.face f)) (ho : ∀ d, o.1 d = o'.1 (R.dart d))
  (hb : ∀ f, R.dart (base.1 f) = base'.1 (R.face f))
  (hj : ∀ b, R.dart (j b) = j' b)
  (h : IsBandIn S M o base Y Γ j disc) (h' : IsBandIn S M' o' base' Y' Γ' j' disc')
  (hdisc : ∀ i, R.face (disc i) = disc' i)
  (hs : h.cutRim.IsCutSphere k C o base) (hs' : h'.cutRim.IsCutSphere k C o' base')
  {b₀ : Rm} (hv : M'.vert (j' b₀) ≠ M'.vert (M'.flip (j' b₀)))
  {f₁ : F'} (hf₁ : Y' f₁ = none) (hone : ∀ f, Y' f = none → f = f₁)
  (hcover : ∀ e, ∃ b, M'.edge (j' b) = e)
  (hroot : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q')
  (d : CutDart M' {f | Y' f = none} Rm)
  (hconn : ∀ d', h'.cutRim.cutMap.component d' = h'.cutRim.cutMap.component d)
  (hχ : h'.cutRim.cutMap.componentEulerChar (h'.cutRim.cutMap.component d) = 2)
  {w : k} (hw : w ≠ 0) {x : extendedStateSpace k C M o base Y}
  {x' : extendedStateSpace k C M' o' base' Y'}
  (hx : ∀ g θ, h.bandFunctional hs g θ r.1 w x = h'.bandFunctional hs' g θ r.1 w x')

include hdim hr ho hj h hdisc hv hf₁ hone hcover hroot hconn hχ hw hx in
/-- **States with the same functionals correspond along the isomorphism.** -/
theorem IsBandIn.state_eq_of_bandFunctional_eq : R.state k hY (fun f _ => hb f) r x = x' := by
  have hΓ : ∀ e, e ∈ Γ ↔ R.edge e ∈ Γ' := fun e => by
    obtain ⟨b, hb'⟩ := hcover (R.edge e)
    have hjb : M.edge (j b) = e := R.edge.injective (by rw [R.map_edge, hj, hb'])
    exact iff_of_true (hjb ▸ h.cutRim.edge_rim b) (hb' ▸ h'.cutRim.edge_rim b)
  refine eq_of_sub_eq_zero (h'.eq_zero_of_bandFunctional_eq_zero hdim hs' hf₁ hone hcover hroot
    (Quotient.mk _ b₀) d hconn hχ r.1 hw fun g θ => ?_)
  rw [map_sub, sub_eq_zero, ← hx g θ]
  exact LinearMap.congr_fun
    (IsBandIn.bandFunctional_state R hΓ hj hY ho hb r hr h h' hdisc hs hs' hv g θ w) x

include hdim hY hb hr ho hj h hdisc hv hf₁ hone hcover hroot hconn hχ hw hx in
/-- **States with the same functionals have the same evaluation.** -/
theorem IsBandIn.evalTree_eq_of_bandFunctional_eq {f₀ : F} {f₀' : F'} {T : TreeShape}
    (hT : IsTreeSphere M base.1 (leftDualColours Y) f₀ T)
    (hT' : IsTreeSphere M' base'.1 (leftDualColours Y') f₀' T) (hf : R.face f₀ = f₀') :
    evalTree k o hT (stateNetEquiv k M o base Y r x) =
      evalTree k o' hT' (stateNetEquiv k M' o' base' Y' r x') ≫
        eqToHom (congrArg (·.1) (treeBlock_relabel R hb (Z := leftDualColours Y)
          (Z' := leftDualColours Y') (fun f => congrArg (fun y : Option (Center C) =>
            (show Option (DrinfeldCenter C) from y).map fun Z => (ᘁZ : DrinfeldCenter C)) (hY f))
          hf)) := by
  rw [evalTree_state R r hY ho hb hr hT hT' hf x, IsBandIn.state_eq_of_bandFunctional_eq hdim r hr
    hY ho hb hj h h' hdisc hs hs' hv hf₁ hone hcover hroot d hconn hχ hw hx]

end ShortProofs.TuraevViroExtended
