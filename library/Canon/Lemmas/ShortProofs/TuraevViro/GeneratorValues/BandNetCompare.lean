/-
String nets with the same functionals of a band.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandCompare
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandNets
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.NetRelabel

/-!
# String nets compared by the functionals of a band

On isomorphic decompositions into one cell around bands of the same shape, string nets with the
same functionals of the bands are renamings of each other.

## Main results

* `IsBandIn.relabelNet_eq_of_bandNet_eq`: the nets correspond.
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
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} (R : CellRelabel M M')
  {o : Orientation M} {o' : Orientation M'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}
  {ι : Type*} [Fintype ι] {S : BandShape C Rm ι} {Γ : Set E} {Γ' : Set E'} {j : Rm → D}
  {j' : Rm → D'} {disc : ι → F} {disc' : ι → F'}

/-- **Nets with the same functionals correspond along the isomorphism.** -/
theorem IsBandIn.relabelNet_eq_of_bandNet_eq
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (hY : ∀ f, Y f = Y' (R.face f)) (ho : ∀ d, o.1 d = o'.1 (R.dart d))
    (hb : ∀ f, R.dart (base.1 f) = base'.1 (R.face f)) (hj : ∀ b, R.dart (j b) = j' b)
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
    {w : k} (hw : w ≠ 0) {x : extendedSpace k C M o base.1 (leftDualColours Y)}
    {x' : extendedSpace k C M' o' base'.1 (leftDualColours Y')}
    (hx : ∀ g θ, h.bandNet hs g θ r w x = h'.bandNet hs' g θ r w x') :
    relabelNet R (Z := leftDualColours Y) (Z' := leftDualColours Y')
      (fun f => congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C) from y).map
        fun Z => (ᘁZ : DrinfeldCenter C)) (hY f)) ho hb k x = x' := by
  have key := IsBandIn.state_eq_of_bandFunctional_eq hdim r hr hY ho hb hj h h' hdisc hs hs' hv
    hf₁ hone hcover hroot d hconn hχ hw
    (x := (stateNetEquiv k M o base Y r).symm x) (x' := (stateNetEquiv k M' o' base' Y' r).symm x')
    hx
  have := congrArg (stateNetEquiv k M' o' base' Y' r) key
  rwa [stateNetEquiv_state R r hY ho hb hr, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply] at this

end ShortProofs.TuraevViroExtended
