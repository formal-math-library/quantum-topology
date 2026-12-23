/-
The functionals of a band along an isomorphism that keeps the orientation of the spine.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandMovesSum
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandRelabel
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandReorient

/-!
# Bands along relabellings

An isomorphism of cell decompositions carries states to states whatever the orientations and the
first sides of the 2-cells without colour.  When it keeps the orientation of the edges of a spine,
it keeps the functionals of the bands along it.

## Main results

* `stateNetEquiv_reorientState`: another orientation acts on states as on graphs.
* `IsBandIn.bandFunctional_relabelling`: **the functionals.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (CellRelabel reorientState rebaseState netTransfer leftDualColours
  base_eq_of_leftDualColours_ne_none)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' Rm : Type t} [Finite D] [Finite D'] [Finite Rm]
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsSpherical C] in
/-- Another orientation acts on states as on graphs. -/
theorem stateNetEquiv_reorientState (p : Orientation M) (x : extendedStateSpace k C M o base Y) :
    stateNetEquiv k M p base Y r (reorientState k o p base Y r x) =
      extendedReorient k M o p base.1 (leftDualColours Y) (stateNetEquiv k M o base Y r x) := by
  simp only [stateNetEquiv, reorientState, netTransfer, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]

variable (R : CellRelabel M M') (hY : ∀ f, Y f = Y' (R.face f))
  (hb : ∀ f, Y f ≠ none → R.dart (base.1 f) = base'.1 (R.face f))
  {κ : Type*} [Fintype κ] {S : BandShape C Rm κ} {Γ : Set E} {Γ' : Set E'} {j : Rm → D}
  {j' : Rm → D'} {disc : κ → F} {disc' : κ → F'}

omit [IsSpherical C] in
open Classical in
/-- **The functionals of a band along an isomorphism that keeps the orientation of its spine.** -/
theorem IsBandIn.bandFunctional_relabelling (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (hΓ : ∀ e, e ∈ Γ ↔ R.edge e ∈ Γ') (hj : ∀ b, R.dart (j b) = j' b)
    (ho : ∀ d, M.edge d ∈ Γ → o.1 d = o'.1 (R.dart d))
    (h : IsBandIn S M o base Y Γ j disc) (h' : IsBandIn S M' o' base' Y' Γ' j' disc')
    (hdisc : ∀ i, R.face (disc i) = disc' i)
    (hs : h.cutRim.IsCutSphere k C o base) (hs' : h'.cutRim.IsCutSphere k C o' base')
    {b₀ : Rm} (hv : M'.vert (j' b₀) ≠ M'.vert (M'.flip (j' b₀)))
    (g : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q)
    (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k) (w : k)
    (x : extendedStateSpace k C M o base Y) :
    h'.bandFunctional hs' g θ r.1 w (R.state k hY hb r x) =
      h.bandFunctional hs g θ r.1 w x := by
  have hb₁ := R.base_eq_pullBase (base' := base') hb
  have hreo := h.reorient (o' := R.pullOrientation o') ho
  have hsreo := h.cutRim.isCutSphere_reorient (o' := R.pullOrientation o') hs
  have h₁ := hreo.rebase (base₂ := R.pullBase base') hb₁
  have hs₁ : h₁.cutRim.IsCutSphere k C (R.pullOrientation o') (R.pullBase base') :=
    hreo.cutRim.isCutSphere_rebase hsreo
  set z := rebaseState k (R.pullOrientation o') (base := base) (base' := R.pullBase base') Y hb₁ r
    (reorientState k o (R.pullOrientation o') base Y r x) with hz
  have hagree : ∀ f, R.dart ((R.pullBase base').1 f) = base'.1 (R.face f) := fun f =>
    R.dart.apply_symm_apply _
  have e : R.state k hY hb r x =
      R.state k (o := R.pullOrientation o') (o' := o') hY (fun f _ => hagree f) r z := by
    have e₁ : reorientState k (R.pullOrientation o') (R.pullOrientation o') (R.pullBase base') Y r
        z = z := (stateNetEquiv k M _ _ Y r).injective
      ((stateNetEquiv_reorientState r _ z).trans (extendedReorient_self _ _ _ _))
    have e₂ : rebaseState k (R.pullOrientation o') (base := R.pullBase base')
        (base' := R.pullBase base') Y (fun _ _ => rfl) r z = z :=
      (stateNetEquiv k M _ _ Y r).injective
        ((stateNetEquiv_rebaseState r _ z).trans (extendedRebase_self _ _ _ _))
    simp only [CellRelabel.state_apply]
    rw [e₁, e₂]
  have key := LinearMap.congr_fun (IsBandIn.bandFunctional_state R hΓ hj hY (fun _ => rfl) hagree
    r hr h₁ h' hdisc hs₁ hs' hv g θ w) z
  rw [e]
  refine key.trans ?_
  have hnet : ∀ {p : Orientation M} {b : {b : F → D // ∀ f, M.face (b f) = f}}
      (H : IsBandIn S M p b Y Γ j disc) (Hs : H.cutRim.IsCutSphere k C p b)
      (y : extendedStateSpace k C M p b Y),
      H.bandFunctional Hs g θ r.1 w y = H.bandNet Hs g θ r w (stateNetEquiv k M p b Y r y) :=
    fun H Hs y => by
      simp only [IsBandIn.bandNet, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
  rw [hnet, hnet, hz, stateNetEquiv_rebaseState, hreo.bandNet_rebase r hb₁ h₁ hsreo hs₁,
    stateNetEquiv_reorientState, h.bandNet_reorient r hreo ho hs hsreo]

end ShortProofs.TuraevViroExtended
