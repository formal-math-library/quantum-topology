/-
The functional of a band along chains of erasures and along isomorphisms.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandNetCompare
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChain
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ReadsBands

/-!
# Bands along chains and isomorphisms

The functional of a band passes through a chain of erasures of vertices off its spine, through
another choice of first sides and through an isomorphism of decompositions; reading for another
orientation commutes with another choice of first sides.

## Main results

* `VertexChain.exists_bandNet`: the band after a chain.
* `IsBandIn.bandNet_rebase`, `IsBandIn.bandNet_relabelNet`: the functionals.
* `relabelNet_mem_fixedNets`: an isomorphism keeps fixed nets.
* `extendedReorient_extendedRebase`: the two changes of choices commute.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (CellRelabel leftDualColours base_eq_of_leftDualColours_ne_none)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- **The band after a chain of erasures off its spine.** -/
theorem VertexChain.exists_bandNet
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {D V E F D' V' E' F' Rm : Type t} [Finite D] [Finite D'] [Finite Rm] {κ : Type*} [Fintype κ]
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {o : Orientation M}
    {o' : Orientation M'} {base : F → D} {base' : F' → D'} {Z : F → Option (Center C)}
    {Z' : F' → Option (Center C)} {ι : D' → D} {l : List D}
    {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}
    (P : VertexChain k M o base Z M' o' base' Z' ι l T) (hb : ∀ f, M.face (base f) = f)
    (hb' : ∀ f, M'.face (base' f) = f) {Y : F → Option (Center C)} (hZ : Z = leftDualColours Y)
    {Y' : F' → Option (Center C)} (hZ' : Z' = leftDualColours Y')
    (hY' : ∀ f, Y' f = Y (M.face (ι (base' f)))) {S : BandShape C Rm κ} {Γ : Set E}
    {j : Rm → D} {disc : κ → F} (h : IsBandIn S M o ⟨base, hb⟩ Y Γ j disc)
    (hs : h.cutRim.IsCutSphere k C o ⟨base, hb⟩)
    (hl : ∀ v ∈ l, M.edge v ∉ Γ ∧ M.edge (M.rot v) ∉ Γ) :
    ∃ (Γ' : Set E') (j' : Rm → D') (disc' : κ → F')
      (h' : IsBandIn S M' o' ⟨base', hb'⟩ Y' Γ' j' disc')
      (hs' : h'.cutRim.IsCutSphere k C o' ⟨base', hb'⟩),
      (∀ x, M'.edge x ∈ Γ' ↔ M.edge (ι x) ∈ Γ) ∧ (∀ b, ι (j' b) = j b) ∧
      (∀ i, M.face (ι (base' (disc' i))) = disc i) ∧
      ∀ (g : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q)
        (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k)
        (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
        (w : k) (x : extendedSpace k C M o base Z),
        h.bandNet hs g θ r w (hZ ▸ x) = w ^ l.length * h'.bandNet hs' g θ r w (hZ' ▸ T x) := by
  induction P with
  | refl M o base Z =>
    subst hZ
    obtain rfl : Y' = Y := funext fun f => (hY' f).trans (congrArg Y (hb f))
    exact ⟨Γ, j, disc, h, hs, fun _ => Iff.rfl, fun _ => rfl, fun i => hb _,
      fun g θ r w x => by simp⟩
  | step he ho hbase hbase₁ hW P ih =>
    rename_i D V E F D₁ V₁ E₁ F₁ D' V' E' F' _ _ _ M M₁ M' o o₁ o' base base₁ base' Z Z₁ Z'
      κ' v ι l T
    subst hZ hZ'
    let Y₁ : F₁ → Option (Center C) := fun f => Y (M.face (κ' (base₁ f)))
    obtain rfl : Z₁ = leftDualColours Y₁ := funext fun f => (hW f).symm
    obtain ⟨hd, hd'⟩ := hl v List.mem_cons_self
    let Γ₁ : Set E₁ := {e | ∃ x, M₁.edge x = e ∧ M.edge (κ' x) ∈ Γ}
    have hΓ₁ : ∀ x, M₁.edge x ∈ Γ₁ ↔ M.edge (κ' x) ∈ Γ := fun x => by
      refine ⟨fun ⟨x', e, hx'⟩ => ?_, fun hx => ⟨x, rfl, hx⟩⟩
      have key : M.edge (κ' (M₁.flip x')) = M.edge (κ' x') := by
        rw [he.flip_apply x' (fun e => hd (by rwa [e, M.edge_flip_eq] at hx'))
          fun e => hd' (by rwa [e, M.edge_flip_eq] at hx'), M.edge_flip_eq]
      rcases (M₁.edge_eq_iff x' x).1 e with rfl | rfl
      exacts [hx', key ▸ hx']
    obtain ⟨j₁, disc₁, hj₁, hdisc₁, h₁⟩ :=
      h.exists_eraseVertex (base' := ⟨base₁, hbase₁⟩) he ho hbase hd hd' hΓ₁
    have hs₁ : h₁.cutRim.IsCutSphere k C o₁ ⟨base₁, hbase₁⟩ :=
      (h.cutRim.isCutSphere_eraseVertex_iff h₁.cutRim (h.keepsSpineVertex he hd hd' hΓ₁) hj₁ ho
        hbase hdim IsFusion.unit_end).1 hs
    have hcell : ∀ x, M.face (κ' (base₁ (M₁.face x))) = M.face (κ' x) := fun x =>
      (he.face_eq_iff _ _).1 (hbase₁ _)
    obtain ⟨Γ', j', disc', h', hs', hm, hj, hdisc, hv⟩ :=
      ih hbase₁ hb' (Y := Y₁) rfl rfl
        (fun f => (hY' f).trans (congrArg Y (hcell _).symm)) h₁ hs₁ fun u hu => by
          obtain ⟨a, b⟩ := hl (κ' u) (List.mem_cons_of_mem _ (List.mem_map_of_mem hu))
          rw [hΓ₁, hΓ₁, he.rot_apply]
          exact ⟨a, b⟩
    refine ⟨Γ', j', disc', h', hs', fun x => (hm x).trans (hΓ₁ _),
      fun b => (congrArg κ' (hj b)).trans (hj₁ b), fun i => ?_, fun g θ r w x => ?_⟩
    · have e := congrArg (fun f => M.face (κ' (base₁ f))) (hdisc i)
      exact ((hcell _).symm.trans e).trans (hdisc₁ i)
    · rw [List.length_cons, List.length_map, pow_succ', mul_assoc]
      exact (IsBandIn.bandNet_eraseVertex r he h h₁ ho hbase hd hd' hΓ₁ hj₁ hdisc₁ hs hs₁ g θ
        x).trans (congrArg (w * ·) (hv g θ r w _))

section Moves

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- **Reading for another orientation commutes with another choice of first sides.** -/
theorem extendedReorient_extendedRebase {p : Orientation M} {base base' : F → D}
    {Z : F → Option (Center C)} (h : ∀ f, M.face (base f) = M.face (base' f))
    (hY : ∀ f, Z f ≠ none → base f = base' f) (x : extendedSpace k C M o base Z) :
    extendedReorient k M o p base' Z (extendedRebase k o h hY x) =
      extendedRebase k p h hY (extendedReorient k M o p base Z x) := by
  suffices key : (extendedReorient k M o p base' Z).toLinearMap ∘ₗ
      (extendedRebase k o h hY).toLinearMap = (extendedRebase k p h hY).toLinearMap ∘ₗ
        (extendedReorient k M o p base Z).toLinearMap from LinearMap.congr_fun key x
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, extendedRebase_mk, extendedReorient_mk]
  exact congrArg _ (funext fun f =>
    (discTurn_comp_listMap (fun d => (reverseLegIso M o p X d).hom) (h f) (Z f) (hY f) (ψ f)).symm)

variable {base base₂ : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  {Rm : Type t} [Finite Rm] {κ : Type*} [Fintype κ] {S : BandShape C Rm κ} {Γ : Set E}
  {j : Rm → D} {disc : κ → F}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsSpherical C] in
/-- **The functional of a band read from other first sides off its discs.** -/
theorem IsBandIn.bandNet_rebase (h : IsBandIn S M o base Y Γ j disc)
    (hb : ∀ f, Y f ≠ none → base.1 f = base₂.1 f) (h₂ : IsBandIn S M o base₂ Y Γ j disc)
    (hs : h.cutRim.IsCutSphere k C o base) (hs₂ : h₂.cutRim.IsCutSphere k C o base₂)
    (g : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k)
    (w : k) (x : extendedSpace k C M o base.1 (leftDualColours Y)) :
    h₂.bandNet hs₂ g θ r w (extendedRebase k o (fun f => (base.2 f).trans (base₂.2 f).symm)
      (base_eq_of_leftDualColours_ne_none Y hb) x) = h.bandNet hs g θ r w x := by
  obtain ⟨y, rfl⟩ := (stateNetEquiv k M o base Y r).surjective x
  rw [← stateNetEquiv_rebaseState r hb]
  simp only [IsBandIn.bandNet, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun (h.bandFunctional_rebaseState h₂ hs hs₂ g θ hb) y

variable {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
  (R : CellRelabel M M') {o' : Orientation M'}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Y' : F' → Option (Center C)}
  (hY : ∀ f, Y f = Y' (R.face f)) (ho : ∀ d, o.1 d = o'.1 (R.dart d))
  (hb : ∀ f, R.dart (base.1 f) = base'.1 (R.face f))
  (hZ : ∀ f, leftDualColours Y f = leftDualColours Y' (R.face f))
  (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)

include hY r hr in
/-- **An isomorphism keeps fixed nets.** -/
theorem relabelNet_mem_fixedNets
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {x : extendedSpace k C M o base.1 (leftDualColours Y)}
    (hx : x ∈ fixedNets k M o base.1 (leftDualColours Y)) :
    relabelNet R hZ ho hb k x ∈ fixedNets k M' o' base'.1 (leftDualColours Y') := by
  obtain ⟨_, ⟨y, rfl⟩, rfl⟩ := (map_range_cylinder_stateNetEquiv k M o base Y r hdim).ge hx
  rw [LinearEquiv.coe_coe, ← stateNetEquiv_state R r hY ho hb hr]
  exact stateNetEquiv_mem_fixedNets k M' o' base' Y' r hdim
    ⟨_, (LinearMap.congr_fun (R.state_comp_cylinder k hY (fun f _ => hb f) r) y).symm⟩

include hY hr in
omit [IsSpherical C] in
/-- **The functional of a band along an isomorphism.** -/
theorem IsBandIn.bandNet_relabelNet {Γ' : Set E'} {j' : Rm → D'} {disc' : κ → F'}
    (hΓ : ∀ e, e ∈ Γ ↔ R.edge e ∈ Γ') (hj : ∀ b, R.dart (j b) = j' b)
    (h : IsBandIn S M o base Y Γ j disc) (h' : IsBandIn S M' o' base' Y' Γ' j' disc')
    (hdisc : ∀ i, R.face (disc i) = disc' i)
    (hs : h.cutRim.IsCutSphere k C o base) (hs' : h'.cutRim.IsCutSphere k C o' base')
    {b₀ : Rm} (hv : M'.vert (j' b₀) ≠ M'.vert (M'.flip (j' b₀)))
    (g : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k)
    (w : k) (x : extendedSpace k C M o base.1 (leftDualColours Y)) :
    h'.bandNet hs' g θ r w (relabelNet R hZ ho hb k x) = h.bandNet hs g θ r w x := by
  obtain ⟨y, rfl⟩ := (stateNetEquiv k M o base Y r).surjective x
  rw [← stateNetEquiv_state R r hY ho hb hr]
  simp only [IsBandIn.bandNet, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun
    (IsBandIn.bandFunctional_state R hΓ hj hY ho hb r hr h h' hdisc hs hs' hv g θ w) y

end Moves

end ShortProofs.TuraevViroExtended
