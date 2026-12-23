/-
Forward moves inside bands as linear maps of coloured graphs.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Dimension
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorCentre
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ReduceBand
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeVertex

/-!
# Moves at given colours

Other first sides of the ordinary 2-cells, other orientations off a spine, and the erasures of
edges and of vertices of valency two off the spine act linearly on the coloured graphs of given
colours.  A composite of such moves keeps the discs with their first sides and carries every band
with its spine in the given one to a band of the same shape, whose functional is multiplied by
the weight of one vertex for each vertex erased.

Unlike `ReadsBands`, which forgets the maps, the composite is kept, so that it can be compared
with other operations on coloured graphs.

## Main definitions

* `BandMoves`: the composites.

## Main results

* `BandMoves.exists_band`: bands and their functionals below.
* `BandMoves.exists_disc`, `BandMoves.face_of_disc`: the discs.
* `ReducesTo.exists_bandMoves`: forward moves away from a spine give such a composite.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours leftDualColours_faceMap_face
  base_eq_of_leftDualColours_ne_none)

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- `BandMoves k C M o base Y Γ M' o' base' Y' Γ' ι n L`: moves at the colours `Y` inside the
bands with spine in `Γ` lead to `M'`; `ι` is the dart below a dart, `n` vertices are erased and
`L` is the composite on coloured graphs. -/
inductive BandMoves : ∀ {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (o : Orientation M) (base : {b : F → D // ∀ f, M.face (b f) = f})
    (Y : F → Option (Center C)) (_ : Set E) {D' V' E' F' : Type t} [Finite D']
    (M' : CombinatorialMapB D' V' E' F') (o' : Orientation M')
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) (Y' : F' → Option (Center C)) (_ : Set E')
    (_ : D' → D) (_ : ℕ),
      (extendedSpace k C M o base.1 (leftDualColours Y) →ₗ[k]
        extendedSpace k C M' o' base'.1 (leftDualColours Y')) → Prop
  /-- Nothing is done. -/
  | refl {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
      (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C)) (Γ : Set E) :
      BandMoves M o base Y Γ M o base Y Γ id 0 LinearMap.id
  /-- Other first sides of the ordinary 2-cells. -/
  | rebase {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
      {base base₂ : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
      (Γ : Set E) (hb : ∀ f, Y f ≠ none → base.1 f = base₂.1 f) :
      BandMoves M o base Y Γ M o base₂ Y Γ id 0
        (extendedRebase k o (fun f => (base.2 f).trans (base₂.2 f).symm)
          (base_eq_of_leftDualColours_ne_none Y hb)).toLinearMap
  /-- Another orientation off the spine. -/
  | reorient {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o o₂ : Orientation M}
      (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C)) {Γ : Set E}
      (ho : ∀ x, M.edge x ∈ Γ → o.1 x = o₂.1 x) :
      BandMoves M o base Y Γ M o₂ base Y Γ id 0
        (extendedReorient k M o o₂ base.1 (leftDualColours Y)).toLinearMap
  /-- An edge off the spine between ordinary 2-cells is erased. -/
  | eraseEdge {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
      {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
      {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Y : F → Option (Center C)}
      {Y' : F' → Option (Center C)} {Γ : Set E} {Γ' : Set E'}
      (hc : EraseCompatible M M' ι d o o' base.1 base'.1)
      (hY : ∀ f, Y f = Y' (hc.1.faceMap f)) (hd : Y' (hc.1.faceMap (M.face d)) = none)
      (hdΓ : M.edge d ∉ Γ) (hΓ' : ∀ e, e ∈ Γ' ↔ hc.1.edgeMap e ∈ Γ) :
      BandMoves M o base Y Γ M' o' base' Y' Γ' ι 0
        (extendedEraseEdgeNet k hc (leftDualColours_faceMap_face hc Y' hd) ∘ₗ
          extendedPrecomp fun f => eqToHom (congrArg discSource
            (congrArg (fun Z => leftDualColours Z f) (funext hY)).symm))
  /-- A vertex of valency two off the spine is erased. -/
  | eraseVertex {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
      {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
      {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Y : F → Option (Center C)}
      {Y' : F' → Option (Center C)} {Γ : Set E} {Γ' : Set E'}
      (he : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
      (hbase : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f))
      (hY : ∀ f, Y (M.face (ι (base'.1 f))) = Y' f)
      (hd : M.edge d ∉ Γ) (hd' : M.edge (M.rot d) ∉ Γ)
      (hΓ' : ∀ x, M'.edge x ∈ Γ' ↔ M.edge (ι x) ∈ Γ) :
      BandMoves M o base Y Γ M' o' base' Y' Γ' ι 1
        (extendedEraseVertexNet k he ho hbase base'.2
          fun f => congrArg (fun y : Option (Center C) =>
            (show Option (DrinfeldCenter C) from y).map
            fun Z => (ᘁZ : DrinfeldCenter C)) (hY f))
  /-- One composite after another. -/
  | trans {D V E F D₁ V₁ E₁ F₁ D' V' E' F' : Type t} [Finite D] [Finite D₁] [Finite D']
      {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
      {M' : CombinatorialMapB D' V' E' F'} {o : Orientation M} {o₁ : Orientation M₁}
      {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Y : F → Option (Center C)}
      {Y₁ : F₁ → Option (Center C)} {Y' : F' → Option (Center C)} {Γ : Set E} {Γ₁ : Set E₁}
      {Γ' : Set E'} {ι : D₁ → D} {κ : D' → D₁} {m n : ℕ}
      {L : extendedSpace k C M o base.1 (leftDualColours Y) →ₗ[k]
        extendedSpace k C M₁ o₁ base₁.1 (leftDualColours Y₁)}
      {L' : extendedSpace k C M₁ o₁ base₁.1 (leftDualColours Y₁) →ₗ[k]
        extendedSpace k C M' o' base'.1 (leftDualColours Y')}
      (P : BandMoves M o base Y Γ M₁ o₁ base₁ Y₁ Γ₁ ι m L)
      (Q : BandMoves M₁ o₁ base₁ Y₁ Γ₁ M' o' base' Y' Γ' κ n L') :
      BandMoves M o base Y Γ M' o' base' Y' Γ' (ι ∘ κ) (m + n) (L' ∘ₗ L)

variable {k C}

namespace BandMoves

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {o : Orientation M} {o' : Orientation M'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)} {Γ : Set E} {Γ' : Set E'}
  {ι : D' → D} {n : ℕ}
  {L : extendedSpace k C M o base.1 (leftDualColours Y) →ₗ[k]
    extendedSpace k C M' o' base'.1 (leftDualColours Y')}
  (P : BandMoves k C M o base Y Γ M' o' base' Y' Γ' ι n L)

include P

omit [IsSpherical C] [IsAlgClosed k] [IsFusion k C] in
/-- The darts below are darts above. -/
theorem injective : Function.Injective ι := by
  induction P with
  | refl | rebase | reorient => exact fun _ _ e => e
  | eraseEdge hc => exact hc.1.injective
  | eraseVertex he => exact he.injective
  | trans _ _ ih ih' => exact ih.comp ih'

omit [IsSpherical C] [IsAlgClosed k] [IsFusion k C] in
/-- An edge is on the spine below exactly when the edge above is on the spine. -/
theorem mem_spine (x : D') : M'.edge x ∈ Γ' ↔ M.edge (ι x) ∈ Γ := by
  induction P with
  | refl | rebase | reorient => exact Iff.rfl
  | eraseEdge hc _ _ _ hΓ' => rw [hΓ', hc.1.edgeMap_edge]
  | eraseVertex _ _ _ _ _ _ hΓ' => exact hΓ' x
  | trans _ _ ih ih' => exact (ih' x).trans (ih _)

omit [IsSpherical C] [IsAlgClosed k] [IsFusion k C] in
/-- The disc below a disc has its first side and its colour. -/
theorem exists_disc {f : F} (hf : Y f ≠ none) :
    ∃ f', ι (base'.1 f') = base.1 f ∧ Y' f' = Y f := by
  induction P with
  | refl => exact ⟨f, rfl, rfl⟩
  | rebase _ _ hb => exact ⟨f, (hb f hf).symm, rfl⟩
  | reorient => exact ⟨f, rfl, rfl⟩
  | @eraseEdge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base base' _ Y' _ _ hc hY hd =>
    rw [hY] at hf
    obtain ⟨hne, hface⟩ := IsBandIn.face_emb_base (base := base) (base' := base') (Y := Y') hc hd hf
    refine ⟨hc.1.faceMap f, ?_, (hY f).symm⟩
    exact ((hc.2.2.2.2.2 (hc.1.faceMap f)).resolve_left hne).symm.trans (congrArg base.1 hface)
  | @eraseVertex _ _ _ _ _ _ _ _ _ _ M M' ι _ _ _ base base' _ _ _ _ he _ hbase hY hd hd' =>
    have e : M.face (ι (base'.1 (he.faceEquiv.symm f))) = f := by
      rw [← he.faceEquiv_face, base'.2, Equiv.apply_symm_apply]
    refine ⟨he.faceEquiv.symm f, ?_, ?_⟩
    · exact (hbase _).symm.trans (congrArg base.1 e)
    · rw [← hY, e]
  | trans _ _ ih ih' =>
    obtain ⟨f₁, h₁, hY₁⟩ := ih hf
    obtain ⟨f₂, h₂, hY₂⟩ := ih' (hY₁ ▸ hf)
    exact ⟨f₂, (congrArg _ h₂).trans h₁, hY₂.trans hY₁⟩

omit [IsSpherical C] [IsAlgClosed k] [IsFusion k C] in
/-- The sides of the disc below a disc are sides of the disc. -/
theorem face_of_disc {f : F} (hf : Y f ≠ none) {f' : F'} (he : ι (base'.1 f') = base.1 f)
    {x : D'} (hx : M'.face x = f') : M.face (ι x) = f := by
  induction P with
  | @refl _ _ _ _ _ M _ base =>
    rw [← base.2 f, ← he]
    exact hx.trans (base.2 _).symm
  | @rebase _ _ _ _ _ M _ base base₂ _ _ hb =>
    rw [← base₂.2 f, ← hb f hf, ← he]
    exact hx.trans (base₂.2 _).symm
  | @reorient _ _ _ _ _ M _ _ base =>
    rw [← base.2 f, ← he]
    exact hx.trans (base.2 _).symm
  | @eraseEdge _ _ _ _ _ _ _ _ _ _ M M' ι d _ _ base base' Y Y' _ _ hc hY hd =>
    have hfe : M.face (ι (base'.1 f')) = f := by rw [he, base.2]
    refine (((hc.1.face_eq_iff x _).1 (hx.trans (base'.2 _).symm)).resolve_right
      fun h2 => hf ?_).trans hfe
    rcases h2.2 with e | e
    · exact (congrArg Y (hfe.symm.trans e.symm)).trans ((hY _).trans hd)
    · exact (congrArg Y (hfe.symm.trans e.symm)).trans
        ((hY _).trans ((congrArg Y' hc.faceMap_face_flip).trans hd))
  | @eraseVertex _ _ _ _ _ _ _ _ _ _ M M' ι _ _ _ base base' _ _ _ _ hve _ _ _ _ _ _ =>
    rw [← base.2 f, ← he]
    exact (hve.face_eq_iff _ _).1 (hx.trans (base'.2 _).symm)
  | trans P Q ih ih' =>
    obtain ⟨f₁, h₁, hY₁⟩ := P.exists_disc hf
    exact ih hf h₁ (ih' (hY₁ ▸ hf) (P.injective (he.trans h₁.symm)) hx)

open Classical in
/-- **A band in the spine passes to a band below**, and its functional is multiplied by the
weights of the vertices erased. -/
theorem exists_band {Rm : Type t} [Finite Rm] {κ : Type*} [Fintype κ] {S : BandShape C Rm κ}
    {Γ₀ : Set E} {j : Rm → D} {disc : κ → F}
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (h : IsBandIn S M o base Y Γ₀ j disc) (hsub : Γ₀ ⊆ Γ)
    (hs : h.cutRim.IsCutSphere k C o base) :
    ∃ (Γ₀' : Set E') (j' : Rm → D') (disc' : κ → F')
      (h' : IsBandIn S M' o' base' Y' Γ₀' j' disc') (hs' : h'.cutRim.IsCutSphere k C o' base'),
      (∀ x, M'.edge x ∈ Γ₀' ↔ M.edge (ι x) ∈ Γ₀) ∧ (∀ b, ι (j' b) = j b) ∧
        (∀ i, ι (base'.1 (disc' i)) = base.1 (disc i)) ∧
        ∀ (g : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k)
          (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
          (w : k) (x : extendedSpace k C M o base.1 (leftDualColours Y)),
          h.bandNet hs g θ r w x = w ^ n * h'.bandNet hs' g θ r w (L x) := by
  induction P with
  | refl =>
    exact ⟨Γ₀, j, disc, h, hs, fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl,
      fun g θ r w x => by rw [pow_zero, one_mul]; rfl⟩
  | @rebase D V E F _ M o base base₂ Y Γ hb =>
    refine ⟨Γ₀, j, disc, h.rebase hb, h.cutRim.isCutSphere_rebase hs, fun _ => Iff.rfl,
      fun _ => rfl, fun i => ?_, fun g θ r w x => ?_⟩
    · exact (hb _ (by rw [h.colour_eq i]; exact Option.some_ne_none _)).symm
    rw [pow_zero, one_mul]
    obtain ⟨y, hy⟩ := (stateNetEquiv k M o base Y r).surjective x
    show _ = (h.rebase hb).bandNet _ g θ r w (extendedRebase k o _ _ x)
    rw [← hy, ← stateNetEquiv_rebaseState r hb]
    simp only [IsBandIn.bandNet, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact (LinearMap.congr_fun (h.bandFunctional_rebaseState (h.rebase hb) hs
      (h.cutRim.isCutSphere_rebase hs) g θ hb) y).symm
  | reorient base Y ho =>
    have ho₀ := fun x hx => ho x (hsub hx)
    refine ⟨Γ₀, j, disc, h.reorient ho₀, h.cutRim.isCutSphere_reorient hs, fun _ => Iff.rfl,
      fun _ => rfl, fun _ => rfl, fun g θ r w x => ?_⟩
    rw [pow_zero, one_mul]
    exact (h.bandNet_reorient r (h.reorient ho₀) ho₀ hs (h.cutRim.isCutSphere_reorient hs)
      g θ x).symm
  | @eraseEdge D V E F D' V' E' F' _ _ M M' ι d o o' base base' Y Y' Γ Γ' hc hY hd hdΓ hΓ' =>
    obtain rfl : Y = fun f => Y' (hc.1.faceMap f) := funext hY
    have hd₀ : M.edge d ∉ Γ₀ := fun e => hdΓ (hsub e)
    obtain ⟨j', hj, h'⟩ :=
      IsBandIn.exists_erase hc hd h hd₀ (Γ' := {e | hc.1.edgeMap e ∈ Γ₀}) fun _ => Iff.rfl
    have hs' : h'.cutRim.IsCutSphere k C o' base' :=
      (h.cutRim.isCutSphere_erase_iff h'.cutRim hc
        (IsBandIn.keepsSpine hc hd hd₀ fun _ => Iff.rfl) hj).1 hs
    refine ⟨_, j', fun i => hc.1.faceMap (disc i), h', hs', fun x => ?_, hj, fun i => ?_,
      fun g θ r w x => ?_⟩
    · show hc.1.edgeMap (M'.edge x) ∈ Γ₀ ↔ _
      rw [hc.1.edgeMap_edge]
    · obtain ⟨hne, hface⟩ := IsBandIn.disc_not_new hc hd h i
      exact ((hc.2.2.2.2.2 _).resolve_left hne).symm.trans (congrArg base.1 hface)
    rw [pow_zero, one_mul]
    exact (h.bandNet_eraseEdge hc hd rfl h' hd₀ (fun _ => Iff.rfl) hj hs hs' g θ r w x).symm
  | @eraseVertex D V E F D' V' E' F' _ _ M M' ι d o o' base base' Y Y' Γ Γ' he ho hbase hY hd hd'
      hΓ' =>
    obtain rfl := (funext hY).symm
    have hd₀ : M.edge d ∉ Γ₀ := fun e => hd (hsub e)
    have hd₀' : M.edge (M.rot d) ∉ Γ₀ := fun e => hd' (hsub e)
    let Γ₀' : Set E' := {e | ∃ x, M'.edge x = e ∧ M.edge (ι x) ∈ Γ₀}
    have hΓ₀' : ∀ x, M'.edge x ∈ Γ₀' ↔ M.edge (ι x) ∈ Γ₀ := fun x => by
      refine ⟨fun ⟨x', e, hx'⟩ => ?_, fun hx => ⟨x, rfl, hx⟩⟩
      have key : M.edge (ι (M'.flip x')) = M.edge (ι x') := by
        rw [he.flip_apply x' (fun e => hd₀ (by rwa [e, M.edge_flip_eq] at hx'))
          fun e => hd₀' (by rwa [e, M.edge_flip_eq] at hx'), M.edge_flip_eq]
      rcases (M'.edge_eq_iff x' x).1 e with rfl | rfl
      exacts [hx', key ▸ hx']
    obtain ⟨j', disc', hj, hdisc, h'⟩ := h.exists_eraseVertex he ho hbase hd₀ hd₀' hΓ₀'
    have hs' : h'.cutRim.IsCutSphere k C o' base' :=
      (h.cutRim.isCutSphere_eraseVertex_iff h'.cutRim (h.keepsSpineVertex he hd₀ hd₀' hΓ₀') hj ho
        hbase hdim IsFusion.unit_end).1 hs
    refine ⟨Γ₀', j', disc', h', hs', hΓ₀', hj, fun i => ?_, fun g θ r w x => ?_⟩
    · exact (hbase _).symm.trans (congrArg base.1 (hdisc i))
    rw [pow_one]
    exact IsBandIn.bandNet_eraseVertex r he h h' ho hbase hd₀ hd₀' hΓ₀' hj hdisc hs hs' g θ x
  | @trans D V E F D₁ V₁ E₁ F₁ D' V' E' F' _ _ _ M M₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P Q
      ih ih' =>
    obtain ⟨Γ₁, j₁, disc₁, h₁, hs₁, hm₁, hj₁, hd₁, hv₁⟩ := ih h hsub hs
    have hsub' : Γ₁ ⊆ _ := fun e he => by
      obtain ⟨x, rfl⟩ := M₁.edge_surjective e
      exact (P.mem_spine x).2 (hsub ((hm₁ x).1 he))
    obtain ⟨Γ₂, j₂, disc₂, h₂, hs₂, hm₂, hj₂, hd₂, hv₂⟩ := ih' h₁ hsub' hs₁
    refine ⟨Γ₂, j₂, disc₂, h₂, hs₂, fun x => (hm₂ x).trans (hm₁ _),
      fun b => (congrArg _ (hj₂ b)).trans (hj₁ b), fun i => (congrArg _ (hd₂ i)).trans (hd₁ i),
      fun g θ r w x => ?_⟩
    rw [hv₁ g θ r w x, hv₂ g θ r w, pow_add, mul_assoc]
    rfl

/-- **The moves carry fixed graphs to fixed graphs.** -/
theorem mapsTo_fixedNets
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) :
    Set.MapsTo L (fixedNets k M o base.1 (leftDualColours Y))
      (fixedNets k M' o' base'.1 (leftDualColours Y')) := by
  induction P with
  | refl => exact fun x hx => hx
  | @rebase D V E F _ M o base base₂ Y Γ hb =>
    exact fun x hx => extendedRebase_mem_fixedNets k _ _ hx
  | @reorient D V E F _ M o o₂ base Y Γ ho =>
    intro x hx
    exact (map_fixedNets_of_equiv k _ (Equiv.refl V) fun p X =>
      extendedReorient_comp_extendedLoops k o o₂ base.1 (leftDualColours Y) (loopAt p X)).le
        ⟨x, hx, rfl⟩
  | @eraseEdge D V E F D' V' E' F' _ _ M M' ι d o o' base base' Y Y' Γ Γ' hc hY hd =>
    obtain rfl : Y = fun f => Y' (hc.1.faceMap f) := funext hY
    intro x hx
    have e := LinearMap.congr_fun (extendedPrecomp_id (k := k) (M := M) (o := o) (base := base.1)
      (Y := leftDualColours fun f => Y' (hc.1.faceMap f))) x
    exact extendedEraseEdgeNet_mem_fixedNets k hc _ (e.symm ▸ hx)
  | @eraseVertex D V E F D' V' E' F' _ _ M M' ι d o o' base base' Y Y' Γ Γ' he ho hbase hY =>
    obtain rfl := (funext hY).symm
    exact fun x hx => extendedEraseVertexNet_mem_fixedNets (k := k) he ho hbase _ hdim base'.2 hx
  | trans P Q ih ih' => exact ih'.comp ih

end BandMoves

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {A : Set F} {Γ : Set E}

open Classical in
omit [IsSpherical C] [IsAlgClosed k] [IsFusion k C] in
/-- **Forward moves away from a spine are band moves** at all colours of the discs. -/
theorem ReducesTo.exists_bandMoves {Φ : F → F'} {A' : Set F'} {Γ' : Set E'}
    (h : ReducesTo M A Γ M' ι Φ A' Γ') (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))
    (hY : ∀ f, Y f = none ↔ f ∈ A) :
    ∃ (o' : Orientation M') (base' : {b : F' → D' // ∀ f, M'.face (b f) = f})
      (Y' : F' → Option (Center C)) (n : ℕ)
      (L : extendedSpace k C M o base.1 (leftDualColours Y) →ₗ[k]
        extendedSpace k C M' o' base'.1 (leftDualColours Y')),
      BandMoves k C M o base Y Γ M' o' base' Y' Γ' ι n L ∧
        (∀ f, Y' f = none ↔ f ∈ A') ∧ ∀ f, Y' (Φ f) = Y f := by
  induction h with
  | refl => exact ⟨o, base, Y, 0, LinearMap.id, .refl M o base Y Γ, hY, fun _ => rfl⟩
  | @eraseEdge D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ _ _ M₁ M₂ ι₁ Φ₁ A₁ Γ₁ ι₂ d A₂ Γ₂ h₁ he hk ih =>
    obtain ⟨o₁, base₁, Y₁, n₁, L₁, hR, hA₁, hΦ⟩ := ih
    let b : F₁ → D₁ := Function.update (Function.update base₁.1 (M₁.face d) d)
      (M₁.face (M₁.flip d)) (M₁.flip d)
    have hbf : ∀ f, M₁.face (b f) = f := fun f => by
      by_cases e₂ : f = M₁.face (M₁.flip d)
      · simp [b, e₂]
      · by_cases e₁ : f = M₁.face d
        · simp [b, e₁, he.face_ne]
        · simp [b, e₁, e₂, base₁.2]
    have hface : M₁.face (M₁.flip d) ∈ A₁ := by
      have e : he.faceMap (M₁.face d) = he.faceMap (M₁.face (M₁.flip d)) :=
        (he.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
      exact (hk.mem_cells _).1 (e ▸ (hk.mem_cells _).2 hk.face_erased)
    have hb₁ : ∀ f, Y₁ f ≠ none → base₁.1 f = (⟨b, hbf⟩ : {b : F₁ → D₁ //
        ∀ f, M₁.face (b f) = f}).1 f := fun f hf => by
      have hf' : f ∉ A₁ := mt (hA₁ f).2 hf
      have e₁ : f ≠ M₁.face d := fun e => hf' (e ▸ hk.face_erased)
      have e₂ : f ≠ M₁.face (M₁.flip d) := fun e => hf' (e ▸ hface)
      simp [b, e₁, e₂]
    obtain ⟨b₂, hc⟩ := exists_eraseCompatible he o₁ hbf
      (by simp [b, he.face_ne]) (by simp [b])
    let Y₂ : F₂ → Option (Center C) := fun f => Y₁ (M₁.face (ι₂ (b₂ f)))
    have hψ : ∀ f, he.faceMap (M₁.face (ι₂ (b₂ f))) = f := fun f => hc.faceMap_face_base' f
    have hA₂ : ∀ f, Y₂ f = none ↔ f ∈ A₂ := fun f => by
      rw [← hψ f, hk.mem_cells, hψ, ← hA₁]
    have hY₂ : ∀ f, Y₁ f = Y₂ (hc.1.faceMap f) := fun f => by
      by_cases hf : f ∈ A₁
      · rw [(hA₁ f).2 hf, (hA₂ _).2 ((hk.mem_cells f).2 hf)]
      · exact congrArg Y₁ (((he.faceMap_eq_iff _ _).1 (hψ (he.faceMap f))).resolve_right fun k₂ =>
          hf (k₂.2.elim (fun e => e ▸ hk.face_erased) fun e => e ▸ hface)).symm
    have hd : Y₂ (hc.1.faceMap (M₁.face d)) = none :=
      (hA₂ _).2 ((hk.mem_cells _).2 hk.face_erased)
    have hE := BandMoves.eraseEdge (k := k) (base := ⟨b, hbf⟩) (base' := ⟨b₂, hc.2.2.2.2.1⟩)
      hc hY₂ hd hk.edge_notMem fun e => hk.mem_spine e
    have hB := BandMoves.rebase (k := k) o₁ Γ₁ hb₁
    exact ⟨restrictOrientation he o₁, ⟨b₂, hc.2.2.2.2.1⟩, Y₂, n₁ + (0 + 0), _,
      hR.trans (hB.trans hE), hA₂, fun f => (hY₂ _).symm.trans (hΦ f)⟩
  | @eraseVertex D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ _ _ M₁ M₂ ι₁ Φ₁ A₁ Γ₁ ι₂ d A₂ Γ₂ h₁ he hk ih =>
    obtain ⟨o₁, base₁, Y₁, n₁, L₁, hR, hA₁, hΦ⟩ := ih
    obtain ⟨o₂, o', b, base', ho₂, hb₁, ho', hb'⟩ := exists_orientation_eraseVertex he o₁ base₁
      hk.edge_rot_notMem hk.face_mem hk.face_rot_mem
    let Y₂ : F₂ → Option (Center C) := fun f => Y₁ (M₁.face (ι₂ (base'.1 f)))
    have hψ : ∀ f, M₁.face (ι₂ (base'.1 f)) = he.faceEquiv f := fun f => by
      rw [← he.faceEquiv_face, base'.2]
    have hV := BandMoves.eraseVertex (k := k) (Y' := Y₂) he ho' hb' (fun _ => rfl) hk.edge_notMem
      hk.edge_rot_notMem hk.edge_mem_iff
    have hB := BandMoves.rebase (k := k) o₂ Γ₁ fun f hf => hb₁ f (mt (hA₁ f).2 hf)
    have hO := BandMoves.reorient (k := k) base₁ Y₁ ho₂
    refine ⟨o', base', Y₂, n₁ + (0 + (0 + 1)), _, hR.trans (hO.trans (hB.trans hV)),
      fun f => ?_, fun f => ?_⟩
    · rw [hA₁, ← hk.face_mem_iff, base'.2]
    · show Y₁ _ = _
      rw [hψ, Function.comp_apply, Equiv.apply_symm_apply]
      exact hΦ f

end ShortProofs.TuraevViroExtended
