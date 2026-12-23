/-
Identifications of fixed coloured graphs through which the functionals of bands pass.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandInvariance
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandVertexErase
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.MergedNets

/-!
# Identifications that read bands

The moves of cell decompositions away from a spine identify the fixed coloured graphs naturally in
the colours of the discs, and the functional of every band whose spine lies in the given one
passes through them, up to the weight of the erased vertices.

## Main definitions

* `ReadsBands`: the relation.

## Main results

* `ReadsBands.refl`, `ReadsBands.trans`: it composes.
* `readsBands_rebase`, `readsBands_reorient`, `readsBands_eraseEdge`, `readsBands_eraseVertex`:
  the moves.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision

/-- The left duals have no colour exactly where the colours have none. -/
theorem leftDualColours_eq_none_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] {F : Type t} {A : Set F} {Y : F → Option (Center C)}
    (hY : ∀ f, Y f = none ↔ f ∈ A) (f : F) : leftDualColours Y f = none ↔ f ∈ A :=
  Option.map_eq_none_iff.trans (hY f)

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The fixed coloured graphs of two decompositions are identified naturally in the colours of
the discs, and every band with its spine in `Γ` goes to one of the same shape with the same
functional, up to the weights of `n` vertices; `ι` is the dart and `ψ` the cell below. -/
def ReadsBands {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
    (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (A : Set F) (Γ : Set E)
    (M' : CombinatorialMapB D' V' E' F') (o' : Orientation M')
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) (ι : D' → D) (ψ : F' → F) (n : ℕ) : Prop :=
  ∃ T : ∀ Z : F → Option (Center C), (∀ f, Z f = none ↔ f ∈ A) →
      fixedNets k M o base.1 Z ≃ₗ[k] fixedNets k M' o' base'.1 fun f' => Z (ψ f'),
    (∀ (Z₁ Z₂ : F → Option (Center C)) (h₁ : ∀ f, Z₁ f = none ↔ f ∈ A)
      (h₂ : ∀ f, Z₂ f = none ↔ f ∈ A) (g : ∀ f, discSource (Z₂ f) ⟶ discSource (Z₁ f))
      (hg : ∀ f, IsDiscHom (Z₂ f) (Z₁ f) (g f)),
      (∀ f (e₁ : Z₁ f = none) (e₂ : Z₂ f = none),
        g f = eqToHom (congrArg discSource (e₂.trans e₁.symm))) →
      ∀ x : fixedNets k M o base.1 Z₁,
        (T Z₂ h₂ ⟨extendedPrecomp g x.1, extendedPrecomp_mem_fixedNets k hg x.2⟩).1 =
          extendedPrecomp (fun f' => g (ψ f')) (T Z₁ h₁ x).1) ∧
    ∀ (Y : F → Option (Center C)) (hY : ∀ f, Y f = none ↔ f ∈ A) {Rm : Type t} [Finite Rm]
      {κ : Type t} [Fintype κ] (S : BandShape C Rm κ) (Γ₀ : Set E) (j : Rm → D) (disc : κ → F)
      (h : IsBandIn S M o base Y Γ₀ j disc), Γ₀ ⊆ Γ → ∀ hs : h.cutRim.IsCutSphere k C o base,
      ∃ (Γ₀' : Set E') (j' : Rm → D') (disc' : κ → F')
        (h' : IsBandIn S M' o' base' (fun f' => Y (ψ f')) Γ₀' j' disc')
        (hs' : h'.cutRim.IsCutSphere k C o' base'),
        (∀ x, M'.edge x ∈ Γ₀' ↔ M.edge (ι x) ∈ Γ₀) ∧ (∀ b, ι (j' b) = j b) ∧
          (∀ i, ψ (disc' i) = disc i) ∧
          ∀ (g : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q)
            (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k)
            (r : {r : SimpleClass C → k //
              ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
            (w : k) (x : fixedNets k M o base.1 (leftDualColours Y)),
            h.bandNet hs g θ r w x.1 = w ^ n * h'.bandNet hs' g θ r w
              (T (leftDualColours Y) (leftDualColours_eq_none_iff hY) x).1

variable {k C} {D V E F D' V' E' F' D'' V'' E'' F'' : Type t} [Finite D] [Finite D'] [Finite D'']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M'' : CombinatorialMapB D'' V'' E'' F''} {o : Orientation M} {o' : Orientation M'}
  {o'' : Orientation M''} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {base'' : {b : F'' → D'' // ∀ f, M''.face (b f) = f}} {A : Set F} {Γ : Set E}

omit [IsSpherical C] in
/-- Identifications that read bands compose. -/
theorem ReadsBands.trans {ι : D' → D} {ψ : F' → F} {n : ℕ} {A' : Set F'} {Γ' : Set E'}
    {ι' : D'' → D'} {ψ' : F'' → F'} {n' : ℕ}
    (h₁ : ReadsBands k C M o base A Γ M' o' base' ι ψ n)
    (hA : ∀ f, f ∈ A' ↔ ψ f ∈ A) (hΓ : ∀ x, M'.edge x ∈ Γ' ↔ M.edge (ι x) ∈ Γ)
    (h₂ : ReadsBands k C M' o' base' A' Γ' M'' o'' base'' ι' ψ' n') :
    ReadsBands k C M o base A Γ M'' o'' base'' (ι ∘ ι') (ψ ∘ ψ') (n + n') := by
  obtain ⟨T, hT, hTb⟩ := h₁
  obtain ⟨T', hT', hTb'⟩ := h₂
  refine ⟨fun Z hZ => (T Z hZ).trans (T' (fun f' => Z (ψ f')) fun f' =>
    (hZ (ψ f')).trans (hA f').symm), fun Z₁ Z₂ e₁ e₂ g hg hS x => ?_, ?_⟩
  · exact (congrArg (fun y => (T' _ fun f' => (e₂ (ψ f')).trans (hA f').symm) y |>.1)
      (Subtype.ext (hT Z₁ Z₂ e₁ e₂ g hg hS x))).trans
      (hT' _ _ (fun f' => (e₁ (ψ f')).trans (hA f').symm)
        (fun f' => (e₂ (ψ f')).trans (hA f').symm) (fun f' => g (ψ f'))
        (fun f' => hg (ψ f')) (fun f' => hS (ψ f')) (T Z₁ e₁ x))
  intro Y hY Rm _ κ _ S Γ₀ j disc h hsub hs
  obtain ⟨Γ₁, j₁, disc₁, h', hs₁, hm₁, hj₁, hd₁, hv₁⟩ := hTb Y hY S Γ₀ j disc h hsub hs
  have hsub' : Γ₁ ⊆ Γ' := fun e he => by
    obtain ⟨x, rfl⟩ := M'.edge_surjective e
    exact (hΓ x).2 (hsub ((hm₁ x).1 he))
  obtain ⟨Γ₂, j₂, disc₂, h'', hs₂, hm₂, hj₂, hd₂, hv₂⟩ :=
    hTb' _ (fun f' => (hY (ψ f')).trans (hA f').symm) S Γ₁ j₁ disc₁ h' hsub' hs₁
  refine ⟨Γ₂, j₂, disc₂, h'', hs₂, fun x => (hm₂ x).trans (hm₁ _),
    fun b => (congrArg ι (hj₂ b)).trans (hj₁ b), fun i => (congrArg ψ (hd₂ i)).trans (hd₁ i),
    fun g θ r w x => ?_⟩
  rw [hv₁ g θ r w x, hv₂ g θ r w, pow_add, mul_assoc]
  rfl

omit [IsSpherical C] in
/-- Other first sides of the ordinary 2-cells. -/
theorem readsBands_rebase {base₂ : {b : F → D // ∀ f, M.face (b f) = f}}
    (hb : ∀ f, f ∉ A → base.1 f = base₂.1 f) :
    ReadsBands k C M o base A Γ M o base₂ id id 0 := by
  have hY : ∀ {Z : F → Option (Center C)}, (∀ f, Z f = none ↔ f ∈ A) →
      ∀ f, Z f ≠ none → base.1 f = base₂.1 f := fun hZ f hf => hb f (mt (hZ f).2 hf)
  refine ⟨fun Z hZ => ((extendedRebase k o (fun f => (base.2 f).trans (base₂.2 f).symm)
      (hY hZ)).submoduleMap _).trans (LinearEquiv.ofEq _ _
        (map_fixedNets_of_equiv k _ (Equiv.refl V) fun p X =>
          TuraevViro.Excision.extendedRebase_comp_loops k o _ _ (loopAt p X))),
    fun Z₁ Z₂ h₁ h₂ g _ hg x => ?_, ?_⟩
  · exact LinearMap.congr_fun (extendedRebase_comp_extendedPrecomp k
      (fun f => (base.2 f).trans (base₂.2 f).symm) _ _ g hg
      fun f => (h₁ f).trans (h₂ f).symm) x.1
  intro Y hY' Rm _ κ _ S Γ₀ j disc h _ hs
  refine ⟨Γ₀, j, disc, h.rebase (hY hY'), h.cutRim.isCutSphere_rebase hs, fun _ => Iff.rfl,
    fun _ => rfl, fun _ => rfl, fun g θ r w x => ?_⟩
  rw [pow_zero, one_mul]
  obtain ⟨y, hy⟩ := (stateNetEquiv k M o base Y r).surjective x.1
  show h.bandNet hs g θ r w x.1 = (h.rebase (hY hY')).bandNet _ g θ r w
    (extendedRebase k o (fun f => (base.2 f).trans (base₂.2 f).symm)
      (base_eq_of_leftDualColours_ne_none Y (hY hY')) x.1)
  rw [← hy, ← stateNetEquiv_rebaseState r (hY hY')]
  simp only [IsBandIn.bandNet, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact (LinearMap.congr_fun (h.bandFunctional_rebaseState (h.rebase (hY hY')) hs
    (h.cutRim.isCutSphere_rebase hs) g θ (hY hY')) y).symm

omit [IsSpherical C] in
/-- Nothing is done. -/
theorem ReadsBands.refl : ReadsBands k C M o base A Γ M o base id id 0 :=
  readsBands_rebase fun _ _ => rfl

omit [IsSpherical C] in
/-- Orientations that agree on the spine. -/
theorem readsBands_reorient {o₂ : Orientation M}
    (ho : ∀ x, M.edge x ∈ Γ → o.1 x = o₂.1 x) :
    ReadsBands k C M o base A Γ M o₂ base id id 0 := by
  refine ⟨fun Z _ => ((extendedReorient k M o o₂ base.1 Z).submoduleMap _).trans
    (LinearEquiv.ofEq _ _ (map_fixedNets_of_equiv k _ (Equiv.refl V) fun p X =>
      extendedReorient_comp_extendedLoops k o o₂ base.1 Z (loopAt p X))),
    fun Z₁ Z₂ _ _ g _ _ x => ?_, ?_⟩
  · exact LinearMap.congr_fun (extendedReorient_comp_extendedPrecomp k g) x.1
  intro Y hY Rm _ κ _ S Γ₀ j disc h hsub hs
  have ho₀ : ∀ x, M.edge x ∈ Γ₀ → o.1 x = o₂.1 x := fun x hx => ho x (hsub hx)
  refine ⟨Γ₀, j, disc, h.reorient ho₀, h.cutRim.isCutSphere_reorient hs, fun _ => Iff.rfl,
    fun _ => rfl, fun _ => rfl, fun g θ r w x => ?_⟩
  rw [pow_zero, one_mul]
  exact (h.bandNet_reorient r (h.reorient ho₀) ho₀ hs (h.cutRim.isCutSphere_reorient hs)
    g θ x.1).symm

variable {ι : D' → D} {d : D}

omit [IsSpherical C] in
/-- The functional of a band through the erasure of an edge, with the colours in any form. -/
theorem IsBandIn.bandNet_eraseEdge (hc : EraseCompatible M M' ι d o o' base.1 base'.1)
    {Y' : F' → Option (Center C)} (hY' : Y' (hc.1.faceMap (M.face d)) = none)
    {Y : F → Option (Center C)} (e : Y = fun f => Y' (hc.1.faceMap f)) {Rm : Type t} [Finite Rm]
    {κ : Type*} [Fintype κ] {S : BandShape C Rm κ} {Γ₀ : Set E} {Γ₀' : Set E'} {j : Rm → D}
    {j' : Rm → D'} {disc : κ → F} (h : IsBandIn S M o base Y Γ₀ j disc)
    (h' : IsBandIn S M' o' base' Y' Γ₀' j' fun i => hc.1.faceMap (disc i))
    (hd : M.edge d ∉ Γ₀) (hΓ' : ∀ e, e ∈ Γ₀' ↔ hc.1.edgeMap e ∈ Γ₀) (hj : ∀ b, ι (j' b) = j b)
    (hs : h.cutRim.IsCutSphere k C o base) (hs' : h'.cutRim.IsCutSphere k C o' base')
    (g : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (w : k)
    (x : extendedSpace k C M o base.1 (leftDualColours Y)) :
    h'.bandNet hs' g θ r w (extendedEraseEdgeNet k hc (leftDualColours_faceMap_face hc Y' hY')
        (extendedPrecomp (fun f => eqToHom (congrArg discSource
          (congrArg (fun Z => leftDualColours Z f) e).symm)) x)) =
      h.bandNet hs g θ r w x := by
  subst e
  obtain ⟨y, rfl⟩ := (stateNetEquiv k M o base (fun f => Y' (hc.1.faceMap f)) r).surjective x
  refine (congrArg (fun z => h'.bandNet hs' g θ r w (extendedEraseEdgeNet k hc _ z))
    (LinearMap.congr_fun extendedPrecomp_id _)).trans ?_
  refine (congrArg (h'.bandNet hs' g θ r w)
    (stateNetEquiv_eraseEdgeState r hc Y' hY' y).symm).trans ?_
  simp only [IsBandIn.bandNet, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun (IsBandIn.bandFunctional_eraseEdgeState hc hY' h hd hΓ' h' hj hs hs'
    g θ) y

omit [IsSpherical C] in
/-- The erasure of an edge off the spine between ordinary 2-cells. -/
theorem readsBands_eraseEdge (hc : EraseCompatible M M' ι d o o' base.1 base'.1)
    (hd : M.edge d ∉ Γ) (h₁ : M.face d ∈ A) (h₂ : M.face (M.flip d) ∈ A)
    {ψ : F' → F} (hψ : ∀ f', hc.1.faceMap (ψ f') = f') :
    ReadsBands k C M o base A Γ M' o' base' ι ψ 0 := by
  have hoff : ∀ f, f ∉ A → ψ (hc.1.faceMap f) = f := fun f hf =>
    ((hc.1.faceMap_eq_iff _ _).1 (hψ (hc.1.faceMap f))).resolve_right fun h =>
      hf (h.2.elim (fun e => e ▸ h₁) fun e => e ▸ h₂)
  have hmem : ∀ f, f ∈ A → ψ (hc.1.faceMap f) ∈ A := fun f hf => by
    rcases (hc.1.faceMap_eq_iff _ _).1 (hψ (hc.1.faceMap f)) with e | ⟨e | e, -⟩ <;> rw [e]
    exacts [hf, h₁, h₂]
  have hcast : ∀ Z : F → Option (Center C), (∀ f, Z f = none ↔ f ∈ A) →
      Z = fun f => Z (ψ (hc.1.faceMap f)) := fun Z hZ => funext fun f => by
    by_cases hf : f ∈ A
    · rw [(hZ f).2 hf, (hZ _).2 (hmem f hf)]
    · rw [hoff f hf]
  have hnone : ∀ Z : F → Option (Center C), (∀ f, Z f = none ↔ f ∈ A) →
      Z (ψ (hc.1.faceMap (M.face d))) = none := fun Z hZ => (hZ _).2 (hmem _ h₁)
  refine ⟨fun Z hZ => (castNets (hcast Z hZ)).trans
    (((eraseEdgeNetEquiv k hc (Y' := fun f' => Z (ψ f')) (hnone Z hZ)).submoduleMap _).trans
      (LinearEquiv.ofEq _ _ (map_fixedNets_of_equiv k _ hc.1.vertEquiv fun p X => ?_))),
    fun Z₁ Z₂ e₁ e₂ g hg hS x => ?_, ?_⟩
  · refine (eraseEdgeNetEquiv_comp_loops k hc (hnone Z hZ) (loopAt (hc.1.vertEquiv p) X)).trans ?_
    congr 2
    funext v
    by_cases hv : v = p
    · subst hv
      rw [loopAt_of_eq rfl, loopAt_of_eq rfl]
    · rw [loopAt_of_ne (fun h => hv (hc.1.vertEquiv.injective h)), loopAt_of_ne hv]
  · show extendedEraseEdgeNet k hc _ (castNets _ _).1 =
      extendedPrecomp _ (extendedEraseEdgeNet k hc _ (castNets _ _).1)
    rw [coe_castNets, coe_castNets]
    refine Eq.trans ?_ (LinearMap.congr_fun (extendedEraseEdgeNet_comp_extendedPrecomp k hc
      (hnone Z₁ e₁) (hnone Z₂ e₂) (fun f' => g (ψ f')) fun f' => hS (ψ f')) _)
    refine congrArg (extendedEraseEdgeNet k hc _) ?_
    refine (LinearMap.congr_fun (extendedPrecomp_comp _ g) x.1).trans
      ((congrArg (fun m => extendedPrecomp m x.1) (funext fun f => ?_)).trans
        (LinearMap.congr_fun (extendedPrecomp_comp _ _) x.1).symm)
    by_cases hf : f ∈ A
    · rw [hS f ((e₁ f).2 hf) ((e₂ f).2 hf),
        hS _ ((e₁ _).2 (hmem f hf)) ((e₂ _).2 (hmem f hf)), eqToHom_trans, eqToHom_trans]
    · have key : ∀ {a b : F} (e : a = b) (q₁ : discSource (Z₁ a) = discSource (Z₁ b))
          (q₂ : discSource (Z₂ a) = discSource (Z₂ b)),
          eqToHom q₂ ≫ g b = g a ≫ eqToHom q₁ := by
        intro a b e q₁ q₂
        subst e
        simp
      exact key (hoff f hf) _ _
  intro Y hY Rm _ κ _ S Γ₀ j disc h hsub hs
  have hd₀ : M.edge d ∉ Γ₀ := fun e => hd (hsub e)
  have hY' : Y (ψ (hc.1.faceMap (M.face d))) = none := hnone Y hY
  let Γ₀' : Set E' := {e | hc.1.edgeMap e ∈ Γ₀}
  have h₀ : IsBandIn S M o base (fun f => Y (ψ (hc.1.faceMap f))) Γ₀ j disc :=
    hcast Y hY ▸ h
  obtain ⟨j', hj, h'⟩ :=
    IsBandIn.exists_erase (Y := fun f' => Y (ψ f')) hc hY' h₀ hd₀ (Γ' := Γ₀') fun _ => Iff.rfl
  have hs₀ : h₀.cutRim.IsCutSphere k C o base := by
    have key : ∀ {Y₂ : F → Option (Center C)} (e : Y = Y₂)
        (h₂ : IsBandIn S M o base Y₂ Γ₀ j disc), h₂.cutRim.IsCutSphere k C o base := by
      intro Y₂ e h₂
      subst e
      exact hs
    exact key (hcast Y hY) h₀
  have hs' : h'.cutRim.IsCutSphere k C o' base' :=
    (h₀.cutRim.isCutSphere_erase_iff h'.cutRim hc
      (IsBandIn.keepsSpine (Y := fun f' => Y (ψ f')) hc hY' hd₀ fun _ => Iff.rfl) hj).1 hs₀
  refine ⟨Γ₀', j', fun i => hc.1.faceMap (disc i), h', hs', fun x => ?_, hj, fun i => ?_,
    fun g θ r w x => ?_⟩
  · show hc.1.edgeMap (M'.edge x) ∈ Γ₀ ↔ _
    rw [hc.1.edgeMap_edge]
  · exact hoff _ fun hA => Option.some_ne_none _ ((h.colour_eq i).symm.trans ((hY _).2 hA))
  rw [pow_zero, one_mul]
  refine Eq.trans ?_ (congrArg (fun z => h'.bandNet hs' g θ r w (extendedEraseEdgeNet k hc
    (leftDualColours_faceMap_face hc (fun f' => Y (ψ f')) hY') z)) (coe_castNets _ x).symm)
  exact (h.bandNet_eraseEdge hc (Y' := fun f' => Y (ψ f')) hY' (hcast Y hY) h' hd₀
    (fun _ => Iff.rfl) hj hs hs' g θ r w x.1).symm

/-- The erasure of a vertex of valency two off the spine. -/
theorem readsBands_eraseVertex
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (he : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f))
    (hd : M.edge d ∉ Γ) (hd' : M.edge (M.rot d) ∉ Γ) :
    ReadsBands k C M o base A Γ M' o' base' ι (fun f' => M.face (ι (base'.1 f'))) 1 := by
  obtain ⟨T, hTv, hT⟩ := exists_eraseVertex_fixedNets k he ho hbase base'.2 hdim base.2
  refine ⟨fun Z _ => T Z, fun Z₁ Z₂ _ _ g hg _ x => hT Z₁ Z₂ g hg x, ?_⟩
  intro Y hY Rm _ κ _ S Γ₀ j disc h hsub hs
  have hd₀ : M.edge d ∉ Γ₀ := fun e => hd (hsub e)
  have hd₀' : M.edge (M.rot d) ∉ Γ₀ := fun e => hd' (hsub e)
  let Γ₀' : Set E' := {e | ∃ x, M'.edge x = e ∧ M.edge (ι x) ∈ Γ₀}
  have hΓ' : ∀ x, M'.edge x ∈ Γ₀' ↔ M.edge (ι x) ∈ Γ₀ := fun x => by
    refine ⟨fun ⟨x', e, hx'⟩ => ?_, fun hx => ⟨x, rfl, hx⟩⟩
    have key : M.edge (ι (M'.flip x')) = M.edge (ι x') := by
      rw [he.flip_apply x' (fun e => hd₀ (by rwa [e, M.edge_flip_eq] at hx'))
        fun e => hd₀' (by rwa [e, M.edge_flip_eq] at hx'), M.edge_flip_eq]
    rcases (M'.edge_eq_iff x' x).1 e with rfl | rfl
    exacts [hx', key ▸ hx']
  obtain ⟨j', disc', hj, hdisc, h'⟩ := h.exists_eraseVertex he ho hbase hd₀ hd₀' hΓ'
  have hs' : h'.cutRim.IsCutSphere k C o' base' :=
    (h.cutRim.isCutSphere_eraseVertex_iff h'.cutRim (h.keepsSpineVertex he hd₀ hd₀' hΓ') hj ho
      hbase hdim IsFusion.unit_end).1 hs
  refine ⟨Γ₀', j', disc', h', hs', hΓ', hj, hdisc, fun g θ r w x => ?_⟩
  rw [pow_one]
  exact (IsBandIn.bandNet_eraseVertex r he h h' ho hbase hd₀ hd₀' hΓ' hj hdisc hs hs' g θ
    x.1).trans (congrArg (fun z => w * h'.bandNet hs' g θ r w z) (hTv _ x).symm)

end ShortProofs.TuraevViroExtended
