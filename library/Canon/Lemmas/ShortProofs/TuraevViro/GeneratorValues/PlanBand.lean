/-
The functional of a band through the merging of 2-cells inside it.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandErasure
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandInvariance

/-!
# A band through a merge plan

A plan merges 2-cells inside a band by erasing edges off its spine.  The decomposition with the
2-cells merged has a band of the same shape, and the isomorphism of the states that merges the
vertices as the plan says carries the functional of the one band to that of the other.

## Main definitions

* `MergeReadsBand`: the property, for one decomposition with the 2-cells merged.

## Main results

* `exists_band_merged`: **it holds for every plan with an edge erased.**
-/

universe w v u t s

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision
open scoped TensorProduct

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {α : Type t} {J : Type s} {word : J → List α} {L : List α}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Y : F → Option (Center C)} {emb : α → D} {cell : J → F}
  {Rm : Type t} [Finite Rm] {κ : Type*} [Fintype κ] {S : BandShape C Rm κ} {Γ : Set E}
  {j : Rm → D} {disc : κ → F}

/-- On `M'`, where the plan is carried out, there is a band below the given one to whose
functional the merging of the vertices carries the functional of that one. -/
def MergeReadsBand (r : {r : SimpleClass C → k //
      ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (hband : IsBandIn S M o base Y Γ j disc) (hs : hband.cutRim.IsCutSphere k C o base)
    {P : MergePlan word L} (hP : P.IsBand M base.1 emb cell) {M' : CombinatorialMapB D' V' E' F'}
    {base' : F' → D'} {ι : D' → D} {f₀ : F'} {keep : F' → F} {em : E' → E}
    (h : P.IsMerged M base.1 emb cell M' base' ι f₀ keep em) : Prop :=
  ∀ (o' : Orientation M') (ho : ∀ x, o'.1 x = o.1 (ι x)) (Y' : F' → Option (Center C))
    (hY₀ : Y' f₀ = none) (hYk : ∀ f, f ≠ f₀ → Y' f = Y (keep f)),
    ∃ (Γ' : Set E') (j' : Rm → D') (disc' : κ → F')
      (h' : IsBandIn S M' o' ⟨base', h.face_base⟩ Y' Γ' j' disc')
      (hs' : h'.cutRim.IsCutSphere k C o' ⟨base', h.face_base⟩),
      (∀ e, e ∈ Γ' ↔ em e ∈ Γ) ∧ (∀ b, ι (j' b) = j b) ∧ (∀ i, keep (disc' i) = disc i) ∧
        ∃ T : extendedStateSpace k C M o base Y ≃ₗ[k]
            extendedStateSpace k C M' o' ⟨base', h.face_base⟩ Y',
          (∀ (l : E → SimpleClass C)
            (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)),
            T (discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ)) =
              (P.spokes.map fun p => r.1 (l (M.edge (emb p.1)))).prod •
                discLabelIncl k M' o' ⟨base', h.face_base⟩ Y' (fun e => l (em e))
                  (PiTensorProduct.tprod k
                    (MergePlan.mergedVertices ho hP h Y hY₀ hYk (fun e => (l e).out) ψ))) ∧
          ∀ g θ w, (h'.bandFunctional hs' g θ r.1 w).comp T.toLinearMap =
            hband.bandFunctional hs g θ r.1 w

variable {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}}
  {hband : IsBandIn S M o base Y Γ j disc} {hs : hband.cutRim.IsCutSphere k C o base}

omit [IsSpherical C] in
/-- Reading the merged 2-cell from another side. -/
theorem MergeReadsBand.turn {L₁ L₂ : List α} {P : MergePlan word (L₁ ++ L₂)}
    (hQ : (P.turn L₁ L₂).IsBand M base.1 emb cell) {M' : CombinatorialMapB D' V' E' F'}
    {b b' : F' → D'} {ι : D' → D} {f₀ : F'} {keep : F' → F} {em : E' → E}
    (h' : P.IsMerged M base.1 emb cell M' b ι f₀ keep em)
    (h : (P.turn L₁ L₂).IsMerged M base.1 emb cell M' b' ι f₀ keep em)
    (hb : ∀ f, f ≠ f₀ → b f = b' f) (H : MergeReadsBand r hband hs hQ.of_turn h') :
    MergeReadsBand r hband hs hQ h := by
  intro o' ho Y' hY₀ hYk
  obtain ⟨Γ', j', disc', h₁, hs₁, hΓ', hj, hdisc, T, hT, hval⟩ := H o' ho Y' hY₀ hYk
  have hY' : ∀ f, Y' f ≠ none → (⟨b, h'.face_base⟩ :
      {b : F' → D' // ∀ f, M'.face (b f) = f}).1 f = (⟨b', h.face_base⟩ :
      {b : F' → D' // ∀ f, M'.face (b f) = f}).1 f := fun f hf => hb f fun e => hf (e ▸ hY₀)
  refine ⟨Γ', j', disc', h₁.rebase hY', h₁.cutRim.isCutSphere_rebase hs₁, hΓ', hj, hdisc,
    T.trans (rebaseState k o' Y' hY' r), fun l ψ => ?_, fun g θ w => ?_⟩
  · rw [LinearEquiv.trans_apply, hT, map_smul, rebaseState_tprod]
    congr 3
    funext f
    exact MergePlan.mergedVertices_turn hQ h' h ho hY₀ hYk (fun f hf => hb f fun e => hf (e ▸ hY₀))
      hb (fun e => (l e).out) ψ f
  · rw [LinearEquiv.coe_trans, ← LinearMap.comp_assoc,
      h₁.bandFunctional_rebaseState (h₁.rebase hY') hs₁ (h₁.cutRim.isCutSphere_rebase hs₁) g θ hY']
    exact hval g θ w

omit [IsSpherical C] in
/-- Merging one more 2-cell. -/
theorem MergeReadsBand.merge {a : α} {i : J} {R₁ R₂ : List α} {b : α}
    {hw : word i = R₁ ++ b :: R₂} {P : MergePlan word (a :: L)}
    (hP : (MergePlan.merge i R₁ b R₂ hw P).IsBand M base.1 emb cell)
    {D₁ V₁ E₁ F₁ : Type t} [Finite D₁] {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
    {base₁ : F₁ → D₁} {ι₁ : D₁ → D} {f₁ : F₁} {keep₁ : F₁ → F} {em₁ : E₁ → E}
    (h₁ : P.IsMerged M base.1 emb cell M₁ base₁ ι₁ f₁ keep₁ em₁)
    (hv₁ : ∀ x y, M₁.vert x = M₁.vert y ↔ M.vert (ι₁ x) = M.vert (ι₁ y))
    (hY : ∀ i' ∈ (MergePlan.merge i R₁ b R₂ hw P).faces, Y (cell i') = none)
    (hΓ : ∀ p ∈ (MergePlan.merge i R₁ b R₂ hw P).spokes, M.edge (emb p.1) ∉ Γ)
    {M' : CombinatorialMapB D' V' E' F'} {base' : F' → D'} {ι : D' → D} {f₀ : F'}
    {keep : F' → F} {em : E' → E}
    (h : (MergePlan.merge i R₁ b R₂ hw P).IsMerged M base.1 emb cell M' base' ι f₀ keep em)
    (H : MergeReadsBand r hband hs hP.of_merge h₁) : MergeReadsBand r hband hs hP h := by
  intro o' ho Y' hY₀ hYk
  let o₁ : Orientation M₁ :=
    ⟨fun x => o.1 (ι₁ x), fun x => (congrArg o.1 (h₁.flip_apply x)).trans (o.2 _)⟩
  obtain ⟨ι₂, base₂, hc, hι₂, hb₂, hnew, hold, hkeep⟩ :=
    h₁.exists_eraseCompatible base.2 hP hv₁ h (o := o) (o₁ := o₁) (o' := o') (fun _ => rfl) ho
  obtain ⟨ha, -, -, hk, -⟩ := h₁.next_spoke base.2 hP hv₁
  have hF : hc.1.faceMap (M₁.face (base₁ f₁)) = f₀ := (hc.eq_faceMap_of_new f₀ hnew).symm
  have hf₁ : M₁.face (base₁ f₁) = f₁ := h₁.face_base f₁
  let Y₁ := fun g => Y' (hc.1.faceMap g)
  have hY' : Y' (hc.1.faceMap (M₁.face (base₁ f₁))) = none := by rw [hF, hY₀]
  have hY₁₀ : Y₁ f₁ = none := (congrArg Y₁ hf₁).symm.trans hY'
  have hY₁b : Y₁ (M₁.face (M₁.flip (base₁ f₁))) = none := by
    show Y' _ = none
    rw [hc.faceMap_face_flip]
    exact hY'
  have hY₁k : ∀ g, g ≠ f₁ → Y₁ g = Y (keep₁ g) := by
    intro g hg
    by_cases hg₂ : g = M₁.face (M₁.flip (base₁ f₁))
    · rw [hg₂, hY₁b, hk, hY i List.mem_cons_self]
    · exact (hYk _ (hkeep g hg hg₂).1).trans (congrArg Y (hkeep g hg hg₂).2)
  obtain ⟨Γ₁, j₁, disc₁, k₁, hs₁, hΓ₁, hj₁, hdisc₁, T, hT, hval⟩ :=
    H o₁ (fun _ => rfl) Y₁ hY₁₀ hY₁k
  have hY₁r : ∀ g, Y₁ g ≠ none → (⟨base₁, h₁.face_base⟩ :
      {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}).1 g = (⟨base₂, hc.face_base⟩ :
      {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}).1 g :=
    fun g hg => (hb₂ g fun e => hg (e ▸ hY₁b)).symm
  have hd : M₁.edge (base₁ f₁) ∉ Γ₁ := by
    rw [hΓ₁, h₁.edge_apply, ha]
    exact hΓ _ List.mem_cons_self
  have hem : em = fun e => em₁ (hc.1.edgeMap e) := funext fun e => by
    obtain ⟨x, rfl⟩ := M'.edge_surjective e
    rw [hc.1.edgeMap_edge, h₁.edge_apply, h.edge_apply, hι₂]
  let Γ' : Set E' := {e | hc.1.edgeMap e ∈ Γ₁}
  have k₂ := k₁.rebase hY₁r
  have hs₂ := k₁.cutRim.isCutSphere_rebase (base' := ⟨base₂, hc.face_base⟩) hs₁
  obtain ⟨j', hj', h'⟩ := IsBandIn.exists_erase (Y := Y') (base' := ⟨base', h.face_base⟩) hc hY' k₂
    hd (Γ' := Γ') fun _ => Iff.rfl
  have hs' : h'.cutRim.IsCutSphere k C o' ⟨base', h.face_base⟩ :=
    (k₂.cutRim.isCutSphere_erase_iff h'.cutRim hc
      (IsBandIn.keepsSpine (Y := Y') (base := ⟨base₂, hc.face_base⟩) (base' := ⟨base', h.face_base⟩)
        hc hY' hd fun _ => Iff.rfl) hj').1 hs₂
  refine ⟨Γ', j', fun c => hc.1.faceMap (disc₁ c), h', hs', fun e => ?_, fun c => ?_, fun c => ?_,
    T.trans ((rebaseState k o₁ Y₁ hY₁r r).trans (eraseEdgeState k hc Y' hY' r)),
    fun l ψ => ?_, fun g θ w => ?_⟩
  · show hc.1.edgeMap e ∈ Γ₁ ↔ _
    rw [hΓ₁, hem]
  · rw [← hι₂, hj', hj₁]
  · have hn : Y₁ (disc₁ c) ≠ none := by
      rw [k₁.colour_eq c]
      exact Option.some_ne_none _
    rw [(hkeep (disc₁ c) (fun e => hn (e ▸ hY₁₀)) fun e => hn (e ▸ hY₁b)).2]
    exact hdisc₁ c
  · obtain rfl := hem
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hT, map_smul, map_smul,
      rebaseState_tprod, eraseEdgeState_tprod, smul_smul]
    have hprod : (P.spokes.map fun p => r.1 (l (M.edge (emb p.1)))).prod *
        r.1 (l (em₁ (M₁.edge (base₁ f₁)))) =
        ((MergePlan.merge i R₁ b R₂ hw P).spokes.map fun p =>
          r.1 (l (M.edge (emb p.1)))).prod := by
      rw [h₁.edge_apply, ha, mul_comm]
      exact (List.prod_cons).symm
    rw [hprod]
    congr 3
    funext f
    exact MergePlan.mergedVertices_merge hP base.2 h₁ hv₁ (fun _ => rfl) ho hc h hY hY₀ hYk hb₂
      hnew hold hY' hY₁₀ hY₁k hY₁r (fun e => (l e).out) ψ f
  · rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, ← LinearMap.comp_assoc,
      ← LinearMap.comp_assoc,
      IsBandIn.bandFunctional_eraseEdgeState hc hY' k₂ hd (fun _ => Iff.rfl) h' hj' hs₂ hs' g θ,
      k₁.bandFunctional_rebaseState k₂ hs₁ hs₂ g θ hY₁r]
    exact hval g θ w

omit [IsSpherical C] in
/-- A band can be merged keeping the functional. -/
theorem exists_merged_readsBand (hband : IsBandIn S M o base Y Γ j disc)
    (hs : hband.cutRim.IsCutSphere k C o base) {P : MergePlan word L}
    (hP : P.IsBand M base.1 emb cell) (hY : ∀ i ∈ P.faces, Y (cell i) = none)
    (hΓ : ∀ p ∈ P.spokes, M.edge (emb p.1) ∉ Γ) :
    ∃ (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁)
      (base₁ : F₁ → D₁) (ι₁ : D₁ → D) (f₁ : F₁) (keep₁ : F₁ → F) (em₁ : E₁ → E)
      (h₁ : P.IsMerged M base.1 emb cell M₁ base₁ ι₁ f₁ keep₁ em₁),
      (∀ x y, M₁.vert x = M₁.vert y ↔ M.vert (ι₁ x) = M.vert (ι₁ y)) ∧
        MergeReadsBand r hband hs hP h₁ := by
  induction P with
  | start i =>
    have h₁ : (MergePlan.start i).IsMerged M base.1 emb cell M base.1 id (cell i) id id :=
      { injective := Function.injective_id
        range_eq := by simp [MergePlan.spokes]
        flip_apply := fun _ => rfl
        edge_apply := fun _ => rfl
        face_base := base.2
        walk_merged := by rw [List.map_id]; exact (hP.walk_eq i).symm
        walk_kept := fun f _ => List.map_id _
        keep_ne := fun f hf i' hi => by
          rw [List.mem_singleton.1 hi]
          exact hf }
    refine ⟨D, V, E, F, ‹_›, M, base.1, id, cell i, id, id, h₁, fun _ _ => Iff.rfl, ?_⟩
    intro o' ho Y' hY₀ hYk
    obtain rfl : o' = o := Subtype.ext (funext ho)
    obtain rfl : Y' = Y := funext fun f => by
      by_cases hf : f = cell i
      · rw [hf, hY₀, hY i (List.mem_singleton_self i)]
      · exact hYk f hf
    refine ⟨Γ, j, disc, hband, hs, fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl,
      LinearEquiv.refl k _, fun l ψ => ?_, fun _ _ _ => rfl⟩
    rw [MergePlan.spokes, List.map_nil, List.prod_nil, one_smul]
    refine congrArg (discLabelIncl k M o' base Y' l) (congrArg _ (funext fun f => ?_))
    by_cases hf : f = cell i
    · subst hf
      simp only [MergePlan.mergedVertices, dite_true, MergePlan.vertex, MergePlan.bandVertices,
        discHollow, dif_pos hY₀, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    · simp only [MergePlan.mergedVertices, dif_neg hf, id, eqToHom_refl, Category.comp_id]
  | turn L₁ L₂ P ih =>
    obtain ⟨D₁, V₁, E₁, F₁, _, M₁, base₁, ι₁, f₁, keep₁, em₁, h₁, hv, H⟩ := ih hP.of_turn hY hΓ
    obtain ⟨b, hb, hb'⟩ := h₁.exists_rotate (Q := P.turn L₁ L₂) rfl rfl
    exact ⟨D₁, V₁, E₁, F₁, ‹_›, M₁, b, ι₁, f₁, keep₁, em₁, hb, hv,
      MergeReadsBand.turn hP h₁ hb (fun f hf => (hb' f hf).symm) H⟩
  | merge i R₁ b R₂ hw P ih =>
    obtain ⟨D₁, V₁, E₁, F₁, _, M₁, base₁, ι₁, f₁, keep₁, em₁, h₁, hv, H⟩ :=
      ih hP.of_merge (fun i' hi => hY i' (List.mem_cons_of_mem _ hi))
        fun p hp => hΓ p (List.mem_cons_of_mem _ hp)
    obtain ⟨D₂, V₂, E₂, F₂, _, M₂, base₂, ι₂, f₂, keep₂, em₂, h₂, hv₂⟩ :=
      h₁.exists_merge base.2 hP hv
    exact ⟨D₂, V₂, E₂, F₂, ‹_›, M₂, base₂, ι₂, f₂, keep₂, em₂, h₂, hv₂,
      MergeReadsBand.merge hP h₁ hv hY hΓ h₂ H⟩

omit [IsSpherical C] in
/-- **A band passes through a plan of merges inside it**: the decomposition with the 2-cells
merged has a band of the same shape, and the merging of the vertices keeps the functional. -/
theorem exists_band_merged (hband : IsBandIn S M o base Y Γ j disc)
    (hs : hband.cutRim.IsCutSphere k C o base) {P : MergePlan word L}
    (hP : P.IsBand M base.1 emb cell) (hY : ∀ i ∈ P.faces, Y (cell i) = none)
    (hΓ : ∀ p ∈ P.spokes, M.edge (emb p.1) ∉ Γ) (hne : P.spokes ≠ [])
    {M' : CombinatorialMapB D' V' E' F'} {base' : F' → D'} {ι : D' → D} {f₀ : F'}
    {keep : F' → F} {em : E' → E} (h : P.IsMerged M base.1 emb cell M' base' ι f₀ keep em) :
    MergeReadsBand r hband hs hP h := by
  induction P generalizing base' with
  | start i => exact absurd rfl hne
  | turn L₁ L₂ P ih =>
    obtain ⟨b, hb, hb'⟩ := h.exists_rotate (Q := P) rfl rfl
    exact MergeReadsBand.turn hP hb h hb' (ih hP.of_turn hY hΓ hne hb)
  | merge i R₁ b R₂ hw P ih =>
    obtain ⟨D₁, V₁, E₁, F₁, _, M₁, base₁, ι₁, f₁, keep₁, em₁, h₁, hv, H⟩ :=
      exists_merged_readsBand (r := r) hband hs hP.of_merge
        (fun i' hi => hY i' (List.mem_cons_of_mem _ hi))
        fun p hp => hΓ p (List.mem_cons_of_mem _ hp)
    exact MergeReadsBand.merge hP h₁ hv hY hΓ h H

end ShortProofs.TuraevViroExtended
