/-
The states of an extended surface with a band of 2-cells merged.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.MergeVertices

/-!
# The band step on states

A band of ordinary 2-cells is merged into one by erasing the edges between them.  On the state
spaces this is an isomorphism that intertwines the cylinder operators; it multiplies by the roots
of the dimensions of the erased colours, contracts the vertices of the band as the plan says, and
keeps the other vertices.

* `TuraevViro.Excision.MergePlan.HasMergeEquiv`: there is such an isomorphism.
* `TuraevViro.Excision.MergePlan.exists_mergeEquiv`: **there is one for every decomposition with
  the band merged**.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

universe w v u t s

noncomputable section

namespace TuraevViro.Excision.MergePlan

open ShortProofs.TuraevViroExtended

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {α : Type t} {J : Type s} {word : J → List α} {L : List α}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) {emb : α → D} {cell : J → F}
  (Y : F → Option (Center C))
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- There is an isomorphism from the states of `M` to those of `M'`, with the band merged, that
intertwines the cylinder operators and merges the vertices as the plan says. -/
def HasMergeEquiv {P : MergePlan word L} (hP : P.IsBand M base.1 emb cell)
    {M' : CombinatorialMapB D' V' E' F'} {base' : F' → D'} {ι : D' → D} {f₀ : F'}
    {keep : F' → F} {em : E' → E} (h : P.IsMerged M base.1 emb cell M' base' ι f₀ keep em) :
    Prop :=
  ∀ (o' : Orientation M') (ho : ∀ x, o'.1 x = o.1 (ι x)) (Y' : F' → Option (Center C))
    (hY₀ : Y' f₀ = none) (hYk : ∀ f, f ≠ f₀ → Y' f = Y (keep f)),
    ∃ T : extendedStateSpace k C M o base Y ≃ₗ[k]
        extendedStateSpace k C M' o' ⟨base', h.face_base⟩ Y',
      T.toLinearMap ∘ₗ cylinderOperator k M o base Y r =
          cylinderOperator k M' o' ⟨base', h.face_base⟩ Y' r ∘ₗ T.toLinearMap ∧
        ∀ (l : E → SimpleClass C)
          (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)),
          T (discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ)) =
            (P.spokes.map fun p => r.1 (l (M.edge (emb p.1)))).prod •
              discLabelIncl k M' o' ⟨base', h.face_base⟩ Y' (fun e => l (em e))
                (PiTensorProduct.tprod k
                  (mergedVertices ho hP h Y hY₀ hYk (fun e => (l e).out) ψ))

variable {o base Y}

omit [IsAlgClosed k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- Two isomorphisms that intertwine operators, in succession. -/
theorem trans_intertwines {S₁ S₂ S₃ : Type*} [AddCommGroup S₁] [Module k S₁] [AddCommGroup S₂]
    [Module k S₂] [AddCommGroup S₃] [Module k S₃] {e : S₁ ≃ₗ[k] S₂} {e' : S₂ ≃ₗ[k] S₃}
    {A : S₁ →ₗ[k] S₁} {A' : S₂ →ₗ[k] S₂} {A'' : S₃ →ₗ[k] S₃}
    (he : e.toLinearMap ∘ₗ A = A' ∘ₗ e.toLinearMap)
    (he' : e'.toLinearMap ∘ₗ A' = A'' ∘ₗ e'.toLinearMap) :
    (e.trans e').toLinearMap ∘ₗ A = A'' ∘ₗ (e.trans e').toLinearMap :=
  LinearMap.ext fun x =>
    (congrArg e' (LinearMap.congr_fun he x)).trans (LinearMap.congr_fun he' (e x))

section Turn

variable {L₁ L₂ : List α} {P : MergePlan word (L₁ ++ L₂)}
  (hQ : (P.turn L₁ L₂).IsBand M base.1 emb cell)
  {M' : CombinatorialMapB D' V' E' F'} {b b' : F' → D'} {ι : D' → D} {f₀ : F'}
  {keep : F' → F} {em : E' → E} (h' : P.IsMerged M base.1 emb cell M' b ι f₀ keep em)
  (h : (P.turn L₁ L₂).IsMerged M base.1 emb cell M' b' ι f₀ keep em)
  (hb : ∀ f, f ≠ f₀ → b f = b' f)

include hb in
/-- Reading the merged 2-cell from another side. -/
theorem HasMergeEquiv.turn (H : HasMergeEquiv k o base Y r hQ.of_turn h') :
    HasMergeEquiv k o base Y r hQ h := by
  intro o' ho Y' hY₀ hYk
  obtain ⟨T, hT, hT'⟩ := H o' ho Y' hY₀ hYk
  have hY' : ∀ f, Y' f ≠ none → (⟨b, h'.face_base⟩ :
      {b : F' → D' // ∀ f, M'.face (b f) = f}).1 f = (⟨b', h.face_base⟩ :
      {b : F' → D' // ∀ f, M'.face (b f) = f}).1 f := fun f hf => hb f fun e => hf (e ▸ hY₀)
  refine ⟨T.trans (rebaseState k o' Y' hY' r),
    trans_intertwines k hT (rebaseState_comp_cylinder k o' Y' hY' r), fun l ψ => ?_⟩
  rw [LinearEquiv.trans_apply, hT', map_smul, rebaseState_tprod]
  congr 3
  funext f
  exact mergedVertices_turn hQ h' h ho hY₀ hYk (fun f hf => hb f fun e => hf (e ▸ hY₀)) hb
    (fun e => (l e).out) ψ f

end Turn

section Merge

variable {a : α} {j : J} {R₁ R₂ : List α} {b : α} {hw : word j = R₁ ++ b :: R₂}
  {P : MergePlan word (a :: L)} (hP : (MergePlan.merge j R₁ b R₂ hw P).IsBand M base.1 emb cell)
  {D₁ V₁ E₁ F₁ : Type t} [Finite D₁] {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {base₁ : F₁ → D₁} {ι₁ : D₁ → D} {f₁ : F₁} {keep₁ : F₁ → F} {em₁ : E₁ → E}
  (h₁ : P.IsMerged M base.1 emb cell M₁ base₁ ι₁ f₁ keep₁ em₁)
  (hv₁ : ∀ x y, M₁.vert x = M₁.vert y ↔ M.vert (ι₁ x) = M.vert (ι₁ y))
  (hY : ∀ i ∈ (MergePlan.merge j R₁ b R₂ hw P).faces, Y (cell i) = none)
  {M' : CombinatorialMapB D' V' E' F'} {base' : F' → D'} {ι : D' → D} {f₀ : F'}
  {keep : F' → F} {em : E' → E}
  (h : (MergePlan.merge j R₁ b R₂ hw P).IsMerged M base.1 emb cell M' base' ι f₀ keep em)

include hv₁ hY in
/-- Merging one more 2-cell. -/
theorem HasMergeEquiv.merge (H : HasMergeEquiv k o base Y r hP.of_merge h₁) :
    HasMergeEquiv k o base Y r hP h := by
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
    · rw [hg₂, hY₁b, hk, hY j List.mem_cons_self]
    · exact (hYk _ (hkeep g hg hg₂).1).trans (congrArg Y (hkeep g hg hg₂).2)
  obtain ⟨T, hT, hT'⟩ := H o₁ (fun _ => rfl) Y₁ hY₁₀ hY₁k
  have hY₁r : ∀ g, Y₁ g ≠ none → (⟨base₁, h₁.face_base⟩ :
      {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}).1 g = (⟨base₂, hc.face_base⟩ :
      {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}).1 g :=
    fun g hg => (hb₂ g fun e => hg (e ▸ hY₁b)).symm
  refine ⟨T.trans ((rebaseState k o₁ Y₁ hY₁r r).trans (eraseEdgeState k hc Y' hY' r)),
    trans_intertwines k hT (trans_intertwines k (rebaseState_comp_cylinder k o₁ Y₁ hY₁r r)
      (eraseEdgeState_comp_cylinder k hc Y' hY' r)), fun l ψ => ?_⟩
  obtain rfl : em = fun e => em₁ (hc.1.edgeMap e) := funext fun e => by
    obtain ⟨x, rfl⟩ := M'.edge_surjective e
    rw [hc.1.edgeMap_edge, h₁.edge_apply, h.edge_apply, hι₂]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hT', map_smul, map_smul,
    rebaseState_tprod, eraseEdgeState_tprod, smul_smul]
  have hprod : (P.spokes.map fun p => r.1 (l (M.edge (emb p.1)))).prod *
      r.1 (l (em₁ (M₁.edge (base₁ f₁)))) =
      ((MergePlan.merge j R₁ b R₂ hw P).spokes.map fun p => r.1 (l (M.edge (emb p.1)))).prod := by
    rw [h₁.edge_apply, ha, mul_comm]
    exact (List.prod_cons).symm
  rw [hprod]
  congr 3
  funext f
  exact mergedVertices_merge hP base.2 h₁ hv₁ (fun _ => rfl) ho hc h hY hY₀ hYk hb₂ hnew hold
    hY' hY₁₀ hY₁k hY₁r (fun e => (l e).out) ψ f

end Merge

/-- **A band can be merged**, with an isomorphism of the states. -/
theorem exists_merged {P : MergePlan word L} (hP : P.IsBand M base.1 emb cell)
    (hY : ∀ i ∈ P.faces, Y (cell i) = none) :
    ∃ (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁)
      (base₁ : F₁ → D₁) (ι₁ : D₁ → D) (f₁ : F₁) (keep₁ : F₁ → F) (em₁ : E₁ → E)
      (h₁ : P.IsMerged M base.1 emb cell M₁ base₁ ι₁ f₁ keep₁ em₁),
      (∀ x y, M₁.vert x = M₁.vert y ↔ M.vert (ι₁ x) = M.vert (ι₁ y)) ∧
        HasMergeEquiv k o base Y r hP h₁ := by
  induction P with
  | start j =>
    have h₁ : (MergePlan.start j).IsMerged M base.1 emb cell M base.1 id (cell j) id id :=
      { injective := Function.injective_id
        range_eq := by simp [MergePlan.spokes]
        flip_apply := fun _ => rfl
        edge_apply := fun _ => rfl
        face_base := base.2
        walk_merged := by rw [List.map_id]; exact (hP.walk_eq j).symm
        walk_kept := fun f _ => List.map_id _
        keep_ne := fun f hf i hi => by
          rw [List.mem_singleton.1 hi]
          exact hf }
    refine ⟨D, V, E, F, ‹_›, M, base.1, id, cell j, id, id, h₁, fun _ _ => Iff.rfl, ?_⟩
    intro o' ho Y' hY₀ hYk
    obtain rfl : o' = o := Subtype.ext (funext ho)
    obtain rfl : Y' = Y := funext fun f => by
      by_cases hf : f = cell j
      · rw [hf, hY₀, hY j (List.mem_singleton_self j)]
      · exact hYk f hf
    refine ⟨LinearEquiv.refl k _, rfl, fun l ψ => ?_⟩
    rw [MergePlan.spokes, List.map_nil, List.prod_nil, one_smul]
    refine congrArg (discLabelIncl k M o' base Y' l) (congrArg _ (funext fun f => ?_))
    by_cases hf : f = cell j
    · subst hf
      simp only [mergedVertices, dite_true, MergePlan.vertex, bandVertices, discHollow,
        dif_pos hY₀, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    · simp only [mergedVertices, dif_neg hf, id, eqToHom_refl, Category.comp_id]
  | turn L₁ L₂ P ih =>
    obtain ⟨D₁, V₁, E₁, F₁, _, M₁, base₁, ι₁, f₁, keep₁, em₁, h₁, hv, H⟩ := ih hP.of_turn hY
    obtain ⟨b, hb, hb'⟩ := h₁.exists_rotate (Q := P.turn L₁ L₂) rfl rfl
    exact ⟨D₁, V₁, E₁, F₁, ‹_›, M₁, b, ι₁, f₁, keep₁, em₁, hb, hv,
      HasMergeEquiv.turn k r hP h₁ hb (fun f hf => (hb' f hf).symm) H⟩
  | merge j R₁ b R₂ hw P ih =>
    obtain ⟨D₁, V₁, E₁, F₁, _, M₁, base₁, ι₁, f₁, keep₁, em₁, h₁, hv, H⟩ :=
      ih hP.of_merge fun i hi => hY i (List.mem_cons_of_mem _ hi)
    obtain ⟨D₂, V₂, E₂, F₂, _, M₂, base₂, ι₂, f₂, keep₂, em₂, h₂, hv₂⟩ :=
      h₁.exists_merge base.2 hP hv
    exact ⟨D₂, V₂, E₂, F₂, ‹_›, M₂, base₂, ι₂, f₂, keep₂, em₂, h₂, hv₂,
      HasMergeEquiv.merge k r hP h₁ hv hY h₂ H⟩

/-- **The band step.** For every decomposition with the band merged the states of `M` are
isomorphic to its states, compatibly with the cylinder operators and by the merged vertices. -/
theorem hasMergeEquiv {P : MergePlan word L} (hP : P.IsBand M base.1 emb cell)
    (hY : ∀ i ∈ P.faces, Y (cell i) = none) (hs : P.spokes ≠ [])
    {M' : CombinatorialMapB D' V' E' F'} {base' : F' → D'} {ι : D' → D} {f₀ : F'}
    {keep : F' → F} {em : E' → E} (h : P.IsMerged M base.1 emb cell M' base' ι f₀ keep em) :
    HasMergeEquiv k o base Y r hP h := by
  induction P generalizing base' with
  | start j => exact absurd rfl hs
  | turn L₁ L₂ P ih =>
    obtain ⟨b, hb, hb'⟩ := h.exists_rotate (Q := P) rfl rfl
    exact HasMergeEquiv.turn k r hP hb h hb' (ih hP.of_turn hY hs hb)
  | merge j R₁ b R₂ hw P ih =>
    obtain ⟨D₁, V₁, E₁, F₁, _, M₁, base₁, ι₁, f₁, keep₁, em₁, h₁, hv, H⟩ :=
      exists_merged k r hP.of_merge fun i hi => hY i (List.mem_cons_of_mem _ hi)
    exact HasMergeEquiv.merge k r hP h₁ hv hY h H

/-- **The band step**, for given orientations, first sides and colours. -/
theorem exists_mergeEquiv {P : MergePlan word L} (hP : P.IsBand M base.1 emb cell)
    (hs : P.spokes ≠ []) {M' : CombinatorialMapB D' V' E' F'} {o' : Orientation M'}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {ι : D' → D} {f₀ : F'} {keep : F' → F}
    {em : E' → E} (h : P.IsMerged M base.1 emb cell M' base'.1 ι f₀ keep em)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) {Y' : F' → Option (Center C)}
    (hY : ∀ j ∈ P.faces, Y (cell j) = none) (hY₀ : Y' f₀ = none)
    (hYk : ∀ f, f ≠ f₀ → Y' f = Y (keep f)) :
    ∃ T : extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M' o' base' Y',
      T.toLinearMap ∘ₗ cylinderOperator k M o base Y r =
          cylinderOperator k M' o' base' Y' r ∘ₗ T.toLinearMap ∧
        ∀ (l : E → SimpleClass C)
          (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)),
          T (discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ)) =
            (P.spokes.map fun p => r.1 (l (M.edge (emb p.1)))).prod •
              discLabelIncl k M' o' base' Y' (fun e => l (em e)) (PiTensorProduct.tprod k
                (mergedVertices ho hP h Y hY₀ hYk (fun e => (l e).out) ψ)) :=
  hasMergeEquiv k r hP hY hs h o' ho Y' hY₀ hYk

end TuraevViro.Excision.MergePlan
