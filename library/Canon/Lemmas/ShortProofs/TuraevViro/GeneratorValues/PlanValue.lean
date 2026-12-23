/-
The sphere value of a decomposition with a band of 2-cells merged.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.MergeVertices
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SphereChoices
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SphereFlip

/-!
# Merging a band keeps the sphere value

A band of 2-cells of a decomposition of the sphere is merged by erasing the edges between them
one after another, with turns of the merged 2-cell in between.  Neither step changes the value of
a graph, so the graph and the graph with the band merged have one value.

## Main results

* `sphereValue_mk_rebase`: a graph read from other first sides.
* `sphereValue_mk_mergedVertices`: a graph with a band merged.
-/

universe w v u t s

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}

/-- The value of a graph read from other first sides. -/
theorem sphereValue_mk_rebase {base base' : F → D} (hb : ∀ f, M.face (base f) = M.face (base' f))
    (h : HasSphereValue k C M o base) (h' : HasSphereValue k C M o base') (X : E → C)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) :
    sphereValue h (extendedMk k M o base (fun _ => none) X ψ) =
      sphereValue h' (extendedMk k M o base' (fun _ => none) X
        fun f => turnWalk M (leg M o X) (hb f) (ψ f)) := by
  have hnone : ∀ f : F, (none : Option (Center C)) ≠ none → base f = base' f :=
    fun _ hn => absurd rfl hn
  have key := LinearMap.congr_fun (sphereValue_comp_of_transfer
    (τ := (extendedRebase k o hb hnone).toLinearMap) h h'
    (extendedRebase_plainNet k hb) fun ψ' hψ' p Z => by
      rw [LinearMap.comp_assoc, extendedRebase_comp_loops k o hb hnone (loopAt p Z),
        ← LinearMap.comp_assoc, hψ' p Z, LinearMap.smul_comp])
    (extendedMk k M o base (fun _ => none) X ψ)
  exact key.symm.trans (congrArg (sphereValue h') (extendedRebase_mk k o hb hnone X ψ))

variable {α : Type t} {J : Type s} {word : J → List α} {L : List α}
  {D' V' E' F' : Type t} [Finite D'] {base : F → D} {emb : α → D} {cell : J → F}

/-- The value of a graph is that of the graph with the band merged, whatever the vertices. -/
def MergeKeepsValue {P : MergePlan word L} (hP : P.IsBand M base emb cell)
    {M' : CombinatorialMapB D' V' E' F'} {base' : F' → D'} {ι : D' → D} {f₀ : F'}
    {keep : F' → F} {em : E' → E} (h : P.IsMerged M base emb cell M' base' ι f₀ keep em) : Prop :=
  ∀ (o' : Orientation M') (ho : ∀ x, o'.1 x = o.1 (ι x)) (hM : HasSphereValue k C M o base)
    (hM' : HasSphereValue k C M' o' base') (X : E → C)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f),
    sphereValue hM (extendedMk k M o base (fun _ => none) X ψ) =
      sphereValue hM' (extendedMk k M' o' base' (fun _ => none) (fun e => X (em e))
        (MergePlan.mergedVertices ho hP h (fun _ => none) rfl (fun _ _ => rfl) X ψ))

section Turn

variable {L₁ L₂ : List α} {P : MergePlan word (L₁ ++ L₂)}
  (hQ : (P.turn L₁ L₂).IsBand M base emb cell)
  {M' : CombinatorialMapB D' V' E' F'} {b b' : F' → D'} {ι : D' → D} {f₀ : F'}
  {keep : F' → F} {em : E' → E} (h' : P.IsMerged M base emb cell M' b ι f₀ keep em)
  (h : (P.turn L₁ L₂).IsMerged M base emb cell M' b' ι f₀ keep em)

/-- Reading the merged 2-cell from another side keeps the value. -/
theorem MergeKeepsValue.turn (hb : ∀ f, f ≠ f₀ → b f = b' f)
    (H : MergeKeepsValue (k := k) (C := C) (o := o) hQ.of_turn h') :
    MergeKeepsValue (k := k) (C := C) (o := o) hQ h := by
  intro o' ho hM hM' X ψ
  have hf : ∀ f, M'.face (b f) = M'.face (b' f) :=
    fun f => (h'.face_base f).trans (h.face_base f).symm
  have h₁ : HasSphereValue k C M' o' b := (hasSphereValue_choices_iff k o' hf).2 hM'
  refine (H o' ho hM h₁ X ψ).trans ((sphereValue_mk_rebase hf h₁ hM' _ _).trans ?_)
  congr 2
  funext f
  exact MergePlan.mergedVertices_turn hQ h' h ho (Y := fun _ => none) (Y' := fun _ => none) rfl
    (fun _ _ => rfl) (fun _ hn => absurd rfl hn) hb X ψ f

end Turn

section Merge

variable {a : α} {j : J} {R₁ R₂ : List α} {b : α} {hw : word j = R₁ ++ b :: R₂}
  {P : MergePlan word (a :: L)} (hP : (MergePlan.merge j R₁ b R₂ hw P).IsBand M base emb cell)
  {D₁ V₁ E₁ F₁ : Type t} [Finite D₁] {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {base₁ : F₁ → D₁} {ι₁ : D₁ → D} {f₁ : F₁} {keep₁ : F₁ → F} {em₁ : E₁ → E}
  (h₁ : P.IsMerged M base emb cell M₁ base₁ ι₁ f₁ keep₁ em₁)
  (hv₁ : ∀ x y, M₁.vert x = M₁.vert y ↔ M.vert (ι₁ x) = M.vert (ι₁ y))
  (hbase : ∀ f, M.face (base f) = f)
  {M' : CombinatorialMapB D' V' E' F'} {base' : F' → D'} {ι : D' → D} {f₀ : F'}
  {keep : F' → F} {em : E' → E}
  (h : (MergePlan.merge j R₁ b R₂ hw P).IsMerged M base emb cell M' base' ι f₀ keep em)

include hv₁ hbase in
/-- Merging one more 2-cell keeps the value. -/
theorem MergeKeepsValue.merge (H : MergeKeepsValue (k := k) (C := C) (o := o) hP.of_merge h₁) :
    MergeKeepsValue (k := k) (C := C) (o := o) hP h := by
  intro o' ho hM hM' X ψ
  let o₁ : Orientation M₁ :=
    ⟨fun x => o.1 (ι₁ x), fun x => (congrArg o.1 (h₁.flip_apply x)).trans (o.2 _)⟩
  obtain ⟨ι₂, base₂, hc, hι₂, hb₂, hnew, hold, -⟩ :=
    h₁.exists_eraseCompatible hbase hP hv₁ h (o := o) (o₁ := o₁) (o' := o') (fun _ => rfl) ho
  obtain rfl : em = fun e => em₁ (hc.1.edgeMap e) := funext fun e => by
    obtain ⟨x, rfl⟩ := M'.edge_surjective e
    rw [hc.1.edgeMap_edge, h₁.edge_apply, h.edge_apply, hι₂]
  have hf : ∀ g, M₁.face (base₁ g) = M₁.face (base₂ g) :=
    fun g => (h₁.face_base g).trans (hc.face_base g).symm
  have hM₂ : HasSphereValue k C M₁ o₁ base₂ := (hasSphereValue_eraseEdge_iff hc).2 hM'
  have hM₁ : HasSphereValue k C M₁ o₁ base₁ := (hasSphereValue_choices_iff k o₁ hf).2 hM₂
  refine (H o₁ (fun _ => rfl) hM hM₁ X ψ).trans ((sphereValue_mk_rebase hf hM₁ hM₂ _ _).trans
    ((sphereValue_mk_eraseEdge hc hM₂ hM' _ _).trans ?_))
  congr 2
  funext f
  refine Eq.trans ?_ (MergePlan.mergedVertices_merge hP hbase h₁ hv₁ (fun _ => rfl) ho hc h
    (Y := fun _ => none) (fun _ _ => rfl) (Y' := fun _ => none) rfl (fun _ _ => rfl) hb₂ hnew hold
    rfl rfl (fun _ _ => rfl) (fun _ hn => absurd rfl hn) X ψ f)
  simp only [mergedVertex, extendedEraseVertex, discEraseVertex, discWordTurn]
  split
  · refine (Category.id_comp _).trans ((congrArg (fun χ => eraseVertex hc _ _ χ f) ?_).trans
      (Category.comp_id _).symm)
    funext g
    exact (hollowVertex_of_eq _ rfl).trans
      ((Category.id_comp _).trans ((dif_pos rfl).trans (Category.comp_id _)).symm)
  · exact Category.id_comp _

end Merge

/-- A band can be merged keeping the value. -/
theorem exists_merged_keepsValue {P : MergePlan word L} (hP : P.IsBand M base emb cell)
    (hbase : ∀ f, M.face (base f) = f) :
    ∃ (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁)
      (base₁ : F₁ → D₁) (ι₁ : D₁ → D) (f₁ : F₁) (keep₁ : F₁ → F) (em₁ : E₁ → E)
      (h₁ : P.IsMerged M base emb cell M₁ base₁ ι₁ f₁ keep₁ em₁),
      (∀ x y, M₁.vert x = M₁.vert y ↔ M.vert (ι₁ x) = M.vert (ι₁ y)) ∧
        MergeKeepsValue (k := k) (C := C) (o := o) hP h₁ := by
  induction P with
  | start j =>
    have h₁ : (MergePlan.start j).IsMerged M base emb cell M base id (cell j) id id :=
      { injective := Function.injective_id
        range_eq := by simp [MergePlan.spokes]
        flip_apply := fun _ => rfl
        edge_apply := fun _ => rfl
        face_base := hbase
        walk_merged := by rw [List.map_id]; exact (hP.walk_eq j).symm
        walk_kept := fun f _ => List.map_id _
        keep_ne := fun f hf i hi => by
          rw [List.mem_singleton.1 hi]
          exact hf }
    refine ⟨D, V, E, F, ‹_›, M, base, id, cell j, id, id, h₁, fun _ _ => Iff.rfl, ?_⟩
    intro o' ho hM hM' X ψ
    obtain rfl : o' = o := Subtype.ext (funext ho)
    congr 2
    funext f
    by_cases hf : f = cell j
    · subst hf
      simp only [MergePlan.mergedVertices, dite_true, MergePlan.vertex, MergePlan.bandVertices,
        discHollow]
      exact ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        ((congrArg (ψ (cell j) ≫ ·) ((congrArg _ (eqToHom_trans _ _)).trans
          (eqToHom_trans _ _))).trans (Category.comp_id _)))).symm
    · simp only [MergePlan.mergedVertices, dif_neg hf]
      exact (Category.comp_id (ψ f)).symm
  | turn L₁ L₂ P ih =>
    obtain ⟨D₁, V₁, E₁, F₁, _, M₁, base₁, ι₁, f₁, keep₁, em₁, h₁, hv, H⟩ := ih hP.of_turn
    obtain ⟨b, hb, hb'⟩ := h₁.exists_rotate (Q := P.turn L₁ L₂) rfl rfl
    exact ⟨D₁, V₁, E₁, F₁, ‹_›, M₁, b, ι₁, f₁, keep₁, em₁, hb, hv,
      MergeKeepsValue.turn hP h₁ hb (fun f hf => (hb' f hf).symm) H⟩
  | merge j R₁ b R₂ hw P ih =>
    obtain ⟨D₁, V₁, E₁, F₁, _, M₁, base₁, ι₁, f₁, keep₁, em₁, h₁, hv, H⟩ := ih hP.of_merge
    obtain ⟨D₂, V₂, E₂, F₂, _, M₂, base₂, ι₂, f₂, keep₂, em₂, h₂, hv₂⟩ :=
      h₁.exists_merge hbase hP hv
    exact ⟨D₂, V₂, E₂, F₂, ‹_›, M₂, base₂, ι₂, f₂, keep₂, em₂, h₂, hv₂,
      MergeKeepsValue.merge hP h₁ hv hbase h₂ H⟩

/-- **Merging a band keeps the sphere value**: for every decomposition with the band merged, a
graph and the graph with the merged vertices have one value. -/
theorem sphereValue_mk_mergedVertices {P : MergePlan word L} (hP : P.IsBand M base emb cell)
    (hbase : ∀ f, M.face (base f) = f) (hs : P.spokes ≠ [])
    {M' : CombinatorialMapB D' V' E' F'} {o' : Orientation M'} {base' : F' → D'} {ι : D' → D}
    {f₀ : F'} {keep : F' → F} {em : E' → E}
    (h : P.IsMerged M base emb cell M' base' ι f₀ keep em) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hM : HasSphereValue k C M o base) (hM' : HasSphereValue k C M' o' base') (X : E → C)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) :
    sphereValue hM (extendedMk k M o base (fun _ => none) X ψ) =
      sphereValue hM' (extendedMk k M' o' base' (fun _ => none) (fun e => X (em e))
        (MergePlan.mergedVertices ho hP h (fun _ => none) rfl (fun _ _ => rfl) X ψ)) := by
  suffices H : MergeKeepsValue (k := k) (C := C) (o := o) hP h from H o' ho hM hM' X ψ
  clear hM' ho X ψ
  induction P generalizing base' with
  | start j => exact absurd rfl hs
  | turn L₁ L₂ P ih =>
    obtain ⟨b, hb, hb'⟩ := h.exists_rotate (Q := P) rfl rfl
    exact MergeKeepsValue.turn hP hb h hb' (ih hP.of_turn hs hb)
  | merge j R₁ b R₂ hw P ih =>
    obtain ⟨D₁, V₁, E₁, F₁, _, M₁, base₁, ι₁, f₁, keep₁, em₁, h₁, hv, H⟩ :=
      exists_merged_keepsValue (k := k) (C := C) (o := o) hP.of_merge hbase
    exact MergeKeepsValue.merge hP h₁ hv hbase h H

end ShortProofs.TuraevViroExtended
