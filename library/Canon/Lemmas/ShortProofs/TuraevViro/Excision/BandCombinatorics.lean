/-
The cells of a decomposition with a band merged.
-/
import Canon.Lemmas.CombinatorialMap.MoveExistence
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.MergePlan
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.WalkTransfer
import Canon.Lemmas.StringNet.EdgeErasureLift

/-!
# Merging one more 2-cell into a band

In a decomposition with a band merged the 2-cells off the band are those of the old one. Merging
one more 2-cell is the erasure of one edge, and such a decomposition always exists.

* `TuraevViro.Excision.MergePlan.IsMerged.exists_rotate`: the merged 2-cell read from another
  side.
* `TuraevViro.Excision.MergePlan.IsMerged.exists_eraseCompatible`: merging one more 2-cell.
* `TuraevViro.Excision.MergePlan.IsMerged.exists_merge`: such a decomposition exists.
-/

open StringNet CombinatorialMapB Function

universe t s

namespace TuraevViro.Excision.MergePlan

variable {α : Type t} {J : Type s} {word : J → List α} {D V E F D' V' E' F' : Type t}
  [Finite D] [Finite D'] {M : CombinatorialMapB D V E F} {base : F → D} {emb : α → D}
  {cell : J → F} {M' : CombinatorialMapB D' V' E' F'} {base' : F' → D'} {ι : D' → D} {f₀ : F'}
  {keep : F' → F} {em : E' → E}

section Basic

variable {L : List α} {P : MergePlan word L}
  (h : P.IsMerged M base emb cell M' base' ι f₀ keep em)

include h

/-- The first side of a 2-cell off the band is that of the old decomposition. -/
theorem IsMerged.apply_base {f : F'} (hf : f ≠ f₀) : ι (base' f) = base (keep f) := by
  have := congrArg List.head? (h.walk_kept f hf)
  rw [List.head?_map, head?_walk, head?_walk] at this
  exact Option.some.inj this

/-- Different 2-cells off the band come from different ones. -/
theorem IsMerged.keep_injective {f g : F'} (hf : f ≠ f₀) (hg : g ≠ f₀) (he : keep f = keep g) :
    f = g := by
  rw [← h.face_base f, ← h.face_base g,
    h.injective (by rw [h.apply_base hf, h.apply_base hg, he] : ι (base' f) = ι (base' g))]

/-- A side off the merged 2-cell lies in the old 2-cell. -/
theorem IsMerged.face_apply (hbase : ∀ f, M.face (base f) = f) {x : D'} (hx : M'.face x ≠ f₀) :
    M.face (ι x) = keep (M'.face x) :=
  ((map_walk_of_map_walk (h.walk_kept _ hx) (h.face_base _).symm).1).trans (hbase _)

/-- A side of the merged 2-cell lies in the band. -/
theorem IsMerged.exists_cell_eq (hP : P.IsBand M base emb cell)
    (hbase : ∀ f, M.face (base f) = f) {x : D'} (hx : M'.face x = f₀) :
    ∃ i ∈ P.faces, M.face (ι x) = cell i := by
  have hmem : ι x ∈ (walk M' (base' f₀)).map ι :=
    List.mem_map_of_mem ((mem_walk_base_iff M' h.face_base f₀ x).2 hx)
  rw [h.walk_merged] at hmem
  obtain ⟨a, ha, he⟩ := List.mem_map.1 hmem
  obtain ⟨i, hi, hi'⟩ := P.exists_mem_word ha
  refine ⟨i, hi, (mem_walk_base_iff M hbase _ _).1 ?_⟩
  rw [← hP.walk_eq, ← he]
  exact List.mem_map_of_mem hi'

/-- A 2-cell off the band is still a 2-cell. -/
theorem IsMerged.exists_keep_eq (hP : P.IsBand M base emb cell) (hbase : ∀ f, M.face (base f) = f)
    {f : F} (hf : ∀ i ∈ P.faces, f ≠ cell i) : ∃ g, g ≠ f₀ ∧ keep g = f := by
  have hne : ∀ i ∈ P.faces, ∀ a ∈ word i, base f ≠ emb a := by
    intro i hi a ha he
    refine hf i hi ((hbase f).symm.trans ((mem_walk_base_iff M hbase _ _).1 ?_))
    rw [← hP.walk_eq, he]
    exact List.mem_map_of_mem ha
  obtain ⟨x, hx⟩ : base f ∈ Set.range ι := by
    rw [h.range_eq]
    intro p hp
    obtain ⟨⟨i, hi, hi'⟩, i₂, hi₂, hi₂'⟩ := P.exists_mem_word_spoke hp
    exact ⟨hne i hi _ hi', hne i₂ hi₂ _ hi₂'⟩
  have hx₀ : M'.face x ≠ f₀ := fun he => by
    obtain ⟨i, hi, he'⟩ := h.exists_cell_eq hP hbase he
    exact hf i hi (by rw [← he', hx, hbase])
  exact ⟨M'.face x, hx₀, by rw [← h.face_apply hbase hx₀, hx, hbase]⟩

end Basic

/-- The band of a plan without its last step. -/
theorem IsBand.of_merge {a : α} {L : List α} {j : J} {R₁ R₂ : List α} {b : α}
    {hw : word j = R₁ ++ b :: R₂} {P : MergePlan word (a :: L)}
    (hP : (MergePlan.merge j R₁ b R₂ hw P).IsBand M base emb cell) :
    P.IsBand M base emb cell where
  cell_injective := hP.cell_injective
  nodup := (List.nodup_cons.1 hP.nodup).2
  walk_eq := hP.walk_eq
  flip_eq p hp := hP.flip_eq p (List.mem_cons_of_mem _ hp)
  vert_ne p hp := hP.vert_ne p (List.mem_cons_of_mem _ hp)

/-- The band of a plan without its last turn. -/
theorem IsBand.of_turn {L₁ L₂ : List α} {P : MergePlan word (L₁ ++ L₂)}
    (hP : (P.turn L₁ L₂).IsBand M base emb cell) : P.IsBand M base emb cell :=
  { hP with }

/-- The merged 2-cell read from another of its sides. -/
theorem IsMerged.exists_rotate {L₁ L₂ : List α} {P : MergePlan word (L₁ ++ L₂)}
    {Q : MergePlan word (L₂ ++ L₁)} (hf : Q.faces = P.faces) (hs : Q.spokes = P.spokes)
    (h : P.IsMerged M base emb cell M' base' ι f₀ keep em) :
    ∃ b : F' → D', Q.IsMerged M base emb cell M' b ι f₀ keep em ∧
      ∀ f, f ≠ f₀ → b f = base' f := by
  classical
  obtain ⟨A₁, A₂, hA, h₁, h₂⟩ := List.map_eq_append_iff.1 (h.walk_merged.trans List.map_append)
  obtain ⟨c, hc, hw⟩ := exists_walk_rotate hA
  refine ⟨update base' f₀ c, ?_, fun f hne => update_of_ne hne _ _⟩
  exact
    { injective := h.injective
      range_eq := hs ▸ h.range_eq
      flip_apply := h.flip_apply
      edge_apply := h.edge_apply
      face_base := fun f => by
        rcases eq_or_ne f f₀ with rfl | hne
        · rw [update_self, hc, h.face_base]
        · rw [update_of_ne hne, h.face_base]
      walk_merged := by rw [update_self, hw, List.map_append, h₁, h₂, List.map_append]
      walk_kept := fun f hne => by rw [update_of_ne hne]; exact h.walk_kept f hne
      keep_ne := hf ▸ h.keep_ne }

section Merge

variable {D₁ V₁ E₁ F₁ : Type t} [Finite D₁] {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {base₁ : F₁ → D₁} {ι₁ : D₁ → D} {f₁ : F₁} {keep₁ : F₁ → F} {em₁ : E₁ → E}
  {a : α} {L : List α} {j : J} {R₁ R₂ : List α} {b : α} {hw : word j = R₁ ++ b :: R₂}
  {P : MergePlan word (a :: L)} (hbase : ∀ f, M.face (base f) = f)
  (hP : (MergePlan.merge j R₁ b R₂ hw P).IsBand M base emb cell)
  (h₁ : P.IsMerged M base emb cell M₁ base₁ ι₁ f₁ keep₁ em₁)
  (hv₁ : ∀ x y, M₁.vert x = M₁.vert y ↔ M.vert (ι₁ x) = M.vert (ι₁ y))

include hbase hP h₁ hv₁

/-- The edge to erase for merging one more 2-cell. -/
theorem IsMerged.next_spoke :
    ι₁ (base₁ f₁) = emb a ∧ ι₁ (M₁.flip (base₁ f₁)) = emb b ∧
      M₁.face (M₁.flip (base₁ f₁)) ≠ f₁ ∧ keep₁ (M₁.face (M₁.flip (base₁ f₁))) = cell j ∧
      M₁.vert (base₁ f₁) ≠ M₁.vert (M₁.flip (base₁ f₁)) ∧
      (walk M₁ (base₁ f₁)).tail.map ι₁ = L.map emb ∧
      (walk M₁ (M₁.flip (base₁ f₁))).tail.map ι₁ = (R₂ ++ R₁).map emb ∧
      (walk M₁ (M₁.flip (base₁ f₁))).map ι₁ = walk M (emb b) := by
  have ha : ι₁ (base₁ f₁) = emb a := by
    have := congrArg List.head? h₁.walk_merged
    rw [List.head?_map, head?_walk] at this
    exact Option.some.inj this
  have hb : ι₁ (M₁.flip (base₁ f₁)) = emb b := by
    rw [h₁.flip_apply, ha]
    exact hP.flip_eq (a, b) List.mem_cons_self
  obtain ⟨hbf, hbw⟩ := walk_eq_cons_of_split
    ((hP.walk_eq j).symm.trans (by rw [hw, List.map_append, List.map_cons]))
  have hne : M₁.face (M₁.flip (base₁ f₁)) ≠ f₁ := fun he => by
    obtain ⟨i, hi, he'⟩ := h₁.exists_cell_eq hP.of_merge hbase he
    rw [hb, hbf, hbase] at he'
    exact (List.nodup_cons.1 hP.nodup).1 (hP.cell_injective he' ▸ hi)
  have hkeep : keep₁ (M₁.face (M₁.flip (base₁ f₁))) = cell j := by
    rw [← h₁.face_apply hbase hne, hb, hbf, hbase]
  have hwalk : (walk M₁ (M₁.flip (base₁ f₁))).map ι₁ = walk M (emb b) := by
    rw [(map_walk_of_map_walk (h₁.walk_kept _ hne) (h₁.face_base _).symm).2, hb]
  refine ⟨ha, hb, hne, hkeep, fun he => hP.vert_ne (a, b) List.mem_cons_self ?_, ?_, ?_, hwalk⟩
  · show M.vert (emb a) = M.vert (emb b)
    rw [← ha, ← hb]
    exact (hv₁ _ _).1 he
  · rw [List.map_tail, h₁.walk_merged]
    rfl
  · rw [List.map_tail, hwalk, hbw, List.tail_cons, List.map_append]

/-- **Merging one more 2-cell is the erasure of one edge.** -/
theorem IsMerged.exists_eraseCompatible
    (h : (MergePlan.merge j R₁ b R₂ hw P).IsMerged M base emb cell M' base' ι f₀ keep em)
    {o : Orientation M} {o₁ : Orientation M₁} {o' : Orientation M'}
    (ho₁ : ∀ x, o₁.1 x = o.1 (ι₁ x)) (ho : ∀ x, o'.1 x = o.1 (ι x)) :
    ∃ (ι₂ : D' → D₁) (base₂ : F₁ → D₁)
      (hc : EraseCompatible M₁ M' ι₂ (base₁ f₁) o₁ o' base₂ base'),
      (∀ x, ι₁ (ι₂ x) = ι x) ∧
      (∀ g, g ≠ M₁.face (M₁.flip (base₁ f₁)) → base₂ g = base₁ g) ∧
      ι₂ (base' f₀) = (M₁.rot⁻¹ * M₁.flip) (base₁ f₁) ∧
      (∀ f, f ≠ f₀ → keep₁ (M₁.face (ι₂ (base' f))) = keep f ∧
        M₁.face (ι₂ (base' f)) ≠ f₁ ∧
        M₁.face (ι₂ (base' f)) ≠ M₁.face (M₁.flip (base₁ f₁))) ∧
      ∀ g, g ≠ f₁ → g ≠ M₁.face (M₁.flip (base₁ f₁)) →
        hc.1.faceMap g ≠ f₀ ∧ keep (hc.1.faceMap g) = keep₁ g := by
  classical
  obtain ⟨ha, hb, hne, hkeep, hvert, htA, htB, -⟩ := h₁.next_spoke hbase hP hv₁
  have hmem : ∀ x, ι x ∈ Set.range ι₁ := fun x => by
    have hx : ι x ∈ Set.range ι := ⟨x, rfl⟩
    rw [h.range_eq] at hx
    rw [h₁.range_eq]
    exact fun p hp => hx p (List.mem_cons_of_mem _ hp)
  choose ι₂ hι₂ using hmem
  have hinj : Injective ι₂ := fun x y he => h.injective (by rw [← hι₂ x, ← hι₂ y, he])
  have hrange : Set.range ι₂ = {base₁ f₁, M₁.flip (base₁ f₁)}ᶜ := by
    ext y
    have hy : ι₁ y ∈ Set.range ι₁ := ⟨y, rfl⟩
    rw [h₁.range_eq] at hy
    constructor
    · rintro ⟨x, rfl⟩
      have hx : ι x ∈ Set.range ι := ⟨x, rfl⟩
      rw [h.range_eq] at hx
      obtain ⟨hxa, hxb⟩ := hx (a, b) List.mem_cons_self
      rintro (he | he)
      · exact hxa (by rw [← hι₂, he, ha])
      · exact hxb (by rw [← hι₂, Set.mem_singleton_iff.1 he, hb])
    · intro hy'
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy'
      obtain ⟨x, hx⟩ : ι₁ y ∈ Set.range ι := by
        rw [h.range_eq]
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨fun e => hy'.1 (h₁.injective (e.trans ha.symm)),
            fun e => hy'.2 (h₁.injective (e.trans hb.symm))⟩
        · exact hy p hp
      exact ⟨x, h₁.injective ((hι₂ x).trans hx)⟩
  have hflip : ∀ x, ι₂ (M'.flip x) = M₁.flip (ι₂ x) := fun x => h₁.injective (by
    rw [hι₂, h.flip_apply, h₁.flip_apply, hι₂])
  have hface : M₁.face (base₁ f₁) ≠ M₁.face (M₁.flip (base₁ f₁)) := by
    rw [h₁.face_base]
    exact hne.symm
  have hold : ∀ f, f ≠ f₀ → keep₁ (M₁.face (ι₂ (base' f))) = keep f ∧
      M₁.face (ι₂ (base' f)) ≠ f₁ ∧
      M₁.face (ι₂ (base' f)) ≠ M₁.face (M₁.flip (base₁ f₁)) := by
    intro f hf
    have hne₁ : M₁.face (ι₂ (base' f)) ≠ f₁ := fun he => by
      obtain ⟨i, hi, he'⟩ := h₁.exists_cell_eq hP.of_merge hbase he
      rw [hι₂, h.apply_base hf, hbase] at he'
      exact h.keep_ne f hf i (List.mem_cons_of_mem _ hi) he'
    have hk : keep₁ (M₁.face (ι₂ (base' f))) = keep f := by
      rw [← h₁.face_apply hbase hne₁, hι₂, h.apply_base hf, hbase]
    exact ⟨hk, hne₁, fun he => h.keep_ne f hf j List.mem_cons_self (by rw [← hk, he, hkeep])⟩
  have hold' : ∀ f, f ≠ f₀ → base₁ (M₁.face (ι₂ (base' f))) = ι₂ (base' f) := fun f hf =>
    h₁.injective (by rw [h₁.apply_base (hold f hf).2.1, (hold f hf).1, hι₂, h.apply_base hf])
  have hwnew : (walk M' (base' f₀)).map ι₂ =
      (walk M₁ (base₁ f₁)).tail ++ (walk M₁ (M₁.flip (base₁ f₁))).tail := by
    refine (List.map_injective_iff.2 h₁.injective) ?_
    rw [List.map_map, show ι₁ ∘ ι₂ = ι from funext hι₂, h.walk_merged]
    simp only [List.map_append] at htB ⊢
    rw [htA, htB]
  have hwold : ∀ f, f ≠ f₀ → (walk M' (base' f)).map ι₂ = walk M₁ (ι₂ (base' f)) := by
    intro f hf
    refine (List.map_injective_iff.2 h₁.injective) ?_
    rw [List.map_map, show ι₁ ∘ ι₂ = ι from funext hι₂, h.walk_kept f hf,
      (map_walk_of_map_walk (h₁.walk_kept _ (hold f hf).2.1) (h₁.face_base _).symm).2, hι₂,
      h.apply_base hf]
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, ι₀, h₀⟩ := exists_isEdgeErasure M₁ hvert hface
  have hE : M₁.IsEdgeErasure M' ι₂ (base₁ f₁) := by
    refine isEdgeErasure_of_walks h₀ hinj hrange hflip fun f => ?_
    rcases eq_or_ne f f₀ with rfl | hf
    · obtain ⟨c, hc⟩ := h₀.exists_map_iterate_faceStep
      exact ⟨base' f, c, h.face_base f, hwnew.trans hc.symm⟩
    · obtain ⟨y, hy⟩ : ι₂ (base' f) ∈ Set.range ι₀ := by
        rw [h₀.range_eq, ← hrange]
        exact ⟨_, rfl⟩
      refine ⟨base' f, y, h.face_base f, (hwold f hf).trans ?_⟩
      rw [← hy]
      refine (h₀.map_iterate_faceStep_of_ne y ?_ ?_).symm
      · rw [hy, h₁.face_base]
        exact (hold f hf).2.1
      · rw [hy]
        exact (hold f hf).2.2
  have hnew : ι₂ (base' f₀) = (M₁.rot⁻¹ * M₁.flip) (base₁ f₁) := by
    obtain ⟨x, hx⟩ := exists_next_eq hE
    have he := congrArg List.head? ((List.map_injective_iff.2 hinj)
      (hwnew.trans (hE.map_iterate_faceStep x hx).symm))
    rw [head?_walk] at he
    rw [show base' f₀ = x from Option.some.inj (he.trans (head?_walk M' x)), hx]
  let base₂ := update base₁ (M₁.face (M₁.flip (base₁ f₁))) (M₁.flip (base₁ f₁))
  have hb₂ : ∀ g, g ≠ M₁.face (M₁.flip (base₁ f₁)) → base₂ g = base₁ g :=
    fun g hg => update_of_ne hg _ _
  have hc : EraseCompatible M₁ M' ι₂ (base₁ f₁) o₁ o' base₂ base' := by
    refine ⟨hE, fun x => by rw [ho, ho₁, hι₂], ?_, update_self _ _ _, h.face_base, fun f => ?_⟩
    · rw [hb₂ _ hface, h₁.face_base]
    · rcases eq_or_ne f f₀ with rfl | hf
      · exact Or.inl hnew
      · exact Or.inr (by rw [hb₂ _ (hold f hf).2.2, hold' f hf])
  refine ⟨ι₂, base₂, hc, hι₂, hb₂, hnew, hold, fun g hg₁ hg₂ => ?_⟩
  have hf : hc.1.faceMap g ≠ f₀ := by
    rw [hc.eq_faceMap_of_new f₀ hnew]
    exact hc.faceMap_ne (by rwa [h₁.face_base]) hg₂
  refine ⟨hf, ?_⟩
  rw [← (hold _ hf).1]
  congr 1
  rcases (hc.1.faceMap_eq_iff _ _).1 (hc.faceMap_face_base' (hc.1.faceMap g)) with e | ⟨-, e⟩
  · exact e
  · exact (e.elim (fun e => hg₁ (e.trans (h₁.face_base _))) hg₂).elim

/-- **One more 2-cell can be merged.** -/
theorem IsMerged.exists_merge :
    ∃ (D₂ V₂ E₂ F₂ : Type t) (_ : Finite D₂) (M₂ : CombinatorialMapB D₂ V₂ E₂ F₂)
      (base₂ : F₂ → D₂) (ι₂ : D₂ → D) (f₂ : F₂) (keep₂ : F₂ → F) (em₂ : E₂ → E),
      (MergePlan.merge j R₁ b R₂ hw P).IsMerged M base emb cell M₂ base₂ ι₂ f₂ keep₂ em₂ ∧
        ∀ x y, M₂.vert x = M₂.vert y ↔ M.vert (ι₂ x) = M.vert (ι₂ y) := by
  classical
  obtain ⟨ha, hb, hne, hkeep, hvert, htA, htB, -⟩ := h₁.next_spoke hbase hP hv₁
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, ι', h'⟩ := exists_isEdgeErasure M₁ hvert
    (by rw [h₁.face_base]; exact hne.symm)
  obtain ⟨x₀, hx₀⟩ := exists_next_eq h'
  let f₂ := M₂.face x₀
  have hf₂ : f₂ = h'.faceMap (M₁.face (base₁ f₁)) := by
    show M₂.face x₀ = _
    rw [← h'.faceMap_face x₀, hx₀]
    congr 1
    exact ((M₁.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm
  choose pre hpre using h'.faceMap_surjective
  have hout : ∀ f, f ≠ f₂ → pre f ≠ f₁ ∧ pre f ≠ M₁.face (M₁.flip (base₁ f₁)) := fun f hf =>
    ⟨fun e => hf (by rw [hf₂, ← hpre f, e, h₁.face_base]),
      fun e => hf (by
        rw [hf₂, ← hpre f, e]
        exact (h'.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩))⟩
  have hsel : ∀ f, ∃ y, M₂.face y = f ∧ (f ≠ f₂ → ι' y = base₁ (pre f)) ∧ (f = f₂ → y = x₀) := by
    intro f
    by_cases hf : f = f₂
    · exact ⟨x₀, hf.symm, fun h => absurd hf h, fun _ => rfl⟩
    · obtain ⟨hp₁, hp₂⟩ := hout f hf
      obtain ⟨y, hy⟩ := h'.exists_eq (y := base₁ (pre f))
        (fun e => hp₁ (by rw [← h₁.face_base (pre f), e, h₁.face_base]))
        (fun e => hp₂ (by rw [← h₁.face_base (pre f), e]))
      refine ⟨y, ?_, fun _ => hy, fun e => absurd e hf⟩
      rw [← h'.faceMap_face y, hy, h₁.face_base, hpre]
  choose base₂ hb₂ hbold hbnew using hsel
  refine ⟨D₂, V₂, E₂, F₂, ‹_›, M₂, base₂, ι₁ ∘ ι', f₂, keep₁ ∘ pre, em₁ ∘ h'.edgeMap, ?_,
    fun x y => (h'.vert_eq_iff x y).trans (hv₁ _ _)⟩
  exact
    { injective := h₁.injective.comp h'.injective
      range_eq := by
        rw [Set.range_comp, h'.range_eq]
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩ p hp
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨fun e => hz.1 (h₁.injective (e.trans ha.symm)),
              fun e => hz.2 (h₁.injective (e.trans hb.symm))⟩
          · have hz' : ι₁ z ∈ Set.range ι₁ := ⟨z, rfl⟩
            rw [h₁.range_eq] at hz'
            exact hz' p hp
        · intro hy
          obtain ⟨z, rfl⟩ : y ∈ Set.range ι₁ := by
            rw [h₁.range_eq]
            exact fun p hp => hy p (List.mem_cons_of_mem _ hp)
          obtain ⟨hya, hyb⟩ := hy (a, b) List.mem_cons_self
          refine ⟨z, ?_, rfl⟩
          rintro (e | e)
          · exact hya (by rw [e, ha])
          · exact hyb (by rw [Set.mem_singleton_iff.1 e, hb])
      flip_apply := fun x => by
        simp only [Function.comp_apply, h'.flip_apply, h₁.flip_apply]
      edge_apply := fun x => by
        simp only [Function.comp_apply, h'.edgeMap_edge, h₁.edge_apply]
      face_base := hb₂
      walk_merged := by
        rw [hbnew f₂ rfl, ← List.map_map]
        show List.map ι₁ ((List.iterate _ x₀ _).map ι') = _
        rw [h'.map_iterate_faceStep x₀ hx₀, List.map_append]
        exact (congrArg₂ (· ++ ·) htA htB).trans List.map_append.symm
      walk_kept := fun f hf => by
        obtain ⟨hp₁, hp₂⟩ := hout f hf
        rw [← List.map_map]
        show List.map ι₁ ((List.iterate _ (base₂ f) _).map ι') = _
        rw [h'.map_iterate_faceStep_of_ne _
          (by rw [hbold f hf, h₁.face_base, h₁.face_base]; exact hp₁)
          (by rw [hbold f hf, h₁.face_base]; exact hp₂), hbold f hf]
        exact h₁.walk_kept _ hp₁
      keep_ne := fun f hf i hi => by
        obtain ⟨hp₁, hp₂⟩ := hout f hf
        rcases List.mem_cons.1 hi with rfl | hi
        · exact fun e => hp₂ (h₁.keep_injective hp₁ hne (e.trans hkeep.symm))
        · exact h₁.keep_ne _ hp₁ i hi }

end Merge

end TuraevViro.Excision.MergePlan
