/-
The square of a merged 2-cell and the erasure of a vertex of valency two.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.EraseCommute
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergedCell

/-!
# A merged 2-cell and a vertex

Two decompositions, the second with a vertex of valency two erased, each have an edge between two
ordinary 2-cells taken out, the two cells merged.  Then the second result is the first with that
vertex erased.  The edge may be a loop, so nothing is asked of its ends.

## Main results

* `apply_succ_of_flatMap`: successors along a word made of blocks.
* `HasMergedCell.exists_vertexSquare`: the square on darts, first sides and colours.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory StringNet

/-- A list of iterates in the image of a map, from one of its places on. -/
theorem exists_iterate_of_append {α γ : Type*} (s : α → α) (ι : α → γ) :
    ∀ (U W : List γ) (c : α) (n : ℕ), (List.iterate s c n).map ι = U ++ W →
      n = U.length + W.length ∧ (List.iterate s (s^[U.length] c) W.length).map ι = W
  | [], W, c, n, h => by
    have hl : n = W.length := by simpa using congrArg List.length h
    exact ⟨by simp [hl], hl ▸ h⟩
  | u :: U, W, c, 0, h => by simp at h
  | u :: U, W, c, n + 1, h => by
    obtain ⟨h₁, h₂⟩ := exists_iterate_of_append s ι U W (s c) n (List.cons.inj h).2
    exact ⟨by simp only [List.length_cons]; omega, h₂⟩

/-- **Successors along a word made of blocks**: the iterates of `s` from `c` are, through `ι`,
the blocks at the iterates of `s₁` from `b`, and `κ` gives the heads of the blocks. -/
theorem apply_succ_of_flatMap {α β γ : Type*} {s : α → α} {s₁ : β → β} {ι : α → γ}
    (hι : Function.Injective ι) {κ : β → α} {σ : β → List γ} (t : β → List γ)
    (hσ : ∀ y, σ y = ι (κ y) :: t y) {c : α} {b : β} {n n₁ : ℕ}
    (h : (List.iterate s c n).map ι = (List.iterate s₁ b n₁).flatMap σ) (hc : s^[n] c = c)
    (hb : s₁^[n₁] b = b) (hcb : c = κ b) {y : β} (hy : y ∈ List.iterate s₁ b n₁) :
    s^[(t y).length + 1] (κ y) = κ (s₁ y) ∧ ∀ z r, t y = z :: r → ι (s (κ y)) = z := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iterate.1 hy
  obtain ⟨q, rfl⟩ : ∃ q, n₁ = m + (q + 1) := ⟨n₁ - m - 1, by omega⟩
  rw [List.iterate_add, List.iterate, List.flatMap_append, List.flatMap_cons] at h
  obtain ⟨hn, hw⟩ := exists_iterate_of_append s ι _ _ c n h
  set U := (List.iterate s₁ b m).flatMap σ
  rw [hσ, List.cons_append, List.length_cons, List.iterate, List.map_cons, List.cons.injEq] at hw
  have hκ : s^[U.length] c = κ (s₁^[m] b) := hι hw.1
  rw [hκ] at hw
  obtain ⟨-, hrest⟩ := exists_iterate_of_append s ι _ _ _ _ hw.2
  refine ⟨?_, fun z r hz => ?_⟩
  · rw [Function.iterate_succ_apply]
    cases q with
    | zero =>
      have he : s^[(t (s₁^[m] b)).length + 1] (s^[U.length] c) = c := by
        rw [← Function.iterate_add_apply]
        exact (congrArg (fun i => s^[i] c) (by simp [hσ, List.iterate] at hn ⊢; omega)).trans hc
      rw [hκ, Function.iterate_succ_apply] at he
      rw [he, hcb]
      refine congrArg κ ?_
      rw [← Function.iterate_succ_apply' s₁]
      exact hb.symm
    | succ q =>
      rw [List.iterate, List.flatMap_cons, hσ, List.cons_append, List.length_cons, List.iterate,
        List.map_cons, List.cons.injEq] at hrest
      exact hι hrest.1
  · rw [hz, List.cons_append, List.length_cons, List.iterate, List.map_cons, List.cons.injEq]
      at hw
    exact hw.2.1

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F D₁ V₁ E₁ F₁ D' V' E' F' D₁' V₁' E₁' F₁' : Type t}
  [Finite D] [Finite D₁] [Finite D'] [Finite D₁']
  {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {M' : CombinatorialMapB D' V' E' F'} {M₁' : CombinatorialMapB D₁' V₁' E₁' F₁'}
  {κ : D₁ → D} {v : D} {ι : D' → D} {d : D} {ι₁ : D₁' → D₁} {d₁ : D₁}
  {o : Orientation M} {o₁ : Orientation M₁} {o' : Orientation M'} {o₁' : Orientation M₁'}
  {base : F → D} {base₁ : F₁ → D₁} {base' : F' → D'} {base₁' : F₁' → D₁'}
  {em : E' → E} {em₁ : E₁' → E₁} {g : F'} {g₁ : F₁'} {K₁ K₂ : List D} {K₁' K₂' : List D₁}
  {Z : F → Option (Center C)} {Z₁ : F₁ → Option (Center C)} {Z' : F' → Option (Center C)}
  {Z₁' : F₁' → Option (Center C)}

omit [Category.{v} C] [MonoidalCategory C] [Finite D']
  [Finite D₁'] in
/-- The words of the edge are the words below with each side replaced by its sides above. -/
theorem eq_flatMap_of_walk (h : M.IsVertexErasure M₁ κ v) (hd : κ d₁ = d)
    (hm : isMerged M κ v d₁ = false) (hw : walk M d = d :: K₁)
    (hw₁ : walk M₁ d₁ = d₁ :: K₁') :
    K₁ = K₁'.flatMap fun y => sides M (isMerged M κ v y) (κ y) := by
  have := tail_walk_eq_flatMap h d₁ hm
  rwa [hd, hw, hw₁] at this

open Classical in
/-- **The square of a merged cell and a vertex.** -/
theorem HasMergedCell.exists_vertexSquare
    (hM : HasMergedCell M M' ι o o' base base' em g (K₁ ++ K₂))
    (hM₁ : HasMergedCell M₁ M₁' ι₁ o₁ o₁' base₁ base₁' em₁ g₁ (K₁' ++ K₂'))
    (h : M.IsVertexErasure M₁ κ v) (hι : ∀ x, o₁.1 x = o.1 (κ x))
    (hbase : ∀ f, base (M.face (κ (base₁ f))) = κ (base₁ f))
    (hbase₁ : ∀ f, M₁.face (base₁ f) = f) (hd : κ d₁ = d) (hm : isMerged M κ v d₁ = false)
    (hr : Set.range ι = {d, M.flip d}ᶜ) (hr₁ : Set.range ι₁ = {d₁, M₁.flip d₁}ᶜ)
    (hb₁ : base (M.face d) = d) (hb₂ : base (M.face (M.flip d)) = M.flip d)
    (hw₁ : walk M d = d :: K₁) (hw₂ : walk M (M.flip d) = M.flip d :: K₂)
    (hw₁' : walk M₁ d₁ = d₁ :: K₁') (hw₂' : walk M₁ (M₁.flip d₁) = M₁.flip d₁ :: K₂')
    (hY₀ : ∀ f, Z (M.face (κ (base₁ f))) = Z₁ f) (hg : Z' g = none) (hg₁ : Z₁' g₁ = none)
    (hY : ∀ f, f ≠ g → Z (M.face (ι (base' f))) = Z' f)
    (hY₁ : ∀ f, f ≠ g₁ → Z₁ (M₁.face (ι₁ (base₁' f))) = Z₁' f) :
    ∃ (κ' : D₁' → D') (v' : D') (_ : M'.IsVertexErasure M₁' κ' v'),
      (∀ x, ι (κ' x) = κ (ι₁ x)) ∧ ι v' = v ∧ ι (M'.rot v') = M.rot v ∧
        (∀ x, o₁'.1 x = o'.1 (κ' x)) ∧
        (∀ f, base' (M'.face (κ' (base₁' f))) = κ' (base₁' f)) ∧
        (∀ f, M'.face (κ' (base₁' f)) = g ↔ f = g₁) ∧
        ∀ f, Z' (M'.face (κ' (base₁' f))) = Z₁' f := by
  have hfl : κ (M₁.flip d₁) = M.flip d := apply_flip_of_isMerged_eq_false h hd hm
  have hm' : isMerged M κ v (M₁.flip d₁) = false := (isMerged_flip h d₁).trans hm
  have hpair : ∀ z, κ z ∈ ({d, M.flip d} : Set D) ↔ z ∈ ({d₁, M₁.flip d₁} : Set D₁) := fun z => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← hfl, ← hd]
    simp only [h.injective.eq_iff]
  have hfirst : ∀ z, base (M.face (κ z)) = κ (base₁ (M₁.face z)) := fun z => by
    rw [← hbase, (h.face_eq_iff _ _).1 (hbase₁ (M₁.face z))]
  have hb₁' : base₁ (M₁.face d₁) = d₁ := h.injective (by rw [← hfirst, hd, hb₁])
  have hb₂' : base₁ (M₁.face (M₁.flip d₁)) = M₁.flip d₁ :=
    h.injective (by rw [← hfirst, hfl, hb₂])
  have hK : K₁ ++ K₂ = (K₁' ++ K₂').flatMap fun y => sides M (isMerged M κ v y) (κ y) := by
    rw [List.flatMap_append, eq_flatMap_of_walk h hd hm hw₁ hw₁',
      eq_flatMap_of_walk h hfl hm' hw₂ hw₂']
  -- the map of darts
  have hκ : ∀ x, κ (ι₁ x) ∈ Set.range ι := fun x => by
    rw [hr, Set.mem_compl_iff, hpair, ← Set.mem_compl_iff, ← hr₁]
    exact ⟨x, rfl⟩
  choose κ' hκ' using hκ
  -- first sides
  have hnew : κ' (base₁' g₁) = base' g := by
    have e₁ := hM.walk_new.trans hK
    rw [← hM₁.walk_new, List.flatMap_map] at e₁
    obtain ⟨p, hp⟩ : ∃ p, walk M₁' (base₁' g₁) = base₁' g₁ :: p :=
      ⟨_, CombinatorialMapB.iterate_eq_cons_tail _ _ (Function.minimalPeriod_pos_of_mem_periodicPts
        ((M₁'.rot⁻¹ * M₁'.flip).injective.mem_periodicPts _))⟩
    obtain ⟨q, hq⟩ : ∃ q, walk M' (base' g) = base' g :: q :=
      ⟨_, CombinatorialMapB.iterate_eq_cons_tail _ _ (Function.minimalPeriod_pos_of_mem_periodicPts
        ((M'.rot⁻¹ * M'.flip).injective.mem_periodicPts _))⟩
    have hs : ∀ (a : Bool) (y : D), ∃ r, sides M a y = y :: r := by
      intro a y
      cases a
      exacts [⟨[], rfl⟩, ⟨_, rfl⟩]
    obtain ⟨r, hr'⟩ := hs (isMerged M κ v (ι₁ (base₁' g₁))) (κ (ι₁ (base₁' g₁)))
    rw [hp, hq, List.map_cons, List.flatMap_cons, hr', List.cons_append, List.cons.injEq] at e₁
    exact hM.injective ((hκ' _).trans e₁.1.symm)
  have hold : ∀ f, f ≠ g₁ → M'.face (κ' (base₁' f)) ≠ g ∧
      base' (M'.face (κ' (base₁' f))) = κ' (base₁' f) := fun f hf => by
    have e : base₁ (M₁.face (ι₁ (base₁' f))) = ι₁ (base₁' f) := hM₁.base_old f hf
    have hout : ι₁ (base₁' f) ∉ ({d₁, M₁.flip d₁} : Set D₁) := by
      rw [← Set.mem_compl_iff, ← hr₁]
      exact ⟨_, rfl⟩
    have hne : M'.face (κ' (base₁' f)) ≠ g := fun eg => by
      have hmem : ι (κ' (base₁' f)) ∈ K₁ ++ K₂ := hM.walk_new ▸ List.mem_map_of_mem
        ((mem_walk_iff M' _ _).2 (eg.trans (hM.face_base g).symm))
      rw [hκ'] at hmem
      have hcase : ∀ z, κ (ι₁ (base₁' f)) ∈ walk M (κ z) → base₁ (M₁.face z) = z →
          z ∈ ({d₁, M₁.flip d₁} : Set D₁) → False := fun z hz hbz hmz => hout (by
        rw [mem_walk_iff, ← h.face_eq_iff] at hz
        rwa [← e, hz, hbz])
      rcases List.mem_append.1 hmem with hx | hx
      · exact hcase d₁ (by rw [hd, hw₁]; exact List.mem_cons_of_mem _ hx) hb₁' (Or.inl rfl)
      · exact hcase _ (by rw [hfl, hw₂]; exact List.mem_cons_of_mem _ hx) hb₂' (Or.inr rfl)
    refine ⟨hne, hM.injective ?_⟩
    rw [← hM.base_old _ hne, hM.face_old _ hne, hκ', hfirst, e]
  have hbase' : ∀ f, base' (M'.face (κ' (base₁' f))) = κ' (base₁' f) := fun f => by
    by_cases hf : f = g₁
    · rw [hf, hnew, hM.face_base]
    · exact (hold f hf).2
  have hwalk : ∀ f, (walk M' (κ' (base₁' f))).map ι = (walk M₁' (base₁' f)).flatMap
      fun y => sides M (isMerged M κ v (ι₁ y)) (κ (ι₁ y)) := fun f => by
    rw [← List.flatMap_map ι₁ fun y => sides M (isMerged M κ v y) (κ y)]
    by_cases hf : f = g₁
    · rw [hf, hnew, hM.walk_new, hM₁.walk_new, hK]
    · obtain ⟨hne, hb⟩ := hold f hf
      rw [← hb, hM.walk_old _ hne, hb, hκ', hM₁.walk_old f hf, hM₁.base_old f hf,
        hfirst, hM₁.base_old f hf, walk_eq_flatMap_sides h]
  -- steps
  have hstep : ∀ x, (isMerged M κ v (ι₁ x) = false →
        (M'.rot⁻¹ * M'.flip) (κ' x) = κ' ((M₁'.rot⁻¹ * M₁'.flip) x)) ∧
      (isMerged M κ v (ι₁ x) = true →
        (M'.rot⁻¹ * M'.flip) ((M'.rot⁻¹ * M'.flip) (κ' x)) = κ' ((M₁'.rot⁻¹ * M₁'.flip) x) ∧
          ι ((M'.rot⁻¹ * M'.flip) (κ' x)) = (M.rot⁻¹ * M.flip) (κ (ι₁ x))) := fun x => by
    have key := fun y (hy : y ∈ walk M₁' (base₁' (M₁'.face x))) =>
      apply_succ_of_flatMap hM.injective (κ := κ') (fun y => (sides M (isMerged M κ v (ι₁ y))
        (κ (ι₁ y))).tail) (fun y => by
          rw [hκ']
          cases isMerged M κ v (ι₁ y) <;> rfl)
        (hwalk _) Function.iterate_minimalPeriod Function.iterate_minimalPeriod rfl hy
    obtain ⟨h₁, h₂⟩ := key x ((mem_walk_iff M₁' _ _).2 (hM₁.face_base _).symm)
    refine ⟨fun e => ?_, fun e => ⟨?_, h₂ _ [] (by rw [e]; rfl)⟩⟩
    · rw [e] at h₁
      exact h₁
    · rw [e] at h₁
      exact h₁
  have hflipκ : ∀ x, isMerged M κ v (ι₁ x) = false →
      κ (M₁.flip (ι₁ x)) = M.flip (κ (ι₁ x)) := fun x hx => by
    rw [Bool.eq_false_iff, Ne, isMerged_eq_true_iff, not_or] at hx
    exact h.flip_apply _ hx.1 hx.2
  -- the vertex
  obtain ⟨v', hv⟩ : v ∈ Set.range ι := by
    rw [hr, Set.mem_compl_iff]
    rintro (e | e)
    exacts [h.ne_left d₁ (hd.trans e.symm), h.ne_left _ (hfl.trans e.symm)]
  have hfar : ∀ w, (w = v ∨ w = M.rot v) →
      ∃ x, κ (ι₁ x) = M.flip w ∧ isMerged M κ v (ι₁ x) = true := by
    intro w hw
    obtain ⟨z, hz⟩ : M.flip w ∈ Set.range κ := by
      rw [h.range_eq, Set.mem_compl_iff]
      rintro (e | e) <;> rcases hw with rfl | rfl
      · exact M.flip_ne _ e
      · exact h.rot_ne_flip (by rw [← M.flip_flip (M.rot v), e])
      · exact h.rot_ne_flip (Set.mem_singleton_iff.1 e).symm
      · exact M.flip_ne _ (Set.mem_singleton_iff.1 e)
    have hzm : isMerged M κ v z = true := (isMerged_eq_true_iff z).2 (by
      rcases hw with rfl | rfl
      exacts [Or.inl hz, Or.inr hz])
    obtain ⟨x, rfl⟩ : z ∈ Set.range ι₁ := by
      rw [hr₁, Set.mem_compl_iff]
      rintro (rfl | rfl)
      exacts [by simp [hm] at hzm, by simp [hm'] at hzm]
    exact ⟨x, hz, hzm⟩
  have hrot : ∀ y, M'.rot ((M'.rot⁻¹ * M'.flip) y) = M'.flip y := fun y => by simp
  obtain ⟨x₂, hx₂, hm₂⟩ := hfar (M.rot v) (Or.inr rfl)
  obtain ⟨x₁, hx₁, hm₁⟩ := hfar v (Or.inl rfl)
  have hvx : (M'.rot⁻¹ * M'.flip) (κ' x₂) = v' := hM.injective (by
    rw [((hstep x₂).2 hm₂).2, hx₂, Equiv.Perm.mul_apply, M.flip_flip, hv]
    simp)
  have hrv : ι (M'.rot v') = M.rot v := by
    rw [← hvx, hrot, hM.flip_apply, hκ', hx₂, M.flip_flip]
  have hrx : (M'.rot⁻¹ * M'.flip) (κ' x₁) = M'.rot v' := hM.injective (by
    rw [((hstep x₁).2 hm₁).2, hx₁, Equiv.Perm.mul_apply, M.flip_flip, hrv]
    exact Equiv.Perm.inv_eq_iff_eq.2 h.rot_rot.symm)
  refine ⟨κ', v', ⟨hM.injective ?_, fun e => h.rot_ne ?_, fun e => h.rot_ne_flip ?_,
    fun x y e => hM₁.injective (h.injective (by rw [← hκ', e, hκ'])), ?_, fun x => ?_,
    fun x hx hx' => ?_, fun x hx => hM.injective ?_⟩, hκ', hv, hrv, fun x => ?_, hbase', fun f => ?_,
    fun f => ?_⟩
  · rw [← hrx, hrot, hM.flip_apply, hκ', hx₁, M.flip_flip, hv]
  · rw [← hrv, e, hv]
  · rw [← hrv, e, hM.flip_apply, hv]
  · ext y
    have hy : ι y ∈ Set.range κ ↔ y ∉ ({v', M'.rot v'} : Set D') := by
      rw [h.range_eq, Set.mem_compl_iff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [← hrv, ← hv, hM.injective.eq_iff, hM.injective.eq_iff]
    refine ⟨?_, fun hy' => ?_⟩
    · rintro ⟨x, rfl⟩
      exact hy.1 ⟨ι₁ x, (hκ' x).symm⟩
    · obtain ⟨z, hz⟩ := hy.2 hy'
      have hzn : z ∈ Set.range ι₁ := by
        rw [hr₁, Set.mem_compl_iff, ← hpair, hz, ← Set.mem_compl_iff, ← hr]
        exact ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hzn
      exact ⟨x, hM.injective ((hκ' x).trans hz)⟩
  · obtain ⟨z, rfl⟩ := (M₁'.rot⁻¹ * M₁'.flip).surjective x
    have e : M₁'.rot ((M₁'.rot⁻¹ * M₁'.flip) z) = M₁'.flip z := by simp
    rw [e]
    apply hM.injective
    cases hz : isMerged M κ v (ι₁ z) with
    | false =>
      rw [← (hstep z).1 hz, hrot, hM.flip_apply, hκ',
        hκ', hM₁.flip_apply, hflipκ z hz]
    | true =>
      rw [← ((hstep z).2 hz).1, hrot, hM.flip_apply,
        ((hstep z).2 hz).2, hκ', hM₁.flip_apply,
        h.faceStep_eq_flip _ ((isMerged_eq_true_iff _).1 hz), M.flip_flip]
  · apply hM.injective
    rw [hκ', hM₁.flip_apply, hM.flip_apply, hκ']
    refine h.flip_apply _ (fun e => hx (hM.injective ?_)) fun e => hx' (hM.injective ?_)
    · rw [hκ', e, hM.flip_apply, hv]
    · rw [hκ', e, hM.flip_apply, hrv]
  · rw [hκ', hM₁.flip_apply, hM.flip_apply, hrv,
      h.flip_apply_flip _ (by rw [← hκ', hx, hM.flip_apply, hv])]
  · rw [hM₁.orientation_eq, hι, hM.orientation_eq, hκ']
  · by_cases hf : f = g₁
    · exact iff_of_true (by rw [hf, hnew, hM.face_base]) hf
    · exact iff_of_false (hold f hf).1 hf
  · by_cases hf : f = g₁
    · rw [hf, hnew, hM.face_base, hg, hg₁]
    · obtain ⟨hne, hb⟩ := hold f hf
      rw [← hY _ hne, hM.face_old _ hne, hκ', ← hY₁ f hf, ← hY₀,
        (h.face_eq_iff _ _).1 (hbase₁ (M₁.face (ι₁ (base₁' f))))]

end ShortProofs.TuraevViroExtended

end
