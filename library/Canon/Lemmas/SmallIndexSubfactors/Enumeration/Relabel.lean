/-
States that differ only in the order of their vertices.
-/
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Truncation

/-!
# States up to relabelling

Two states describe the same pair of graphs when one is turned into the other by permuting the
units of each depth and exchanging the two vertices of a pair of dual ones, the rows following
the new order of the depth below. The search needs only one state of each kind.

## Main results

* `SmallIndexSubfactors.Enumeration.sameUpTo`: the test for this relation.
* `SmallIndexSubfactors.Enumeration.IsTruncationFrom.exists_of_sameUpTo`: the test is sound.
-/

namespace SmallIndexSubfactors.Enumeration

open Subfactor.Gap

/-- A row read in a new order of the depth below: entry `j` is the old entry `π[j]`. -/
def permRow (π row : List ℕ) : List ℕ :=
  π.map fun i => row.getD i 0

/-- The ways of writing `target` with one variant of each item, every item used once: the tags
of the variants used. -/
def pickings {α β : Type*} [DecidableEq α] [DecidableEq β] :
    List (List (α × β)) → List β → List (List α)
  | items, [] => if items.isEmpty then [[]] else []
  | items, b :: bs => items.flatMap fun vs =>
      ((vs.filter fun v => v.2 == b).map Prod.fst).flatMap fun a =>
        (pickings (items.erase vs) bs).map (a :: ·)

/-- The items of an odd depth: each pair of rows, tagged with its position. -/
def pairedItems (π π' : List ℕ) :
    ℕ → List (List ℕ × List ℕ) → List (List (List ℕ × (List ℕ × List ℕ)))
  | _, [] => []
  | p, a :: l => [([p], (permRow π a.1, permRow π' a.2))] :: pairedItems π π' (p + 1) l

/-- The items of an even depth: each unit in both orientations, tagged with its positions. -/
def orbitItems (π : List ℕ) :
    ℕ → List (List ℕ ⊕ List ℕ × List ℕ) → List (List (List ℕ × (List ℕ ⊕ List ℕ × List ℕ)))
  | _, [] => []
  | p, Sum.inl a :: l => [([p], Sum.inl (permRow π a))] :: orbitItems π (p + 1) l
  | p, Sum.inr (a, b) :: l =>
      [([p, p + 1], Sum.inr (permRow π a, permRow π b)),
        ([p + 1, p], Sum.inr (permRow π b, permRow π a))] :: orbitItems π (p + 2) l

/-- The second list of depths is the first one up to relabelling, where the depth below the first
entries has been put into the orders `π`, `π'`. -/
def sameFrom : List ℕ → List ℕ → List LevelUnits → List LevelUnits → Bool
  | _, _, [], [] => true
  | π, π', .odd u :: s, .odd u' :: t =>
      (pickings (pairedItems π π' 0 u) u').any fun ρ => sameFrom ρ.flatten ρ.flatten s t
  | π, π', .even l r :: s, .even l' r' :: t =>
      (pickings (orbitItems π 0 l) l').any fun ρ =>
        (pickings (orbitItems π' 0 r) r').any fun ρ' => sameFrom ρ.flatten ρ'.flatten s t
  | _, _, _, _ => false

/-- The second state is the first up to relabelling. -/
def sameUpTo (s t : List LevelUnits) : Bool :=
  sameFrom [0] [0] s t

/-- A number made of the sizes of the depths of a state, both graphs together: a cheap invariant
of relabelling and of the exchange of the two graphs, by which candidates for `sameUpTo` are
sorted out. Recursor and `Nat` operations are for the kernel. -/
noncomputable def sizeCode (s : List LevelUnits) : ℕ :=
  List.rec (motive := fun _ => ℕ) 1
    (fun u _ a => Nat.add (Nat.mul a 256) (Nat.add u.leftRows.length u.rightRows.length)) s

/-- Two states have depths of the same sizes. -/
noncomputable def sameSizes (s t : List LevelUnits) : Bool :=
  Nat.beq (sizeCode s) (sizeCode t)

/-- A pairing of the points with the items stays one when a point and its item are taken out. -/
theorem forall₂_erase {ι γ : Type*} [BEq γ] [LawfulBEq γ] {R : ι → γ → Prop} :
    ∀ {os : List ι} {items : List γ}, List.Forall₂ R os items → ∀ {x : γ}, x ∈ items →
      ∃ v os₀, R v x ∧ os.Perm (v :: os₀) ∧ List.Forall₂ R os₀ (items.erase x)
  | _, _, .nil, x, hx => by simp at hx
  | _, _, .cons (a := a) (b := b) (l₁ := l₁) hab h, x, hx => by
    classical
    by_cases hbx : b = x
    · subst hbx
      exact ⟨a, l₁, hab, List.Perm.refl _, by rw [List.erase_cons_head]; exact h⟩
    · obtain ⟨v, os₀, hv, hp, hf⟩ :=
        forall₂_erase h ((List.mem_cons.1 hx).resolve_left (Ne.symm hbx))
      refine ⟨v, a :: os₀, hv, (hp.cons a).trans (List.Perm.swap _ _ _), ?_⟩
      rw [List.erase_cons_tail (by simpa using hbx)]
      exact List.Forall₂.cons hab hf

/-- What a picking is: if the variants of each item are those of the points with the same list
`f`, up to order, the tags and targets are those of such points, which write out the same
elements. -/
theorem exists_of_mem_pickings {ι κ α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : ι → List κ} {tag : ι → α} {key : ι → β} :
    ∀ {target : List β} {os : List ι} {items : List (List (α × β))} {res : List α},
      List.Forall₂ (fun v vs => ∀ x ∈ vs, ∃ v', (f v').Perm (f v) ∧ x = (tag v', key v')) os items →
      res ∈ pickings items target →
      ∃ os' : List ι, (os'.flatMap f).Perm (os.flatMap f) ∧ res = os'.map tag ∧ target = os'.map key
  | [], os, items, res, h, hres => by
    rw [pickings] at hres
    split_ifs at hres with he
    · rw [List.isEmpty_iff] at he
      subst he
      cases h
      exact ⟨[], List.Perm.refl _, by simpa using hres, rfl⟩
    · simp at hres
  | b :: bs, os, items, res, h, hres => by
    simp only [pickings, List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq] at hres
    obtain ⟨vs, hvs, a, ⟨x, ⟨hx, hxb⟩, rfl⟩, rest, hrest, rfl⟩ := hres
    obtain ⟨v, os₀, hv, hperm, hf⟩ := forall₂_erase h hvs
    obtain ⟨v', hv', rfl⟩ := hv x hx
    obtain ⟨os', hp, rfl, rfl⟩ := exists_of_mem_pickings hf hrest
    refine ⟨v' :: os', ?_, rfl, by rw [← hxb, List.map_cons]⟩
    refine List.Perm.trans ?_ (hperm.flatMap_right f).symm
    rw [List.flatMap_cons, List.flatMap_cons]
    exact hv'.append hp

/-- Positions are preserved by an injective map. -/
theorem idxOf_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (a : α) : ∀ l : List α, (l.map f).idxOf (f a) = l.idxOf a
  | [] => rfl
  | b :: l => by
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, idxOf_map_of_injective hf a l]
    by_cases h : b = a
    · subst h; simp
    · rw [beq_eq_false_iff_ne.2 h, beq_eq_false_iff_ne.2 (hf.ne h)]

/-- Writing each value as a one-element list and joining gives the list of values. -/
theorem flatten_map_singleton {α β : Type*} (g : α → β) :
    ∀ l : List α, (l.map fun a => [g a]).flatten = l.map g
  | [] => rfl
  | a :: l => by simp [flatten_map_singleton g l]

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'}

/-- The row to a reordered depth is the row read in the new order. -/
theorem permRow_map_idxOf [DecidableEq V] {prev newprev : List V} (h : newprev.Perm prev)
    (w : V) : permRow (newprev.map prev.idxOf) (levelRow G prev w) = levelRow G newprev w := by
  rw [permRow, levelRow, levelRow, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  have hlt : prev.idxOf x < prev.length := List.idxOf_lt_length_iff.2 (h.mem_iff.1 hx)
  simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt, Option.map_some, Option.getD_some]

/-- The position of an element in the whole list, after a part of length `p`. -/
theorem idxOf_append_cons [DecidableEq V] {pre rest : List V} {x : V}
    (hnd : (pre ++ x :: rest).Nodup) : (pre ++ x :: rest).idxOf x = pre.length := by
  have h := (List.nodup_append.1 hnd).2.2
  rw [List.idxOf_append_of_notMem fun hm => h x hm x List.mem_cons_self rfl, List.idxOf_cons_self,
    Nat.add_zero]

/-- The items of an odd depth are those of its vertices. -/
theorem forall₂_pairedItems {α : Type*} [DecidableEq V] (val : α → V)
    (key key' : α → List ℕ × List ℕ) {π π' : List ℕ}
    (hkey : ∀ v, (permRow π (key v).1, permRow π' (key v).2) = key' v) :
    ∀ (ws : List α) (pre : List V), (pre ++ ws.map val).Nodup →
      List.Forall₂ (fun v vs => ∀ x ∈ vs, ∃ v', [v'].Perm [v] ∧
        x = (([v'].map fun z => (pre ++ ws.map val).idxOf (val z)), key' v'))
        ws (pairedItems π π' pre.length (ws.map key))
  | [], _, _ => List.Forall₂.nil
  | v :: ws, pre, hnd => by
    simp only [List.map_cons, pairedItems]
    refine List.Forall₂.cons (fun x hx => ⟨v, List.Perm.refl _, ?_⟩) ?_
    · rw [List.mem_singleton] at hx
      rw [List.map_cons] at hnd
      simp only [hx, hkey, List.map_nil, idxOf_append_cons hnd]
    · have hl : pre.length + 1 = (pre ++ [val v]).length := by simp
      have happ : pre ++ val v :: ws.map val = pre ++ [val v] ++ ws.map val := by simp
      rw [List.map_cons] at hnd
      simp only [List.map_nil] at *
      rw [happ, hl]
      exact forall₂_pairedItems val key key' hkey ws (pre ++ [val v]) (happ ▸ hnd)

/-- The items of an even depth are those of its orbits in either orientation. -/
theorem forall₂_orbitItems {α : Type*} [DecidableEq V] [DecidableEq α] (val : α → V) (τ : α → α)
    (hτ : ∀ v, τ (τ v) = v) (key key' : α → List ℕ) {π : List ℕ}
    (hkey : ∀ v, permRow π (key v) = key' v) :
    ∀ (os : List α) (pre : List V), (pre ++ (os.flatMap (orbitList τ)).map val).Nodup →
      List.Forall₂ (fun v vs => ∀ x ∈ vs, ∃ v', (orbitList τ v').Perm (orbitList τ v) ∧
        x = ((orbitList τ v').map fun z =>
          (pre ++ (os.flatMap (orbitList τ)).map val).idxOf (val z), orbitUnit τ key' v'))
        os (orbitItems π pre.length (os.map (orbitUnit τ key)))
  | [], _, _ => List.Forall₂.nil
  | v :: os, pre, hnd => by
    have happ : pre ++ ((v :: os).flatMap (orbitList τ)).map val =
        pre ++ (orbitList τ v).map val ++ (os.flatMap (orbitList τ)).map val := by simp
    rw [happ] at hnd ⊢
    have ih := forall₂_orbitItems val τ hτ key key' hkey os (pre ++ (orbitList τ v).map val) hnd
    by_cases hfix : τ v = v
    · have hol : orbitList τ v = [v] := if_pos hfix
      rw [hol, List.map_singleton] at hnd ih
      rw [List.map_cons, orbitUnit, if_pos hfix, orbitItems]
      refine List.Forall₂.cons (fun x hx => ⟨v, List.Perm.refl _, ?_⟩) ?_
      · rw [List.mem_singleton] at hx
        rw [hx, orbitUnit, if_pos hfix, hkey, hol, List.map_singleton]
        rw [List.append_assoc, List.singleton_append] at hnd
        rw [List.map_singleton, List.append_assoc, List.singleton_append]
        rw [idxOf_append_cons hnd]
      · rw [List.length_append, List.length_singleton] at ih
        rw [hol, List.map_singleton]
        exact ih
    · have hol : orbitList τ v = [v, τ v] := if_neg hfix
      rw [hol] at hnd ih
      simp only [List.map_cons, List.map_nil] at hnd ih
      rw [List.map_cons, orbitUnit, if_neg hfix, orbitItems]
      have hnd1 : (pre ++ val v :: ([val (τ v)] ++ (os.flatMap (orbitList τ)).map val)).Nodup := by
        simpa [List.append_assoc] using hnd
      have hnd2 : ((pre ++ [val v]) ++ val (τ v) :: (os.flatMap (orbitList τ)).map val).Nodup := by
        simpa [List.append_assoc] using hnd
      have h1 : (pre ++ [val v, val (τ v)] ++ (os.flatMap (orbitList τ)).map val).idxOf (val v) =
          pre.length := by simpa [List.append_assoc] using idxOf_append_cons hnd1
      have h2 : (pre ++ [val v, val (τ v)] ++ (os.flatMap (orbitList τ)).map val).idxOf
          (val (τ v)) = pre.length + 1 := by
        simpa [List.append_assoc] using idxOf_append_cons hnd2
      refine List.Forall₂.cons (fun x hx => ?_) ?_
      · rw [hol]
        rcases List.mem_cons.1 hx with rfl | hx
        · refine ⟨v, by rw [hol], ?_⟩
          simp only [hol, orbitUnit, if_neg hfix, hkey, List.map_cons, List.map_nil, h1, h2]
        · rw [List.mem_singleton] at hx
          subst hx
          have hfix' : τ (τ v) ≠ τ v := fun h => hfix (by rw [← h, hτ])
          have hol' : orbitList τ (τ v) = [τ v, v] := by rw [orbitList, if_neg hfix', hτ]
          refine ⟨τ v, by rw [hol']; exact List.Perm.swap _ _ _, ?_⟩
          simp only [hol', orbitUnit, hτ, if_neg (Ne.symm hfix), hkey, List.map_cons, List.map_nil,
            h1, h2]
      · rw [List.length_append] at ih
        rw [hol]
        simp only [List.map_cons, List.map_nil]
        exact ih

/-- A depth in a new order enumerates the same vertices. -/
theorem IsLevelList.of_perm {n : ℕ} {l l' : List V} (h : IsLevelList G n l) (hp : l'.Perm l) :
    IsLevelList G n l' :=
  ⟨hp.nodup_iff.2 h.1, fun v => hp.mem_iff.trans (h.2 v)⟩

open Classical in
/-- The induction along the depths: `s₀`, `t₀` are done and their last depths differ by the
orders `π`, `π'`. -/
theorem exists_of_sameFrom {D : DepthMatching G G'} {m : ℕ} {lv : ℕ → List V}
    {lv' : ℕ → List V'} :
    ∀ {s t s₀ t₀ : List LevelUnits} {kv : ℕ → List V} {kv' : ℕ → List V'} {π π' : List ℕ},
      IsTruncationFrom D m lv lv' (s₀ ++ s) → IsTruncationFrom D m kv kv' t₀ →
      s₀.length = t₀.length →
      (kv t₀.length).Perm (lv s₀.length) → π = (kv t₀.length).map (lv s₀.length).idxOf →
      (kv' t₀.length).Perm (lv' s₀.length) → π' = (kv' t₀.length).map (lv' s₀.length).idxOf →
      sameFrom π π' s t = true → ∃ jv jv', IsTruncationFrom D m jv jv' (t₀ ++ t)
  | [], [], _, _, kv, kv', _, _, _, hk, _, _, _, _, _, _ =>
    ⟨kv, kv', by rw [List.append_nil]; exact hk⟩
  | .odd u :: s, .odd u' :: t, s₀, t₀, kv, kv', π, π', hs, hk, hlen, hp, hπ, hp', hπ', h => by
    simp only [sameFrom, List.any_eq_true] at h
    obtain ⟨ρ, hρ, hrec⟩ := h
    have hlt : s₀.length < (s₀ ++ .odd u :: s).length := by simp
    obtain ⟨hodd, ws, hn, hn', hu⟩ : ∃ (h : Odd (m + s₀.length + 1))
        (ws : List {v // G.depth v = m + s₀.length + 1}),
        lv (s₀.length + 1) = ws.map Subtype.val ∧
        lv' (s₀.length + 1) = ws.map (fun v => (D.across _ h v).1) ∧
        u = ws.map fun v => (levelRow G (lv s₀.length) v.1,
          levelRow G' (lv' s₀.length) (D.across _ h v).1) := by
      have := hs.describes s₀.length hlt
      rwa [List.getElem_append_right le_rfl, getElem_congr_idx (Nat.sub_self _)] at this
    have hnd := (hs.isLevelList_left (s₀.length + 1) (by simp)).1
    rw [hn] at hnd
    subst hu
    have hitems := forall₂_pairedItems Subtype.val
      (fun v : {v // G.depth v = m + s₀.length + 1} => (levelRow G (lv s₀.length) v.1,
        levelRow G' (lv' s₀.length) (D.across _ hodd v).1))
      (fun v => (levelRow G (kv t₀.length) v.1, levelRow G' (kv' t₀.length) (D.across _ hodd v).1))
      (π := π) (π' := π') (fun v => by rw [hπ, hπ', permRow_map_idxOf hp, permRow_map_idxOf hp'])
      ws [] (by simpa using hnd)
    obtain ⟨ws', hperm, rfl, rfl⟩ := exists_of_mem_pickings (f := fun v => [v]) hitems hρ
    simp only [List.flatMap_singleton'] at hperm
    let next := ws'.map Subtype.val
    let next' := ws'.map fun v => (D.across _ hodd v).1
    have hl : next.Perm (lv (s₀.length + 1)) := hn ▸ hperm.map _
    have hl' : next'.Perm (lv' (s₀.length + 1)) := hn' ▸ hperm.map _
    have hidx : (ws'.map fun v => [v].map fun z => ([] ++ ws.map Subtype.val).idxOf z.1).flatten =
        next.map (lv (s₀.length + 1)).idxOf := by
      rw [List.nil_append, ← hn]
      simp only [next, List.map_singleton, flatten_map_singleton, List.map_map, Function.comp_def]
    have hidx' : next'.map (lv' (s₀.length + 1)).idxOf = next.map (lv (s₀.length + 1)).idxOf := by
      simp only [next, next', hn, hn', List.map_map]
      refine List.map_congr_left fun v _ => ?_
      simp only [Function.comp_apply]
      rw [idxOf_map_of_injective Subtype.val_injective, idxOf_map_of_injective
        (f := fun v : {v // G.depth v = m + s₀.length + 1} => (D.across _ hodd v).1)
        (Subtype.val_injective.comp (D.across _ hodd).injective)]
    rw [hidx] at hrec
    have hsl : m + s₀.length + 1 = m + t₀.length + 1 := by rw [hlen]
    have hkt : IsTruncationFrom D m (Function.update kv (t₀.length + 1) next)
        (Function.update kv' (t₀.length + 1) next')
        (t₀ ++ [.odd (ws'.map fun v => (levelRow G (kv t₀.length) v.1,
          levelRow G' (kv' t₀.length) (D.across _ hodd v).1))]) := by
      refine hk.concat (hsl ▸ (hs.isLevelList_left (s₀.length + 1) (by simp)).of_perm hl)
        (hsl ▸ (hs.isLevelList_right (s₀.length + 1) (by simp)).of_perm hl') ?_
      rw [← hlen]
      exact ⟨hodd, ws', rfl, rfl, rfl⟩
    have := exists_of_sameFrom (s := s) (t := t) (s₀ := s₀ ++ [.odd _])
      (t₀ := t₀ ++ [.odd _]) (by rw [List.append_assoc]; exact hs) hkt (by simp [hlen])
      (by simpa [hlen] using hl) (by simp [hlen]) (by simpa [hlen] using hl')
      (by simpa [hlen] using hidx'.symm) hrec
    simpa [List.append_assoc] using this
  | .even l r :: s, .even l' r' :: t, s₀, t₀, kv, kv', π, π', hs, hk, hlen, hp, hπ, hp', hπ',
      h => by
    simp only [sameFrom, List.any_eq_true] at h
    obtain ⟨ρ, hρ, ρ', hρ', hrec⟩ := h
    have hlt : s₀.length < (s₀ ++ .even l r :: s).length := by simp
    obtain ⟨heven, os, os', hn, hn', hl₀, hr₀⟩ : Even (m + s₀.length + 1) ∧
        ∃ (os : List {v // G.depth v = m + s₀.length + 1})
          (os' : List {v // G'.depth v = m + s₀.length + 1}),
        lv (s₀.length + 1) = (os.flatMap (orbitList (D.left _))).map Subtype.val ∧
        lv' (s₀.length + 1) = (os'.flatMap (orbitList (D.right _))).map Subtype.val ∧
        l = os.map (orbitUnit (D.left _) fun v => levelRow G (lv s₀.length) v.1) ∧
        r = os'.map (orbitUnit (D.right _) fun v => levelRow G' (lv' s₀.length) v.1) := by
      have := hs.describes s₀.length hlt
      rwa [List.getElem_append_right le_rfl, getElem_congr_idx (Nat.sub_self _)] at this
    have hnd := (hs.isLevelList_left (s₀.length + 1) (by simp)).1
    have hnd' := (hs.isLevelList_right (s₀.length + 1) (by simp)).1
    rw [hn] at hnd
    rw [hn'] at hnd'
    subst hl₀
    subst hr₀
    have hitems := forall₂_orbitItems Subtype.val (D.left _) (D.left_left _)
      (fun v : {v // G.depth v = m + s₀.length + 1} => levelRow G (lv s₀.length) v.1)
      (fun v => levelRow G (kv t₀.length) v.1) (π := π)
      (fun v => by rw [hπ, permRow_map_idxOf hp]) os [] (by simpa using hnd)
    have hitems' := forall₂_orbitItems Subtype.val (D.right _) (D.right_right _)
      (fun v : {v // G'.depth v = m + s₀.length + 1} => levelRow G' (lv' s₀.length) v.1)
      (fun v => levelRow G' (kv' t₀.length) v.1) (π := π')
      (fun v => by rw [hπ', permRow_map_idxOf hp']) os' [] (by simpa using hnd')
    obtain ⟨os₁, hperm, rfl, rfl⟩ := exists_of_mem_pickings hitems hρ
    obtain ⟨os₁', hperm', rfl, rfl⟩ := exists_of_mem_pickings hitems' hρ'
    let next := (os₁.flatMap (orbitList (D.left _))).map Subtype.val
    let next' := (os₁'.flatMap (orbitList (D.right _))).map Subtype.val
    have hl : next.Perm (lv (s₀.length + 1)) := hn ▸ hperm.map _
    have hl' : next'.Perm (lv' (s₀.length + 1)) := hn' ▸ hperm'.map _
    rw [List.nil_append, List.nil_append, ← hn, ← hn', ← List.flatMap_def, ← List.flatMap_def,
      ← List.map_flatMap, ← List.map_flatMap] at hrec
    have hsl : m + s₀.length + 1 = m + t₀.length + 1 := by rw [hlen]
    have hkt : IsTruncationFrom D m (Function.update kv (t₀.length + 1) next)
        (Function.update kv' (t₀.length + 1) next')
        (t₀ ++ [.even (os₁.map (orbitUnit (D.left _) fun v => levelRow G (kv t₀.length) v.1))
          (os₁'.map (orbitUnit (D.right _) fun v => levelRow G' (kv' t₀.length) v.1))]) := by
      refine hk.concat (hsl ▸ (hs.isLevelList_left (s₀.length + 1) (by simp)).of_perm hl)
        (hsl ▸ (hs.isLevelList_right (s₀.length + 1) (by simp)).of_perm hl') ?_
      rw [← hlen]
      exact ⟨heven, os₁, os₁', rfl, rfl, rfl, rfl⟩
    have := exists_of_sameFrom (s := s) (t := t) (s₀ := s₀ ++ [.even _ _])
      (t₀ := t₀ ++ [.even _ _]) (by rw [List.append_assoc]; exact hs) hkt (by simp [hlen])
      (by simpa [hlen] using hl) (by simp [hlen, next])
      (by simpa [hlen] using hl') (by simp [hlen, next']) hrec
    simpa [List.append_assoc] using this
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [sameFrom] at h
  | .odd _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [sameFrom] at h
  | .odd _ :: _, .even _ _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by
    simp [sameFrom] at h
  | .even _ _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [sameFrom] at h
  | .even _ _ :: _, .odd _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by
    simp [sameFrom] at h

/-- **Relabelling.** A state that a truncation equals up to relabelling records a truncation too. -/
theorem IsTruncationFrom.exists_of_sameUpTo {D : DepthMatching G G'} {m : ℕ} {lv : ℕ → List V}
    {lv' : ℕ → List V'} {s t : List LevelUnits} (h : IsTruncationFrom D m lv lv' s)
    (hst : sameUpTo s t = true) : ∃ kv kv', IsTruncationFrom D m kv kv' t := by
  classical
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h.length_left
  obtain ⟨a', ha'⟩ := List.length_eq_one_iff.1 h.length_right
  have h0 : IsTruncationFrom D m lv lv' [] :=
    ⟨h.even, h.length_left, h.length_right,
      fun i hi => h.isLevelList_left i (le_trans hi (Nat.zero_le _)),
      fun i hi => h.isLevelList_right i (le_trans hi (Nat.zero_le _)),
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  exact exists_of_sameFrom (s₀ := []) (t₀ := []) (s := s) (t := t) h h0 rfl (List.Perm.refl _)
    (by simp [ha]) (List.Perm.refl _) (by simp [ha']) hst

end SmallIndexSubfactors.Enumeration
