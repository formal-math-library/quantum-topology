import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation

/-!
# Coherence of moves across the squares of a cube

Points lie over finite sets of colours and are joined by steps that add one colour. If across
each square every two-step path has exactly one partner in the other order, and going round the
six orders of three colours brings every path back, then two paths with the same colours in the
same order are equal as soon as square moves join them. This is the word problem of the symmetric
group, solved by sorting.
-/

namespace Canon

namespace LinkHomology

/-- Steps between points over finite sets of colours, with a relation `pairs a b h k` that picks,
for a path through `h` adding `a` then `b`, the point `k` of the path adding `b` then `a`. -/
structure ColouredSteps (C X : Type*) [DecidableEq C] where
  /-- The colours below a point. -/
  colours : X → Finset C
  /-- A step that adds one colour. -/
  Step : C → X → X → Prop
  /-- The choice across a square. -/
  pairs : C → C → X → X → Prop
  colours_step : ∀ {a g h}, Step a g h → a ∉ colours g ∧ colours h = insert a (colours g)

namespace ColouredSteps

variable {C X : Type*} [DecidableEq C] (S : ColouredSteps C X)

/-- The two sides of a square: `g → h → y` adds `a` then `b`, and `g → k → y` is its partner. -/
def Partner (g : X) (a b : C) (h y k : X) : Prop :=
  S.Step a g h ∧ S.Step b h y ∧ S.Step b g k ∧ S.Step a k y ∧ S.pairs a b h k

/-- A list of steps is a path from a point. -/
def IsPath : X → List (C × X) → Prop
  | _, [] => True
  | g, (a, h) :: w => S.Step a g h ∧ IsPath h w

/-- The end of a path. -/
def endPoint : X → List (C × X) → X
  | g, [] => g
  | _, (_, h) :: w => endPoint h w

/-- One move across a square. -/
inductive Move : X → List (C × X) → List (C × X) → Prop
  | square {g h y k : X} {a b : C} (t : List (C × X)) (hp : S.Partner g a b h y k) :
      Move g ((a, h) :: (b, y) :: t) ((b, k) :: (a, y) :: t)
  | tail {g h : X} {w v : List (C × X)} (a : C) (hm : Move h w v) :
      Move g ((a, h) :: w) ((a, h) :: v)

/-- The colour `c` of a path is moved to the front, the first step then ending at `k`. -/
inductive Pull (c : C) : X → List (C × X) → X → List (C × X) → Prop
  | here {g k : X} (t : List (C × X)) : Pull c g ((c, k) :: t) k t
  | skip {g h y k : X} {t t' : List (C × X)} (a : C) (hac : a ≠ c) (ht : Pull c h t y t')
      (hp : S.Partner g a c h y k) : Pull c g ((a, h) :: t) k ((a, y) :: t')

/-- Paths joined by moves. -/
def Related (g : X) : List (C × X) → List (C × X) → Prop := Relation.EqvGen (S.Move g)

/-- Every square has exactly one partner for each of its paths, partners are mutual, and the
six moves round three colours return to the path they start from. -/
structure IsCoherent : Prop where
  existsUnique_partner : ∀ {g a b h y}, S.Step a g h → S.Step b h y → ∃! k, S.Partner g a b h y k
  partner_symm : ∀ {g a b h y k}, S.Partner g a b h y k → S.Partner g b a k y h
  hexagon : ∀ {g a b c h y z k m k' m' h' y'}, S.Partner g a b h y k →
    S.Partner k a c y z m → S.Partner g b c k m k' → S.Partner k' b a m z m' →
    S.Partner g c a k' m' h' → S.Partner h' c b m' z y' → h' = h ∧ y' = y

variable {S}

theorem colours_endPoint : ∀ {w : List (C × X)} {g : X}, S.IsPath g w →
    S.colours (endPoint g w) = S.colours g ∪ (w.map Prod.fst).toFinset
  | [], g, _ => by simp [endPoint]
  | (a, h) :: w, g, hw => by
    rw [endPoint, colours_endPoint hw.2, (S.colours_step hw.1).2, List.map_cons,
      List.toFinset_cons, Finset.union_insert, Finset.insert_union]

omit [DecidableEq C] in
theorem endPoint_append (g : X) : ∀ w v : List (C × X),
    endPoint g (w ++ v) = endPoint (endPoint g w) v
  | [], _ => rfl
  | (_, h) :: w, v => endPoint_append h w v

theorem isPath_append {g : X} : ∀ {w v : List (C × X)},
    S.IsPath g (w ++ v) ↔ S.IsPath g w ∧ S.IsPath (endPoint g w) v
  | [], _ => by simp [IsPath, endPoint]
  | (a, h) :: w, v => by
    simp only [List.cons_append, IsPath, endPoint, isPath_append (g := h), and_assoc]

theorem Move.perm {g : X} {w v : List (C × X)} (hm : S.Move g w v) :
    (w.map Prod.fst).Perm (v.map Prod.fst) := by
  induction hm with
  | square t => exact List.Perm.swap _ _ _
  | tail a _ ih => exact ih.cons a

theorem Move.isPath_iff {g : X} {w v : List (C × X)} (hm : S.Move g w v) :
    (S.IsPath g w ↔ S.IsPath g v) ∧ endPoint g w = endPoint g v := by
  induction hm with
  | square t hp =>
    obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hp
    exact ⟨⟨fun h => ⟨h₃, h₄, h.2.2⟩, fun h => ⟨h₁, h₂, h.2.2⟩⟩, rfl⟩
  | tail a _ ih => exact ⟨and_congr_right' ih.1, ih.2⟩

theorem Related.tail {g h : X} {w v : List (C × X)} (a : C) (hr : S.Related h w v) :
    S.Related g ((a, h) :: w) ((a, h) :: v) := by
  induction hr with
  | rel _ _ h => exact .rel _ _ (.tail a h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem Move.append_right {g : X} {w v : List (C × X)} (hm : S.Move g w v) (t : List (C × X)) :
    S.Move g (w ++ t) (v ++ t) := by
  induction hm with
  | square r hp => exact .square (r ++ t) hp
  | tail a _ ih => exact .tail a ih

theorem Related.append_left {g : X} {w v v' : List (C × X)}
    (hr : S.Related (endPoint g w) v v') : S.Related g (w ++ v) (w ++ v') := by
  induction w generalizing g with
  | nil => exact hr
  | cons p w ih => exact (ih hr).tail p.1

theorem Related.append_right {g : X} {w w' : List (C × X)} (hr : S.Related g w w')
    (t : List (C × X)) : S.Related g (w ++ t) (w' ++ t) := by
  induction hr with
  | rel _ _ h => exact .rel _ _ (h.append_right t)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem Related.isPath_iff {g : X} {w v : List (C × X)} (hr : S.Related g w v) :
    (S.IsPath g w ↔ S.IsPath g v) ∧ endPoint g w = endPoint g v ∧
      (w.map Prod.fst).Perm (v.map Prod.fst) := by
  induction hr with
  | rel _ _ h => exact ⟨h.isPath_iff.1, h.isPath_iff.2, h.perm⟩
  | refl => exact ⟨Iff.rfl, rfl, .refl _⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, ih₁.2.1.trans ih₂.2.1, ih₁.2.2.trans ih₂.2.2⟩

theorem Pull.spec {c : C} {g k : X} {w w' : List (C × X)} (hp : S.Pull c g w k w')
    (hw : S.IsPath g w) :
    S.Step c g k ∧ S.IsPath k w' ∧ S.Related g w ((c, k) :: w') ∧
      w'.map Prod.fst = (w.map Prod.fst).erase c := by
  induction hp with
  | here t => exact ⟨hw.1, hw.2, .refl _, by simp⟩
  | skip a hac ht hp ih =>
    obtain ⟨-, h₂, h₃, h₄⟩ := ih hw.2
    refine ⟨hp.2.2.1, ⟨hp.2.2.2.1, h₂⟩, .trans _ _ _ (h₃.tail a) (.rel _ _ (.square _ hp)), ?_⟩
    simp [List.erase_cons_tail, hac, h₄]

theorem IsCoherent.exists_pull (H : S.IsCoherent) {c : C} : ∀ {w : List (C × X)} {g : X},
    S.IsPath g w → c ∈ w.map Prod.fst → ∃ k w', S.Pull c g w k w'
  | [], _, _, h => absurd h List.not_mem_nil
  | (a, h) :: w, g, hw, hc => by
    by_cases hac : a = c
    · subst hac; exact ⟨h, w, .here w⟩
    · obtain ⟨y, t', ht⟩ := H.exists_pull hw.2
        ((List.mem_cons.1 hc).resolve_left (Ne.symm hac))
      obtain ⟨k, hk, -⟩ := H.existsUnique_partner hw.1 (ht.spec hw.2).1
      exact ⟨k, (a, y) :: t', .skip a hac ht hk⟩

theorem IsCoherent.pull_unique (H : S.IsCoherent) {c : C} {g k₁ : X} {w w₁ : List (C × X)}
    (h₁ : S.Pull c g w k₁ w₁) {k₂ : X} {w₂ : List (C × X)} (h₂ : S.Pull c g w k₂ w₂) :
    k₁ = k₂ ∧ w₁ = w₂ := by
  induction h₁ generalizing k₂ w₂ with
  | here t =>
    cases h₂ with
    | here => exact ⟨rfl, rfl⟩
    | skip a hac _ _ => exact absurd rfl hac
  | skip a hac _ hp ih =>
    cases h₂ with
    | here => exact absurd rfl hac
    | skip a _ ht' hp' =>
      obtain ⟨rfl, rfl⟩ := ih ht'
      exact ⟨(H.existsUnique_partner hp.1 hp.2.1).unique hp hp', rfl⟩

/-- Pulling a colour out of two paths joined by a move gives the same first step, and rests that
are equal or joined by a move. -/
theorem IsCoherent.pull_move (H : S.IsCoherent) {c : C} {g : X} {w v : List (C × X)}
    (hm : S.Move g w v) {k₁ k₂ : X} {w₁ w₂ : List (C × X)} (h₁ : S.Pull c g w k₁ w₁)
    (h₂ : S.Pull c g v k₂ w₂) : k₁ = k₂ ∧ (w₁ = w₂ ∨ S.Move k₁ w₁ w₂) := by
  induction hm generalizing k₁ k₂ w₁ w₂ with
  | @square g h y k a b t hp =>
    cases h₁ with
    | here =>
      cases h₂ with
      | here =>
        exact absurd ((S.colours_step hp.1).2 ▸ Finset.mem_insert_self _ _)
          (S.colours_step hp.2.1).1
      | skip _ _ ht' hp' =>
        cases ht' with
        | here =>
          exact ⟨(H.existsUnique_partner hp'.1 hp'.2.1).unique (H.partner_symm hp) hp', Or.inl rfl⟩
        | skip _ hne _ _ => exact absurd rfl hne
    | skip _ hac ht hp₁ =>
      cases ht with
      | here =>
        cases h₂ with
        | here => exact ⟨(H.existsUnique_partner hp₁.1 hp₁.2.1).unique hp₁ hp, Or.inl rfl⟩
        | skip _ hne _ _ => exact absurd rfl hne
      | @skip _ _ m₁ _ _ t₁ _ hbc ht hp₂ =>
        cases h₂ with
        | here => exact absurd rfl hbc
        | skip _ _ hv hq₁ =>
          cases hv with
          | here => exact absurd rfl hac
          | @skip _ _ m₂ _ _ t₂ _ _ hv hq₂ =>
            obtain ⟨rfl, rfl⟩ := H.pull_unique ht hv
            obtain ⟨m', hm', -⟩ :=
              H.existsUnique_partner hq₁.2.2.2.1 hq₂.2.2.2.1
            obtain ⟨h', hh', -⟩ := H.existsUnique_partner hq₁.2.2.1 hm'.2.2.1
            obtain ⟨y', hy', -⟩ := H.existsUnique_partner hh'.2.2.2.1 hm'.2.2.2.1
            obtain ⟨rfl, rfl⟩ := H.hexagon hp hq₂ hq₁ hm' hh' hy'
            obtain rfl := (H.existsUnique_partner hp₂.1 hp₂.2.1).unique hp₂ (H.partner_symm hy')
            obtain rfl := (H.existsUnique_partner hp₁.1 hp₁.2.1).unique hp₁ (H.partner_symm hh')
            exact ⟨rfl, Or.inr (.square _ (H.partner_symm hm'))⟩
  | @tail g h w v a hm ih =>
    cases h₁ with
    | here =>
      cases h₂ with
      | here => exact ⟨rfl, Or.inr hm⟩
      | skip _ hne _ _ => exact absurd rfl hne
    | skip _ hac ht hp =>
      cases h₂ with
      | here => exact absurd rfl hac
      | skip _ _ hv hq =>
        obtain ⟨rfl, hrest⟩ := ih ht hv
        obtain rfl := (H.existsUnique_partner hp.1 hp.2.1).unique hp hq
        exact ⟨rfl, hrest.imp (congrArg _) (Move.tail a)⟩

/-- Pulling a colour out of paths with the same colours in the same order loses nothing. -/
theorem IsCoherent.pull_injective (H : S.IsCoherent) {c : C} {g k : X} {w w' : List (C × X)}
    (hw : S.Pull c g w k w') {v v' : List (C × X)} (hv : S.Pull c g v k v') (hv' : w' = v')
    (hfst : w.map Prod.fst = v.map Prod.fst) : w = v := by
  induction hw generalizing v v' with
  | here t =>
    cases hv with
    | here => rw [hv']
    | skip a hac _ _ => exact absurd (by simpa using hfst : c = a ∧ _).1.symm hac
  | skip a hac ht hp ih =>
    cases hv with
    | here => exact absurd (by simpa using hfst : a = c ∧ _).1 hac
    | skip a' _ hv hq =>
      obtain ⟨h₁, h₂⟩ : a = a' ∧ _ := by simpa using hfst
      subst h₁
      simp only [List.cons.injEq, Prod.mk.injEq, true_and] at hv'
      obtain ⟨rfl, rfl⟩ := hv'
      obtain rfl := (H.existsUnique_partner hp.2.2.1 hp.2.2.2.1).unique (H.partner_symm hp)
        (H.partner_symm hq)
      rw [ih hv rfl h₂]

section Order

variable [LinearOrder C]

/-- The sorted path joined to a path by moves. -/
inductive Sorted : X → List (C × X) → List (C × X) → Prop
  | nil (g : X) : Sorted g [] []
  | cons {g k : X} {w w' n : List (C × X)} {c : C} (hc : ∀ x ∈ w, c ≤ x.1)
      (hp : S.Pull c g w k w') (hn : Sorted k w' n) : Sorted g w ((c, k) :: n)

omit [LinearOrder C] in
theorem Pull.mem {c : C} {g k : X} {w w' : List (C × X)} (hp : S.Pull c g w k w') :
    ∃ x ∈ w, x.1 = c := by
  induction hp with
  | here t => exact ⟨_, List.mem_cons_self, rfl⟩
  | skip a _ _ _ ih =>
    obtain ⟨x, hx, rfl⟩ := ih
    exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

theorem IsCoherent.sorted_unique (H : S.IsCoherent) {g : X} {w n : List (C × X)}
    (hn : S.Sorted g w n) {v n' : List (C × X)} (hwv : w = v ∨ S.Move g w v)
    (hn' : S.Sorted g v n') : n = n' := by
  induction hn generalizing v n' with
  | nil g =>
    obtain rfl : [] = v := hwv.elim id fun h => by cases h
    cases hn' with
    | nil => rfl
    | cons _ hp _ => obtain ⟨x, hx, -⟩ := hp.mem; exact absurd hx List.not_mem_nil
  | @cons g k w w' n c hc hp _ ih =>
    cases hn' with
    | nil =>
      exfalso
      rcases hwv with rfl | h
      · obtain ⟨x, hx, -⟩ := hp.mem; exact List.not_mem_nil hx
      · cases h
    | @cons _ k' _ v' n' c' hc' hp' hn' =>
      have hperm : (w.map Prod.fst).Perm (v.map Prod.fst) :=
        hwv.elim (fun h => h ▸ .refl _) fun h => h.perm
      obtain ⟨x, hx, hxc⟩ := hp.mem
      obtain ⟨x', hx', hxc'⟩ := hp'.mem
      obtain ⟨z, hz, hzc⟩ := List.mem_map.1 (hperm.mem_iff.1 (List.mem_map_of_mem hx))
      obtain ⟨z', hz', hzc'⟩ := List.mem_map.1 (hperm.mem_iff.2 (List.mem_map_of_mem hx'))
      obtain rfl : c = c' :=
        le_antisymm (hxc' ▸ hzc' ▸ hc z' hz') (hxc ▸ hzc ▸ hc' z hz)
      rcases hwv with rfl | hm
      · obtain ⟨rfl, rfl⟩ := H.pull_unique hp hp'
        rw [ih (Or.inl rfl) hn']
      · obtain ⟨rfl, hrest⟩ := H.pull_move hm hp hp'
        rw [ih hrest hn']

theorem IsCoherent.exists_sorted (H : S.IsCoherent) : ∀ {m : ℕ} {g : X} {w : List (C × X)},
    w.length = m → S.IsPath g w → ∃ n, S.Sorted g w n
  | 0, g, w, hm, _ => by obtain rfl := List.length_eq_zero_iff.1 hm; exact ⟨[], .nil g⟩
  | m + 1, g, w, hm, hw => by
    have hne : (w.map Prod.fst).toFinset.Nonempty := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (l := w) (by omega)
      exact ⟨x.1, List.mem_toFinset.2 (List.mem_map_of_mem hx)⟩
    let c := (w.map Prod.fst).toFinset.min' hne
    obtain ⟨k, w', hp⟩ := H.exists_pull hw (List.mem_toFinset.1 (Finset.min'_mem _ hne) : c ∈ _)
    obtain ⟨-, hw', -, hfst⟩ := hp.spec hw
    have hlen : w'.length = m := by
      have := congrArg List.length hfst
      rw [List.length_map, List.length_erase_of_mem (List.mem_toFinset.1 (Finset.min'_mem _ hne)),
        List.length_map, hm] at this
      omega
    obtain ⟨n, hn⟩ := H.exists_sorted hlen hw'
    exact ⟨_, .cons (fun x hx => Finset.min'_le _ _ (List.mem_toFinset.2 (List.mem_map_of_mem hx)))
      hp hn⟩

theorem IsCoherent.sorted_related (H : S.IsCoherent) {g : X} {w v : List (C × X)}
    (hr : S.Related g w v) (hw : S.IsPath g w) {n n' : List (C × X)} (hn : S.Sorted g w n)
    (hn' : S.Sorted g v n') : n = n' := by
  induction hr generalizing n n' with
  | rel _ _ h => exact H.sorted_unique hn (Or.inr h) hn'
  | refl => exact H.sorted_unique hn (Or.inl rfl) hn'
  | symm _ _ h ih => exact (ih ((Related.isPath_iff h).1.2 hw) hn' hn).symm
  | trans w u v h _ ih₁ ih₂ =>
    have hu := (Related.isPath_iff h).1.1 hw
    obtain ⟨m, hm⟩ := H.exists_sorted rfl hu
    exact (ih₁ hw hn hm).trans (ih₂ hu hm hn')

theorem IsCoherent.eq_of_sorted (H : S.IsCoherent) {g : X} {w n : List (C × X)}
    (hn : S.Sorted g w n) {v n' : List (C × X)} (hn' : S.Sorted g v n') (he : n = n')
    (hw : S.IsPath g w) (hv : S.IsPath g v) (hfst : w.map Prod.fst = v.map Prod.fst) : w = v := by
  induction hn generalizing v n' with
  | nil g =>
    cases hn' with
    | nil => rfl
    | cons _ _ _ => cases he
  | cons hc hp _ ih =>
    cases hn' with
    | nil => cases he
    | cons hc' hp' hn' =>
      simp only [List.cons.injEq, Prod.mk.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, he⟩ := he
      obtain ⟨-, hw', -, h₁⟩ := hp.spec hw
      obtain ⟨-, hv', -, h₂⟩ := hp'.spec hv
      exact H.pull_injective hp hp' (ih hn' he hw' hv' (by rw [h₁, h₂, hfst])) hfst

end Order

/-- Two paths joined by moves that take the colours in the same order are equal. -/
theorem IsCoherent.eq_of_related (H : S.IsCoherent) [LinearOrder C] {g : X} {w v : List (C × X)}
    (hr : S.Related g w v) (hw : S.IsPath g w) (hfst : w.map Prod.fst = v.map Prod.fst) :
    w = v := by
  obtain ⟨n, hn⟩ := H.exists_sorted rfl hw
  have hv := hr.isPath_iff.1.1 hw
  obtain ⟨n', hn'⟩ := H.exists_sorted rfl hv
  exact H.eq_of_sorted hn hn' (H.sorted_related hr hw hn hn') hw hv hfst

/-- A path can be moved to any order of its colours. -/
theorem IsCoherent.exists_related_order (H : S.IsCoherent) : ∀ (l : List C) {g : X}
    {w : List (C × X)}, S.IsPath g w → (w.map Prod.fst).Perm l →
    ∃ v, S.Related g w v ∧ v.map Prod.fst = l
  | [], g, w, _, hl => by
    obtain rfl : w = [] := List.map_eq_nil_iff.1 hl.eq_nil
    exact ⟨[], .refl _, rfl⟩
  | c :: l, g, w, hw, hl => by
    obtain ⟨k, w', hp⟩ := H.exists_pull hw (hl.mem_iff.2 List.mem_cons_self)
    obtain ⟨-, hw', hr, hfst⟩ := hp.spec hw
    obtain ⟨v, hv, hvl⟩ := H.exists_related_order l hw'
      (hfst ▸ by simpa using hl.erase c)
    exact ⟨(c, k) :: v, .trans _ _ _ hr (hv.tail c), by simp [hvl]⟩

end ColouredSteps

end LinkHomology

end Canon
