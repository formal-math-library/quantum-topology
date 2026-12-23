import Canon.Lemmas.RibbonDiagram.Sweep.Merge

/-!
# The numbering of the regions is sound

The pictures drawn by events that fit have one more interval than open strands, one quadruple
of corners for each crossing, and a sound numbering of their regions.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

/-- A list with more than `p` entries, from the place `p` on. -/
theorem exists_drop_eq_cons {α : Type*} {l : List α} {p : ℕ} (h : p < l.length) :
    ∃ a post, l.drop p = a :: post ∧ post.length + (p + 1) = l.length :=
  ⟨l[p], l.drop (p + 1), List.drop_eq_getElem_cons h, by rw [List.length_drop]; omega⟩

/-- A list with more than `p + 1` entries, from the place `p` on. -/
theorem exists_drop_eq_cons_cons {α : Type*} {l : List α} {p : ℕ} (h : p + 1 < l.length) :
    ∃ a b post, l.drop p = a :: b :: post ∧ post.length + (p + 2) = l.length := by
  obtain ⟨a, l', h₁, h₂⟩ := exists_drop_eq_cons (l := l) (p := p) (by omega)
  obtain ⟨b, post, h₃, h₄⟩ := exists_drop_eq_cons (l := l') (p := 0) (by omega)
  exact ⟨a, b, post, by rw [h₁, ← h₃, List.drop_zero], by omega⟩

/-- A list with more than `p + 2` entries, from the place `p` on. -/
theorem exists_drop_eq_cons_cons_cons {α : Type*} {l : List α} {p : ℕ} (h : p + 2 < l.length) :
    ∃ a b c post, l.drop p = a :: b :: c :: post ∧ post.length + (p + 3) = l.length := by
  obtain ⟨a, l', h₁, h₂⟩ := exists_drop_eq_cons (l := l) (p := p) (by omega)
  obtain ⟨b, c, post, h₃, h₄⟩ := exists_drop_eq_cons_cons (l := l') (p := 0) (by omega)
  exact ⟨a, b, c, post, by rw [h₁, ← h₃, List.drop_zero], by omega⟩

/-- The first entry of a list does not depend on what follows one of its entries. -/
theorem head?_append_cons {α : Type*} (pre : List α) (y : α) (l l' : List α) :
    (pre ++ y :: l).head? = (pre ++ y :: l').head? := by
  cases pre <;> rfl

/-- The last entry of a list does not depend on what precedes one of its entries. -/
theorem getLast?_append_append_cons {α : Type*} (pre l l' : List α) (z : α) (post : List α) :
    (pre ++ (l ++ z :: post)).getLast? = (pre ++ (l' ++ z :: post)).getLast? := by
  simp [List.getLast?_append, List.getLast?_cons]

/-- An entry of a quadruple is one of its four entries. -/
theorem quad_eq_or {α : Type*} (t : α × α × α × α) (i : ZMod 4) :
    quad t i = t.1 ∨ quad t i = t.2.1 ∨ quad t i = t.2.2.1 ∨ quad t i = t.2.2.2 := by
  unfold quad
  split_ifs <;> simp

/-- The numbering of the regions of the empty picture is sound. -/
theorem RegionState.wf_init : RegionState.init.WF where
  row_lt := by simp [RegionState.init]
  corners_lt := by simp [RegionState.init]
  name_lt := fun a ha => ha
  name_name := fun _ => rfl
  name_ge := fun _ _ => rfl
  outer := ⟨0, 0, rfl, rfl, rfl⟩

/-- A sound numbering stays sound when a new region is numbered and the names and the two ends
of the row are kept. -/
theorem RegionState.WF.succ {r r' : RegionState} (h : r.WF) (hname : r'.name = r.name)
    (hfresh : r'.fresh = r.fresh + 1) (hrow : ∀ a ∈ r'.row, a < r.fresh + 1)
    (hcorners : ∀ k ∈ r'.corners, ∀ i : ZMod 4, quad k i < r.fresh + 1)
    (hhead : r'.row.head? = r.row.head?) (hlast : r'.row.getLast? = r.row.getLast?) :
    r'.WF where
  row_lt := by rw [hfresh]; exact hrow
  corners_lt := by rw [hfresh]; exact hcorners
  name_lt := fun a ha => by
    rw [hname, hfresh]
    rw [hfresh] at ha
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h₁ | h₁
    · exact (h.name_lt a h₁).trans (Nat.lt_succ_self _)
    · rw [h.name_ge a h₁.ge, h₁]
      exact Nat.lt_succ_self _
  name_name := by rw [hname]; exact h.name_name
  name_ge := fun a ha => by
    rw [hname]
    exact h.name_ge a (by rw [hfresh] at ha; omega)
  outer := by rw [hhead, hlast, hname]; exact h.outer

/-- A cup keeps the numbering sound. -/
theorem RegionState.WF.cup {r : RegionState} (h : r.WF) {pre post : List ℕ} {y : ℕ}
    (hr : pre ++ y :: post = r.row) (sd : ℕ → ℕ × ℕ) :
    RegionState.WF { r with
      row := pre ++ y :: r.fresh :: y :: post
      fresh := r.fresh + 1
      side := sd } := by
  have hlt := h.row_lt
  rw [← hr] at hlt
  refine h.succ rfl rfl ?_ (fun k hk i => (h.corners_lt k hk i).trans (Nat.lt_succ_self _)) ?_ ?_
  · intro a ha
    have ha' : a = r.fresh ∨ a ∈ pre ++ y :: post := by
      simp only [List.mem_append, List.mem_cons] at ha ⊢
      tauto
    rcases ha' with rfl | ha'
    · exact Nat.lt_succ_self _
    · exact (hlt a ha').trans (Nat.lt_succ_self _)
  · rw [← hr]
    exact head?_append_cons pre y _ _
  · rw [← hr]
    exact getLast?_append_append_cons pre [y, r.fresh] [] y post

/-- A crossing keeps the numbering sound. -/
theorem RegionState.WF.cross {r : RegionState} (h : r.WF) {pre post : List ℕ} {y m z : ℕ}
    (hr : pre ++ y :: m :: z :: post = r.row) (sd : ℕ → ℕ × ℕ) :
    RegionState.WF { r with
      row := pre ++ y :: r.fresh :: z :: post
      fresh := r.fresh + 1
      corners := r.corners ++ [(y, m, z, r.fresh)]
      side := sd } := by
  have hlt := h.row_lt
  rw [← hr] at hlt
  have hy : y < r.fresh := hlt y (by simp)
  have hm : m < r.fresh := hlt m (by simp)
  have hz : z < r.fresh := hlt z (by simp)
  refine h.succ rfl rfl ?_ ?_ ?_ ?_
  · intro a ha
    have ha' : a = r.fresh ∨ a ∈ pre ++ y :: m :: z :: post := by
      simp only [List.mem_append, List.mem_cons] at ha ⊢
      tauto
    rcases ha' with rfl | ha'
    · exact Nat.lt_succ_self _
    · exact (hlt a ha').trans (Nat.lt_succ_self _)
  · intro k hk i
    rcases List.mem_append.mp hk with hk | hk
    · exact (h.corners_lt k hk i).trans (Nat.lt_succ_self _)
    · rw [List.mem_singleton.mp hk]
      rcases quad_eq_or (y, m, z, r.fresh) i with h' | h' | h' | h' <;> rw [h'] <;>
        dsimp only <;> omega
  · rw [← hr]
    exact head?_append_cons pre y _ _
  · rw [← hr]
    exact getLast?_append_append_cons pre [y, r.fresh] [y, m] z post

/-- A curl keeps the numbering sound. -/
theorem RegionState.WF.curl {r : RegionState} (h : r.WF) {pre post : List ℕ} {y z : ℕ}
    (hr : pre ++ y :: z :: post = r.row) (sd : ℕ → ℕ × ℕ) :
    RegionState.WF { r with
      fresh := r.fresh + 1
      corners := r.corners ++ [(y, z, r.fresh, z)]
      side := sd } := by
  have hlt := h.row_lt
  have hy : y < r.fresh := hlt y (by simp [← hr])
  have hz : z < r.fresh := hlt z (by simp [← hr])
  refine h.succ rfl rfl (fun a ha => (hlt a ha).trans (Nat.lt_succ_self _)) ?_ rfl rfl
  intro k hk i
  rcases List.mem_append.mp hk with hk | hk
  · exact (h.corners_lt k hk i).trans (Nat.lt_succ_self _)
  · rw [List.mem_singleton.mp hk]
    rcases quad_eq_or (y, z, r.fresh, z) i with h' | h' | h' | h' <;> rw [h'] <;>
      dsimp only <;> omega

/-- A cap between two intervals of one region keeps the numbering sound. -/
theorem RegionState.WF.cap_self {r : RegionState} (h : r.WF) {pre post : List ℕ} {y m z : ℕ}
    (hr : pre ++ y :: m :: z :: post = r.row) (hyz : r.name y = r.name z) :
    RegionState.WF { r with
      row := pre ++ y :: post
      selfMerges := r.selfMerges + 1 } := by
  have hlt := h.row_lt
  obtain ⟨a, b, ha, hb, hab⟩ := h.outer
  rw [← hr] at hlt ha hb
  refine ⟨fun c hc => hlt c ?_, h.corners_lt, h.name_lt, h.name_name, h.name_ge, ?_⟩
  · simp only [List.mem_append, List.mem_cons] at hc ⊢
    tauto
  · cases post with
    | nil =>
      have hbz : z = b := by simpa using hb
      exact ⟨a, y, (head?_append_cons pre y _ _).trans ha, by simp, by rw [hab, ← hbz, hyz]⟩
    | cons c post =>
      exact ⟨a, b, (head?_append_cons pre y _ _).trans ha,
        (getLast?_append_append_cons pre [y] [y, m, z] c post).trans hb, hab⟩

/-- A cap between two intervals of different regions keeps the numbering sound. -/
theorem RegionState.WF.cap_merge {r : RegionState} (h : r.WF) {pre post : List ℕ} {y m z : ℕ}
    (hr : pre ++ y :: m :: z :: post = r.row) (hyz : r.name y ≠ r.name z) :
    RegionState.WF { r with
      row := pre ++ y :: post
      name := fun a => if r.name a = r.name z then r.name y else r.name a } := by
  have hlt := h.row_lt
  obtain ⟨a, b, ha, hb, hab⟩ := h.outer
  rw [← hr] at hlt ha hb
  have hy : y < r.fresh := hlt y (by simp)
  have hz : z < r.fresh := hlt z (by simp)
  refine ⟨fun c hc => hlt c ?_, h.corners_lt, fun c hc => ?_, fun c => ?_, fun c hc => ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons] at hc ⊢
    tauto
  · dsimp only
    split_ifs
    · exact h.name_lt y hy
    · exact h.name_lt c hc
  · dsimp only
    by_cases hc : r.name c = r.name z
    · simp [hc, h.name_name, hyz]
    · simp [hc, h.name_name]
  · have hc' : r.fresh ≤ c := hc
    have h₁ := h.name_ge c hc'
    have h₂ := h.name_lt z hz
    dsimp only
    rw [if_neg (by omega), h₁]
  · cases post with
    | nil =>
      have hbz : z = b := by simpa using hb
      refine ⟨a, y, (head?_append_cons pre y _ _).trans ha, by simp, ?_⟩
      dsimp only
      rw [if_pos (by rw [hab, hbz]), if_neg hyz]
    | cons c post =>
      refine ⟨a, b, (head?_append_cons pre y _ _).trans ha,
        (getLast?_append_append_cons pre [y] [y, m, z] c post).trans hb, ?_⟩
      dsimp only
      rw [hab]

/-- The three invariants of the numbering of the regions, proved together. -/
theorem Reach.sound {x : List (LinkStrand C) × LinkState C} {r : RegionState} (h : Reach x r) :
    r.row.length = x.1.length + 1 ∧ r.corners.length = x.2.crossings.length ∧ r.WF := by
  induction h with
  | init => exact ⟨rfl, rfl, RegionState.wf_init⟩
  | @step x r e _ hfit ih =>
    obtain ⟨hlen, hcor, hwf⟩ := ih
    cases e with
    | cross p o =>
      obtain ⟨a, b, rest, hx, hx'⟩ := exists_drop_eq_cons_cons (l := x.1) (p := p) hfit
      obtain ⟨y, m, z, post, hr, hr'⟩ :=
        exists_drop_eq_cons_cons_cons (l := r.row) (p := p) (by omega)
      have hsplit : r.row.take p ++ y :: m :: z :: post = r.row := by
        rw [← hr, List.take_append_drop]
      simp only [SweepEvent.draw, regionStep, hx, hr]
      refine ⟨?_, ?_, hwf.cross hsplit _⟩
      · simp only [List.length_append, List.length_take, List.length_cons]
        omega
      · simp [LinkState.cross, LinkState.crossings, hcor]
    | curl p o =>
      obtain ⟨a, rest, hx, hx'⟩ := exists_drop_eq_cons (l := x.1) (p := p) hfit
      obtain ⟨y, z, post, hr, hr'⟩ :=
        exists_drop_eq_cons_cons (l := r.row) (p := p) (by omega)
      have hsplit : r.row.take p ++ y :: z :: post = r.row := by
        rw [← hr, List.take_append_drop]
      simp only [SweepEvent.draw, regionStep, hx, hr]
      refine ⟨?_, ?_, hwf.curl hsplit _⟩
      · simp only [List.length_append, List.length_take, List.length_cons]
        omega
      · simp [LinkState.curl, LinkState.crossings, hcor]
    | cup p V =>
      have hp : p ≤ x.1.length := hfit
      obtain ⟨y, post, hr, hr'⟩ := exists_drop_eq_cons (l := r.row) (p := p) (by omega)
      have hsplit : r.row.take p ++ y :: post = r.row := by
        rw [← hr, List.take_append_drop]
      simp only [SweepEvent.draw, regionStep, hr]
      refine ⟨?_, hcor, hwf.cup hsplit _⟩
      simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
      omega
    | cap p =>
      obtain ⟨a, b, -, hb, -, -⟩ := hfit
      have hp : p + 1 < x.1.length := (List.getElem?_eq_some_iff.mp hb).1
      obtain ⟨a, b, rest, hx, hx'⟩ := exists_drop_eq_cons_cons (l := x.1) (p := p) hp
      obtain ⟨y, m, z, post, hr, hr'⟩ :=
        exists_drop_eq_cons_cons_cons (l := r.row) (p := p) (by omega)
      have hsplit : r.row.take p ++ y :: m :: z :: post = r.row := by
        rw [← hr, List.take_append_drop]
      simp only [SweepEvent.draw, regionStep, hx, hr]
      refine ⟨?_, ?_, ?_⟩
      · split_ifs <;> simp only [List.length_append, List.length_take, List.length_cons] <;>
          omega
      · split_ifs <;> exact hcor
      · split_ifs with hyz
        · exact hwf.cap_self hsplit hyz
        · exact hwf.cap_merge hsplit hyz

/-- There is one more interval than open strands. -/
theorem Reach.length_row {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) : r.row.length = x.1.length + 1 :=
  h.sound.1

/-- Every crossing has its quadruple of corners. -/
theorem Reach.length_corners {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) : r.corners.length = x.2.crossings.length :=
  h.sound.2.1

/-- The numbering of the regions is sound. -/
theorem Reach.wf {x : List (LinkStrand C) × LinkState C} {r : RegionState} (h : Reach x r) :
    r.WF :=
  h.sound.2.2

/-- One event does not touch the sides of the arcs already numbered. -/
theorem side_regionStep_eq (e : SweepEvent C) (x : List (LinkStrand C) × LinkState C)
    (r : RegionState) {a : ℕ} (ha : a < x.2.fresh) : (e.regionStep x r).side a = r.side a := by
  cases e with
  | cross p o =>
    simp only [regionStep]
    split
    · exact (Function.update_of_ne (by omega) _ _).trans (Function.update_of_ne (by omega) _ _)
    · rfl
  | curl p o =>
    simp only [regionStep]
    split
    · exact (Function.update_of_ne (by omega) _ _).trans (Function.update_of_ne (by omega) _ _)
    · rfl
  | cup p V =>
    simp only [regionStep]
    split
    · exact Function.update_of_ne (by omega) _ _
    · rfl
  | cap p =>
    simp only [regionStep]
    split
    · split_ifs <;> rfl
    · rfl

/-- The sides of the arcs already numbered are not touched later. -/
theorem side_regionRun_eq (es : List (SweepEvent C)) (x : List (LinkStrand C) × LinkState C)
    (r : RegionState) {a : ℕ} (ha : a < x.2.fresh) :
    (regionRun es x r).side a = r.side a := by
  induction es generalizing x r with
  | nil => rfl
  | cons e es ih =>
    exact (ih (e.draw x) (e.regionStep x r) (lt_of_lt_of_le ha (fresh_le_drawAll [e] x))).trans
      (side_regionStep_eq e x r ha)

end RibbonDiagramB
