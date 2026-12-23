import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Push

/-!
# The effect of a push on the complexity

A push from the pivot along a chain that leaves the face cuts the face in two, leaves squares
along the chain and gives one more corner pair to the face at the end of the chain. The distances
of the bad faces do not grow past that of the pivot.
-/

open Function

noncomputable section

namespace Canon.Floer.Heegaard.SquareMap

variable {M : SquareMap} {t : M.Dart}

attribute [local implicit_reducible] SquareMap.push

/-- The face of `x` is neither that of `t` nor passable at the distance of `t`. -/
def IsOutside (M : SquareMap) (t x : M.Dart) : Prop :=
  ¬ M.SameFace t x ∧ ¬ M.IsPassable (M.dist t) x

theorem SameFace.isOutside_iff {x y : M.Dart} (h : M.SameFace x y) :
    M.IsOutside t x ↔ M.IsOutside t y := by
  have : M.SameFace t x ↔ M.SameFace t y := ⟨(·.trans h), (·.trans h.symm)⟩
  simp [IsOutside, h.isPassable_iff, this]

theorem isOutside_of_dist_lt {x : M.Dart} (h : M.dist x < M.dist t) : M.IsOutside t x :=
  ⟨fun hs => h.ne hs.dist_eq, fun hp => hp.2.2.not_gt h⟩

theorem IsOutside.of_bad {x : M.Dart} (h : ¬ M.SameFace t x) (hb : M.IsBad x) :
    M.IsOutside t x :=
  ⟨h, fun hp => by have := hb.2; have := hp.2.1; omega⟩

/-- The alpha edges met by a push from the edge `j` of the face of `t` along `N` squares. -/
abbrev pushEdges (M : SquareMap) (t : M.Dart) (j N : ℕ) : Fin (N + 1) → M.Dart :=
  M.chainEdge (M.corner t j) N

section

variable {j N : ℕ} (ht : M.IsPivot t) (h : M.IsChain (M.dist t) (M.corner t j) N)
  (ha : M.CanPush t (M.pushEdges t j N))

/-- The map after a push along the chain from a corner. -/
abbrev pushed : SquareMap := M.push t (M.pushEdges t j N) ha

include h in
theorem chainEdge_cases (i : Fin (N + 1)) (f : Bool) :
    (i = 0 ∧ f = false) ∨ M.IsPassable (M.dist t)
        (if f then M.fA (M.pushEdges t j N i) else M.pushEdges t j N i) ∨
      (i = Fin.last N ∧ f = true) := by
  cases f
  · cases i using Fin.cases with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ i => exact Or.inr (Or.inl (h.passable_succ i.2))
  · cases i using Fin.lastCases with
    | last => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | cast i => exact Or.inr (Or.inl (h.passable i i.2))

include h ha in
theorem sameFace_inl_sA {x : M.Dart} (hx : M.IsOutside t x) :
    (pushed ha).SameFace (.inl x) (.inl (M.sA x)) := by
  by_cases hr : ∃ q, alphaEnd (M.pushEdges t j N) q = x
  swap
  · exact push_sA_inl ha hr ▸ sameFace_sA _
  obtain ⟨⟨i, e, f⟩, rfl⟩ := hr
  have hs := sameFace_alphaEnd (a := (M.pushEdges t j N)) i e f
  rcases chainEdge_cases h i f with ⟨rfl, rfl⟩ | hp | ⟨rfl, rfl⟩
  · exact absurd ((sameFace_corner t j).trans hs) hx.1
  · exact absurd (hs.isPassable_iff.1 hp) hx.2
  · rw [sA_alphaEnd]
    have h₁ : (pushed ha).SameFace (.inl (alphaEnd (M.pushEdges t j N) (Fin.last N, e, true)))
        (.inr (Fin.last N, e, true, false)) := push_sA_alphaEnd ha _ _ _ ▸ sameFace_sA _
    have h₂ : (pushed ha).SameFace (.inl (alphaEnd (M.pushEdges t j N) (Fin.last N, !e, true)))
        (.inr (Fin.last N, !e, true, false)) := push_sA_alphaEnd ha _ _ _ ▸ sameFace_sA _
    exact h₁.trans ((push_sB_last ha e false ▸ sameFace_sB _).trans h₂.symm)

include ha in
theorem sameFace_inl_sB {x : M.Dart} (hx : M.IsOutside t x) :
    (pushed ha).SameFace (.inl x) (.inl (M.sB x)) := by
  by_cases hr : ∃ q, betaEnd t q = x
  swap
  · exact push_sB_inl ha hr ▸ sameFace_sB _
  obtain ⟨⟨e, k⟩, rfl⟩ := hr
  cases k
  · exact absurd (sameFace_betaEnd e false) hx.1
  · rw [sB_betaEnd]
    have h₁ : (pushed ha).SameFace (.inl (betaEnd t (e, true))) (.inr (0, e, false, true)) :=
      push_sB_betaEnd ha _ _ ▸ sameFace_sB _
    have h₂ : (pushed ha).SameFace (.inl (betaEnd t (!e, true))) (.inr (0, !e, false, true)) :=
      push_sB_betaEnd ha _ _ ▸ sameFace_sB _
    exact h₁.trans ((push_sA_inr_inner ha 0 e false ▸ sameFace_sA _).trans h₂.symm)

include h ha in
theorem sameFace_inl {x y : M.Dart} (hx : M.IsOutside t x) (hxy : M.SameFace x y) :
    (pushed ha).SameFace (.inl x) (.inl y) :=
  SameFace.lift (N := pushed ha) Sum.inl hxy fun _ hz =>
    ⟨sameFace_inl_sA h ha (hz.isOutside_iff.1 hx), sameFace_inl_sB ha (hz.isOutside_iff.1 hx)⟩

include h ha in
theorem reach_inl {k : ℕ} {x : M.Dart} (hr : M.Reach k x) :
    k ≤ M.dist t → M.IsOutside t x → (pushed ha).Reach k (.inl x) := by
  induction hr with
  | marked hm => exact fun _ _ => .marked hm
  | @face k x y _ s ih =>
    intro hk hy
    have hxy : M.SameFace x y := Relation.ReflTransGen.single s
    have hx := hxy.isOutside_iff.2 hy
    exact (ih hk hx).of_sameFace (sameFace_inl h ha hx hxy)
  | @cross k x hr ih =>
    intro hk _
    exact (ih (by omega) (isOutside_of_dist_lt (hr.dist_le.trans_lt (by omega)))).cross

include h ha in
theorem dist_inl_le (hcov : M.IsCovered) {x : M.Dart} (hx : M.IsOutside t x)
    (hd : M.dist x ≤ M.dist t) : (pushed ha).dist (.inl x) ≤ M.dist x :=
  (reach_inl h ha (hcov.reach_dist x) hd hx).dist_le

include ht h ha in
theorem dist_inl_betaEnd_le (hcov : M.IsCovered) (e : Bool) :
    (pushed ha).dist (.inl (betaEnd t (e, false))) ≤ M.dist t := by
  have hd : M.dist (betaEnd t (e, true)) = M.dist (M.fB t) :=
    (sameFace_betaEnd e true).dist_eq
  have hlt := ht.dist_fB_lt
  have hr := reach_inl h ha (hcov.reach_dist (betaEnd t (e, true))) (by omega)
    (isOutside_of_dist_lt (by omega))
  have hb : M.fB (betaEnd t (e, true)) = betaEnd t (e, false) := by cases e <;> simp [betaEnd]
  have hc := hr.cross
  rw [push_fB_inl, hb] at hc
  exact hc.dist_le.trans (by omega)

include ht h ha in
theorem half_inl_outside_le {x : M.Dart} (hx : M.IsOutside t x) (hd : M.dist t ≤ M.dist x) :
    (pushed ha).half (.inl x) ≤ M.half x + 1 ∧
      (¬ M.SameFace (M.fA (M.pushEdges t j N (Fin.last N))) x →
        (pushed ha).half (.inl x) ≤ M.half x) := by
  set E := M.fA (M.pushEdges t j N (Fin.last N))
  let T : Set (pushed ha).Dart := {z | (∃ y, z = .inl y ∧ M.SameFace x y) ∨
    ∃ e, z = .inr (Fin.last N, e, true, false) ∧ M.SameFace E x}
  have hT : ∀ z ∈ T, (pushed ha).sA z ∈ T ∧ (pushed ha).sB z ∈ T := by
    rintro z (⟨y, rfl, hy⟩ | ⟨e, rfl, he⟩)
    · have hy' := hy.isOutside_iff.1 hx
      constructor
      · by_cases hr : ∃ q, alphaEnd (M.pushEdges t j N) q = y
        swap
        · exact Or.inl ⟨_, push_sA_inl ha hr, sameFace_sA_right.2 hy⟩
        obtain ⟨⟨i, e, f⟩, rfl⟩ := hr
        have hs := sameFace_alphaEnd (a := (M.pushEdges t j N)) i e f
        rcases chainEdge_cases h i f with ⟨rfl, rfl⟩ | hp | ⟨rfl, rfl⟩
        · exact absurd ((sameFace_corner t j).trans hs) hy'.1
        · exact absurd (hs.isPassable_iff.1 hp) hy'.2
        · exact Or.inr ⟨e, push_sA_alphaEnd ha _ _ _, hs.trans hy.symm⟩
      · by_cases hr : ∃ q, betaEnd t q = y
        swap
        · exact Or.inl ⟨_, push_sB_inl ha hr, sameFace_sB_right.2 hy⟩
        obtain ⟨⟨e, k⟩, rfl⟩ := hr
        cases k
        · exact absurd (sameFace_betaEnd e false) hy'.1
        · have := (sameFace_betaEnd (t := t) e true).dist_eq
          rw [if_pos rfl, hy.dist_eq] at this
          exact absurd ht.dist_fB_lt (by omega)
    · refine ⟨Or.inl ⟨_, push_sA_inr_outer ha _ _ _, ?_⟩,
        Or.inr ⟨!e, push_sB_last ha e false, he⟩⟩
      exact he.symm.trans
          (by simpa using sameFace_alphaEnd (a := (M.pushEdges t j N)) (Fin.last N) e true)
  have hmem : (.inl x : (pushed ha).Dart) ∈ T := Or.inl ⟨x, rfl, .refl x⟩
  constructor
  · refine half_le_of_closed hT hmem ((Set.ncard_le_ncard (t := Sum.inl '' {y | M.SameFace x y} ∪
      {(.inr (Fin.last N, false, true, false) : (pushed ha).Dart), .inr
          (Fin.last N, true, true, false)})
      ?_ (Set.toFinite _)).trans ?_)
    · rintro z (⟨y, rfl, hy⟩ | ⟨e, rfl, -⟩)
      · exact Or.inl ⟨y, hy, rfl⟩
      · cases e
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · refine (Set.ncard_union_le _ _).trans ?_
      have h₁ := Set.ncard_image_le (f := (Sum.inl : M.Dart → (pushed ha).Dart))
        (s := {y | M.SameFace x y}) (Set.toFinite _)
      rw [ncard_face] at h₁
      have h₂ := Set.ncard_insert_le (.inr (Fin.last N, false, true, false) : (pushed ha).Dart)
        {.inr (Fin.last N, true, true, false)}
      rw [Set.ncard_singleton] at h₂
      omega
  · intro hE
    refine half_le_of_closed hT hmem ((Set.ncard_le_ncard (t := Sum.inl '' {y | M.SameFace x y})
      ?_ (Set.toFinite _)).trans ?_)
    · rintro z (⟨y, rfl, hy⟩ | ⟨e, rfl, he⟩)
      exacts [⟨y, hy, rfl⟩, absurd he hE]
    · exact (Set.ncard_image_le (Set.toFinite _)).trans (ncard_face x).le

include h in
theorem sB_alphaEnd_castSucc (m : Fin N) (e : Bool) :
    M.sB (alphaEnd (M.pushEdges t j N) (m.castSucc, e, true)) =
      alphaEnd (M.pushEdges t j N) (m.succ, e, false) := by
  have : M.pushEdges t j N m.succ = M.next (M.pushEdges t j N m.castSucc) :=
    iterate_succ_apply' M.next m _
  cases e <;> simp only [alphaEnd, this, next]
  rw [← M.sA_fA]
  exact (sA_sB_comm (h.passable m m.2).2.1).symm

include ht h ha in
theorem half_inl_passable_le {x : M.Dart} (hx : M.IsPassable (M.dist t) x) :
    (pushed ha).half (.inl x) ≤ 2 := by
  have hnb : ∀ y, M.SameFace x y → ¬ ∃ q, betaEnd t q = y := by
    rintro y hy ⟨q, rfl⟩
    exact ht.not_isPassable_betaEnd q (hy.isPassable_iff.1 hx)
  by_cases hr : ∃ y, M.SameFace x y ∧ ∃ q, alphaEnd (M.pushEdges t j N) q = y
  swap
  · let T : Set (pushed ha).Dart := Sum.inl '' {y | M.SameFace x y}
    refine half_le_of_closed (T := T) ?_ ⟨x, SameFace.refl x, rfl⟩
      ((Set.ncard_image_le (Set.toFinite _)).trans (le_of_eq ?_))
    · rintro - ⟨y, hy, rfl⟩
      exact ⟨⟨_, sameFace_sA_right.2 hy, (push_sA_inl ha fun hq => hr ⟨y, hy, hq⟩).symm⟩,
        ⟨_, sameFace_sB_right.2 hy, (push_sB_inl ha (hnb y hy)).symm⟩⟩
    · rw [ncard_face, hx.2.1]
  have hmid : ∀ y, M.SameFace x y → (∃ q, alphaEnd (M.pushEdges t j N) q = y) →
      ∃ (m : Fin N) (e : Bool),
        y = alphaEnd (M.pushEdges t j N) (m.castSucc, e, true) ∨ y = alphaEnd (M.pushEdges t j N)
            (m.succ, e, false) := by
    rintro - hy ⟨⟨i, e, f⟩, rfl⟩
    have hp := (sameFace_alphaEnd i e f).isPassable_iff.2 (hy.isPassable_iff.1 hx)
    cases f
    · cases i using Fin.cases with
      | zero => exact absurd hp (not_isPassable_corner ht.isBad j)
      | succ i => exact ⟨i, e, Or.inr rfl⟩
    · cases i using Fin.lastCases with
      | last => exact absurd hp h.stop
      | cast i => exact ⟨i, e, Or.inl rfl⟩
  obtain ⟨y, hy, hq⟩ := hr
  have hmem : ∃ q, alphaEnd (M.pushEdges t j N) q = x :=
    (hy.symm.mem_of_closed (T := {z | M.SameFace x z ∧ ∃ q, alphaEnd (M.pushEdges t j N) q = z}) (by
      rintro z ⟨hz, ⟨⟨i, e, f⟩, rfl⟩⟩
      refine ⟨⟨sameFace_sA_right.2 hz, ⟨_, (sA_alphaEnd _ _ _ _).symm⟩⟩,
        sameFace_sB_right.2 hz, ?_⟩
      obtain ⟨m, b, e₁ | e₁⟩ := hmid _ hz ⟨_, rfl⟩ <;> rw [e₁]
      · exact ⟨_, (sB_alphaEnd_castSucc h m b).symm⟩
      · exact ⟨(m.castSucc, b, true), by rw [← sB_alphaEnd_castSucc h m b, M.sB_sB]⟩)
      ⟨hy, hq⟩).2
  obtain ⟨m, e, hm⟩ := hmid x (.refl x) hmem
  let f : Bool × Bool → (pushed ha).Dart
    | (false, false) => .inl (alphaEnd (M.pushEdges t j N) (m.castSucc, e, true))
    | (false, true) => .inl (alphaEnd (M.pushEdges t j N) (m.succ, e, false))
    | (true, false) => .inr (m.castSucc, e, true, false)
    | (true, true) => .inr (m.succ, e, false, false)
  have hface : ∀ f' : Bool, M.SameFace x
      (alphaEnd (M.pushEdges t j N) (if f' then m.succ else m.castSucc, e, !f')) := by
    have := sB_alphaEnd_castSucc h m e
    intro f'
    rcases hm with rfl | rfl <;> cases f'
    · exact .refl _
    · exact this ▸ sameFace_sB_right.2 (.refl _)
    · exact this ▸ sameFace_sB_left.2 (.refl _)
    · exact .refl _
  have hf : ∀ q, (pushed ha).sA (f q) ∈ Set.range f ∧ (pushed ha).sB (f q) ∈ Set.range f := by
    rintro ⟨_ | _, _ | _⟩
    · exact ⟨⟨(true, false), (push_sA_alphaEnd ha _ _ _).symm⟩, ⟨(false, true),
        ((push_sB_inl ha (hnb _ (hface false))).trans
          (congrArg Sum.inl (sB_alphaEnd_castSucc h m e))).symm⟩⟩
    · exact ⟨⟨(true, true), (push_sA_alphaEnd ha _ _ _).symm⟩, ⟨(false, false),
        ((push_sB_inl ha (hnb _ (hface true))).trans
          (congrArg Sum.inl (by simp [← sB_alphaEnd_castSucc h m e]))).symm⟩⟩
    · exact ⟨⟨(false, false), rfl⟩, ⟨(true, true), (push_sB_castSucc ha m e false).symm⟩⟩
    · exact ⟨⟨(false, true), rfl⟩, ⟨(true, false), (push_sB_succ ha m e false).symm⟩⟩
  rcases hm with rfl | rfl
  exacts [half_le_of_range f hf (false, false) (by simp), half_le_of_range f hf (false, true)
    (by simp)]

include ha in
theorem half_strip_le (i : Fin (N + 1)) (e f : Bool) (hif : f = true ∨ i ≠ 0) :
    (pushed ha).half (.inr (i, e, f, true)) ≤ 2 := by
  have hcast : ∀ m : Fin N, ∀ b c : Bool,
      (pushed ha).half (.inr (if c then m.succ else m.castSucc, b, !c, true)) ≤ 2 := fun m b c => by
    refine half_le_of_range (M := pushed ha) (fun q : Bool × Bool =>
      Sum.inr (if q.2 then m.succ else m.castSucc, q.1, !q.2, true)) ?_ (b, c) (by simp)
    rintro ⟨b', _ | _⟩
    · exact ⟨⟨(!b', false), rfl⟩, ⟨(b', true), (push_sB_castSucc ha m b' true).symm⟩⟩
    · exact ⟨⟨(!b', true), rfl⟩, ⟨(b', false), (push_sB_succ ha m b' true).symm⟩⟩
  cases f
  · cases i using Fin.cases with
    | zero => simp at hif
    | succ m => exact hcast m e true
  · cases i using Fin.lastCases with
    | last =>
      refine (half_le_of_range (M := pushed ha) (fun b : Bool =>
        Sum.inr (Fin.last N, b, true, true)) (k := 1) ?_ e (by simp)).trans one_le_two
      exact fun b => ⟨⟨!b, rfl⟩, ⟨!b, (push_sB_last ha b true).symm⟩⟩
    | cast m => exact hcast m e false

variable (hne : ¬ M.SameFace t (M.fA (M.next^[N] (M.corner t j)))) (hj : 0 < j)
  (hjn : j + 1 < M.half t)

include ht h hne in
theorem alphaEnd_face_iff {x : M.Dart} (hx : M.SameFace t x) :
    (∃ q, alphaEnd (M.pushEdges t j N) q = x) → x = M.corner t j ∨ x = M.sA (M.corner t j) := by
  rintro ⟨⟨i, e, f⟩, rfl⟩
  have hs := hx.trans (sameFace_alphaEnd i e f).symm
  rcases chainEdge_cases h i f with ⟨rfl, rfl⟩ | hp | ⟨rfl, rfl⟩
  · cases e
    exacts [Or.inl rfl, Or.inr rfl]
  · exact absurd (hs.isPassable_iff.2 hp) ht.not_isPassable
  · exact absurd hs hne

include ht in
theorem betaEnd_face_iff {x : M.Dart} (hx : M.SameFace t x) :
    (∃ q, betaEnd t q = x) → x = M.sB t ∨ x = t := by
  rintro ⟨⟨e, k⟩, rfl⟩
  cases k
  · cases e
    exacts [Or.inl rfl, Or.inr rfl]
  · have := (hx.trans (sameFace_betaEnd e true).symm).dist_eq
    exact absurd this ht.dist_fB_lt.ne

include ht h hne ha hjn in
theorem push_corner_maps :
    (∀ i < M.half t, i ≠ j → (pushed ha).sA (.inl (M.corner t i)) = .inl (M.sA (M.corner t i))) ∧
      (∀ i, i + 1 < M.half t →
        (pushed ha).sB (.inl (M.sA (M.corner t i))) = .inl (M.corner t (i + 1))) := by
  constructor
  · intro i hi hij
    refine push_sA_inl ha fun hq => ?_
    rcases alphaEnd_face_iff ht h hne (sameFace_corner t i) hq with e | e
    · exact hij ((corner_inj hi (by omega)).1 e)
    · simpa using congrArg M.parity e
  · intro i hi
    rw [push_sB_inl ha fun hq => ?_, ← sB_corner_succ, M.sB_sB]
    rcases betaEnd_face_iff ht (sameFace_sA_right.2 (sameFace_corner t i)) hq with e | e
    · simpa using congrArg M.parity e
    · have := (corner_inj (by omega) (show M.half t - 1 < M.half t by omega)).1
        (M.sA_injective (e.trans (sA_corner_last t).symm))
      omega

include ht h hne ha hjn in
theorem sameFace_low {i : ℕ} (hi : i ≤ j) :
    (pushed ha).SameFace (.inl (M.sB t)) (.inl (M.corner t i)) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    obtain ⟨hA, hB⟩ := push_corner_maps ht h ha hne hjn
    refine (ih (by omega)).trans ?_
    rw [← hB i (by omega), sameFace_sB_right, ← hA i (by omega) (by omega), sameFace_sA_right]
    exact .refl _

include ht h hne ha hjn in
theorem sameFace_high {i : ℕ} (hji : j ≤ i) (hi : i < M.half t) :
    (pushed ha).SameFace (.inl t) (.inl (M.sA (M.corner t i))) := by
  obtain ⟨hA, hB⟩ := push_corner_maps ht h ha hne hjn
  induction hg : M.half t - 1 - i generalizing i with
  | zero =>
    rw [show i = M.half t - 1 by omega, sA_corner_last]
    exact .refl _
  | succ g ih =>
    have := ih (i := i + 1) (by omega) (by omega) (by omega)
    rw [← hA (i + 1) (by omega) (by omega), sameFace_sA_right, ← hB i (by omega),
      sameFace_sB_right] at this
    exact this

include ht h hne ha hjn in
theorem half_low : (pushed ha).half (.inl (M.sB t)) ≤ j + 1 := by
  obtain ⟨hA, hB⟩ := push_corner_maps ht h ha hne hjn
  let f : Fin (j + 1) × Bool → (pushed ha).Dart
    | (i, false) => .inl (M.corner t i)
    | (i, true) => if (i : ℕ) < j then .inl (M.sA (M.corner t i)) else .inr (0, false, false, false)
  refine half_le_of_range f ?_ (0, false) (by simp [mul_comm])
  have hz : (pushed ha).sB (.inl (M.sB t)) = .inr (0, false, false, false) :=
    push_sB_betaEnd ha false false
  have hp : (pushed ha).sA (.inl (M.corner t j)) = .inr (0, false, false, false) :=
    push_sA_alphaEnd ha 0 false false
  rintro ⟨⟨i, hi⟩, _ | _⟩
  · constructor
    · refine ⟨(⟨i, hi⟩, true), ?_⟩
      by_cases hij : i < j
      · simp only [f, hij, if_true]
        exact (hA i (by omega) (by omega)).symm
      · obtain rfl : i = j := by omega
        simp only [f, lt_irrefl, if_false]
        exact hp.symm
    · rcases i with - | i
      · exact ⟨(⟨j, by omega⟩, true), by simp [f]; exact hz.symm⟩
      · refine ⟨(⟨i, by omega⟩, true), ?_⟩
        simp only [f, show i < j by omega, if_true]
        rw [← hB i (by omega), (pushed ha).sB_sB]
  · by_cases hij : i < j
    · simp only [f, hij, if_true]
      refine ⟨⟨(⟨i, hi⟩, false), ?_⟩, ⟨(⟨i + 1, by omega⟩, false), (hB i (by omega)).symm⟩⟩
      rw [← hA i (by omega) (by omega), (pushed ha).sA_sA]
    · simp only [f, hij, if_false]
      exact ⟨⟨(⟨j, by omega⟩, false), by rw [← hp, (pushed ha).sA_sA]⟩,
        ⟨(⟨0, by omega⟩, false), by rw [← hz, (pushed ha).sB_sB]; rfl⟩⟩

include ht h hne ha hjn in
theorem half_high : (pushed ha).half (.inl t) ≤ M.half t - j := by
  obtain ⟨hA, hB⟩ := push_corner_maps ht h ha hne hjn
  let f : Fin (M.half t - j) × Bool → (pushed ha).Dart
    | (i, true) => .inl (M.sA (M.corner t (j + i)))
    | (i, false) => if 0 < (i : ℕ) then .inl (M.corner t (j + i)) else .inr (0, true, false, false)
  have hz : (pushed ha).sB (.inl t) = .inr (0, true, false, false) := push_sB_betaEnd ha true false
  have hp : (pushed ha).sA (.inl (M.sA (M.corner t j))) = .inr (0, true, false, false) :=
    push_sA_alphaEnd ha 0 true false
  have hlast : f (⟨M.half t - j - 1, by omega⟩, true) = .inl t := by
    simp only [f]
    rw [show j + (M.half t - j - 1) = M.half t - 1 by omega, sA_corner_last]
  refine hlast ▸ half_le_of_range (k := M.half t - j) f ?_
    (⟨M.half t - j - 1, by omega⟩, true) (by simp [mul_comm])
  rintro ⟨⟨i, hi⟩, _ | _⟩
  · by_cases hi0 : 0 < i
    · simp only [f, hi0, if_true]
      refine ⟨⟨(⟨i, hi⟩, true), (hA (j + i) (by omega) (by omega)).symm⟩,
        ⟨(⟨i - 1, by omega⟩, true), ?_⟩⟩
      rw [show j + i = (j + (i - 1)) + 1 by omega, ← hB (j + (i - 1)) (by omega), (pushed ha).sB_sB]
    · simp only [f, hi0, if_false]
      refine ⟨⟨(⟨0, by omega⟩, true), ?_⟩, ⟨(⟨M.half t - j - 1, by omega⟩, true), ?_⟩⟩
      · rw [← hp, (pushed ha).sA_sA]
        rfl
      · exact hlast.trans (by rw [← hz, (pushed ha).sB_sB])
  · constructor
    · refine ⟨(⟨i, hi⟩, false), ?_⟩
      rcases i with - | i
      · simp only [f, lt_irrefl, if_false]
        exact hp.symm
      · simp only [f, Nat.succ_pos, if_true]
        rw [← hA (j + (i + 1)) (by omega) (by omega), (pushed ha).sA_sA]
    · by_cases hil : i + 1 < M.half t - j
      · refine ⟨(⟨i + 1, hil⟩, false), ?_⟩
        simp only [f, Nat.succ_pos, if_true]
        exact (hB (j + i) (by omega)).symm
      · refine ⟨(⟨0, by omega⟩, false), ?_⟩
        simp only [f, lt_irrefl, if_false]
        rw [show j + i = M.half t - 1 by omega, sA_corner_last]
        exact hz.symm

include ht h hne ha hjn hj in
/-- A push along a chain that leaves the face lowers the complexity. -/
theorem IsPivot.complexity_push_lt (hcov : M.IsCovered) : (pushed ha).complexity < M.complexity :=
    by
  let part : Bool → (pushed ha).Dart := fun b => .inl (betaEnd t (b, false))
  have hR : ∀ x, M.SameFace t x → ∃ s, (pushed ha).SameFace (.inl x) (part s) := by
    intro x hx
    obtain ⟨hA, hB⟩ := push_corner_maps ht h ha hne hjn
    obtain ⟨i, hi, rfl | rfl⟩ := exists_corner hx
    · rcases le_or_gt i j with hij | hij
      · exact ⟨false, (sameFace_low ht h ha hne hjn hij).symm⟩
      · refine ⟨true, SameFace.symm ?_⟩
        have := sameFace_high ht h ha hne hjn hij.le hi
        rwa [← hA i hi (by omega), sameFace_sA_right] at this
    · rcases le_or_gt j i with hij | hij
      · exact ⟨true, (sameFace_high ht h ha hne hjn hij hi).symm⟩
      · refine ⟨false, ?_⟩
        rw [← hA i hi (by omega), sameFace_sA_left]
        exact (sameFace_low ht h ha hne hjn hij.le).symm
  have key : ∀ x, (pushed ha).IsBad (.inl x) → (pushed ha).dist (.inl x) ≤ M.dist t ∧
      ((pushed ha).dist (.inl x) = M.dist t → (∃ s, (pushed ha).SameFace (.inl x) (part s)) ∨
        ∃ y, ¬ M.SameFace t y ∧ M.IsBad y ∧ M.dist y = M.dist t ∧
          ∀ w, M.SameFace y w → (pushed ha).SameFace (.inl x) (.inl w)) := by
    intro x hb
    by_cases hx : M.SameFace t x
    · obtain ⟨s, hs⟩ := hR x hx
      refine ⟨?_, fun _ => Or.inl ⟨s, hs⟩⟩
      rw [← hs.dist_eq]
      exact dist_inl_betaEnd_le ht h ha hcov s
    by_cases hpass : M.IsPassable (M.dist t) x
    · exact absurd hb.2 (half_inl_passable_le ht h ha hpass).not_gt
    have hout : M.IsOutside t x := ⟨hx, hpass⟩
    by_cases hbad : M.IsBad x
    · have hdx := ht.dist_le x hbad
      have hle := dist_inl_le h ha hcov hout hdx
      exact ⟨hle.trans hdx, fun he => Or.inr ⟨x, hx, hbad, le_antisymm hdx (he ▸ hle),
        fun w hw => sameFace_inl h ha hout hw⟩⟩
    have hum : ¬ M.marked x := hb.1
    have hlt : M.dist x < M.dist t := by
      by_contra hge
      have h₁ := (half_inl_outside_le ht h ha hout (not_lt.1 hge)).1
      have h₂ : M.half x ≤ 2 := not_lt.1 fun h₂ => hbad ⟨hum, h₂⟩
      have h₃ : M.half x ≠ 2 := fun h₃ => hpass ⟨hum, h₃, not_lt.1 hge⟩
      have := hb.2
      omega
    have hle := dist_inl_le h ha hcov hout hlt.le
    exact ⟨hle.trans hlt.le, fun he => absurd he (hle.trans_lt hlt).ne⟩
  have hred : ∀ z, (pushed ha).IsBad z → ∃ x, (pushed ha).SameFace z (.inl x) := by
    rintro (x | ⟨i, e, f, _ | _⟩) hz
    · exact ⟨x, .refl _⟩
    · exact ⟨_, push_sA_inr_outer ha i e f ▸ sameFace_sA _⟩
    · by_cases hif : f = true ∨ i ≠ 0
      · exact absurd hz.2 (half_strip_le ha i e f hif).not_gt
      · push Not at hif
        obtain ⟨hf, rfl⟩ := hif
        obtain rfl : f = false := by simpa using hf
        exact ⟨_, push_sB_zero ha e true ▸ sameFace_sB _⟩
  refine ht.complexity_lt (M.fA (M.pushEdges t j N (Fin.last N))) part (fun x => .inl x) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨x, hx⟩ := hred z hz
    rw [← hx.dist_eq]
    exact (key x (hx.isBad_iff.1 hz)).1
  · intro z hz hzd
    obtain ⟨x, hx⟩ := hred z hz
    rcases (key x (hx.isBad_iff.1 hz)).2 (hx.dist_eq.trans hzd) with
      ⟨s, hs⟩ | ⟨y, h₁, h₂, h₃, h₄⟩
    exacts [Or.inl ⟨s, hx.trans hs⟩, Or.inr ⟨y, h₁, h₂, h₃, fun w hw => hx.trans (h₄ w hw)⟩]
  · intro x hx hb hd
    obtain ⟨h₁, h₂⟩ := half_inl_outside_le ht h ha (.of_bad hx hb) hd.ge
    have := hb.2
    refine ⟨?_, fun hE => ?_⟩
    · simp only [badness]
      omega
    · have := h₂ hE
      simp only [badness]
      omega
  · have h₁ := half_low ht h ha hne hjn
    have h₂ := half_high ht h ha hne hjn
    have := ht.isBad.2
    simp only [badness, part, betaEnd]
    omega

end

end Canon.Floer.Heegaard.SquareMap

end
