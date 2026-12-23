/-
The straight-ahead graph of a switched arrangement in a simply connected space is a forest.
-/
import Canon.Lemmas.NormalSurfaces.Haken.SwitchedArrangement

/-!
# Straight continuations at switched lines

If the two traces of every line of a switched arrangement lie in different walls and every trace
disconnects its wall, then the graph whose vertices are patches and whose edges continue straight
ahead at the lines is a forest.  Hence each component of either of the two original surfaces is a
tree of patches.

A reduced chain of straight continuations that comes back to the wall where it started is
replaced by the path in that wall, by induction on its length.  When no proper part comes back,
all the strips lie in one region, and there the cells form a forest with one edge per strip.

## Main results

* `NormalSurfaces.Haken.SwitchedArrangement.exists_walk_of_chain`: the excursion lemma.
* `NormalSurfaces.Haken.SwitchedArrangement.exists_straightForest`: the forest.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces.Haken

namespace SwitchedArrangement

variable {Patch Line Cell Wall : Type*} (D : SwitchedArrangement Patch Line Cell Wall)

/-! ### Chains of straight continuations -/

/-- The patch from which a straight continuation starts. -/
def start (h : Line × Bool × Bool) : Patch :=
  D.pend h.1 h.2.1 h.2.2

/-- The patch at which a straight continuation arrives. -/
def land (h : Line × Bool × Bool) : Patch :=
  D.pend h.1 (!h.2.1) h.2.2

/-- Two straight continuations follow each other: a walk inside a wall joins them without
touching either line again, and the lines differ. -/
def Follows (h h' : Line × Bool × Bool) : Prop :=
  h.1 ≠ h'.1 ∧ ∃ l, IsEdgeWalk D.wallForest.ends (D.land h) l (D.start h') ∧
    (l.map Prod.fst).Nodup ∧ (h.1, !h.2.1) ∉ l.map Prod.fst ∧
    (h'.1, h'.2.1) ∉ l.map Prod.fst

/-- Continuations that follow each other meet in one wall. -/
theorem wall_eq_of_follows {h h' : Line × Bool × Bool} (hf : D.Follows h h') :
    D.wall (D.land h) = D.wall (D.start h') :=
  let ⟨_, _, hl, _⟩ := hf
  D.wall_eq_of_walk hl

/-- The region crossed by the strip of a continuation. -/
noncomputable def regionAt (h : Line × Bool × Bool) : Wall → Bool :=
  D.regionOf (D.middle h.1 false)

/-- Side cells of one colour along a walk inside a wall lie in one region. -/
theorem regionOf_sideCell {p q : Patch} {l : List ((Line × Bool) × Bool)}
    (h : IsEdgeWalk D.wallForest.ends p l q) (c : Bool) :
    D.regionOf (D.sideCell p c) = D.regionOf (D.sideCell q c) := by
  have hw := D.isEdgeWalk_stripWalk h c
  generalize D.stripWalk (D.wall p) c l = m at hw
  generalize D.sideCell p c = z at hw
  induction m generalizing z with
  | nil => exact congrArg D.regionOf hw
  | cons s m ih =>
    rw [← ih _ hw.2, ← hw.1]
    exact (D.regionOf_middle _ _).trans (D.regionOf_middle _ _).symm

/-- The region at a continuation is that of the side cell at its first patch. -/
theorem regionAt_eq_start (h : Line × Bool × Bool) :
    D.regionAt h =
      D.regionOf (D.sideCell (D.start h) (D.regionAt h (D.wall (D.start h)))) := by
  rw [regionAt, start, ← D.middle_eq_sideCell]
  exact (D.regionOf_middle _ _).symm

/-- The region at a continuation is that of the side cell at its last patch. -/
theorem regionAt_eq_land (h : Line × Bool × Bool) :
    D.regionAt h =
      D.regionOf (D.sideCell (D.land h) (D.regionAt h (D.wall (D.land h)))) := by
  rw [regionAt, land, ← D.middle_eq_sideCell]
  exact (D.regionOf_middle _ _).symm

/-- Regions beside one wall on one side are equal, and regions on the two sides differ only in
this wall. -/
theorem regionAt_eq_of_walk {h h' : Line × Bool × Bool} {l : List ((Line × Bool) × Bool)}
    (hl : IsEdgeWalk D.wallForest.ends (D.land h) l (D.start h')) {W : Wall}
    (hW : W ≠ D.wall (D.land h) ∨ D.regionAt h (D.wall (D.land h)) =
      D.regionAt h' (D.wall (D.land h))) :
    D.regionAt h W = D.regionAt h' W := by
  classical
  have hw := D.wall_eq_of_walk hl
  rw [D.regionAt_eq_land h, D.regionAt_eq_start h', D.regionOf_sideCell hl, ← hw]
  generalize D.regionAt h (D.wall (D.land h)) = c at hW ⊢
  generalize D.regionAt h' (D.wall (D.land h)) = c' at hW ⊢
  by_cases hc : c = c'
  · rw [hc]
  have hne := hW.resolve_right hc
  have := D.wallColour_cell_not W (D.start h') (c ^^ D.wallColour (D.wall (D.start h'))
    (D.cell (D.start h') false))
  rw [decide_eq_false (by rw [← hw]; exact Ne.symm hne), Bool.xor_false] at this
  show D.wallColour W (D.sideCell _ c) = D.wallColour W (D.sideCell _ c')
  unfold sideCell
  revert this hc
  cases c <;> cases c' <;> cases D.wallColour (D.wall (D.start h')) (D.cell (D.start h') false) <;>
    simp +contextual

/-- The excursion lemma, when no proper part of the chain comes back to a wall: all the strips lie
in one region. -/
theorem regionAt_eq_of_chain {a z : Line × Bool × Bool} {l : List (Line × Bool × Bool)}
    (hl : (a :: l).IsChain D.Follows) (hz : (a :: l).getLast (List.cons_ne_nil _ _) = z)
    (hP : D.wall (D.start a) = D.wall (D.land z))
    (hn : ((a :: l).map fun h => D.wall (D.start h)).Nodup) :
    ∀ h ∈ a :: l, D.regionAt h = D.regionAt a := by
  -- coordinates outside the crossed walls are constant
  have key : ∀ (m : List (Line × Bool × Bool)) (b : Line × Bool × Bool) (W : Wall),
      (b :: m).IsChain D.Follows → (∀ h ∈ m, D.wall (D.start h) ≠ W) →
      ∀ h ∈ b :: m, D.regionAt h W = D.regionAt b W := by
    intro m
    induction m with
    | nil => simp
    | cons c m ih =>
      intro b W hm hW h hh
      obtain ⟨hbc, hm⟩ := List.isChain_cons_cons.1 hm
      obtain ⟨-, q, hq, -⟩ := id hbc
      have hstep : D.regionAt b W = D.regionAt c W :=
        D.regionAt_eq_of_walk hq (Or.inl fun h => hW c List.mem_cons_self
          (by rw [← D.wall_eq_of_follows hbc, h]))
      rcases List.mem_cons.1 hh with rfl | hh
      · rfl
      · rw [hstep]
        exact ih c W hm (fun h' hh' => hW h' (List.mem_cons_of_mem _ hh')) h hh
  rw [List.map_cons, List.nodup_cons] at hn
  have hzmem : z ∈ a :: l := hz ▸ List.getLast_mem _
  have hfirst := key l a _ hl fun h hh e =>
    hn.1 (List.mem_map.2 ⟨h, hh, e⟩)
  -- the two ends agree
  obtain ⟨q, hq⟩ := D.connected _ _ hP
  have hends : D.regionAt z = D.regionAt a := by
    rw [D.regionAt_eq_land z, ← hP, hfirst z hzmem,
      ← D.regionOf_sideCell (p := D.start a) hq, ← D.regionAt_eq_start]
  intro h hh
  funext W
  by_cases hW : ∀ g ∈ l, D.wall (D.start g) ≠ W
  · exact key l a W hl hW h hh
  obtain ⟨g, hg, rfl⟩ : ∃ g ∈ l, D.wall (D.start g) = W := by
    by_contra h
    exact hW fun g hg e => h ⟨g, hg, e⟩
  -- the coordinate of a crossed wall changes only at its own link
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hg
  rw [List.map_append, List.map_cons, List.nodup_append] at hn
  obtain ⟨-, -, hn₂, hdis⟩ := hn
  rw [List.nodup_cons] at hn₂
  rw [← List.cons_append] at hl
  obtain ⟨hl₁, hl₂, -⟩ := List.isChain_append.1 hl
  have h₁ := key l₁ a (D.wall (D.start g)) hl₁ fun h' hh' e =>
    hdis _ (List.mem_map_of_mem hh') _ List.mem_cons_self e
  have h₂ := key l₂ g (D.wall (D.start g)) hl₂ fun h' hh' e =>
    hn₂.1 (e ▸ List.mem_map_of_mem hh')
  have hz₂ : z ∈ g :: l₂ := by
    rw [← hz]
    simp only [← List.cons_append]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil g l₂)]
    exact List.getLast_mem _
  have hga : D.regionAt g (D.wall (D.start g)) = D.regionAt a (D.wall (D.start g)) := by
    rw [← h₂ z hz₂, hends]
  rw [← List.cons_append] at hh
  rcases List.mem_append.1 hh with hh | hh
  · exact h₁ h hh
  · rw [h₂ h hh, hga]

/-- The strips of a chain inside one region form a walk of cells that repeats no strip. -/
theorem exists_stripWalk_of_chain {a z : Line × Bool × Bool} {l : List (Line × Bool × Bool)}
    {R : Wall → Bool} (hl : (a :: l).IsChain D.Follows)
    (hz : (a :: l).getLast (List.cons_ne_nil _ _) = z)
    (hR : ∀ h ∈ a :: l, D.regionAt h = R) :
    ∃ m, IsEdgeWalk D.stripForest.ends (D.middle a.1 (a.2.2 ^^ a.2.1)) m
        (D.middle z.1 (z.2.2 ^^ !z.2.1)) ∧ IsReducedWalk m ∧
      (m.map Prod.fst).head? = some a.1 ∧ z.1 ∈ m.map Prod.fst := by
  have hsingle : ∀ h : Line × Bool × Bool, IsEdgeWalk D.stripForest.ends
      (D.middle h.1 (h.2.2 ^^ h.2.1)) [(h.1, h.2.2 ^^ !h.2.1)]
      (D.middle h.1 (h.2.2 ^^ !h.2.1)) := fun h => by
    refine ⟨?_, rfl⟩
    show D.middle _ _ = _
    congr 1
    cases h.2.2 <;> cases h.2.1 <;> rfl
  induction l generalizing a with
  | nil =>
    obtain rfl : a = z := by simpa using hz
    exact ⟨_, hsingle a, List.isChain_singleton _, rfl, by simp⟩
  | cons b l ih =>
    obtain ⟨⟨hab, q, hq, hqn, hqa, hqb⟩, hl⟩ := List.isChain_cons_cons.1 hl
    obtain ⟨m, hm, hmr, hmh, hmz⟩ := ih hl (by simpa using hz)
      fun h hh => hR h (List.mem_cons_of_mem _ hh)
    have hw := D.wall_eq_of_walk hq
    have hc : D.regionAt a (D.wall (D.land a)) = D.regionAt b (D.wall (D.land a)) := by
      rw [hR a List.mem_cons_self, hR b (List.mem_cons_of_mem _ List.mem_cons_self)]
    have hwalk := D.isEdgeWalk_stripWalk hq (D.regionAt a (D.wall (D.land a)))
    have h₁ : D.sideCell (D.land a) (D.regionAt a (D.wall (D.land a))) =
        D.middle a.1 (a.2.2 ^^ !a.2.1) :=
      (D.middle_eq_sideCell _ _ _).symm
    have h₂ : D.sideCell (D.start b) (D.regionAt a (D.wall (D.land a))) =
        D.middle b.1 (b.2.2 ^^ b.2.1) := by
      rw [hc, hw]
      exact (D.middle_eq_sideCell _ _ _).symm
    rw [h₁, h₂] at hwalk
    set S := D.stripWalk (D.wall (D.land a)) (D.regionAt a (D.wall (D.land a))) q
    -- a strip of the shadow differs from the lines at both ends
    have havoid : ∀ ℓ ∈ S.map Prod.fst, ℓ ≠ a.1 ∧ ℓ ≠ b.1 := fun ℓ hℓ => by
      obtain ⟨k, hk⟩ := D.exists_mem_of_mem_stripWalk hℓ
      obtain ⟨s, hs, hs'⟩ := List.mem_map.1 hk
      have hsw := D.wall_eq_of_mem hq hs false
      rw [hs'] at hsw
      refine ⟨fun e => ?_, fun e => ?_⟩
      · subst e
        obtain rfl := D.eq_of_wall_eq (hsw.trans rfl : D.wall (D.pend a.1 k false) =
          D.wall (D.pend a.1 (!a.2.1) a.2.2))
        exact hqa hk
      · subst e
        obtain rfl := D.eq_of_wall_eq (hsw.trans hw : D.wall (D.pend b.1 k false) =
          D.wall (D.pend b.1 b.2.1 b.2.2))
        exact hqb hk
    refine ⟨(a.1, a.2.2 ^^ !a.2.1) :: (S ++ m), (hsingle a).append (hwalk.append hm), ?_, rfl,
      by simp [hmz]⟩
    show List.IsChain _ _
    rw [List.map_cons, List.map_append, List.isChain_cons, List.isChain_append]
    refine ⟨fun ℓ hℓ => ?_, (D.nodup_stripWalk hq hqn _).isChain, hmr, fun x hx y hy => ?_⟩
    · rcases hempty : S.map Prod.fst with _ | ⟨e, es⟩
      · rw [hempty, List.nil_append, hmh] at hℓ
        rw [← Option.some.inj hℓ]
        exact hab
      · rw [hempty] at hℓ havoid
        obtain rfl : e = ℓ := by simpa using hℓ
        exact (havoid e List.mem_cons_self).1.symm
    · rw [hmh] at hy
      rw [← Option.some.inj hy]
      exact (havoid x (List.mem_of_mem_getLast? hx)).2

/-- The trace entered by a continuation, as a directed edge of the forest inside the walls. -/
theorem isEdgeWalk_intoLand (h : Line × Bool × Bool) :
    IsEdgeWalk D.wallForest.ends (D.pend h.1 (!h.2.1) (!h.2.2)) [((h.1, !h.2.1), h.2.2)]
      (D.land h) :=
  ⟨rfl, rfl⟩

/-- The trace left by a continuation, as a directed edge of the forest inside the walls. -/
theorem isEdgeWalk_fromStart (h : Line × Bool × Bool) :
    IsEdgeWalk D.wallForest.ends (D.start h) [((h.1, h.2.1), !h.2.2)]
      (D.pend h.1 h.2.1 (!h.2.2)) :=
  ⟨by simp [start], rfl⟩

/-- A walk inside a wall from the trace left by a part of a chain to the trace it enters joins the
continuations before and after that part. -/
private theorem follows_of_excursion {x y a z : Line × Bool × Bool}
    {q : List ((Line × Bool) × Bool)} (hxa : D.Follows x a) (hzy : D.Follows z y)
    (hq : IsEdgeWalk D.wallForest.ends (D.start a) q (D.land z))
    (hqn : (q.map Prod.fst).Nodup) (hqa : (q.map Prod.fst).head? = some (a.1, a.2.1))
    (hqz : (q.map Prod.fst).getLast? = some (z.1, !z.2.1)) : D.Follows x y := by
  obtain ⟨hxy₁, r, hr, hrn, hrx, hra⟩ := hxa
  obtain ⟨hxy₂, r', hr', hrn', hrz, hry⟩ := hzy
  obtain ⟨hw, hwn⟩ := D.wallForest.nodup_join (D.isEdgeWalk_intoLand x) (by simp) hr hrn hq hqn
    (by simp) hqa hrx hra fun e => hxy₁ (congrArg Prod.fst e :)
  obtain ⟨hw', hwn'⟩ := D.wallForest.nodup_join hw hwn hr' hrn' (D.isEdgeWalk_fromStart y)
    (by simp) (by rw [List.map_append, List.getLast?_append, hqz]; rfl) rfl hrz hry
    fun e => hxy₂ (congrArg Prod.fst e :)
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.nodup_cons,
    List.nodup_append, List.mem_append, List.mem_singleton] at hwn'
  have hmid : IsEdgeWalk D.wallForest.ends (D.land x) (r ++ q ++ r') (D.start y) :=
    (hr.append hq).append hr'
  refine ⟨fun e => ?_, r ++ q ++ r', hmid, ?_, ?_, ?_⟩
  · have hk : (!x.2.1) = y.2.1 := by
      have h := D.wall_eq_of_walk hmid
      simp only [land, start] at h
      rw [e] at h
      exact D.eq_of_wall_eq h
    exact hwn'.1 (by simp [e, hk])
  · simp only [List.map_append, List.nodup_append, List.mem_append]
    grind
  · simp only [List.map_append, List.mem_append]
    grind
  · simp only [List.map_append, List.mem_append]
    grind

/-- The excursion lemma for a chain of which no proper part comes back to a wall. -/
private theorem exists_walk_of_simpleChain {l : List (Line × Bool × Bool)} (hne : l ≠ [])
    (hl : l.IsChain D.Follows)
    (hP : D.wall (D.start (l.head hne)) = D.wall (D.land (l.getLast hne)))
    (hsplit : ¬ ∃ l₁ m l₂, l = l₁ ++ m ++ l₂ ∧ (l₁ ≠ [] ∨ l₂ ≠ []) ∧ ∃ hm : m ≠ [],
      D.wall (D.start (m.head hm)) = D.wall (D.land (m.getLast hm))) :
    ∃ q, IsEdgeWalk D.wallForest.ends (D.start (l.head hne)) q (D.land (l.getLast hne)) ∧
      (q.map Prod.fst).Nodup ∧
      (q.map Prod.fst).head? = some ((l.head hne).1, (l.head hne).2.1) ∧
      (q.map Prod.fst).getLast? = some ((l.getLast hne).1, !(l.getLast hne).2.1) := by
  have hn : (l.map fun h => D.wall (D.start h)).Nodup := by
    refine List.pairwise_map.2 (List.pairwise_iff_forall_sublist.2 fun {u v} huv e => hsplit ?_)
    obtain ⟨r₁, r₂, rfl, hu, hv⟩ := List.cons_sublist_iff.1 huv
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hu
    obtain ⟨l₃, l₄, rfl⟩ := List.append_of_mem (List.singleton_sublist.1 hv)
    refine ⟨l₁, u :: (l₂ ++ l₃), v :: l₄, by simp, Or.inr (List.cons_ne_nil _ _),
      List.cons_ne_nil _ _, ?_⟩
    rw [show l₁ ++ u :: l₂ ++ (l₃ ++ v :: l₄) = l₁ ++ (u :: (l₂ ++ l₃)) ++ v :: l₄ by simp] at hl
    rw [List.head_cons, e]
    exact (D.wall_eq_of_follows ((List.isChain_append.1 hl).2.2 _
      (by simp [List.getLast?_eq_some_getLast]) v rfl)).symm
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.head_cons] at hP ⊢
  set z := (a :: l).getLast hne with hz
  have hR := D.regionAt_eq_of_chain hl rfl hP hn
  obtain ⟨m, hm, hmr, hma, hmz⟩ := D.exists_stripWalk_of_chain hl rfl hR
  obtain ⟨q₀, hq₀⟩ := D.connected _ _ hP
  obtain ⟨q, hq, hqn⟩ := D.wallForest.exists_nodup hq₀
  have hw := D.isEdgeWalk_stripWalk hq (D.regionAt a (D.wall (D.start a)))
  have hca : D.sideCell (D.start a) (D.regionAt a (D.wall (D.start a))) =
      D.middle a.1 (a.2.2 ^^ a.2.1) := (D.middle_eq_sideCell _ _ _).symm
  have hcz : D.sideCell (D.land z) (D.regionAt a (D.wall (D.start a))) =
      D.middle z.1 (z.2.2 ^^ !z.2.1) := by
    rw [hP, ← hR z (List.getLast_mem _)]
    exact (D.middle_eq_sideCell _ _ _).symm
  rw [hca, hcz] at hw
  have hmem := D.stripForest.mem_iff_mem hm (D.stripForest.nodup_of_isReducedWalk hm hmr) hw
    (D.nodup_stripWalk hq hqn _)
  -- the strips at the two ends come from their traces
  have htrace : ∀ (h : Line × Bool × Bool) (k : Bool), h.1 ∈ m.map Prod.fst →
      D.wall (D.pend h.1 k h.2.2) = D.wall (D.start a) → (h.1, k) ∈ q.map Prod.fst := by
    intro h k hh hwk
    obtain ⟨k', hk'⟩ := D.exists_mem_of_mem_stripWalk ((hmem _).1 hh)
    obtain ⟨s, hs, hs'⟩ := List.mem_map.1 hk'
    have hsw := D.wall_eq_of_mem hq hs false
    rw [hs', ← hwk] at hsw
    exact (D.eq_of_wall_eq hsw : k' = k) ▸ hk'
  have hqa := htrace a a.2.1 (List.mem_of_mem_head? hma) rfl
  have hqz := htrace z (!z.2.1) hmz hP.symm
  obtain ⟨qa, hqa'⟩ := D.wallForest.exists_eq_cons_of_mem (e := (a.1, a.2.1)) (c := a.2.2)
    hq hqn hqa
  obtain ⟨qz, hqz'⟩ := D.wallForest.exists_eq_concat_of_mem (e := (z.1, !z.2.1)) (c := z.2.2)
    hq hqn hqz
  exact ⟨q, hq, hqn, by simp [hqa'], by simp [hqz']⟩

/-- **Excursion lemma.**  A chain of straight continuations that comes back to the wall in which
it started joins the two patches by a walk inside this wall that starts with the trace left at
the beginning and ends with the trace entered at the end. -/
theorem exists_walk_of_chain (n : ℕ) :
    ∀ (l : List (Line × Bool × Bool)) (hne : l ≠ []), l.length = n → l.IsChain D.Follows →
      D.wall (D.start (l.head hne)) = D.wall (D.land (l.getLast hne)) →
      ∃ q, IsEdgeWalk D.wallForest.ends (D.start (l.head hne)) q (D.land (l.getLast hne)) ∧
        (q.map Prod.fst).Nodup ∧
        (q.map Prod.fst).head? = some ((l.head hne).1, (l.head hne).2.1) ∧
        (q.map Prod.fst).getLast? = some ((l.getLast hne).1, !(l.getLast hne).2.1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hne hln hl hP
  by_cases hsplit : ∃ l₁ m l₂, l = l₁ ++ m ++ l₂ ∧ (l₁ ≠ [] ∨ l₂ ≠ []) ∧ ∃ hm : m ≠ [],
      D.wall (D.start (m.head hm)) = D.wall (D.land (m.getLast hm))
  · obtain ⟨l₁, m, l₂, rfl, hout, hm, hmw⟩ := hsplit
    -- a proper part comes back: replace it by the walk in its wall
    have hml : m.length < n := by
      rw [← hln]
      rcases hout with h | h <;> have := List.length_pos_iff.2 h <;> simp <;> omega
    obtain ⟨hl₁, hl₂, h₁₂⟩ := List.isChain_append.1 hl
    obtain ⟨hl₀, hlm, h₀⟩ := List.isChain_append.1 hl₁
    obtain ⟨q, hq, hqn, hqa, hqz⟩ := ih _ hml m hm rfl hlm hmw
    have hzy : ∀ y ∈ l₂.head?, D.Follows (m.getLast hm) y :=
      h₁₂ _ (by simp [List.getLast?_eq_some_getLast hm, List.getLast?_append])
    have hxa : ∀ x ∈ l₁.getLast?, D.Follows x (m.head hm) := fun x hx =>
      h₀ x hx _ (List.head?_eq_some_head hm)
    by_cases h₁ : l₁ = []
    · subst h₁
      have h₂ : l₂ ≠ [] := by simpa using hout
      obtain ⟨hab, r, hr, hrn, hrz, hry⟩ := hzy _ (List.head?_eq_some_head h₂)
      simp only [List.nil_append, List.head_append_of_ne_nil hm,
        List.getLast_append_of_ne_nil _ h₂] at hP ⊢
      obtain ⟨q', hq', hqn', hqy, hqw⟩ := ih _ (by
        rw [← hln]; have := List.length_pos_iff.2 hm; simp; omega) l₂ h₂ rfl hl₂
          (by rw [← hP, hmw]; exact (D.wall_eq_of_walk hr).symm)
      obtain ⟨hw, hwn⟩ := D.wallForest.nodup_join hq hqn hr hrn hq' hqn' hqz hqy hrz hry
        fun e => hab (congrArg Prod.fst e :)
      refine ⟨_, hw, hwn, ?_, ?_⟩
      · simp [List.head?_append, hqa]
      · simp [List.getLast?_append, hqw]
    by_cases h₂ : l₂ = []
    · subst h₂
      obtain ⟨hab, r, hr, hrn, hrx, hra⟩ := hxa _ (List.getLast?_eq_some_getLast h₁)
      simp only [List.append_nil, List.head_append_of_ne_nil h₁,
        List.getLast_append_of_ne_nil _ hm] at hP ⊢
      obtain ⟨q', hq', hqn', hqy, hqw⟩ := ih _ (by
        rw [← hln]; have := List.length_pos_iff.2 hm; simp; omega) l₁ h₁ rfl hl₀
          (by rw [hP, ← hmw]; exact (D.wall_eq_of_walk hr).symm)
      obtain ⟨hw, hwn⟩ := D.wallForest.nodup_join hq' hqn' hr hrn hq hqn hqw hqa hrx hra
        fun e => hab (congrArg Prod.fst e :)
      refine ⟨_, hw, hwn, ?_, ?_⟩
      · simp [List.head?_append, hqy]
      · simp [List.getLast?_append, hqz]
    -- both sides remain: they form a shorter chain
    set x := l₁.getLast h₁
    set y := l₂.head h₂
    have hxy : D.Follows x y :=
      D.follows_of_excursion (hxa _ (List.getLast?_eq_some_getLast h₁))
        (hzy _ (List.head?_eq_some_head h₂)) hq hqn hqa hqz
    have hchain : (l₁ ++ l₂).IsChain D.Follows := by
      refine List.isChain_append.2 ⟨hl₀, hl₂, fun u hu v hv => ?_⟩
      rw [List.getLast?_eq_some_getLast h₁] at hu
      rw [List.head?_eq_some_head h₂] at hv
      rw [← Option.some.inj hu, ← Option.some.inj hv]
      exact hxy
    have hne' : l₁ ++ l₂ ≠ [] := by simp [h₁]
    have hlt : (l₁ ++ l₂).length < n := by
      rw [← hln]; have := List.length_pos_iff.2 hm; simp; omega
    simp only [List.append_assoc, List.head_append_of_ne_nil h₁,
      List.getLast_append_of_ne_nil _ (show m ++ l₂ ≠ [] by simp [h₂]),
      List.getLast_append_of_ne_nil _ h₂] at hP ⊢
    have := ih _ hlt (l₁ ++ l₂) hne' rfl hchain (by
      simpa [List.head_append_of_ne_nil h₁, List.getLast_append_of_ne_nil _ h₂] using hP)
    simpa [List.head_append_of_ne_nil h₁, List.getLast_append_of_ne_nil _ h₂] using this
  exact D.exists_walk_of_simpleChain hne hl hP hsplit

/-- **The straight-ahead graph is a forest.**  Its edges are the lines with one of the two
Booleans `j`, joining `pend ℓ false j` to `pend ℓ true j`: each has a colouring of the patches
that changes on it alone. -/
theorem exists_straightForest :
    ∃ F : EdgeForest (Line × Bool) Patch, F.ends = fun e k => D.pend e.1 k e.2 := by
  refine exists_edgeForest _ fun x w hw hr => ?_
  by_contra hwne
  let hop : (Line × Bool) × Bool → Line × Bool × Bool := fun s => (s.1.1, !s.2, s.1.2)
  have hstart : ∀ s, D.start (hop s) = D.pend s.1.1 (!s.2) s.1.2 := fun _ => rfl
  have hland : ∀ s, D.land (hop s) = D.pend s.1.1 s.2 s.1.2 := fun s => by simp [hop, land]
  have key : ∀ (w : List ((Line × Bool) × Bool)) (hne : w ≠ []) (p r : Patch),
      IsEdgeWalk (fun (e : Line × Bool) k => D.pend e.1 k e.2) p w r → IsReducedWalk w →
      (w.map hop).IsChain D.Follows ∧ D.start (hop (w.head hne)) = p ∧
        D.land (hop (w.getLast hne)) = r := by
    intro w
    induction w with
    | nil => simp
    | cons s w ih =>
      intro _ p r hw hr
      refine ⟨?_, (hstart s).trans hw.1, ?_⟩
      · rcases w with _ | ⟨t, w⟩
        · exact List.isChain_singleton _
        obtain ⟨hst, hr⟩ := List.isChain_cons_cons.1 hr
        obtain ⟨hchain, hp, -⟩ := ih (List.cons_ne_nil _ _) _ _ hw.2 hr
        rw [List.head_cons] at hp
        replace hp : D.start (hop t) = D.land (hop s) := hp.trans (hland s).symm
        refine List.isChain_cons_cons.2 ⟨⟨fun e => hst ?_, [], ?_, List.nodup_nil, by simp,
          by simp⟩, hchain⟩
        · obtain ⟨⟨ℓ, j⟩, b⟩ := s
          obtain ⟨⟨ℓ', j'⟩, b'⟩ := t
          simp only [hop] at e
          subst e
          simp only [hop, land, start, Bool.not_not] at hp
          have hb : (!b') = b := D.eq_of_wall_eq (congrArg D.wall hp)
          rw [hb] at hp
          have := congrArg (D.separates ℓ b).choose hp
          rw [(D.separates ℓ b).choose_spec.1, (D.separates ℓ b).choose_spec.1] at this
          rw [this]
        · exact hp.symm
      · rcases w with _ | ⟨t, w⟩
        · exact (hland s).trans hw.2
        · exact (ih (List.cons_ne_nil _ _) _ _ hw.2 (List.isChain_cons_cons.1 hr).2).2.2
  obtain ⟨hchain, ha, hz⟩ := key w hwne x x hw hr
  obtain ⟨q, hq, hqn, hqa, -⟩ := D.exists_walk_of_chain _ (w.map hop) (by simpa) rfl hchain
    (by rw [List.head_map, List.getLast_map, ha, hz])
  rw [List.head_map, List.getLast_map, ha, hz] at hq
  rw [D.wallForest.eq_nil_of_nodup_closed hq hqn] at hqa
  simp at hqa

end SwitchedArrangement

end NormalSurfaces.Haken
