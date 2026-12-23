/-
The fan of the flags at a vertex or in a face.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.MidFan
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.OrbitList
import Mathlib.Data.Sym.Sym2

/-!
# The fan of an orbit of flags

Around an apex lie the flags of an orbit of two involutions `a` and `b`.  A flag brings a joint
`j`, shared with its partner under `b`, perhaps a point `q` of its own, and a corner `c`, shared
with its partner under `a`.  The triangles of the apex on these paths are charted by the corners
and points, and by the joints but for the inner ones, which lie half way between the points on
their sides.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.FanData`, `cyclicSides`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.FanData.exists_chart`: the chart and its sides.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

variable {V Φ : Type*}

/-- The sides of the closed list, without direction. -/
def cyclicSides (l : List V) : Set (Sym2 V) :=
  {z | ∃ p ∈ sidesFrom (l ++ l.take 1), z = s(p.1, p.2)}

/-- An apex, two involutions of flags and the points that flags bring. -/
structure FanData (V Φ : Type*) where
  /-- The apex. -/
  apex : V
  /-- The partner at the corner. -/
  a : Φ → Φ
  /-- The partner at the joint. -/
  b : Φ → Φ
  /-- The corner. -/
  c : Φ → V
  /-- The joint. -/
  j : Φ → V
  /-- The own point. -/
  q : Φ → Option V
  /-- The joint is a middle. -/
  inner : Φ → Prop

namespace FanData

variable (D : FanData V Φ) (O : Set Φ)

/-- The laws on an orbit. -/
structure IsValidOn : Prop where
  a_invol : Involutive D.a
  b_invol : Involutive D.b
  a_ne : ∀ φ, D.a φ ≠ φ
  b_ne_a : ∀ φ ∈ O, D.b φ ≠ D.a φ
  c_a : ∀ φ, D.c (D.a φ) = D.c φ
  j_b : ∀ φ, D.j (D.b φ) = D.j φ
  c_inj : ∀ φ ∈ O, ∀ ψ ∈ O, D.c φ = D.c ψ → ψ = φ ∨ ψ = D.a φ
  j_inj : ∀ φ ∈ O, ∀ ψ ∈ O, D.j φ = D.j ψ → ψ = φ ∨ ψ = D.b φ
  q_inj : ∀ φ ∈ O, ∀ ψ ∈ O, ∀ u, D.q φ = some u → D.q ψ = some u → φ = ψ
  c_ne_j : ∀ φ ∈ O, ∀ ψ ∈ O, D.c φ ≠ D.j ψ
  c_ne_q : ∀ φ ∈ O, ∀ ψ ∈ O, D.q ψ ≠ some (D.c φ)
  j_ne_q : ∀ φ ∈ O, ∀ ψ ∈ O, D.q ψ ≠ some (D.j φ)
  apex_ne : ∀ φ ∈ O, D.c φ ≠ D.apex ∧ D.j φ ≠ D.apex ∧ D.q φ ≠ some D.apex
  inner_b : ∀ φ, D.inner φ → D.inner (D.b φ)
  inner_q : ∀ φ ∈ O, D.inner φ → D.b φ ≠ φ ∧ (D.q φ).isSome

/-- The triangles of a flag at the apex. -/
def flagTriangles [DecidableEq V] (φ : Φ) : Set (Finset V) :=
  match D.q φ with
  | none => {{D.apex, D.j φ, D.c φ}}
  | some u => {{D.apex, D.j φ, u}, {D.apex, u, D.c φ}}

/-- The named middles. -/
def middles : Set (V × V × V) :=
  {m | ∃ φ ∈ O, D.inner φ ∧ D.q φ = some m.1 ∧ D.j φ = m.2.1 ∧ D.q (D.b φ) = some m.2.2}

/-- The sides of the chart. -/
def sides : Set (Sym2 V) :=
  {z | ∃ φ ∈ O, (D.q φ = none ∧ z = s(D.j φ, D.c φ)) ∨
    (∃ u, D.q φ = some u ∧ (z = s(u, D.c φ) ∨ (¬D.inner φ ∧ z = s(D.j φ, u)) ∨
      (D.inner φ ∧ ∃ w, D.q (D.b φ) = some w ∧ z = s(u, w)))) ∨
    (D.b φ = φ ∧ z = s(D.apex, D.j φ))}

/-- The vertices of the chart. -/
def points : Set V :=
  {u | ∃ φ ∈ O, u = D.c φ ∨ D.q φ = some u ∨ (¬D.inner φ ∧ u = D.j φ) ∨
    (D.b φ = φ ∧ u = D.apex)}

end FanData

/-- A list with pairs of a corner and an optional middle, read in full. -/
def fullList (items : List (V × Option V)) : List V :=
  items.flatMap fun p => p.1 :: p.2.toList

theorem mem_fullList {items : List (V × Option V)} {u : V} :
    u ∈ fullList items ↔ ∃ p ∈ items, u = p.1 ∨ p.2 = some u := by
  simp [fullList]

/-- Inserting the middles of a list of items gives its full list. -/
theorem withMids_items {mid : V → Option V} : ∀ {items : List (V × Option V)} {z : V},
    (∀ p ∈ items, mid p.1 = p.2) →
      withMids mid (items.map Prod.fst ++ [z]) = fullList items ++ [z]
  | [], z, _ => rfl
  | [p], z, h => by simp [withMids, fullList, h p (by simp)]
  | p :: p' :: items, z, h => by
    have ih := withMids_items (items := p' :: items) (z := z) fun q hq =>
      h q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.cons_append] at ih ⊢
    rw [withMids, ih, h p (by simp)]
    simp [fullList]

/-- A list without repeats has simple sides. -/
theorem hasSimpleSides_of_nodup {l : List V} (h : l.Nodup) : HasSimpleSides l := by
  have key : ∀ {l : List V}, l.Nodup → (sidesFrom l).Nodup := fun {l} h =>
    List.Nodup.of_map Prod.fst (h.sublist (by
      clear h
      induction l with
      | nil => simp [sidesFrom]
      | cons x l ih =>
        rcases l with _ | ⟨y, l⟩
        · simp [sidesFrom]
        · rw [sidesFrom_cons, List.map_cons]
          exact ih.cons_cons _))
  refine ⟨key h, fun x y hxy hyx => ?_⟩
  obtain ⟨P, S, hl⟩ := sidesFrom_split hxy
  obtain ⟨P', S', hl'⟩ := sidesFrom_split hyx
  simp only at hl hl'
  have h₁ := List.nodup_append.1 (hl ▸ h)
  have h₂ := List.nodup_append.1 (hl' ▸ h)
  classical
  have i₁ : l.idxOf x = P.length ∧ l.idxOf y = P.length + 1 := by
    constructor
    · rw [hl, List.idxOf_append_of_notMem fun hm => h₁.2.2 x hm x (by simp) rfl]
      simp
    · rw [hl, List.idxOf_append_of_notMem fun hm => h₁.2.2 y hm y (by simp) rfl,
        List.idxOf_cons_ne _ fun e => (List.nodup_cons.1 h₁.2.1).1 (List.mem_cons.2 (.inl e))]
      simp
  have i₂ : l.idxOf y = P'.length ∧ l.idxOf x = P'.length + 1 := by
    constructor
    · rw [hl', List.idxOf_append_of_notMem fun hm => h₂.2.2 y hm y (by simp) rfl]
      simp
    · rw [hl', List.idxOf_append_of_notMem fun hm => h₂.2.2 x hm x (by simp) rfl,
        List.idxOf_cons_ne _ fun e => (List.nodup_cons.1 h₂.2.1).1 (List.mem_cons.2 (.inl e))]
      simp
  omega

/-- The closed list of three or more members without repeats has simple sides. -/
theorem hasSimpleSides_closed {l : List V} (h : l.Nodup) (hlen : 3 ≤ l.length) :
    HasSimpleSides (l ++ l.take 1) := by
  obtain ⟨x, m, y, rfl⟩ : ∃ x m y, l = x :: (m ++ [y]) := by
    rcases l with _ | ⟨x, l⟩
    · simp at hlen
    · rcases l.eq_nil_or_concat with rfl | ⟨m, y, rfl⟩
      · simp at hlen
      · exact ⟨x, m, y, by simp⟩
  obtain ⟨hnd, hrev⟩ := hasSimpleSides_of_nodup h
  rw [List.nodup_cons] at h
  simp only [List.mem_append, List.mem_singleton, not_or] at h
  obtain ⟨⟨hxm, hxy⟩, hmy⟩ := h
  have e : (x :: (m ++ [y])) ++ (x :: (m ++ [y])).take 1 = (x :: m) ++ y :: [x] := by simp
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [sidesFrom_append_cons, List.cons_append]
    refine List.nodup_append.2 ⟨hnd, by simp [sidesFrom], fun p hp p' hp' hpp => ?_⟩
    obtain rfl : p' = (y, x) := by simpa [sidesFrom] using hp'
    subst hpp
    obtain ⟨P, S, hP⟩ := sidesFrom_split hp
    rcases P with _ | ⟨x', P⟩
    · simp at hP
      exact hxy hP.1
    · simp at hP
      have : x ∈ m ++ [y] := by rw [hP.2]; simp
      simp [hxm, hxy] at this
  · have hmem : ∀ p, p ∈ sidesFrom ((x :: m) ++ y :: [x]) ↔
        p ∈ sidesFrom (x :: (m ++ [y])) ∨ p = (y, x) := fun p => by
      rw [sidesFrom_append_cons, List.cons_append]
      simp [sidesFrom]
    intro u w huw hwu
    rw [hmem] at huw hwu
    have hbad : (x, y) ∉ sidesFrom (x :: (m ++ [y])) := by
      rintro hp
      rcases m with _ | ⟨z, m⟩
      · simp at hlen
      · rw [List.cons_append, sidesFrom_cons, List.mem_cons] at hp
        rcases hp with hp | hp
        · simp only [Prod.mk.injEq] at hp
          exact (List.nodup_cons.1 hmy).1 (by simp [hp.2])
        · have := (fst_mem_of_mem_sidesFrom hp).1
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at this hxm
          tauto
    rcases huw with huw | huw <;> rcases hwu with hwu | hwu
    · exact hrev u w huw hwu
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hwu
      exact hbad huw
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ huw
      exact hbad hwu
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ huw
      exact hxy (Prod.mk.injEq .. ▸ hwu).1

variable [Fintype V] [DecidableEq V] {v : V}

/-- **A fan over items, closed or open**: corners charted, middles named. -/
theorem exists_itemsFan {items : List (V × Option V)} (hnd : (fullList items).Nodup)
    (hv : v ∉ fullList items) :
    (3 ≤ items.length → IsPolygonChart
      (fanTriangles v (sidesFrom (fullList items ++ (fullList items).take 1)))
      (items.map Prod.fst) {m | (m.1, m.2.2) ∈ sidesFrom (items.map Prod.fst ++
        (items.map Prod.fst).take 1) ∧ (m.1, some m.2.1) ∈ items}) ∧
    (∀ z, 1 ≤ items.length → z ∉ fullList items → z ≠ v → IsPolygonChart
      (fanTriangles v (sidesFrom (fullList items ++ [z]))) (v :: (items.map Prod.fst ++ [z]))
      {m | (m.1, m.2.2) ∈ sidesFrom (items.map Prod.fst ++ [z]) ∧
        (m.1, some m.2.1) ∈ items}) := by
  set l := items.map Prod.fst with hl
  have hsep : ∀ p ∈ items, ∀ p' ∈ items, p ≠ p' → ∀ u, u ∈ p.1 :: p.2.toList →
      u ∉ p'.1 :: p'.2.toList := by
    intro p hp p' hp' hne u hu hu'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp'
    have hd := List.pairwise_iff_getElem.1 (List.nodup_flatMap.1 hnd).2
    rcases lt_trichotomy i k with h | h | h
    · exact hd i k hi hk h hu hu'
    · exact hne (by subst h; rfl)
    · exact hd k i hk hi h hu' hu
  have hlnd : l.Nodup ∧ ∀ p ∈ items, ∀ p' ∈ items, p.1 = p'.1 → p = p' := by
    have h : List.Pairwise (fun p p' : V × Option V => p.1 ≠ p'.1) items :=
      (List.nodup_flatMap.1 hnd).2.imp fun {p p'} hd e =>
        hd (show p.1 ∈ _ from List.mem_cons_self) (by rw [e]; exact List.mem_cons_self)
    refine ⟨List.pairwise_map.2 h, fun p hp p' hp' e => ?_⟩
    by_contra hne
    exact hsep p hp p' hp' hne p.1 List.mem_cons_self (by rw [e]; exact List.mem_cons_self)
  let mid : V → Option V := fun u =>
    if h : ∃ o, (u, o) ∈ items then h.choose else none
  have hmid : ∀ p ∈ items, mid p.1 = p.2 := fun p hp => by
    have h : ∃ o, (p.1, o) ∈ items := ⟨p.2, hp⟩
    simp only [mid, dif_pos h]
    exact congrArg Prod.snd (hlnd.2 _ h.choose_spec _ hp rfl)
  have hmid' : ∀ {u e}, mid u = some e → (u, some e) ∈ items := fun {u e} h => by
    by_cases hu : ∃ o, (u, o) ∈ items
    · simp only [mid, dif_pos hu] at h
      exact h ▸ hu.choose_spec
    · simp only [mid, dif_neg hu] at h
      exact absurd h (by simp)
  have hvl : v ∉ l := fun h => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    exact hv (mem_fullList.2 ⟨p, hp, .inl rfl⟩)
  have hfresh : ∀ {u e}, mid u = some e → e ≠ v ∧ e ∉ l := fun {u e} h => by
    have hp := hmid' h
    refine ⟨fun e' => hv (e' ▸ mem_fullList.2 ⟨_, hp, .inr rfl⟩), fun he => ?_⟩
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 he
    have hne : (u, some p.1) ≠ p := fun e' => by
      have := (List.nodup_flatMap.1 hnd).1 _ hp'
      rw [← e'] at this
      simp only [Option.toList_some, List.nodup_cons, List.mem_singleton] at this
      exact this.1 (congrArg Prod.fst e').symm.symm
    exact hsep _ hp _ hp' hne p.1 (List.mem_cons_of_mem _ (by simp)) List.mem_cons_self
  have hdist : ∀ {u u' e}, mid u = some e → mid u' = some e → u = u' := fun {u u' e} h h' => by
    by_contra hne
    exact hsep _ (hmid' h) _ (hmid' h') (fun e' => hne (congrArg Prod.fst e')) e
      (List.mem_cons_of_mem _ (by simp)) (List.mem_cons_of_mem _ (by simp))
  have hgen : ∀ (l' : List V) (z : V) (K : Set (Finset V)),
      K = fanTriangles v (sidesFrom (l ++ [z])) → IsPolygonChart K l' ∅ →
      HasSimpleSides (l ++ [z]) → z ≠ v → (∀ e u, mid u = some e → e ≠ z ∧ e ∉ l') →
      (∀ x ∈ sidesFrom (l ++ [z]), x.1 ≠ x.2) →
      IsPolygonChart (fanTriangles v (sidesFrom (fullList items ++ [z]))) l'
        {m | (m.1, m.2.2) ∈ sidesFrom (l ++ [z]) ∧ (m.1, some m.2.1) ∈ items} := by
    intro l' z K hK h hs hz he' hne
    subst hK
    have := (IsPolygonChart.withMids_fan (mid := mid) [] (S := l ++ [z]) (by simpa using h)
      (by simpa using hs) (fun x y hxy => ⟨hne _ hxy, ?_, ?_⟩)
      (fun x y e hxy hx => ⟨(hfresh hx).1, by simp, ?_, (he' e x hx).2, by simp⟩) ?_).1
    · rw [List.nil_append, hl, withMids_items hmid] at this
      exact this.mono fun m hm => .inr ⟨hm.1, hmid _ hm.2⟩
    · obtain ⟨h1, -⟩ := fst_mem_of_mem_sidesFrom hxy
      simp only [List.mem_append, List.mem_singleton] at h1
      rintro rfl
      exact h1.elim hvl hz.symm
    · obtain ⟨-, h1⟩ := fst_mem_of_mem_sidesFrom hxy
      simp only [List.mem_append, List.mem_singleton] at h1
      rintro rfl
      exact h1.elim hvl hz.symm
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨(hfresh hx).2, (he' e x hx).1⟩
    · refine List.pairwise_iff_getElem.2 fun i k hi hk hik e hxi hxk => ?_
      have heq := hdist hxi hxk
      simp only [sidesFrom, List.getElem_zip] at heq
      have hlen' : (sidesFrom (l ++ [z])).length = l.length := by simp [sidesFrom]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at heq
      have := (List.Nodup.getElem_inj_iff hlnd.1).1 heq
      omega
  refine ⟨fun hlen => ?_, fun z hlen hz hzv => ?_⟩
  · obtain ⟨p₀, rest, hit⟩ : ∃ p₀ rest, items = p₀ :: rest := by
      rcases items with _ | ⟨p, rest⟩
      · simp at hlen
      · exact ⟨p, rest, rfl⟩
    have ht : l.take 1 = [p₀.1] ∧ (fullList items).take 1 = [p₀.1] := by simp [hl, hit, fullList]
    rw [ht.1, ht.2]
    have hs := hasSimpleSides_closed hlnd.1 (by simpa [hl] using hlen)
    rw [ht.1] at hs
    refine hgen l p₀.1 _ rfl ?_ hs ?_ (fun e u hu => ⟨fun e' => ?_, (hfresh hu).2⟩) ?_
    · have := isPolygonChart_fan (v := v) hlnd.1 (by simpa [hl] using hlen) hvl
      rwa [ht.1] at this
    · exact fun e => hvl (e ▸ by simp [hl, hit])
    · exact (hfresh hu).2 (e' ▸ by simp [hl, hit])
    · exact fun x hx e => hs.2 x.1 x.2 hx
        (by rwa [show (x.2, x.1) = x from Prod.ext e.symm e])
  · have hlz : (l ++ [z]).Nodup := by
      refine List.nodup_append.2 ⟨hlnd.1, by simp, fun u hu w hw e => hz ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
      exact mem_fullList.2 ⟨p, hp, .inl ((List.mem_singleton.1 hw) ▸ e.symm)⟩
    have hnd' : (v :: (l ++ [z])).Nodup := List.nodup_cons.2 ⟨by simp [hvl, hzv.symm], hlz⟩
    have hs := hasSimpleSides_of_nodup hlz
    refine hgen (v :: (l ++ [z])) z _ rfl (isPolygonChart_cornerFan hnd' (by simp [hl]; omega))
      hs hzv (fun e u hu => ?_) fun x hx e => hs.2 x.1 x.2 hx ?_
    · have hz' : e ≠ z := fun e' => hz (e' ▸ mem_fullList.2 ⟨_, hmid' hu, .inr rfl⟩)
      simp [(hfresh hu).1, (hfresh hu).2, hz']
    · rwa [show (x.2, x.1) = x from Prod.ext e.symm e]

end LowDimensionalTopology.Tower.Bundle
