import Canon.Other.Proofs.Knot.Tangle.SlicedWord
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Traced

/-!
# Crossing bundles traced along a link

Two bundles cross by `braidWord` when each strand of the one meets each strand of the other once,
in the order of the word along both strands.

## Main definitions

* `Canon.Link.Visits`: the link runs by given points, through simple points between them.

## Main results

* `Canon.Link.visits_of_isChain`, `Canon.Link.visits_of_times`, `Canon.Link.visits_of_times_down`
* `Canon.SlicedTangle.Traced.passRight`, `Canon.SlicedTangle.Traced.braidWord`
-/

noncomputable section

namespace Canon

open Set

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace Link

variable (L : Link)

/-- The link runs from `p` by the points of the list to `q`, as `DirLeads` says, with a simple
point after each of them, the last being `q`. -/
inductive Visits (d : Bool) : E → List E → E → Prop
  | nil (p : E) : Visits d p [] p
  | cons {p x m q : E} {l : List E} :
      L.DirLeads d p x → L.DirLeads d x m → L.IsSimplePoint m → Visits d m l q →
        Visits d p (x :: l) q

/-- A point of each of two strands, one over the other as `o` says, the branches turning left
along the directions `d` and `e`. -/
def Crosses (o d e : Bool) (x y : E) : Prop :=
  groundPoint x = groundPoint y ∧ (if o then y 2 < x 2 else x 2 < y 2) ∧ L.TurnsLeft d e x y

variable {L} {d : Bool} {p q : E}

theorem Visits.isSimplePoint {l : List E} (h : L.Visits d p l q) (hp : L.IsSimplePoint p) :
    L.IsSimplePoint q := by
  induction h with
  | nil => exact hp
  | cons _ _ hm _ ih => exact ih hm

theorem Visits.eq_of_nil (h : L.Visits d p [] q) : q = p := by
  cases h
  rfl

/-- A run by a list splits at every place of it. -/
theorem Visits.exists_of_append : ∀ {l l' : List E} {p : E}, L.Visits d p (l ++ l') q →
    ∃ m, L.Visits d p l m ∧ L.Visits d m l' q
  | [], _, p, h => ⟨p, .nil p, h⟩
  | _ :: _, _, _, .cons h₁ h₂ hm h =>
    let ⟨n, hn, hn'⟩ := h.exists_of_append
    ⟨n, .cons h₁ h₂ hm hn, hn'⟩

/-- Between two points of a run there is a point without double point. -/
theorem Leads.exists_between (h : L.Leads p q) :
    ∃ m, L.IsSimplePoint m ∧ L.Leads p m ∧ L.Leads m q := by
  obtain ⟨i, s, t, hst, hs, ht, hfree⟩ := h
  refine ⟨L.curve i ((s + t) / 2), fun j u hu => ?_,
    ⟨i, s, _, by linarith, hs, rfl, fun u hu => hfree u ⟨hu.1, by linarith [hu.2]⟩⟩,
    ⟨i, _, t, by linarith, rfl, ht, fun u hu => hfree u ⟨by linarith [hu.1], hu.2⟩⟩⟩
  obtain ⟨rfl, k, hk⟩ := L.eq_imp _ _ _ _ hu
  rw [← L.isDoublePoint_iff_of_eq_add_int j u k, show u + (k : ℝ) = (s + t) / 2 by linarith]
  exact hfree _ ⟨by linarith, by linarith⟩

theorem DirLeads.exists_between (h : L.DirLeads d p q) :
    ∃ m, L.IsSimplePoint m ∧ L.DirLeads d p m ∧ L.DirLeads d m q := by
  cases d
  · obtain ⟨m, hm, h₁, h₂⟩ := Leads.exists_between h
    exact ⟨m, hm, h₂, h₁⟩
  · exact Leads.exists_between h

/-- A run by double points, from one to the next without another, is a run by them with simple
points between. -/
theorem visits_of_isChain (hq : L.IsSimplePoint q) : ∀ {l : List E} {p : E}, l ≠ [] →
    (p :: (l ++ [q])).IsChain (L.DirLeads d) → L.Visits d p l q
  | [], _, h, _ => absurd rfl h
  | [x], p, _, h => by
    obtain ⟨h₁, h₂⟩ : L.DirLeads d p x ∧ L.DirLeads d x q := by simpa using h
    exact .cons h₁ h₂ hq (.nil q)
  | x :: y :: l, p, _, h => by
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons,
      List.isChain_cons_cons] at h
    obtain ⟨h₁, hxy, hrest⟩ := h
    obtain ⟨m, hm, hxm, hmy⟩ := hxy.exists_between
    refine .cons h₁ hxm hm (visits_of_isChain hq (l := y :: l) (List.cons_ne_nil _ _) ?_)
    rw [List.cons_append, List.isChain_cons_cons]
    exact ⟨hmy, hrest⟩

/-- Among times in their order, which hold every double point between two of them, the link
leads from each to the next. -/
theorem isChain_leads_of_times (i : Fin L.numComponents) {ts : List ℝ}
    (hsorted : ts.Pairwise (· < ·))
    (hfree : ∀ a ∈ ts, ∀ b ∈ ts, ∀ u ∈ Ioo a b, L.IsDoublePoint (i, u) → u ∈ ts) :
    ts.IsChain fun a b => L.Leads (L.curve i a) (L.curve i b) := by
  rw [List.isChain_iff_getElem]
  intro k hk
  have hlt := List.pairwise_iff_getElem.1 hsorted
  refine ⟨i, _, _, hlt k (k + 1) (by omega) hk (by omega), rfl, rfl, fun u hu hd => ?_⟩
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem
    (hfree _ (List.getElem_mem _) _ (List.getElem_mem _) u hu hd)
  rcases lt_trichotomy n k with h | rfl | h
  · exact lt_asymm hu.1 (hlt n k hn _ h)
  · exact lt_irrefl _ hu.1
  · rcases (Nat.succ_le_iff.2 h).eq_or_lt with rfl | h'
    · exact lt_irrefl _ hu.2
    · exact lt_asymm hu.2 (hlt (k + 1) n hk hn h')

theorem isChain_leads_of_arc (i : Fin L.numComponents) {s t : ℝ} {us : List ℝ}
    (hsorted : (s :: (us ++ [t])).Pairwise (· < ·))
    (hfree : ∀ u ∈ Ioo s t, L.IsDoublePoint (i, u) → u ∈ us) :
    (s :: (us ++ [t])).IsChain fun a b => L.Leads (L.curve i a) (L.curve i b) := by
  refine isChain_leads_of_times i hsorted fun a ha b hb u hu hd => ?_
  obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 hsorted
  have hsa : s ≤ a := by
    rcases List.mem_cons.1 ha with rfl | ha
    exacts [le_rfl, (h₁ a ha).le]
  have hbt : b ≤ t := by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact (h₁ t (by simp)).le
    rcases List.mem_append.1 hb with hb | hb
    · exact ((List.pairwise_append.1 h₂).2.2 b hb t (by simp)).le
    · exact (List.mem_singleton.1 hb).le
  simp [hfree u ⟨hsa.trans_lt hu.1, hu.2.trans_le hbt⟩ hd]

/-- An arc with the times `us` of its double points, in their order, is a run by them. -/
theorem visits_of_times (i : Fin L.numComponents) {s t : ℝ} {us : List ℝ} (hus : us ≠ [])
    (hsorted : (s :: (us ++ [t])).Pairwise (· < ·))
    (hfree : ∀ u ∈ Ioo s t, L.IsDoublePoint (i, u) → u ∈ us)
    (ht : L.IsSimplePoint (L.curve i t)) :
    L.Visits true (L.curve i s) (us.map (L.curve i)) (L.curve i t) := by
  refine visits_of_isChain ht (by simpa using hus) ?_
  have h := (List.isChain_map (L.curve i) (R := L.DirLeads true)).2
    (isChain_leads_of_arc i hsorted hfree)
  simpa only [List.map_cons, List.map_append, List.map_nil] using h

/-- An arc taken against its direction, with the times of its double points in that order. -/
theorem visits_of_times_down (i : Fin L.numComponents) {s t : ℝ} {us : List ℝ} (hus : us ≠ [])
    (hsorted : (s :: (us.reverse ++ [t])).Pairwise (· < ·))
    (hfree : ∀ u ∈ Ioo s t, L.IsDoublePoint (i, u) → u ∈ us)
    (hs : L.IsSimplePoint (L.curve i s)) :
    L.Visits false (L.curve i t) (us.map (L.curve i)) (L.curve i s) := by
  refine visits_of_isChain hs (by simpa using hus) ?_
  have h := (List.isChain_map (L.curve i) (R := L.Leads)).2
    (isChain_leads_of_arc i hsorted fun u hu hd => List.mem_reverse.2 (hfree u hu hd))
  rw [← List.isChain_reverse] at h
  simp only [List.map_cons, List.map_append, List.map_nil, List.map_reverse, List.reverse_cons,
    List.reverse_append, List.reverse_reverse, List.reverse_nil, List.nil_append,
    List.cons_append] at h
  exact h

end Link

namespace SlicedTangle

universe u v v'

variable {κ : Type u} {L : Link} {σ : Type v} {τ : Type v'}

/-- The crossings of `braidWord` in its order, from the points of the one bundle and of the
other, the upper one first. -/
def braidCrossings (o : Bool) (S : List σ) (T : List τ) (x y : σ → τ → E) : List (E × E) :=
  S.reverse.flatMap fun a => T.map fun b => if o then (x a b, y a b) else (y a b, x a b)

/-- A strand that passes the strands of a bundle one after another. -/
theorem Traced.passRight (a : TangleEnd κ) (o : Bool) (f : τ → TangleEnd κ)
    {x y pt qt : τ → E} : ∀ (T : List τ) {p q : E},
      L.IsSimplePoint p → (∀ b ∈ T, L.IsSimplePoint (pt b)) →
      L.Visits a.2 p (T.map x) q → (∀ b ∈ T, L.Visits (f b).2 (pt b) [y b] (qt b)) →
      (∀ b ∈ T, L.Crosses o a.2 (f b).2 (x b) (y b)) →
      Traced L (SlicedTangle.passRight a o (T.map f)) (p :: T.map pt) (T.map qt ++ [q])
        (T.map fun b => if o then (x b, y b) else (y b, x b))
  | [], _, _, _, _, ha, _, _ => by
    cases ha
    exact .nil _
  | b :: T, p, q, hp, hpt, ha, ht, hc => by
    obtain ⟨m, h₁, h₂, hm, hrest⟩ : ∃ m, L.DirLeads a.2 p (x b) ∧ L.DirLeads a.2 (x b) m ∧
        L.IsSimplePoint m ∧ L.Visits a.2 m (T.map x) q := by
      cases ha with | cons h₁ h₂ hm h => exact ⟨_, h₁, h₂, hm, h⟩
    obtain ⟨k₁, k₂, hq⟩ : L.DirLeads (f b).2 (pt b) (y b) ∧ L.DirLeads (f b).2 (y b) (qt b) ∧
        L.IsSimplePoint (qt b) := by
      cases ht b List.mem_cons_self with | cons k₁ k₂ hq h => cases h; exact ⟨k₁, k₂, hq⟩
    have hpt' := fun c hc' => hpt c (List.mem_cons_of_mem b hc')
    have hw := (Traced.passRight a o f T hm hpt' hrest
      (fun c hc' => ht c (List.mem_cons_of_mem b hc'))
      fun c hc' => hc c (List.mem_cons_of_mem b hc')).whisker
      (l := [f b]) (r := []) (Pl := [qt b]) (Pr := []) rfl rfl (by simpa using hq) (by simp)
    simp only [List.cons_append, List.nil_append, List.append_nil] at hw
    simp only [List.map_cons]
    refine Traced.cons (X := [if o then (x b, y b) else (y b, x b)]) ?_ hw
    refine ⟨fun z hz => ?_, [], [p, pt b], T.map pt, [], [qt b, m],
      T.map pt, rfl, rfl, .nil, TracedStrands.refl (by simp),
      p, pt b, m, qt b, x b, y b, rfl, rfl, rfl, ⟨h₁, h₂⟩, ⟨k₁, k₂⟩,
      hc b List.mem_cons_self⟩
    simp only [List.mem_append, List.mem_cons, List.mem_map] at hz
    rcases hz with (rfl | rfl | ⟨c, hc', rfl⟩) | rfl | rfl | ⟨c, hc', rfl⟩
    exacts [hp, hpt b List.mem_cons_self, hpt' c hc', hq, hm, hpt' c hc']

/-- Two bundles that cross, each strand of the one meeting each of the other once. -/
theorem Traced.braidWord (o : Bool) (e : σ → TangleEnd κ) (f : τ → TangleEnd κ) (T : List τ)
    {ps qs : σ → E} {pt : τ → E} {x y : σ → τ → E} : ∀ (S : List σ) {qt : τ → E},
      (∀ a ∈ S, L.IsSimplePoint (ps a)) → (∀ b ∈ T, L.IsSimplePoint (pt b)) →
      (∀ a ∈ S, L.Visits (e a).2 (ps a) (T.map (x a)) (qs a)) →
      (∀ b ∈ T, L.Visits (f b).2 (pt b) (S.reverse.map (y · b)) (qt b)) →
      (∀ a ∈ S, ∀ b ∈ T, L.Crosses o (e a).2 (f b).2 (x a b) (y a b)) →
      Traced L (SlicedTangle.braidWord o (S.map e) (T.map f)) (S.map ps ++ T.map pt)
        (T.map qt ++ S.map qs) (braidCrossings o S T x y)
  | [], qt, _, _, _, ht, _ => by
    have he : T.map qt = T.map pt := List.map_congr_left fun b hb => (ht b hb).eq_of_nil
    simp only [List.map_nil, List.nil_append, List.append_nil, he, SlicedTangle.braidWord,
      braidCrossings, List.reverse_nil, List.flatMap_nil]
    exact .nil _
  | a :: S, qt, hps, hpt, hs, ht, hc => by
    have hsplit : ∀ b, ∃ M, b ∈ T → L.Visits (f b).2 (pt b) (S.reverse.map (y · b)) M ∧
        L.Visits (f b).2 M [y a b] (qt b) := fun b => by
      by_cases hb : b ∈ T
      · obtain ⟨M, hM⟩ := Link.Visits.exists_of_append (l' := [y a b])
          (by simpa using ht b hb)
        exact ⟨M, fun _ => by rwa [List.map_reverse]⟩
      · exact ⟨0, fun h => absurd h hb⟩
    choose M hM using hsplit
    have hS := fun {c} (hc' : c ∈ S) => List.mem_cons_of_mem a hc'
    have h₁ := (Traced.braidWord o e f T S (qt := M) (fun c hc' => hps c (hS hc')) hpt
      (fun c hc' => hs c (hS hc')) (fun b hb => (hM b hb).1)
      fun c hc' => hc c (hS hc')).whisker (l := [e a]) (r := []) (Pl := [ps a]) (Pr := []) rfl rfl
      (by simpa using hps a List.mem_cons_self) (by simp)
    have h₂ := (Traced.passRight (e a) o f T (hps a List.mem_cons_self)
      (fun b hb => (hM b hb).1.isSimplePoint (hpt b hb)) (hs a List.mem_cons_self)
      (fun b hb => (hM b hb).2) (hc a List.mem_cons_self)).whisker (l := []) (r := S.map e)
      (Pl := []) (Pr := S.map qs) rfl (by simp) (by simp) fun p hp => by
        obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hp
        exact (hs c (hS hc')).isSimplePoint (hps c (hS hc'))
    simp only [List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at h₁ h₂
    have h := h₁.append h₂
    have hX : braidCrossings o (a :: S) T x y = braidCrossings o S T x y ++
        T.map fun b => if o then (x a b, y a b) else (y a b, x a b) := by
      simp [braidCrossings]
    rw [hX]
    exact h

end SlicedTangle

end Canon
