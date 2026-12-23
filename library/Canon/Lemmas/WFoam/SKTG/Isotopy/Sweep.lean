import Canon.Lemmas.WFoam.SKTG.Isotopy.Hop
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# A piece moved across a part of a plane diagram

A piece that crosses an edge of a tangle, over or under everything, is moved across the crossings
and the vertices of the tangle, one after the other.

## Main results

* `WFoamB.SKTG.leads_lay_sweep`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

variable {s : ℕ → Bool} {κ : ℕ} {D : Diagram Bool} {up b : Bool} {nm : Port → ℕ}
  {W u t : List Port} {p q : Port}

/-- The other places at the crossing or the vertex of a place, counterclockwise. -/
def aroundPort (s : ℕ → Bool) : Port → List Port
  | Sum.inl (Mark.over x, i) => [Sum.inl (Mark.under x, i == s x), Sum.inl (Mark.over x, !i),
      Sum.inl (Mark.under x, !(i == s x))]
  | Sum.inl (Mark.under x, i) => [Sum.inl (Mark.over x, !(i == s x)), Sum.inl (Mark.under x, !i),
      Sum.inl (Mark.over x, i == s x)]
  | Sum.inr (End.leg v l) => [Sum.inr (End.leg v (l + 1)), Sum.inr (End.leg v (l + 2))]
  | _ => []

/-- A vertex, or a crossing with a name different from `κ`, at which all the edges of `D` are
there. -/
def IsFull (κ : ℕ) (D : Diagram Bool) : ℕ ⊕ ℕ ⊕ Unit → Prop
  | Sum.inl x => x ≠ κ ∧ Mark.over x ∈ D.marks ∧ Mark.under x ∈ D.marks
  | Sum.inr (Sum.inl v) => v < D.vertices.length ∧ ∀ l, End.leg v l ∈ D.strandEnds
  | Sum.inr (Sum.inr _) => False

/-- **The piece is moved across a crossing or a vertex.** -/
theorem leads_lay_around (h : IsNaming s up b nm D) (hp : IsFull κ D (point p))
    (hW : (u ++ p :: t).Nodup) (h₀ : across D p ∉ u ++ p :: t)
    (h₁ : ∀ q ∈ aroundPort s p, across D q ∉ u ++ p :: t) : Leads s (lay κ up b nm (u ++ p :: t) D)
      (lay κ up b nm (u ++ ((aroundPort s p).map (across D) ++ t)) D) := by
  have m₁ : ∀ {a : Port} {l}, a ∈ a :: l := List.mem_cons_self
  have m₂ : ∀ {a b : Port} {l}, b ∈ a :: b :: l := List.mem_cons_of_mem _ List.mem_cons_self
  have m₃ : ∀ {a b c : Port} {l}, c ∈ a :: b :: c :: l := List.mem_cons_of_mem _ m₂
  rcases p with ⟨(x | x) | _, i⟩ | i | ⟨v, l⟩ | c
  · exact leads_lay_crossing (o := true) h hp.1 hp.2.1 hp.2.2 rfl (beq_true _).symm hW h₀ (h₁ _ m₁)
      (h₁ _ m₂) (h₁ _ m₃)
  · have key := leads_lay_crossing (o := false)
      h hp.1 hp.2.2 hp.2.1 rfl (beq_false _).symm hW h₀ (h₁ _ m₁)
      (h₁ _ m₂) (by rw [Bool.not_not]; exact h₁ _ m₃)
    rwa [Bool.not_not] at key
  · exact hp.elim
  · exact hp.elim
  · exact leads_lay_vertex h hp.1 hp.2 rfl hW h₀ (h₁ _ m₁) (h₁ _ m₂)
  · exact hp.elim

/-- The places at a crossing or a vertex in their cyclic order. -/
theorem isRotated_around (hp : IsFull κ D (point p)) (h : point q = point p) :
    (q :: aroundPort s q) ~r (p :: aroundPort s p) := by
  rcases p with ⟨(x | x) | _, i⟩ | i | ⟨v, l⟩ | c
  rotate_left 2
  · exact hp.elim
  · exact hp.elim
  · rcases q with ⟨(y | y) | _, j⟩ | j | ⟨w, k⟩ | c <;> cases h
    fin_cases l <;> fin_cases k <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  · exact hp.elim
  all_goals
    rcases q with ⟨(y | y) | _, j⟩ | j | ⟨w, k⟩ | c <;> cases h <;> simp only [aroundPort] <;>
      generalize s x = r <;> cases i <;> cases j <;> cases r <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

theorem point_aroundPort (h : q ∈ aroundPort s p) : point q = point p := by
  rcases p with ⟨(x | x) | _, i⟩ | i | ⟨v, l⟩ | c <;>
    simp only [aroundPort, List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl | rfl <;> rfl
  · rcases h with rfl | rfl | rfl <;> rfl
  · rcases h with rfl | rfl <;> rfl

theorem nodup_aroundPort (p : Port) : (p :: aroundPort s p).Nodup := by
  refine List.Nodup.of_map (fun r : Port => match r with
    | Sum.inl (Mark.over _, i) => (true, i, 0)
    | Sum.inl (_, i) => (false, i, 0)
    | Sum.inr (End.leg _ l) => (true, true, l)
    | _ => (false, false, (0 : Leg))) ?_
  rcases p with ⟨(x | x) | _, i⟩ | i | ⟨v, l⟩ | c
  · simp only [aroundPort]
    generalize s x = r
    cases i <;> cases r <;> exact of_decide_eq_true rfl
  · simp only [aroundPort]
    generalize s x = r
    cases i <;> cases r <;> exact of_decide_eq_true rfl
  · exact List.nodup_singleton _
  · exact List.nodup_singleton _
  · fin_cases l <;> exact of_decide_eq_true rfl
  · exact List.nodup_singleton _

/-- What holds after a piece that crossed the piece at the place `p₀` was moved across the crossings
and vertices `U` and now crosses the pieces at the places `W`: it has come to these places from `U`,
and values in a group that fit together elsewhere can be continued over `U`. -/
structure IsSwept (s : ℕ → Bool) (D : Diagram Bool) (p₀ : Port) (W : List Port)
    (U : Finset (ℕ ⊕ ℕ ⊕ Unit)) : Prop where
  nodup : W.Nodup
  place : ∀ r ∈ W, IsPlace D r
  back : ∀ r ∈ W, point (across D r) ∈ U ∨ r = p₀
  label : ∀ {G : Type} [Group G] (e : Port → G), (∀ r, e (across D r) = (e r)⁻¹) → ∃ f : Port → G,
    (∀ r, f (across D r) = (f r)⁻¹) ∧ (∀ r, point r ∈ U → ((r :: aroundPort s r).map f).prod = 1) ∧
      (∀ r, r ≠ across D p₀ → point r ∉ U ∨ r ∈ W → f r = e r) ∧
        (W.map fun r => (e r)⁻¹).prod = (f p₀)⁻¹

theorem isSwept_singleton {p₀ : Port} (h : IsPlace D p₀) : IsSwept s D p₀ [p₀] ∅ where
  nodup := List.nodup_singleton _
  place r hr := List.mem_singleton.1 hr ▸ h
  back r hr := Or.inr (List.mem_singleton.1 hr)
  label e he := ⟨e, he, by simp, fun _ _ _ => rfl, by simp⟩

variable {p₀ : Port} {U : Finset (ℕ ⊕ ℕ ⊕ Unit)}

theorem IsSwept.across_notMem (hO : IsOpen D) (h : IsSwept s D p₀ W U) (hp : point p ∉ U)
    (h₀ : point (across D p₀) ≠ point p) (hq : point q = point p) : across D q ∉ W := fun hm => by
  rcases h.back _ hm with h1 | h1
  · rw [hO.across_across, hq] at h1
    exact hp h1
  · rw [← h1, hO.across_across, hq] at h₀
    exact h₀ rfl

theorem prod_eq_one_of_isRotated {G : Type*} [Group G] {L L' : List G} (h : L ~r L')
    (h1 : L.prod = 1) : L'.prod = 1 := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.prod_append, mul_eq_one_comm, ← List.prod_append,
    List.take_append_drop, h1]

theorem isPlace_of_isFull (h : IsFull κ D (point p)) : IsPlace D p := by
  rcases p with ⟨(x | x) | _, i⟩ | i | ⟨v, l⟩ | c
  · exact isPlace_iff.2 (Or.inr ⟨_, h.2.1, i, rfl⟩)
  · exact isPlace_iff.2 (Or.inr ⟨_, h.2.2, i, rfl⟩)
  · exact h.elim
  · exact h.elim
  · exact isPlace_iff.2 (Or.inl ⟨_, h.2 l, rfl⟩)
  · exact h.elim

/-- The piece is moved across one more crossing or vertex. -/
theorem IsSwept.move (hO : IsOpen D) (h : IsSwept s D p₀ (u ++ p :: t) U)
    (hf : IsFull κ D (point p))
    (hp : point p ∉ U) (h₀ : point (across D p₀) ≠ point p) :
    IsSwept s D p₀ (u ++ ((aroundPort s p).map (across D) ++ t)) ({point p} ∪ U) := by
  have hc : ∀ {q}, point q = point p → across D q ∉ u ++ p :: t := fun hq =>
    h.across_notMem hO hp h₀ hq
  have hpl : ∀ q ∈ aroundPort s p, IsPlace D q := fun q hq =>
    isPlace_of_isFull (by rwa [point_aroundPort hq])
  have hpu : p ∉ u ∧ p ∉ t := by
    have := List.nodup_append.1 h.nodup
    simp only [List.nodup_cons, List.mem_cons] at this
    exact ⟨fun hu => this.2.2 _ hu _ (Or.inl rfl) rfl, this.2.1.1⟩
  refine ⟨?_, fun r hr => ?_, fun r hr => ?_, fun {G} _ e he => ?_⟩
  · refine List.nodup_append.2 ⟨(List.nodup_append.1 h.nodup).1, List.nodup_append.2
      ⟨(List.nodup_cons.1 (nodup_aroundPort p)).2.map hO.across_injective,
        (List.nodup_cons.1 (List.nodup_append.1 h.nodup).2.1).2, fun a ha b hb e => ?_⟩,
      fun a ha b hb e => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      exact hc (point_aroundPort hq) (by simp [e, hb])
    · subst e
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
        exact hc (point_aroundPort hq) (by simp [ha])
      · exact (List.nodup_append.1 h.nodup).2.2 a ha a (List.mem_cons_of_mem _ hb) rfl
  · rcases List.mem_append.1 hr with hr | hr
    · exact h.place r (List.mem_append_left _ hr)
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      exact hO.isPlace_across (hpl q hq)
    · exact h.place r (List.mem_append_right _ (List.mem_cons_of_mem _ hr))
  · rcases List.mem_append.1 hr with hr | hr
    · exact (h.back r (List.mem_append_left _ hr)).imp_left (Finset.mem_union_right _)
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      rw [hO.across_across, point_aroundPort hq]
      exact Or.inl (by simp)
    · exact (h.back r (List.mem_append_right _ (List.mem_cons_of_mem _ hr))).imp_left
        (Finset.mem_union_right _)
  · set z := ((aroundPort s p).map e).prod with hz
    have hpp : across D p ≠ p := hO.across_ne (isPlace_of_isFull hf)
    set e' : Port → G := fun r => if r = p then z⁻¹ else if r = across D p then z else e r with he'
    have e1 : e' p = z⁻¹ := if_pos rfl
    have e2 : e' (across D p) = z := (if_neg hpp).trans (if_pos rfl)
    have e3 : ∀ {r}, r ≠ p → r ≠ across D p → e' r = e r := fun h1 h2 =>
      (if_neg h1).trans (if_neg h2)
    have hinv : ∀ r, e' (across D r) = (e' r)⁻¹ := fun r => by
      by_cases h1 : r = p
      · rw [h1, e1, e2, inv_inv]
      by_cases h2 : r = across D p
      · rw [h2, hO.across_across, e1, e2]
      rw [e3 h1 h2, e3 (fun h => h2 (by rw [← h, hO.across_across]))
        (fun h => h1 (hO.across_injective h)), he]
    obtain ⟨f, f1, f2, f3, f4⟩ := h.label e' hinv
    have e4 : ∀ q ∈ aroundPort s p, e' q = e q := fun q hq => e3
      (fun h => (List.nodup_cons.1 (nodup_aroundPort p)).1 (h ▸ hq)) fun h =>
        hc (point_aroundPort hq)
        (by rw [h, hO.across_across]; simp)
    have f5 : ∀ {q}, point q = point p → f q = e' q := fun {q} hq =>
      f3 q (fun h => h₀ (h ▸ hq)) (Or.inl (hq ▸ hp))
    have f6 : (aroundPort s p).map f = (aroundPort s p).map e := List.map_congr_left fun q hq =>
      (f5 (point_aroundPort hq)).trans (e4 q hq)
    have hu : ∀ r, r ∈ u ∨ r ∈ t → e' r = e r := fun r hr => e3
      (fun h => hr.elim (h ▸ hpu.1) (h ▸ hpu.2)) fun h => hc (q := p) rfl (by
        rw [← h]
        simp only [List.mem_append, List.mem_cons]
        tauto)
    refine ⟨f, f1, fun r hr => ?_, fun r hr hr' => ?_, ?_⟩
    · rcases Finset.mem_union.1 hr with hr | hr
      · have hr : point r = point p := by simpa using hr
        refine prod_eq_one_of_isRotated ((isRotated_around hf hr).symm.map f) ?_
        rw [List.map_cons, List.prod_cons, f5 rfl, e1, f6, inv_mul_cancel]
      · exact f2 r hr
    · have hW : ∀ r, r ∈ u ∨ r ∈ t → f r = e r ∨ r = across D p₀ := fun r hr => by
        by_cases hr0 : r = across D p₀
        · exact Or.inr hr0
        · exact Or.inl ((f3 r hr0 (Or.inr (by simp; tauto))).trans (hu r hr))
      rcases hr' with hr' | hr'
      · simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hr'
        refine (f3 r hr (Or.inl hr'.2)).trans (e3 (fun h2 => hr'.1 (h2 ▸ rfl)) fun h2 => ?_)
        rcases h.back p (by simp) with h1 | h1
        · exact hr'.2 (h2 ▸ h1)
        · exact hr (h1 ▸ h2)
      · rcases List.mem_append.1 hr' with hr' | hr'
        · exact (hW r (Or.inl hr')).resolve_right hr
        rcases List.mem_append.1 hr' with hr' | hr'
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr'
          rw [f1, he, f5 (point_aroundPort hq), e4 q hq]
        · exact (hW r (Or.inr hr')).resolve_right hr
    · rw [← f4]
      have k : ∀ L : List Port, (∀ r ∈ L, r ∈ u ∨ r ∈ t) →
          L.map (fun r => (e' r)⁻¹) = L.map fun r => (e r)⁻¹ := fun L hL =>
        List.map_congr_left fun r hr => by rw [hu r (hL r hr)]
      rw [List.map_append, List.map_append, List.map_append, List.map_cons, k u fun r => Or.inl,
        k t fun r => Or.inr, e1, inv_inv, List.map_map, List.prod_append, List.prod_append,
        List.prod_append, List.prod_cons, hz]
      congr 3
      exact List.map_congr_left fun q _ => by rw [Function.comp_apply, he, inv_inv]

/-- The piece is moved on until it is stopped at no crossing and no vertex of `N`. -/
theorem IsSwept.exists_leads (h : IsNaming s up b nm D) {N : Finset (ℕ ⊕ ℕ ⊕ Unit)}
    (hN : ∀ ν ∈ N, IsFull κ D ν) (h₀ : point (across D p₀) ∉ N)
      (hS : IsSwept s D p₀ W U) (hU : U ⊆ N) :
    ∃ W' U', IsSwept s D p₀ W' U' ∧ U' ⊆ N ∧ (∀ r ∈ W', point r ∈ N → point r ∈ U') ∧
      Leads s (lay κ up b nm W D) (lay κ up b nm W' D) := by
  induction hn : (N \ U).card using Nat.strong_induction_on generalizing W U with
  | _ n ih =>
    by_cases hW : ∀ r ∈ W, point r ∈ N → point r ∈ U
    · exact ⟨W, U, hS, hU, hW, Leads.refl _ _⟩
    push Not at hW
    obtain ⟨p, hpW, hpN, hpU⟩ := hW
    obtain ⟨u, t, rfl⟩ := List.append_of_mem hpW
    have hp : point (across D p₀) ≠ point p := fun e => h₀ (e ▸ hpN)
    have hsub : {point p} ∪ U ⊆ N := Finset.union_subset (by simpa using hpN) hU
    have hlt : (N \ ({point p} ∪ U)).card < n := by
      rw [← hn]
      refine Finset.card_lt_card
        ⟨Finset.sdiff_subset_sdiff le_rfl Finset.subset_union_right, fun hc => ?_⟩
      have := hc (Finset.mem_sdiff.2 ⟨hpN, hpU⟩)
      simp at this
    obtain ⟨W', U', h1, h2, h3, h4⟩ := ih _ hlt (hS.move h.toIsOpen (hN _ hpN) hpU hp) hsub rfl
    refine ⟨W', U', h1, h2, h3, Leads.trans ?_ h4⟩
    exact leads_lay_around h (hN _ hpN) hS.nodup (hS.across_notMem h.toIsOpen hpU hp rfl)
      fun q hq => hS.across_notMem h.toIsOpen hpU hp (point_aroundPort hq)

/-- The letter of a place in the free group on the places that edges leave. -/
def letter (D : Diagram Bool) (r : Port) : Port × Bool :=
  (if leaves D r then r else across D r, !leaves D r)

theorem letter_inj (hO : IsOpen D) : letter D p = letter D q ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h1 : leaves D p = leaves D q := by simpa [letter] using congrArg Prod.snd h
  have h2 := congrArg Prod.fst h
  simp only [letter, h1] at h2
  split_ifs at h2
  · exact h2
  · exact hO.across_injective h2

/-- Letters that cancel belong to the two ends of one piece. -/
theorem eq_across_of_letter (hO : IsOpen D) {x : Port} {c : Bool} (hp : letter D p = (x, c))
    (hq : letter D q = (x, !c)) : q = across D p := by
  have h1 := congrArg Prod.snd hp
  have h2 := congrArg Prod.snd hq
  have h3 := (congrArg Prod.fst hp).trans (congrArg Prod.fst hq).symm
  simp only [letter] at h1 h2 h3
  rw [← h1] at h2
  have h4 : leaves D q = !leaves D p := by simpa using h2
  rw [h4] at h3
  cases h5 : leaves D p <;>
    simp only [h5, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false] at h3
  · exact h3.symm
  · rw [h3, hO.across_across]

/-- The piece is moved off the pieces that it crosses twice in a row, as long as there are such. -/
theorem exists_leads_of_red (h : IsNaming s up b nm D) {L : List (Port × Bool)}
    (hL : FreeGroup.Red (W.map (letter D)) L) (hW : W.Nodup) (hp : ∀ r ∈ W, IsPlace D r) :
    ∃ W', W'.map (letter D) = L ∧ Leads s (lay κ up b nm W D) (lay κ up b nm W' D) := by
  generalize hL₀ : W.map (letter D) = L₀ at hL
  induction hL using Relation.ReflTransGen.head_induction_on generalizing W with
  | refl => exact ⟨W, hL₀, Leads.refl _ _⟩
  | head hstep _ ih =>
    rcases hstep with ⟨L₁, L₂, x, c⟩
    obtain ⟨u, W₁, rfl, hu, hW₁⟩ := List.map_eq_append_iff.1 hL₀
    obtain ⟨p, W₂, rfl, hp', hW₂⟩ := List.map_eq_cons_iff.1 hW₁
    obtain ⟨q, t, rfl, hq', ht⟩ := List.map_eq_cons_iff.1 hW₂
    obtain rfl := eq_across_of_letter h.toIsOpen hp' hq'
    have hsub : (u ++ t).Sublist (u ++ p :: across D p :: t) :=
      (List.Sublist.refl u).append ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _))
    obtain ⟨W', h1, h2⟩ := ih (hW.sublist hsub) (fun r hr => hp r (hsub.subset hr))
      (by rw [List.map_append, hu, ht])
    exact ⟨W', h1, (leads_lay_cancel h (hp p (by simp)) hW).trans h2⟩

/-- **A piece is moved across a part of a plane diagram.** The part `N` has two pieces that lead out
of it, at `p₀` and at `q₀`. A piece that crosses the first one now crosses the second one, or, if
the part falls apart, none. -/
theorem leads_lay_sweep (h : IsNaming s up b nm D) {N : Finset (ℕ ⊕ ℕ ⊕ Unit)}
    (hN : ∀ ν ∈ N, IsFull κ D ν) {q₀ : Port} (hp : IsPlace D p₀) (hpq : p₀ ≠ q₀)
    (h₀ : point (across D p₀) ∉ N) (h₁ : point (across D q₀) ∉ N)
    (H : ∀ f : Port → FreeGroup Port, (∀ r, f (across D r) = (f r)⁻¹) →
      (∀ r, point r ∈ N → ((r :: aroundPort s r).map f).prod = 1) → f p₀ * f q₀ = 1) :
    Leads s (lay κ up b nm [p₀] D) (lay κ up b nm [across D q₀] D) ∨
      Leads s (lay κ up b nm [p₀] D) (lay κ up b nm [] D) := by
  have hO := h.toIsOpen
  obtain ⟨W, U, hS, hU, hW, hl⟩ := (isSwept_singleton (s := s) hp).exists_leads h hN h₀ (by simp)
  set e : Port → FreeGroup Port := fun r => if r ∈ W ∨ across D r ∈ W then
    (FreeGroup.mk [letter D r])⁻¹ else 1 with he
  have hinv : ∀ r, e (across D r) = (e r)⁻¹ := fun r => by
    simp only [he, hO.across_across]
    by_cases hr : IsPlace D r
    · have h1 : FreeGroup.mk [letter D (across D r)] = (FreeGroup.mk [letter D r])⁻¹ := by
        rw [FreeGroup.inv_mk]
        simp only [letter, hO.leaves_across hr, hO.across_across]
        cases leaves D r <;> rfl
      simp only [or_comm (a := across D r ∈ W), h1]
      split_ifs <;> simp
    · have h1 : r ∉ W := fun hm => hr (hS.place r hm)
      have h2 : across D r ∉ W := fun hm => hr (by
        have := hO.isPlace_across (hS.place _ hm)
        rwa [hO.across_across] at this)
      simp [h1, h2]
  have hmem : ∀ {r}, point r ∈ N → point r ∉ U → r ∉ W ∧ across D r ∉ W := fun {r} hr hrU =>
    ⟨fun hm => hrU (hW r hm hr), hS.across_notMem hO hrU (fun e => h₀ (e ▸ hr)) rfl⟩
  obtain ⟨f, f1, f2, f3, f4⟩ := hS.label e hinv
  have hH := H f f1 fun r hr => by
    by_cases hrU : point r ∈ U
    · exact f2 r hrU
    · refine List.prod_eq_one fun x hx => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      have hqr : point q = point r := by
        rcases List.mem_cons.1 hq with rfl | hq
        exacts [rfl, point_aroundPort hq]
      rw [← hqr] at hr hrU
      obtain ⟨k1, k2⟩ := hmem hr hrU
      rw [f3 q (fun e => h₀ (e ▸ hr)) (Or.inl hrU), he]
      simp [k1, k2]
  have hq₀ : q₀ ∉ W := fun hm => (hS.back _ hm).elim (fun h => h₁ (hU h)) fun h => hpq h.symm
  have hprod : ∀ L : List Port, (L.map fun r => FreeGroup.mk [letter D r]).prod =
      FreeGroup.mk (L.map (letter D)) := fun L => by
    induction L with
    | nil => rfl
    | cons r L ih => rw [List.map_cons, List.prod_cons, ih, FreeGroup.mul_mk]; rfl
  have hWe : FreeGroup.mk (W.map (letter D)) = (e (across D q₀))⁻¹ := by
    rw [← f3 (across D q₀) (fun h => hpq (hO.across_injective h).symm)
      (Or.inl fun h => h₁ (hU h)), f1, inv_inv, ← inv_eq_of_mul_eq_one_right hH, ← f4, ← hprod]
    refine congrArg List.prod (List.map_congr_left fun r hr => ?_)
    rw [he]
    simp [hr]
  by_cases hq : across D q₀ ∈ W
  · left
    rw [he] at hWe
    simp only [hq, true_or, if_true, inv_inv] at hWe
    obtain ⟨L, hL, hL'⟩ := FreeGroup.Red.exact.1 hWe
    rw [FreeGroup.Red.singleton_iff] at hL'
    obtain ⟨W', h2, h3⟩ := exists_leads_of_red h hL hS.nodup hS.place
    obtain ⟨r, rfl, h4⟩ : ∃ r, W' = [r] ∧ letter D r = letter D (across D q₀) := by
      rw [hL'] at h2
      obtain ⟨r, W'', rfl, h4, h5⟩ := List.map_eq_cons_iff.1 h2
      exact ⟨r, by simpa using h5, h4⟩
    exact (letter_inj hO).1 h4 ▸ hl.trans h3
  · right
    rw [he] at hWe
    simp only [hq, hO.across_across, hq₀, or_self, if_false, inv_one] at hWe
    rw [FreeGroup.one_eq_mk] at hWe
    obtain ⟨L, hL, hL'⟩ := FreeGroup.Red.exact.1 hWe
    rw [FreeGroup.Red.nil_iff] at hL'
    obtain ⟨W', h2, h3⟩ := exists_leads_of_red h hL hS.nodup hS.place
    rw [hL', List.map_eq_nil_iff] at h2
    exact h2 ▸ hl.trans h3

end WFoamB.SKTG
