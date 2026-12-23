import Canon.Lemmas.WFoam.SKTG.Plane.Values

/-!
# Values that obey a rule at the crossings and vertices

A rule says how the values at the places of a diagram correspond along the pieces, around the
crossings and around the vertices. Flows obey one rule and the heights on the two sides of the
pieces another, and a diagram is planar when the first can be lifted to the second.

## Main definitions

* `WFoamB.SKTG.Rule`, `WFoamB.SKTG.Obeys`: values that obey a rule.
* `WFoamB.SKTG.IsLift`: heights on the two sides of the pieces, for a flow.

## Main results

* `WFoamB.SKTG.planar_iff_exists_isLift`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram Function

variable {α : Type*}

/-- A rule for values at the places of a diagram: how the values at the two ends of a piece, around
a crossing of a given sign and around a vertex correspond to each other. -/
structure Rule (α : Type*) where
  opp : α → α
  crossing : Bool → (Bool → α) → (Bool → α) → Prop
  vertex : α → α → α → Prop

/-- Values at the places of a diagram that obey a rule. -/
structure Obeys (R : Rule α) (F : Mark → Bool → α) (E : End → α) (d : Diagram Bool) : Prop where
  follows : Follows R.opp F E E d
  crossing : ∀ c < d.chords.length, R.crossing (sgn d c) (F (Mark.over c)) (F (Mark.under c))
  vertex : ∀ v < d.vertices.length, R.vertex (E (End.leg v 0)) (E (End.leg v 1)) (E (End.leg v 2))

/-- The rule of flows. -/
def flowRule : Rule ℚ where
  opp a := -a
  crossing _ o u := o false + o true + u false + u true = 0
  vertex a b c := a + b + c = 0

/-- The rule of the heights on the two sides of the pieces. -/
def sideRule : Rule (ℚ × ℚ) where
  opp := Prod.swap
  crossing s o u := ∀ i, (u (i == s)).1 = (o i).2 ∧ (o (i != s)).1 = (u i).2
  vertex a b c := b.1 = a.2 ∧ c.1 = b.2 ∧ a.1 = c.2

/-- The heights `F'`, `E'` on the two sides of the pieces lift the flow `F`, `E`: it is their
difference. -/
structure IsLift (F : Mark → Bool → ℚ) (E : End → ℚ) (F' : Mark → Bool → ℚ × ℚ)
    (E' : End → ℚ × ℚ) (d : Diagram Bool) : Prop extends Obeys sideRule F' E' d where
  mark : ∀ c < d.chords.length, ∀ i, (F' (Mark.over c) i).1 - (F' (Mark.over c) i).2 =
    F (Mark.over c) i ∧ (F' (Mark.under c) i).1 - (F' (Mark.under c) i).2 = F (Mark.under c) i
  leg : ∀ v < d.vertices.length, ∀ l, (E' (End.leg v l)).1 - (E' (End.leg v l)).2 = E (End.leg v l)
  tangle : ∀ i < d.ends, (E' (End.tangle i)).1 - (E' (End.tangle i)).2 = E (End.tangle i)
  ends : d.ends = 2 → E' (End.tangle 1) = (E' (End.tangle 0)).swap

variable {d : Diagram Bool} {F : Mark → Bool → ℚ} {E : End → ℚ}

/-- What flows into a diagram at its tangle ends adds up to zero. -/
theorem Obeys.sum_ends (hd : d.Valid) (hcap : d.caps = 0) (hwen : Mark.wen ∉ d.marks)
    (h : Obeys flowRule F E d) : ((List.range d.ends).map fun i => E (End.tangle i)).sum = 0 := by
  classical
  let z : Port → ℚ := Sum.elim (fun p => F p.1 p.2) E
  have hz : ∀ l ∈ links d, z l.2 = -z l.1 := (forall_mem_links_iff neg_involutive).2 h.follows
  have hsum : ((ports d).map z).sum = 0 := by
    rw [← ((links_places_perm_ports hd hwen).map z).sum_eq, List.map_flatMap]
    have key : ∀ L : List (Port × Port), (∀ l ∈ L, z l.2 = -z l.1) →
        (L.flatMap fun l => List.map z [l.1, l.2]).sum = 0 := fun L hL => by
      induction L with
      | nil => rfl
      | cons l L ih =>
        rw [List.flatMap_cons, List.sum_append, ih fun m hm => hL m (List.mem_cons_of_mem _ hm)]
        simp [hL l List.mem_cons_self]
    exact key _ hz
  rw [sum_map_ports hcap] at hsum
  have hzero : ∀ (n : ℕ) (f : ℕ → ℚ), (∀ i < n, f i = 0) → ((List.range n).map f).sum = 0 :=
    fun n f hf => List.sum_eq_zero fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact hf i (List.mem_range.1 hi)
  have h1 := hzero _ (fun c => z (Sum.inl (Mark.over c, false)) + z (Sum.inl (Mark.over c, true)) +
    z (Sum.inl (Mark.under c, false)) + z (Sum.inl (Mark.under c, true))) h.crossing
  have h2 := hzero _ (fun v => z (Sum.inr (End.leg v 0)) + z (Sum.inr (End.leg v 1)) +
    z (Sum.inr (End.leg v 2))) h.vertex
  rwa [h1, h2, add_zero, zero_add] at hsum

/-- The places of a diagram. -/
theorem mem_ports_iff_exists (hcap : d.caps = 0) {p : Port} : p ∈ ports d ↔
    (∃ c < d.chords.length, ∃ i, p = Sum.inl (Mark.over c, i) ∨ p = Sum.inl (Mark.under c, i)) ∨
      (∃ v < d.vertices.length, ∃ l, p = Sum.inr (End.leg v l)) ∨
        ∃ i < d.ends, p = Sum.inr (End.tangle i) := by
  simp only [ports, skeletonEnds, hcap, List.range_zero, List.map_nil, List.append_nil,
    List.map_append, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false, List.map_map, Function.comp_apply]
  constructor
  · rintro (⟨c, hc, rfl | rfl | rfl | rfl⟩ | ⟨i, hi, rfl⟩ | ⟨e, ⟨v, hv, rfl | rfl | rfl⟩, rfl⟩)
    exacts [Or.inl ⟨c, hc, _, Or.inl rfl⟩, Or.inl ⟨c, hc, _, Or.inl rfl⟩,
      Or.inl ⟨c, hc, _, Or.inr rfl⟩, Or.inl ⟨c, hc, _, Or.inr rfl⟩, Or.inr (Or.inr ⟨i, hi, rfl⟩),
      Or.inr (Or.inl ⟨v, hv, _, rfl⟩), Or.inr (Or.inl ⟨v, hv, _, rfl⟩),
      Or.inr (Or.inl ⟨v, hv, _, rfl⟩)]
  · rintro (⟨c, hc, i, rfl | rfl⟩ | ⟨v, hv, l, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨c, hc, by cases i <;> simp⟩
    · exact Or.inl ⟨c, hc, by cases i <;> simp⟩
    · exact Or.inr (Or.inr ⟨_, ⟨v, hv, by fin_cases l <;> simp⟩, rfl⟩)
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)

/-- **A diagram is planar exactly when every flow lifts to heights on the two sides.** -/
theorem planar_iff_exists_isLift (hd : d.Valid) (hcap : d.caps = 0) (hwen : Mark.wen ∉ d.marks)
    (hends : d.ends = 1 ∨ d.ends = 2) :
    Planar d ↔ ∀ F E, Obeys flowRule F E d → ∃ F' E', IsLift F E F' E' d := by
  rw [planar_iff hd hcap hwen hends]
  refine ⟨fun h F E hF => ?_, fun h z hz => ?_⟩
  · let z : Port → ℚ := Sum.elim (fun p => F p.1 p.2) E
    have hz : IsFlow d z := ⟨(forall_mem_links_iff neg_involutive).2 hF.follows, hF.crossing,
      hF.vertex, hF.sum_ends hd hcap hwen⟩
    obtain ⟨g, hg⟩ := h z hz
    have hdiff : ∀ p ∈ ports d, g p - g (turn d p) = z p := fun p hp => by
      obtain ⟨l, hl, rfl | rfl⟩ := exists_mem_links hd hwen hp
      · rw [(hg l hl).2.2, (hg l hl).1]
      · rw [(hg l hl).2.1, hz.link l hl, (hg l hl).1, neg_sub]
    refine ⟨fun x i => (g (Sum.inl (x, i)), g (turn d (Sum.inl (x, i)))),
      fun e => (g (Sum.inr e), g (turn d (Sum.inr e))),
      ⟨(forall_mem_links_iff (ι := Prod.swap) Prod.swap_swap (G := fun p => (g p, g (turn d p)))).1
        fun l hl => Prod.ext (hg l hl).2.2.symm (hg l hl).2.1, fun c hc i => ⟨rfl, rfl⟩,
        fun v hv => ⟨rfl, rfl, rfl⟩⟩,
      fun c hc i => ⟨hdiff _ ((mem_ports_iff_exists hcap).2 (Or.inl ⟨c, hc, i, Or.inl rfl⟩)),
        hdiff _ ((mem_ports_iff_exists hcap).2 (Or.inl ⟨c, hc, i, Or.inr rfl⟩))⟩,
      fun v hv l => hdiff _ ((mem_ports_iff_exists hcap).2 (Or.inr (Or.inl ⟨v, hv, l, rfl⟩))),
      fun i hi => hdiff _ ((mem_ports_iff_exists hcap).2 (Or.inr (Or.inr ⟨i, hi, rfl⟩))),
      fun h2 => by simp [turn, h2]⟩
  · obtain ⟨F', E', h⟩ := h (fun x i => z (Sum.inl (x, i))) (fun e => z (Sum.inr e))
      ⟨(forall_mem_links_iff neg_involutive).1 hz.link, hz.crossing, hz.vertex⟩
    let G : Port → ℚ × ℚ := Sum.elim (fun p => F' p.1 p.2) E'
    have hlink : ∀ l ∈ links d, G l.2 = (G l.1).swap :=
      (forall_mem_links_iff Prod.swap_swap).2 h.follows
    have hturn : ∀ p ∈ ports d, (G (turn d p)).1 = (G p).2 ∧ (G p).1 - (G p).2 = z p := by
      intro p hp
      obtain ⟨c, hc, i, rfl | rfl⟩ | ⟨v, hv, l, rfl⟩ | ⟨i, hi, rfl⟩ :=
        (mem_ports_iff_exists hcap).1 hp
      · exact ⟨(h.crossing c hc i).1, (h.mark c hc i).1⟩
      · exact ⟨(h.crossing c hc i).2, (h.mark c hc i).2⟩
      · refine ⟨?_, h.leg v hv l⟩
        obtain ⟨h0, h1, h2⟩ := h.vertex v hv
        fin_cases l
        exacts [h0, h1, h2]
      · have ht := h.tangle i hi
        refine ⟨?_, ht⟩
        rcases hends with h1 | h2
        · have h0 := hz.ends
          rw [h1] at hi h0
          obtain rfl : i = 0 := by omega
          have h0' : z (Sum.inr (End.tangle 0)) = 0 := by simpa using h0
          rw [h0'] at ht
          simp only [turn, h1, OfNat.one_ne_ofNat, if_false]
          exact sub_eq_zero.1 ht
        · have h0 := h.ends h2
          rw [h2] at hi
          have e0 : G (Sum.inr (End.tangle 1)) = (G (Sum.inr (End.tangle 0))).swap := h0
          interval_cases i <;> simp [turn, h2, e0]
    refine ⟨fun p => (G p).1, fun l hl => ?_⟩
    dsimp only
    have h1 := hturn _ (mem_ports_of_mem_links hd hwen hl).1
    have h2 := hturn _ (mem_ports_of_mem_links hd hwen hl).2
    have h3 := hlink l hl
    refine ⟨?_, ?_, ?_⟩
    · rw [← h1.2, h3]
      rfl
    · rw [h2.1, h3]
      rfl
    · rw [h1.1, h3]
      rfl

/-- Heights for a flow stay heights for it when the same number is added to all of them. -/
theorem IsLift.add_const {F' : Mark → Bool → ℚ × ℚ} {E' : End → ℚ × ℚ} (h : IsLift F E F' E' d)
    (k : ℚ) : IsLift F E (fun x i => F' x i + (k, k)) (fun e => E' e + (k, k)) d where
  follows := h.follows.comp (φ := (· + (k, k))) fun _ => rfl
  crossing c hc i := ⟨congrArg (· + k) (h.crossing c hc i).1,
    congrArg (· + k) (h.crossing c hc i).2⟩
  vertex v hv := ⟨congrArg (· + k) (h.vertex v hv).1, congrArg (· + k) (h.vertex v hv).2.1,
    congrArg (· + k) (h.vertex v hv).2.2⟩
  mark c hc i := by simpa using h.mark c hc i
  leg v hv l := by simpa using h.leg v hv l
  tangle i hi := by simpa using h.tangle i hi
  ends h2 := by rw [h.ends h2]; rfl

end WFoamB.SKTG
