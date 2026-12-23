import Canon.Lemmas.CombinatorialMap.EdgeSurgery
import Canon.Lemmas.StatementNotions.WFoam.FoamMap.Planar

/-!
# Planar diagrams through flows and heights

A flow on a Gauss diagram is a number for every place, opposite at the two ends of every piece and
adding up to zero around every crossing, every vertex and the tangle ends.  The diagram can be drawn
in the plane exactly when every flow is the difference of heights of the faces on the two sides of
the pieces.

## Main definitions

* `WFoamB.SKTG.IsFlow`, `WFoamB.SKTG.IsHeight`.

## Main results

* `WFoamB.SKTG.planar_iff`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram Equiv CombinatorialMapB

/-- A **flow** on a Gauss diagram: a number for every place, opposite at the two places that a piece
joins, with sum zero around every crossing, every vertex and the tangle ends. -/
structure IsFlow (d : Diagram Bool) (z : Port → ℚ) : Prop where
  link : ∀ l ∈ links d, z l.2 = -z l.1
  crossing : ∀ c < d.chords.length,
    z (Sum.inl (Mark.over c, false)) + z (Sum.inl (Mark.over c, true)) +
      z (Sum.inl (Mark.under c, false)) + z (Sum.inl (Mark.under c, true)) = 0
  vertex : ∀ v < d.vertices.length,
    z (Sum.inr (End.leg v 0)) + z (Sum.inr (End.leg v 1)) + z (Sum.inr (End.leg v 2)) = 0
  ends : ((List.range d.ends).map fun i => z (Sum.inr (End.tangle i))).sum = 0

/-- **Heights** of the faces for a flow `z`: the height `g p` of the face on one side of the piece
that leaves the place `p`, the face on its other side being that of the place at its other end.  The
flow is the difference of the two heights, and neighbouring pieces at a point have the face between
them in common. -/
def IsHeight (d : Diagram Bool) (z g : Port → ℚ) : Prop :=
  ∀ l ∈ links d, z l.1 = g l.1 - g l.2 ∧ g (turn d l.2) = g l.1 ∧ g (turn d l.1) = g l.2

/-- The point at which a place lies, in a diagram without caps and wens: a crossing, a vertex or the
tangle ends.  The value at a cap or a wen is a default. -/
def point : Port → ℕ ⊕ ℕ ⊕ Unit
  | Sum.inl (Mark.over c, _) => Sum.inl c
  | Sum.inl (Mark.under c, _) => Sum.inl c
  | Sum.inl (Mark.wen, _) => Sum.inr (Sum.inr ())
  | Sum.inr (End.tangle _) => Sum.inr (Sum.inr ())
  | Sum.inr (End.leg v _) => Sum.inr (Sum.inl v)
  | Sum.inr (End.cap _) => Sum.inr (Sum.inr ())

theorem point_turn (d : Diagram Bool) (p : Port) : point (turn d p) = point p := by
  rcases p with ⟨(c | c) | _, b⟩ | i | ⟨v, l⟩ | c <;> rfl

variable {d : Diagram Bool}

/-- The turn comes back to a place of a diagram after twelve steps. -/
theorem iterate_turn_twelve (hends : d.ends = 1 ∨ d.ends = 2) (hcap : d.caps = 0) {p : Port}
    (hp : p ∈ ports d) : (turn d)^[12] p = p := by
  have hfix : ∀ {q : Port} {m : ℕ} (k : ℕ), (turn d)^[m] q = q → (turn d)^[m * k] q = q :=
    fun k h => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]
  rcases (mem_ports_iff hcap).1 hp with ⟨c, -, j, -, rfl⟩ | ⟨v, -, j, -, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
    exact congrArg _ (hfix 3 (iterate_turn_cycle d c 0).1.1)
  · rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
    exact congrArg _ (hfix 4 (iterate_turn_cycle d 0 v).2.1)
  · refine hfix (m := 2) 6 ?_
    rcases hends with h | h <;> rw [h] at hi <;> interval_cases i <;> simp [turn, h]

/-- The turn keeps the places of a diagram. -/
theorem turn_mem_ports (hcap : d.caps = 0) {p : Port} (hp : p ∈ ports d) : turn d p ∈ ports d := by
  rcases (mem_ports_iff hcap).1 hp with ⟨c, hc, j, hj, rfl⟩ | ⟨v, hv, j, hj, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [← Function.iterate_succ_apply' (turn d)]
    refine (mem_ports_iff hcap).2 (Or.inl ⟨c, hc, ?_⟩)
    rcases Nat.lt_or_ge (j + 1) 4 with h | h
    · exact ⟨j + 1, h, rfl⟩
    · exact ⟨0, by omega, by rw [show j.succ = 4 by omega]; exact (iterate_turn_cycle d c 0).1.1⟩
  · rw [← Function.iterate_succ_apply' (turn d)]
    refine (mem_ports_iff hcap).2 (Or.inr (Or.inl ⟨v, hv, ?_⟩))
    rcases Nat.lt_or_ge (j + 1) 3 with h | h
    · exact ⟨j + 1, h, rfl⟩
    · exact ⟨0, by omega, by rw [show j.succ = 3 by omega]; rfl⟩
  · refine (mem_ports_iff hcap).2 (Or.inr (Or.inr ?_))
    exact ⟨if d.ends = 2 then 1 - i else i, by split_ifs <;> omega, rfl⟩

/-- Every place of a diagram is an end of a piece. -/
theorem exists_mem_links (hd : d.Valid) (hwen : Mark.wen ∉ d.marks) {p : Port} (hp : p ∈ ports d) :
    ∃ l ∈ links d, p = l.1 ∨ p = l.2 := by
  obtain ⟨l, hl, hp⟩ := List.mem_flatMap.1 ((links_places_perm_ports hd hwen).mem_iff.2 hp)
  exact ⟨l, hl, by simpa using hp⟩

/-- The ends of a piece are places of the diagram. -/
theorem mem_ports_of_mem_links (hd : d.Valid) (hwen : Mark.wen ∉ d.marks) {l : Port × Port}
    (hl : l ∈ links d) : l.1 ∈ ports d ∧ l.2 ∈ ports d :=
  ⟨(links_places_perm_ports hd hwen).mem_iff.1 (List.mem_flatMap.2 ⟨l, hl, by simp⟩),
    (links_places_perm_ports hd hwen).mem_iff.1 (List.mem_flatMap.2 ⟨l, hl, by simp⟩)⟩

/-- The places of a diagram with the turn and the step across the pieces are a combinatorial map,
and the diagram is planar exactly when every one-cycle of this map has a face potential. -/
theorem exists_perm_planar_iff (hd : d.Valid) (hcap : d.caps = 0) (hwen : Mark.wen ∉ d.marks)
    (hends : d.ends = 1 ∨ d.ends = 2) [Fintype {p // p ∈ ports d}] :
    ∃ σ α : Perm {p // p ∈ ports d}, (∀ a, (σ a).1 = turn d a.1) ∧ (∀ a, (α a).1 = across d a.1) ∧
      (Planar d ↔ HasFacePotentials σ α) := by
  classical
  have hnd := nodup_ports d
  have hinv : ∀ p ∈ ports d, across d p ∈ ports d ∧ across d (across d p) = p ∧
      across d p ≠ p := by
    intro p hp
    obtain ⟨l, hm, rfl | rfl⟩ := exists_mem_links hd hwen hp <;>
      obtain ⟨h1, h2, h3⟩ := across_of_mem_links hd hwen hm
    · exact ⟨h1 ▸ (mem_ports_of_mem_links hd hwen hm).2, h1.symm ▸ h2, h1 ▸ h3.symm⟩
    · exact ⟨h2 ▸ (mem_ports_of_mem_links hd hwen hm).1, h2.symm ▸ h1, h2 ▸ h3⟩
  obtain ⟨σ, hσ⟩ := exists_perm_of_forall_mem (fun p => turn_mem_ports hcap)
    fun a ha b hb hab => by
      rw [← iterate_turn_twelve hends hcap ha, ← iterate_turn_twelve hends hcap hb]
      exact congrArg ((turn d)^[11]) hab
  obtain ⟨α, hα⟩ := exists_perm_of_forall_mem (fun p hp => (hinv p hp).1) fun a ha b hb hab => by
    rw [← (hinv a ha).2.1, hab, (hinv b hb).2.1]
  have hα2 : ∀ a, α (α a) = a := fun a => Subtype.ext (by rw [hα, hα]; exact (hinv _ a.2).2.1)
  have hα' : ∀ a, α a ≠ a := fun a h => (hinv _ a.2).2.2 ((hα a).symm.trans (congrArg _ h))
  refine ⟨σ, α, hσ, hα, ?_⟩
  have : LawfulBEq Port :=
    { eq_of_beq := by
        rintro (a | a) (b | b) h <;> first | cases h | exact congrArg _ (eq_of_beq h)
      rfl := by rintro (a | a) <;> exact beq_self_eq_true (α := _) a }
  have he : ∀ k, ((hnd.getEquiv _).symm.symm k).1 = (ports d)[k] := fun k => rfl
  have h3 : Fintype.card {p // p ∈ ports d} = (ports d).length := by
    rw [← Fintype.card_congr (hnd.getEquiv _), Fintype.card_fin]
  rw [hasFacePotentials_iff_euler σ α hα2 hα', numOrbits_singleton, numOrbits_singleton,
    numOrbits_pair, Planar, portMap, portMap, portMap, map_idxOf_eq_permTable hnd _ he σ hσ,
    map_idxOf_eq_permTable hnd _ he α hα,
    map_idxOf_eq_permTable hnd _ he (σ * α) (h := fun p => turn d (across d p))
      fun a => by rw [Perm.mul_apply, hσ, hα],
    cycleCount_eq_natCard, cycleCount_eq_natCard, orbitCount_eq_natCard, sup_comm]
  have h2 := card_eq_two_mul_numOrbits hα2 hα'
  omega

/-- A sum over the places of a diagram is a sum over the crossings, the vertices and the ends. -/
theorem sum_map_ports (hcap : d.caps = 0) (F : Port → ℚ) : ((ports d).map F).sum =
      ((List.range d.chords.length).map fun c =>
        F (Sum.inl (Mark.over c, false)) + F (Sum.inl (Mark.over c, true)) +
          F (Sum.inl (Mark.under c, false)) + F (Sum.inl (Mark.under c, true))).sum +
      ((List.range d.vertices.length).map fun v =>
        F (Sum.inr (End.leg v 0)) + F (Sum.inr (End.leg v 1)) + F (Sum.inr (End.leg v 2))).sum +
      ((List.range d.ends).map fun i => F (Sum.inr (End.tangle i))).sum := by
  have hflat : ∀ (L : List ℕ) (f : ℕ → List ℚ),
      (L.flatMap f).sum = (L.map fun c => (f c).sum).sum :=
    fun L f => by
      induction L with
      | nil => rfl
      | cons a L ih => simp [List.flatMap_cons, ih]
  rw [ports, skeletonEnds, hcap]
  simp only [List.map_append, List.sum_append, List.range_zero, List.map_nil, List.sum_nil,
    List.map_map, add_zero, List.map_cons, List.map_flatMap, hflat, List.sum_cons,
    Function.comp_def, ← add_assoc]
  ring

theorem sum_subtype_ports [Fintype {p // p ∈ ports d}] (F : Port → ℚ) :
    ∑ a : {p // p ∈ ports d}, F a.1 = ((ports d).map F).sum := by
  classical
  rw [← List.sum_toFinset F (nodup_ports d)]
  exact Finset.sum_subtype (ports d).toFinset (fun p => List.mem_toFinset) F |>.symm

/-- A function that the turn keeps has one value around every crossing and every vertex. -/
theorem apply_eq_of_turn {β : Type*} {U : Port → β} (hcap : d.caps = 0)
    (hU : ∀ p ∈ ports d, U (turn d p) = U p) :
    (∀ c < d.chords.length, U (Sum.inl (Mark.over c, false)) = U (Sum.inl (Mark.over c, true)) ∧
      U (Sum.inl (Mark.under c, false)) = U (Sum.inl (Mark.over c, true)) ∧
      U (Sum.inl (Mark.under c, true)) = U (Sum.inl (Mark.over c, true))) ∧
    (∀ v < d.vertices.length, U (Sum.inr (End.leg v 1)) = U (Sum.inr (End.leg v 0)) ∧
      U (Sum.inr (End.leg v 2)) = U (Sum.inr (End.leg v 0))) := by
  refine ⟨fun c hc => ?_, fun v hv => ?_⟩
  · have hm : ∀ j < 4, (turn d)^[j] (Sum.inl (Mark.over c, true)) ∈ ports d := fun j hj =>
      (mem_ports_iff hcap).2 (Or.inl ⟨c, hc, j, hj, rfl⟩)
    have h0 := hU _ (hm 0 (by omega))
    have h1 := hU _ (hm 1 (by omega))
    have h2 := hU _ (hm 2 (by omega))
    have h3 := hU _ (hm 3 (by omega))
    cases hs : sgn d c <;> simp [turn, hs] at h0 h1 h2 h3 <;> simp_all
  · have hm : ∀ j < 3, (turn d)^[j] (Sum.inr (End.leg v 0)) ∈ ports d := fun j hj =>
      (mem_ports_iff hcap).2 (Or.inr (Or.inl ⟨v, hv, j, hj, rfl⟩))
    have h0 := hU _ (hm 0 (by omega))
    have h1 := hU _ (hm 1 (by omega))
    exact ⟨h0, h1.trans h0⟩

/-- **A diagram is planar exactly when every flow has heights.** -/
theorem planar_iff (hd : d.Valid) (hcap : d.caps = 0) (hwen : Mark.wen ∉ d.marks)
    (hends : d.ends = 1 ∨ d.ends = 2) :
    Planar d ↔ ∀ z, IsFlow d z → ∃ g, IsHeight d z g := by
  classical
  let _ : Fintype {p // p ∈ ports d} := Fintype.ofFinite _
  obtain ⟨σ, α, hσ, hα, h⟩ := exists_perm_planar_iff hd hcap hwen hends
  have hacross : ∀ l (hl : l ∈ links d),
      α ⟨l.1, (mem_ports_of_mem_links hd hwen hl).1⟩ =
        ⟨l.2, (mem_ports_of_mem_links hd hwen hl).2⟩ ∧
      α ⟨l.2, (mem_ports_of_mem_links hd hwen hl).2⟩ =
        ⟨l.1, (mem_ports_of_mem_links hd hwen hl).1⟩ :=
    fun l hl => ⟨Subtype.ext (by rw [hα]; exact (across_of_mem_links hd hwen hl).1),
      Subtype.ext (by rw [hα]; exact (across_of_mem_links hd hwen hl).2.1)⟩
  have hext : ∀ f : {p // p ∈ ports d} → ℚ, ∃ F : Port → ℚ, ∀ a, F a.1 = f a := fun f =>
    ⟨fun p => if hp : p ∈ ports d then f ⟨p, hp⟩ else 0, fun a => dif_pos a.2⟩
  rw [h]
  refine ⟨fun h z hz => ?_, fun h z hz => ?_⟩
  · have hcyc : IsOneCycle σ α fun a => z a.1 := by
      refine ⟨fun a => ?_, fun u hu => ?_⟩
      · obtain ⟨l, hl, e | e⟩ := exists_mem_links hd hwen a.2
        · rw [show a = ⟨l.1, (mem_ports_of_mem_links hd hwen hl).1⟩ from Subtype.ext e,
            (hacross l hl).1]
          exact hz.link l hl
        · rw [show a = ⟨l.2, (mem_ports_of_mem_links hd hwen hl).2⟩ from Subtype.ext e,
            (hacross l hl).2]
          show z l.1 = -z l.2
          rw [hz.link l hl, neg_neg]
      · obtain ⟨U, hU⟩ := hext u
        have hUt : ∀ p ∈ ports d, U (turn d p) = U p := fun p hp => by
          have := hu ⟨p, hp⟩
          rwa [← hU, ← hU, hσ] at this
        obtain ⟨hc, hv⟩ := apply_eq_of_turn hcap hUt
        simp only [← hU]
        rw [sum_subtype_ports fun p => U p * z p, sum_map_ports hcap fun p => U p * z p]
        have hsum : ∀ (n : ℕ) (f : ℕ → ℚ), (∀ i < n, f i = 0) → ((List.range n).map f).sum = 0 :=
          fun n f hf => List.sum_eq_zero fun x hx => by
            obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
            exact hf i (List.mem_range.1 hi)
        have key : ∀ x y w : ℚ, x = 0 → y = 0 → w = 0 → x + y + w = 0 := fun x y w hx hy hw => by
          rw [hx, hy, hw, add_zero, add_zero]
        refine key _ _ _ (hsum _ _ fun c hc' => ?_) (hsum _ _ fun v hv' => ?_) ?_
        rotate_left 2
        · have he : ∀ i < d.ends, U (Sum.inr (End.tangle i)) = U (Sum.inr (End.tangle 0)) := by
            have h0 := hUt (Sum.inr (End.tangle 0))
              ((mem_ports_iff hcap).2 (Or.inr (Or.inr ⟨0, by omega, rfl⟩)))
            rcases hends with h | h <;> rw [h] <;> intro i hi <;> interval_cases i
            · rfl
            · rfl
            · simpa [turn, h] using h0
          rw [List.map_congr_left fun i hi => by rw [he i (List.mem_range.1 hi)],
            List.sum_map_mul_left, hz.ends, mul_zero]
        · obtain ⟨h1, h2, h3⟩ := hc c hc'
          rw [h1, h2, h3, ← mul_add, ← mul_add, ← mul_add, hz.crossing c hc', mul_zero]
        · obtain ⟨h1, h2⟩ := hv v hv'
          rw [h1, h2, ← mul_add, ← mul_add, hz.vertex v hv', mul_zero]
    obtain ⟨g, hg, hzg⟩ := h _ hcyc
    obtain ⟨G, hG⟩ := hext g
    refine ⟨G, fun l hl => ?_⟩
    obtain ⟨h1, h2⟩ := hacross l hl
    have e1 := hg ⟨l.1, (mem_ports_of_mem_links hd hwen hl).1⟩
    have e2 := hg ⟨l.2, (mem_ports_of_mem_links hd hwen hl).2⟩
    have e3 := hzg ⟨l.1, (mem_ports_of_mem_links hd hwen hl).1⟩
    rw [h1, ← hG, ← hG, hσ] at e1
    rw [h2, ← hG, ← hG, hσ] at e2
    rw [h1, ← hG, ← hG] at e3
    exact ⟨e3, e1, e2⟩
  · obtain ⟨Z, hZ⟩ := hext z
    -- the sum around one point, through the function that is one there and zero elsewhere
    have hpoint : ∀ q, ∑ a : {p // p ∈ ports d}, (if point a.1 = q then Z a.1 else 0) = 0 := by
      intro q
      refine (Finset.sum_congr rfl fun a _ => ?_).trans
        (hz.2 (fun a => if point a.1 = q then 1 else 0) fun a => by rw [hσ, point_turn])
      rw [hZ]
      split_ifs <;> simp
    have hpoint' := fun q => (sum_map_ports hcap fun p => if point p = q then Z p else 0).symm.trans
      ((sum_subtype_ports fun p => if point p = q then Z p else 0).symm.trans (hpoint q))
    have hone : ∀ (n k : ℕ) (f : ℕ → ℚ), k < n →
        ((List.range n).map fun i => if i = k then f i else 0).sum = f k := fun n k f hk => by
      rw [← List.sum_toFinset _ List.nodup_range, Finset.sum_ite_eq', if_pos (by simpa using hk)]
    have hflow : IsFlow d Z := by
      refine ⟨fun l hl => ?_, fun c hc => ?_, fun v hv => ?_, ?_⟩
      · have h1 := hz.1 ⟨l.1, (mem_ports_of_mem_links hd hwen hl).1⟩
        rwa [(hacross l hl).1, ← hZ, ← hZ] at h1
      · have h1 := hpoint' (Sum.inl c)
        simp only [point, reduceCtorEq, if_false, Sum.inl.injEq,
          List.map_const', List.sum_replicate, smul_zero, add_zero] at h1
        rw [← h1, ← hone _ c (fun c => Z (Sum.inl (Mark.over c, false)) +
          Z (Sum.inl (Mark.over c, true)) + Z (Sum.inl (Mark.under c, false)) +
            Z (Sum.inl (Mark.under c, true))) hc]
        exact congrArg List.sum (List.map_congr_left fun i _ => by split_ifs <;> simp)
      · have h1 := hpoint' (Sum.inr (Sum.inl v))
        simp only [point, reduceCtorEq, if_false, Sum.inl.injEq, Sum.inr.injEq, List.map_const',
          List.sum_replicate, smul_zero, add_zero, zero_add] at h1
        rw [← h1, ← hone _ v (fun v => Z (Sum.inr (End.leg v 0)) + Z (Sum.inr (End.leg v 1)) +
          Z (Sum.inr (End.leg v 2))) hv]
        exact congrArg List.sum (List.map_congr_left fun i _ => by split_ifs <;> simp)
      · have h1 := hpoint' (Sum.inr (Sum.inr ()))
        simpa [point] using h1
    obtain ⟨g, hg⟩ := h Z hflow
    refine ⟨fun a => g a.1, fun a => ?_, fun a => ?_⟩
    · obtain ⟨l, hl, e | e⟩ := exists_mem_links hd hwen a.2
      · rw [show a = ⟨l.1, (mem_ports_of_mem_links hd hwen hl).1⟩ from Subtype.ext e,
          (hacross l hl).1]
        exact (congrArg g (hσ _)).trans (hg l hl).2.1
      · rw [show a = ⟨l.2, (mem_ports_of_mem_links hd hwen hl).2⟩ from Subtype.ext e,
          (hacross l hl).2]
        exact (congrArg g (hσ _)).trans (hg l hl).2.2
    · obtain ⟨l, hl, e | e⟩ := exists_mem_links hd hwen a.2
      · rw [← hZ, show a = ⟨l.1, (mem_ports_of_mem_links hd hwen hl).1⟩ from Subtype.ext e,
          (hacross l hl).1]
        exact (hg l hl).1
      · rw [← hZ, show a = ⟨l.2, (mem_ports_of_mem_links hd hwen hl).2⟩ from Subtype.ext e,
          (hacross l hl).2]
        show Z l.2 = g l.2 - g l.1
        rw [hflow.link l hl, (hg l hl).1, neg_sub]

end WFoamB.SKTG
