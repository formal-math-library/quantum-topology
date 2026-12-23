/-
A loop in place of the circle around every puncture on a fat graph.
-/
import Canon.Lemmas.Surface.FatGraph.Collapse.Forest
import Canon.Lemmas.Surface.FatGraph.CollapsibleCount
import Canon.Lemmas.Surface.FatGraph.Junction
import Canon.Lemmas.Surface.FatGraph.Splitting.Noncrossing

/-!
# Loops around the punctures

A cut chooses one corner at every marked vertex.  When the other arcs of the circle around each
puncture are collapsed, every marked vertex becomes an unmarked one with a loop in that corner.
The collapse of the blown up graph is induced by a homeomorphism of the thickenings.

* `Surface.FatGraph.Cut`: one corner at every marked vertex.
* `Surface.FatGraph.Cut.graph`, `Surface.FatGraph.Cut.collapse`: the graph and the collapse.
* `Surface.FatGraph.Cut.exists_isInducedBy`: it is induced.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- A corner at every marked vertex, given by the dart before it. -/
structure Cut (G : FatGraph) where
  /-- The darts before the chosen corners. -/
  cuts : Set G.Dart
  /-- They are at marked vertices. -/
  mem_marked : ∀ d ∈ cuts, d ∈ G.marked
  /-- Every marked vertex has one. -/
  exists_mem : ∀ a ∈ G.marked, ∃ d ∈ cuts, G.SameVertex a d
  /-- No vertex has two. -/
  eq_of_sameVertex : ∀ c ∈ cuts, ∀ d ∈ cuts, G.SameVertex c d → c = d

namespace Cut

variable (C : G.Cut)

/-- The rotation with a loop in every cut corner. -/
def loopσ : Equiv.Perm (G.Dart ⊕ ({d // d ∈ C.cuts} × Bool)) where
  toFun
    | .inl x => if h : x ∈ C.cuts then .inr (⟨x, h⟩, true) else .inl (G.σ x)
    | .inr (r, true) => .inr (r, false)
    | .inr (r, false) => .inl (G.σ r.1)
  invFun
    | .inl x => if h : G.σ⁻¹ x ∈ C.cuts then .inr (⟨G.σ⁻¹ x, h⟩, false) else .inl (G.σ⁻¹ x)
    | .inr (r, true) => .inl r.1
    | .inr (r, false) => .inr (r, true)
  left_inv := by
    rintro (x | ⟨r, b⟩)
    · by_cases h : x ∈ C.cuts
      · simp [h]
      · simp [h]
    · cases b <;> simp [r.2]
  right_inv := by
    rintro (x | ⟨r, b⟩)
    · by_cases h : G.σ⁻¹ x ∈ C.cuts
      · simp only [dif_pos h]
        simp
      · simp only [dif_neg h]
        simp
    · cases b <;> simp [r.2]

/-- The graph with a loop in every cut corner. -/
@[reducible] def graph : FatGraph where
  Dart := G.Dart ⊕ ({d // d ∈ C.cuts} × Bool)
  σ := C.loopσ
  τ := Sum.map G.τ fun p => (p.1, !p.2)
  τ_τ := by rintro (d | ⟨d, b⟩) <;> simp [G.τ_τ]
  τ_ne := by rintro (d | ⟨d, b⟩) <;> simp [G.τ_ne]
  marked := ∅
  σ_mem_marked := fun _ => Iff.rfl

/-- The dart of `G` at the vertex of a dart. -/
def old : C.graph.Dart → G.Dart
  | .inl x => x
  | .inr (r, _) => r.1

theorem σ_inl {x : G.Dart} (h : x ∉ C.cuts) : C.graph.σ (.inl x) = .inl (G.σ x) :=
  dif_neg h

theorem σ_cut {x : G.Dart} (h : x ∈ C.cuts) :
    C.graph.σ (.inl x) = .inr (⟨x, h⟩, true) :=
  dif_pos h

theorem sameVertex_old (x : C.graph.Dart) : G.SameVertex (C.old x) (C.old (C.graph.σ x)) := by
  rcases x with x | ⟨r, _ | _⟩
  · by_cases h : x ∈ C.cuts
    · rw [σ_cut C h]
      exact SameVertex.refl G x
    · rw [σ_inl C h]
      exact sameVertex_σ x
  · exact sameVertex_σ r.1
  · exact SameVertex.refl G r.1

theorem sameVertex_inl_inr (r : {d // d ∈ C.cuts}) (b : Bool) :
    C.graph.SameVertex (.inl r.1) (.inr (r, b)) := by
  have h : C.graph.SameVertex (.inl r.1) (.inr (r, true)) := by
    rw [← σ_cut C r.2]
    exact sameVertex_σ _
  cases b
  · exact h.trans (sameVertex_σ (G := C.graph) (.inr (r, true)))
  · exact h

theorem sameVertex_inl_σ (x : G.Dart) : C.graph.SameVertex (.inl x) (.inl (G.σ x)) := by
  by_cases h : x ∈ C.cuts
  · exact (C.sameVertex_inl_inr ⟨x, h⟩ false).trans
      (sameVertex_σ (G := C.graph) (.inr (⟨x, h⟩, false)))
  · rw [← σ_inl C h]
    exact sameVertex_σ _

theorem sameVertex_inl_pow (x : G.Dart) (n : ℕ) :
    C.graph.SameVertex (.inl x) (.inl ((G.σ ^ n) x)) := by
  induction n with
  | zero => exact SameVertex.refl _ _
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (C.sameVertex_inl_σ _)

theorem sameVertex_inl {x y : G.Dart} (h : G.SameVertex x y) :
    C.graph.SameVertex (.inl x) (.inl y) := by
  obtain ⟨n, -, rfl⟩ := h.exists_pow_lt
  exact C.sameVertex_inl_pow x n

/-- **The vertices are those of the graph.** -/
theorem sameVertex_iff {p q : C.graph.Dart} :
    C.graph.SameVertex p q ↔ G.SameVertex (C.old p) (C.old q) := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact SameVertex.refl G _
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (C.sameVertex_old _)
  · intro h
    have key : ∀ p : C.graph.Dart, C.graph.SameVertex p (.inl (C.old p)) := by
      rintro (x | ⟨r, b⟩)
      exacts [SameVertex.refl _ _, (C.sameVertex_inl_inr r b).symm]
    exact ((key p).trans (C.sameVertex_inl h)).trans (key q).symm

/-- The collapse of the arcs which are not cut. -/
def collapse : WalkMap G.blowUp C.graph where
  base p := .inl (G.shrink p)
  word
    | .inl x => [.inl x]
    | .inr (d, b) => if h : d.1 ∈ C.cuts then [.inr (⟨d.1, h⟩, b)] else []
  base_σ p := C.sameVertex_inl (G.sameVertex_shrink (sameVertex_σ p))
  word_τ := by
    rintro (x | ⟨d, b⟩)
    · rfl
    · show (if h : d.1 ∈ C.cuts then _ else _) = C.graph.revWalk (if h : d.1 ∈ C.cuts then _ else _)
      split_ifs <;> rfl
  isWalk := by
    rintro (x | ⟨d, b⟩)
    · exact isWalk_singleton (G := C.graph) (.inl x)
    by_cases h : d.1 ∈ C.cuts
    · simp only [dif_pos h]
      cases b
      · refine ⟨?_, C.sameVertex_inl_inr ⟨d.1, h⟩ true |>.symm⟩
        exact (C.sameVertex_inl_σ d.1).symm.trans (C.sameVertex_inl_inr ⟨d.1, h⟩ false)
      · refine ⟨C.sameVertex_inl_inr ⟨d.1, h⟩ true, ?_⟩
        exact (C.sameVertex_inl_inr ⟨d.1, h⟩ false).symm.trans (C.sameVertex_inl_σ d.1)
    · simp only [dif_neg h]
      cases b
      · exact (C.sameVertex_inl_σ d.1).symm
      · exact C.sameVertex_inl_σ d.1

theorem collapse_inr_of_mem {d : {d // d ∈ G.marked}} (h : d.1 ∈ C.cuts) (b : Bool) :
    C.collapse.word (.inr (d, b)) = [.inr (⟨d.1, h⟩, b)] :=
  dif_pos h

theorem collapse_inr_of_notMem {d : {d // d ∈ G.marked}} (h : d.1 ∉ C.cuts) (b : Bool) :
    C.collapse.word (.inr (d, b)) = [] :=
  dif_neg h

omit C in
/-- The darts of the blown up graph at a marked vertex shrink to the stem of their vertex. -/
theorem shrink_eq_of_sameVertex {p q : G.blowUp.Dart} (hp : G.shrink p ∈ G.marked)
    (h : G.blowUp.SameVertex p q) : G.shrink q = G.shrink p := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
    have hm : G.shrink ((G.blowUp.σ ^ n) p) ∈ G.marked := ih.symm ▸ hp
    rcases hq : (G.blowUp.σ ^ n) p with x | ⟨d, _ | _⟩
    · rw [hq] at hm
      exact (congrArg G.shrink (G.blowUp_σ_inl (h := x) hm)).trans rfl
    · rfl
    · exact G.σ.apply_symm_apply d.1

omit C in
/-- Around a puncture the boundary runs back along the circle. -/
theorem next_iterate_inr_false (d : {d // d ∈ G.marked}) :
    ∀ n, ∃ h : (G.σ⁻¹ ^ n) d.1 ∈ G.marked,
      G.blowUp.next^[n] (.inr (d, false)) = .inr (⟨(G.σ⁻¹ ^ n) d.1, h⟩, false)
  | 0 => ⟨d.2, rfl⟩
  | n + 1 => by
    obtain ⟨h, e⟩ := next_iterate_inr_false d n
    have h' : (G.σ⁻¹ ^ (n + 1)) d.1 ∈ G.marked := by
      rw [← G.σ_mem_marked, pow_succ', Equiv.Perm.mul_apply]
      simpa using h
    refine ⟨h', ?_⟩
    refine (Function.iterate_succ_apply' _ _ _).trans ((congrArg G.blowUp.next e).trans ?_)
    exact congrArg Sum.inr (Prod.ext (Subtype.ext (show G.σ⁻¹ ((G.σ⁻¹ ^ n) d.1) =
      (G.σ⁻¹ ^ (n + 1)) d.1 by rw [pow_succ', Equiv.Perm.mul_apply])) rfl)

/-- The number of steps from the cut to the vertex of a dart round its puncture; zero off the
circles. -/
def circleHeight (p : G.blowUp.Dart) : ℕ :=
  if h : G.shrink p ∈ G.marked then G.steps (C.exists_mem _ h).choose (G.shrink p) else 0

theorem circleHeight_eq {c : G.Dart} (hc : c ∈ C.cuts) {p : G.blowUp.Dart}
    (hv : G.SameVertex (G.shrink p) c) : C.circleHeight p = G.steps c (G.shrink p) := by
  have hm : G.shrink p ∈ G.marked := hv.mem_marked.2 (C.mem_marked c hc)
  obtain ⟨h₁, h₂⟩ := (C.exists_mem _ hm).choose_spec
  rw [circleHeight, dif_pos hm, C.eq_of_sameVertex _ h₁ c hc (h₂.symm.trans hv)]

/-- The collapsed arcs climb towards the cut. -/
theorem circleHeight_lt {d : {d // d ∈ G.marked}} (hd : d.1 ∉ C.cuts) :
    C.circleHeight (.inr (d, true)) < C.circleHeight (.inr (d, false)) := by
  obtain ⟨c, hc, hv⟩ := C.exists_mem d.1 d.2
  have hσ : G.SameVertex (G.σ d.1) c := (sameVertex_σ d.1).symm.trans hv
  rw [C.circleHeight_eq hc (p := .inr (d, true)) hv, C.circleHeight_eq hc (p := .inr (d, false)) hσ]
  show G.steps c d.1 < G.steps c (G.σ d.1)
  have hlt := steps_lt_self hv.symm (fun e => hd (e ▸ hc))
  have h := steps_pow_pow (a := c) (i := 0) (j := G.steps c d.1 + 1) (Nat.succ_pos _)
    (by omega)
  rw [pow_zero, Equiv.Perm.one_apply, pow_succ', Equiv.Perm.mul_apply, pow_steps hv.symm] at h
  omega

/-- The collapse is a collapse of a forest. -/
theorem isForestCollapse : C.collapse.IsForestCollapse C.circleHeight := by
  have hkept : ∀ p, (∀ q, C.collapse.word p = [q] → (∃ x, p = .inl x ∧ q = .inl x) ∨
        ∃ d b, ∃ h : d.1 ∈ C.cuts, p = .inr (d, b) ∧ q = .inr (⟨d.1, h⟩, b)) ∧
      ((∃ q, C.collapse.word p = [q]) ∨ ∃ d b, d.1 ∉ C.cuts ∧ p = .inr (d, b)) := by
    rintro (x | ⟨d, b⟩)
    · exact ⟨fun q h => Or.inl ⟨x, rfl, (List.singleton_inj.1 h).symm⟩, Or.inl ⟨_, rfl⟩⟩
    by_cases hd : d.1 ∈ C.cuts
    · refine ⟨fun q h => ?_, Or.inl ⟨_, collapse_inr_of_mem C hd b⟩⟩
      rw [collapse_inr_of_mem C hd] at h
      exact Or.inr ⟨d, b, hd, rfl, (List.singleton_inj.1 h).symm⟩
    · refine ⟨fun q h => ?_, Or.inr ⟨d, b, hd, rfl⟩⟩
      rw [collapse_inr_of_notMem C hd] at h
      exact absurd h.symm (List.cons_ne_nil _ _)
  have hnil : ∀ p, C.collapse.word p = [] → ∃ d b, d.1 ∉ C.cuts ∧ p = .inr (d, b) :=
    fun p hp => (hkept p).2.resolve_left fun ⟨q, hq⟩ => by simp [hp] at hq
  have hlen : ∀ p, (C.collapse.word p).length ≤ 1 := fun p => by
    rcases (hkept p).2 with ⟨q, hq⟩ | ⟨d, b, hd, rfl⟩
    · rw [hq]
      exact le_rfl
    · rw [collapse_inr_of_notMem C hd]
      exact Nat.zero_le _
  have hcut : ∀ d : {d // d ∈ G.marked}, ∃ j, (G.σ⁻¹ ^ j) d.1 ∈ C.cuts := fun d => by
    obtain ⟨r, hr, hv⟩ := C.exists_mem d.1 d.2
    obtain ⟨j, hj⟩ := hv.symm.exists_nat_pow_eq
    refine ⟨j, ?_⟩
    rwa [← hj, inv_pow, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  have hchain : ∀ p q, C.collapse.word p = [q] → ∃ n, 0 < n ∧
      (∀ i, 0 < i → i < n → C.collapse.word (G.blowUp.next^[i] p) = []) ∧
      C.collapse.word (G.blowUp.next^[n] p) = [C.graph.next q] := by
    intro p q h
    rcases (hkept p).1 q h with ⟨x, rfl, rfl⟩ | ⟨d, b, hd, rfl, rfl⟩
    · by_cases hm : G.τ x ∈ G.marked
      · have e₁ : G.blowUp.next (.inl x) = .inr (⟨G.τ x, hm⟩, true) := G.blowUp_σ_inl hm
        by_cases hc : G.τ x ∈ C.cuts
        · refine ⟨1, Nat.one_pos, fun i h0 hi => by omega, ?_⟩
          rw [Function.iterate_one, e₁, collapse_inr_of_mem C hc]
          exact congrArg (fun z => [z]) (σ_cut C hc).symm
        · refine ⟨2, Nat.two_pos, fun i h0 hi => ?_, ?_⟩
          · interval_cases i
            rw [Function.iterate_one, e₁, collapse_inr_of_notMem C hc]
          · show C.collapse.word (G.blowUp.next (G.blowUp.next (.inl x))) = _
            rw [e₁]
            exact congrArg (fun z => [z]) (σ_inl C hc).symm
      · refine ⟨1, Nat.one_pos, fun i h0 hi => by omega, ?_⟩
        have e₁ : G.blowUp.next (.inl x) = .inl (G.σ (G.τ x)) := dif_neg hm
        rw [Function.iterate_one, e₁]
        exact congrArg (fun z => [z]) (σ_inl C fun hc => hm (C.mem_marked _ hc)).symm
    · cases b
      · obtain ⟨N, hN, hN'⟩ : ∃ N, 0 < N ∧ (G.σ⁻¹ ^ N) d.1 = d.1 ∧
            ∀ i, 0 < i → i < N → (G.σ⁻¹ ^ i) d.1 ≠ d.1 := by
          refine ⟨G.valence d.1, valence_pos _, ?_, fun i h0 hi e => ?_⟩
          · rw [inv_pow, Equiv.Perm.coe_inv, Equiv.symm_apply_eq]
            exact (pow_steps (SameVertex.refl G d.1)).symm
          · rw [inv_pow, Equiv.Perm.coe_inv, Equiv.symm_apply_eq] at e
            exact absurd (steps_le h0 e.symm) (not_le.2 hi)
        refine ⟨N, hN, fun i h0 hi => ?_, ?_⟩
        · obtain ⟨hi', e⟩ := next_iterate_inr_false d i
          rw [e]
          refine collapse_inr_of_notMem C (fun hc => hN'.2 i h0 hi ?_) false
          exact C.eq_of_sameVertex _ hc _ hd
            (Equiv.Perm.SameCycle.symm ⟨-(i : ℤ), by simp⟩)
        · obtain ⟨hi', e⟩ := next_iterate_inr_false d N
          rw [e]
          have hd' : (⟨(G.σ⁻¹ ^ N) d.1, hi'⟩ : {d // d ∈ G.marked}) = d := Subtype.ext hN'.1
          rw [hd', collapse_inr_of_mem C hd]
          rfl
      · exact ⟨1, Nat.one_pos, fun i h0 hi => by omega, rfl⟩
  refine ⟨fun _ => id, fun {p q} hpq => ?_, fun p hp => ?_, fun p q hp hq hpq hlp hlq => ?_,
    ⟨?_, fun q => ?_⟩, fun p i h => ?_, fun p h => ?_, fun p hp => ?_⟩
  · by_cases hm : G.shrink p ∈ G.marked
    · simp only [circleHeight, shrink_eq_of_sameVertex hm hpq]
    · have hm' : G.shrink q ∉ G.marked := fun h =>
        hm (shrink_eq_of_sameVertex h hpq.symm ▸ h)
      simp only [circleHeight, dif_neg hm, dif_neg hm']
  · obtain ⟨d, b, hd, rfl⟩ := hnil p hp
    cases b
    exacts [(C.circleHeight_lt hd).ne', (C.circleHeight_lt hd).ne]
  · -- only the arc leaving a vertex forwards climbs
    have hfwd : ∀ p, C.collapse.word p = [] →
        C.circleHeight p < C.circleHeight (G.blowUp.τ p) → ∃ d, p = .inr (d, true) := by
      intro p hp hlt
      obtain ⟨d, b, hd, rfl⟩ := hnil p hp
      cases b
      · exact absurd (C.circleHeight_lt hd) (lt_asymm hlt)
      · exact ⟨d, rfl⟩
    obtain ⟨d, rfl⟩ := hfwd p hp hlp
    obtain ⟨d', rfl⟩ := hfwd q hq hlq
    have e : d'.1 = d.1 := shrink_eq_of_sameVertex (p := .inr (d, true)) d.2 hpq
    rw [Subtype.ext e]
  · rintro ⟨p, i⟩ ⟨q, j⟩ e
    obtain ⟨x, hx⟩ := (hkept p).2.resolve_right (fun ⟨d, b, hd, hp⟩ => by
      have := i.2
      simp [hp, collapse_inr_of_notMem C hd] at this)
    obtain ⟨y, hy⟩ := (hkept q).2.resolve_right (fun ⟨d, b, hd, hq⟩ => by
      have := j.2
      simp [hq, collapse_inr_of_notMem C hd] at this)
    have e' : x = y := by simpa [Strand.over, hx, hy] using e
    subst e'
    have hpq : p = q := by
      rcases (hkept p).1 x hx with ⟨a, rfl, rfl⟩ | ⟨d, b, hd, rfl, rfl⟩ <;>
        rcases (hkept q).1 _ hy with ⟨a', rfl, h⟩ | ⟨d', b', hd', rfl, h⟩
      · rw [Sum.inl.inj h]
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (Sum.inr.inj h)
        exact congrArg Sum.inr (Prod.ext (Subtype.ext (congrArg Subtype.val e₁ :)) e₂)
    subst hpq
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
      have := i.2
      have := j.2
      have := hlen p
      simp only at *
      omega)))
  · obtain ⟨p, hp⟩ : ∃ p, C.collapse.word p = [q] := by
      rcases q with x | ⟨r, b⟩
      · exact ⟨.inl x, rfl⟩
      · exact ⟨.inr (⟨r.1, C.mem_marked r.1 r.2⟩, b), collapse_inr_of_mem C r.2 b⟩
    exact ⟨⟨p, ⟨0, by rw [hp]; exact Nat.one_pos⟩⟩, by simp [Strand.over, hp]⟩
  · have := hlen p
    omega
  · obtain ⟨q, hq⟩ := (hkept p).2.resolve_right fun ⟨d, b, hd, hp⟩ =>
      h (hp ▸ collapse_inr_of_notMem C hd b)
    obtain ⟨n, hn, h₁, h₂⟩ := hchain p q hq
    exact ⟨n, hn, h₁, by simp [h₂, hq]⟩
  · obtain ⟨d, b, hd, rfl⟩ := hnil p hp
    cases b
    · obtain ⟨j, hj⟩ := hcut d
      obtain ⟨h, e⟩ := next_iterate_inr_false d j
      refine ⟨j, ?_⟩
      rw [e, collapse_inr_of_mem C (d := ⟨_, h⟩) hj]
      exact List.cons_ne_nil _ _
    · exact ⟨1, List.cons_ne_nil _ _⟩

/-- **The collapse is induced by a homeomorphism of the thickenings.** -/
theorem exists_isInducedBy : ∃ Φ, C.collapse.IsInducedBy Φ :=
  C.isForestCollapse.exists_isInducedBy

end Cut

end FatGraph

end Surface

end
