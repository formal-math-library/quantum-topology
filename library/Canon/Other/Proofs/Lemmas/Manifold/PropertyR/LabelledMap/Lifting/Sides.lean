import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Basic

/-!
# Types which fail on the edges at a set of labels

A type fails on a set of labels when it switches only at them and the graph of the edges with an
end there has no region uniform for it. A signed count of the switches along the sides of a
uniform region of fewer edges tells when failure passes down to fewer labels.

## Main definitions

* `Canon.LabelledGraph.touching`: the endpoints of the edges with an end at one of some labels.
* `Canon.LabelledGraph.Fails`: a type fails on a set of labels.

## Main results

* `Canon.LabelledGraph.Fails.lift`: failure passes to fewer labels if in every uniform region the
  falling sides and the bad removed edges are outweighed by the removed down switches.
* `Canon.LabelledGraph.Fails.not`: failure does not depend on the overall sign of a type.
-/

open Finset

namespace Canon

namespace LabelledGraph

variable {V : Type*} {m : ℕ} [Fintype V] [NeZero m] (Γ : LabelledGraph V m)

/-- The endpoints of the edges with an end at one of some labels. -/
def touching (S : Finset (ZMod m)) : Finset (GraphDart V m) :=
  {d | d.2 ∈ S ∨ (Γ.edge d).2 ∈ S}

@[simp] theorem mem_touching {S : Finset (ZMod m)} {d : GraphDart V m} :
    d ∈ Γ.touching S ↔ d.2 ∈ S ∨ (Γ.edge d).2 ∈ S := by
  simp [touching]

/-- Both ends of an edge touch the same labels. -/
theorem edge_mem_touching {S : Finset (ZMod m)} (d : GraphDart V m) :
    Γ.edge d ∈ Γ.touching S ↔ d ∈ Γ.touching S := by
  simp [Γ.edge_edge, or_comm]

/-- Fewer labels touch fewer edges. -/
theorem touching_mono {S S' : Finset (ZMod m)} (h : S' ⊆ S) : Γ.touching S' ⊆ Γ.touching S :=
  fun d hd => by
    rw [mem_touching] at hd ⊢
    exact hd.imp (fun hm => h hm) fun hm => h hm

/-- A type fails on a set of labels when it switches only at them and no region left by the
edges with an end at them is uniform for it. -/
structure Fails (G : Type*) [Fintype G] (τ : ZMod m → Bool) (S : Finset (ZMod m)) : Prop where
  switches_mem : ∀ i, Switches τ i → i ∈ S
  exists_regions : ∃ R : Γ.Regions (Γ.touching S) G, ∀ x, ¬ R.Uniform τ x

variable {Γ} {G : Type*} [Fintype G] {τ σ : ZMod m → Bool} {S S' : Finset (ZMod m)}

omit [Fintype V] [NeZero m] in
/-- Switches do not depend on the overall sign of a type. -/
theorem switches_not_iff (i : ZMod m) : Switches (fun j => !τ j) i ↔ Switches τ i := by
  simp [Switches]

omit [Fintype V] [NeZero m] in
/-- The negative of a type has the opposite values. -/
theorem value_not (c : GraphDart V m) : Γ.value (fun j => !τ j) c = !Γ.value τ c := by
  simp only [value]
  cases Γ.sign c.1 <;> cases τ c.2 <;> rfl

/-- Failure does not depend on the overall sign of a type. -/
theorem Fails.not (h : Γ.Fails G τ S) : Γ.Fails G (fun j => !τ j) S := by
  obtain ⟨hsw, R, hR⟩ := h
  refine ⟨fun i hi => hsw i ((switches_not_iff i).1 hi), R, fun x hx => hR x ⟨hx.1, ?_⟩⟩
  intro c c' hc hc'
  simpa [value_not] using hx.2 c c' hc hc'

omit [Fintype V] [NeZero m] in
/-- At a switch the preceding corner has the opposite of the value of the type. -/
theorem value_before_of_switches {d : GraphDart V m} (h : Switches τ d.2) :
    Γ.value τ (Γ.before d) = !τ d.2 := by
  have hne := (Γ.switches_iff τ d).1 h
  rw [Γ.value_after_of_switches h] at hne
  revert hne
  cases Γ.value τ (Γ.before d) <;> cases τ d.2 <;> simp

namespace Regions

variable {K : Finset (GraphDart V m)} (R : Γ.Regions K G) (τ) (x : G)

open scoped Classical in
/-- The sides of a region along kept edges at which a type falls from true to false. -/
noncomputable def fallSides : Finset (GraphDart V m) :=
  {d ∈ K | R.region (Γ.after d) = x ∧ Γ.value τ (Γ.after d) = true ∧
    Γ.value τ (Γ.before (Γ.edge d)) = false}

open scoped Classical in
/-- The endpoints inside a region of bad removed edges. -/
noncomputable def badEnds : Finset (GraphDart V m) :=
  {d | d ∉ K ∧ R.region (Γ.after d) = x ∧ Γ.Bad τ d}

open scoped Classical in
/-- The down switches inside a region at removed endpoints. -/
noncomputable def downEnds : Finset (GraphDart V m) :=
  {d | d ∉ K ∧ R.region (Γ.after d) = x ∧ Switches τ d.2 ∧ τ d.2 = false}

omit [NeZero m] in
/-- The other end of a removed edge inside a region is inside it. -/
theorem region_after_edge {d : GraphDart V m} (hd : d ∉ K) :
    R.region (Γ.after (Γ.edge d)) = R.region (Γ.after d) := by
  rw [R.region_side, Γ.edge_edge, R.region_removed d hd]

open scoped Classical in
/-- The rises and falls along the boundary of a region, kept or not, add up to nothing. -/
theorem sum_sides_eq (f : GraphDart V m → ℤ) :
    ∑ d with R.region (Γ.after d) = x, f (Γ.after d) =
      ∑ d with R.region (Γ.after d) = x, f (Γ.before (Γ.edge d)) :=
  (sum_equiv Γ.after (s := {d | R.region (Γ.after d) = x}) (t := {c | R.region c = x})
      (g := f) (by simp) fun d _ => rfl).trans
    (sum_equiv (Γ.edgePerm.trans Γ.before) (s := {d | R.region (Γ.after d) = x})
      (t := {c | R.region c = x}) (g := f) (fun d => by simp [← R.region_side d])
      fun d _ => rfl).symm

end Regions

open scoped Classical in
/-- A disc made of merged regions in which the falls and bad removed ends are outweighed by the
removed downs holds a region with fewer switches than its index. -/
private theorem exists_switchSides_lt {K K' : Finset (GraphDart V m)} (R : Γ.Regions K G)
    (R' : Γ.Regions K' G) {π : G → G} (hπ : ∀ c, R'.region c = π (R.region c)) {x : G}
    (he : 2 * R'.euler x = 2 * (∑ y with π y = x, R.euler y) -
      ({d ∈ K | d ∉ K' ∧ π (R.region (Γ.after d)) = x} : Finset _).card)
    (hK'K : K' ⊆ K) (hoff : ∀ d : GraphDart V m, d ∉ K → ¬ Switches τ d.2)
    (hx : R'.euler x = 1)
    (hkey : 2 * (R'.fallSides τ x).card + (R'.badEnds τ x).card ≤ 2 * (R'.downEnds τ x).card) :
    ∃ y, ((R.switchSides (Γ.value τ) y).card : ℤ) < 2 * R.euler y := by
  set X : Finset (GraphDart V m) := {d | R'.region (Γ.after d) = x}
  set g : GraphDart V m → ℤ := fun d => if Γ.SideSwitches (Γ.value τ) d then 1 else 0
  set b : GraphDart V m → ℤ := fun c => if Γ.value τ c = true then 1 else 0
  set w : GraphDart V m → ℤ := fun d => if Switches τ d.2 then 1 else 0
  set bd : GraphDart V m → ℤ := fun d => if Γ.Bad τ d then 1 else 0
  set dn : GraphDart V m → ℤ := fun d => if Switches τ d.2 ∧ τ d.2 = false then 1 else 0
  set T := ({d ∈ X | d ∈ K ∧ d ∉ K'} : Finset _) with hT
  have hTinv : ∀ f : GraphDart V m → ℤ, ∑ d ∈ T, f (Γ.edge d) = ∑ d ∈ T, f d := fun f => by
    refine sum_equiv Γ.edgePerm (fun d => ?_) fun d _ => rfl
    simp only [hT, X, mem_filter, mem_univ, true_and, edgePerm_apply, R.mem_edge, R'.mem_edge]
    constructor <;> rintro ⟨hx', hd, hd'⟩ <;> refine ⟨?_, hd, hd'⟩
    · rwa [R'.region_after_edge hd']
    · rwa [R'.region_after_edge hd'] at hx'
  -- the kept sides: rises and falls
  have hkept : ∑ d ∈ X with d ∈ K', g d = 2 * (R'.fallSides τ x).card +
      ∑ d ∈ T, (w d - 2 * dn d) := by
    have h0 := R'.sum_sides_eq x b
    rw [← sum_filter_add_sum_filter_not X (· ∈ K'),
      ← sum_filter_add_sum_filter_not X (· ∈ K') (f := fun d => b (Γ.before (Γ.edge d)))] at h0
    have hsplit : ∀ f : GraphDart V m → ℤ, (∀ d, d ∉ K → d ∈ X → f d = 0) →
        ∑ d ∈ X with d ∉ K', f d = ∑ d ∈ T, f d := fun f hf => by
      refine (sum_subset (fun d hd => ?_) fun d hd hd' => ?_).symm
      · simp only [hT, mem_filter] at hd ⊢; tauto
      · simp only [hT, mem_filter] at hd hd'
        exact hf d (fun hdK => hd' ⟨hd.1, hdK, hd.2⟩) hd.1
    have hrem : ∑ d ∈ X with d ∉ K', b (Γ.after d) -
        ∑ d ∈ X with d ∉ K', b (Γ.before (Γ.edge d)) = ∑ d ∈ T, (w d - 2 * dn d) := by
      have hperm : ∑ d ∈ X with d ∉ K', b (Γ.before (Γ.edge d)) =
          ∑ d ∈ X with d ∉ K', b (Γ.before d) := by
        refine sum_equiv Γ.edgePerm (fun d => ?_) fun d _ => rfl
        simp only [X, mem_filter, mem_univ, true_and, edgePerm_apply, R'.mem_edge]
        constructor <;> rintro ⟨hx', hd'⟩ <;> refine ⟨?_, hd'⟩
        · rwa [R'.region_after_edge hd']
        · rwa [R'.region_after_edge hd'] at hx'
      rw [hperm, ← sum_sub_distrib]
      have hpt : ∀ d, b (Γ.after d) - b (Γ.before d) = w d - 2 * dn d := fun d => by
        simp only [b, w, dn]
        by_cases hs : Switches τ d.2
        · rw [Γ.value_after_of_switches hs, value_before_of_switches hs]
          cases τ d.2 <;> simp [hs]
        · simp [not_not.1 ((Γ.switches_iff τ d).not.1 hs), hs]
      simp only [hpt]
      exact hsplit _ fun d hd _ => by simp [w, dn, hoff d hd]
    have hfall : ((R'.fallSides τ x).card : ℤ) = ∑ d ∈ X with d ∈ K',
        (if Γ.value τ (Γ.after d) = true ∧ Γ.value τ (Γ.before (Γ.edge d)) = false
          then (1 : ℤ) else 0) := by
      rw [sum_boole]
      congr 1
      refine congrArg card ?_
      ext d
      simp only [Regions.fallSides, X, mem_filter, mem_univ, true_and]
      tauto
    have hpt : ∀ d, g d + (b (Γ.after d) - b (Γ.before (Γ.edge d))) =
        2 * if Γ.value τ (Γ.after d) = true ∧ Γ.value τ (Γ.before (Γ.edge d)) = false
          then (1 : ℤ) else 0 := fun d => by
      have hbool : ∀ a c : Bool, (if a ≠ c then (1 : ℤ) else 0) +
          ((if a = true then (1 : ℤ) else 0) - if c = true then 1 else 0) =
            2 * if a = true ∧ c = false then (1 : ℤ) else 0 := by decide
      simp only [g, b, SideSwitches]
      convert hbool (Γ.value τ (Γ.after d)) (Γ.value τ (Γ.before (Γ.edge d)))
      congr
    rw [hfall, mul_sum, ← sum_congr rfl fun d _ => hpt d, sum_add_distrib, sum_sub_distrib]
    linarith
  -- the removed edges
  have hremoved : ∑ d ∈ T, g d + ∑ d ∈ T, w d ≤ T.card + (R'.badEnds τ x).card := by
    have h2 : ∑ d ∈ T, (g d + g (Γ.edge d) + w d + w (Γ.edge d)) ≤
        ∑ d ∈ T, (2 + 2 * bd d) := sum_le_sum fun d _ => by
      have := Γ.edge_count τ d
      have h0 : (0 : ℤ) ≤ if Γ.Flat τ d then 1 else 0 := by split_ifs <;> simp
      simp only [g, w, bd]
      linarith
    simp only [sum_add_distrib, hTinv g, hTinv w, ← mul_sum, sum_const, nsmul_eq_mul] at h2
    have h3 : ∑ d ∈ T, bd d ≤ (R'.badEnds τ x).card := by
      rw [sum_boole]
      refine Int.ofNat_le.2 (card_le_card fun d hd => ?_)
      simp only [hT, X, mem_filter, mem_univ, true_and] at hd
      simp only [Regions.badEnds, mem_filter, mem_univ, true_and]
      exact ⟨hd.1.2.2, hd.1.1, hd.2⟩
    linarith
  have hdown : ((R'.downEnds τ x).card : ℤ) = ∑ d ∈ T, dn d := by
    rw [sum_boole]
    congr 1
    refine congrArg card ?_
    ext d
    simp only [Regions.downEnds, hT, X, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨⟨h.2.1, by_contra fun hn => hoff d hn h.2.2.1, h.1⟩, h.2.2⟩,
      fun h => ⟨h.1.2.2, h.1.1, h.2⟩⟩
  have htotal : ∑ y with π y = x, ((R.switchSides (Γ.value τ) y).card : ℤ) =
      ∑ d ∈ X with d ∈ K', g d + ∑ d ∈ T, g d := by
    have hX : ∀ d, d ∈ X ↔ π (R.region (Γ.after d)) = x := fun d => by simp [X, ← hπ]
    rw [← sum_union (disjoint_left.2 fun d hd hd' => by
        simp only [hT, mem_filter] at hd hd'; exact hd'.2.2 hd.2),
      ← sum_fiberwise_of_maps_to (t := {y | π y = x}) (g := fun d => R.region (Γ.after d))
        (fun d hd => by
          simp only [hT, hX, mem_union, mem_filter, mem_univ, true_and] at hd ⊢
          tauto)]
    refine sum_congr rfl fun y hy => ?_
    rw [sum_boole, Regions.switchSides]
    congr 1
    refine congrArg card ?_
    ext d
    simp only [mem_filter, mem_univ, true_and] at hy
    simp only [hT, hX, mem_union, mem_filter]
    by_cases hd : d ∈ K'
    · have := hK'K hd; grind
    · grind
  have hcard : (({d ∈ K | d ∉ K' ∧ π (R.region (Γ.after d)) = x} : Finset _).card : ℤ) =
      T.card := by
    congr 1
    refine congrArg card ?_
    ext d
    simp [hT, X, ← hπ, and_comm, and_assoc]
  rw [hcard, hx] at he
  rw [sum_sub_distrib, ← mul_sum] at hkept
  have hle : ∑ y with π y = x, ((R.switchSides (Γ.value τ) y).card : ℤ) <
      ∑ y with π y = x, 2 * R.euler y := by
    rw [← mul_sum, htotal]
    have hk : 2 * ((R'.fallSides τ x).card : ℤ) + (R'.badEnds τ x).card ≤
        2 * (R'.downEnds τ x).card := mod_cast hkey
    linarith
  obtain ⟨y, -, hlt⟩ := exists_lt_of_sum_lt hle
  exact ⟨y, hlt⟩

/-- **Failure passes to fewer labels.** If, in every region left by the edges at fewer labels
which is uniform for a new type, twice the falling sides and the bad removed ends are at most
twice the removed down switches, then the new type fails there when the old one fails. -/
theorem Fails.lift (h : Γ.Fails G τ S) (hS : S' ⊆ S) (hσ : ∀ i, Switches σ i → i ∈ S')
    (key : ∀ R' : Γ.Regions (Γ.touching S') G, ∀ x, R'.Uniform σ x →
      2 * (R'.fallSides τ x).card + (R'.badEnds τ x).card ≤ 2 * (R'.downEnds τ x).card) :
    Γ.Fails G σ S' := by
  obtain ⟨hsw, R, hR⟩ := h
  obtain ⟨R', π, hπ, heuler⟩ := R.exists_coarsening (Γ.touching_mono hS) Γ.edge_mem_touching
  refine ⟨hσ, R', fun x hx => ?_⟩
  have hoff : ∀ d : GraphDart V m, d ∉ Γ.touching S → ¬ Switches τ d.2 := fun d hd hs =>
    hd (Γ.mem_touching.2 (.inl (hsw _ hs)))
  obtain ⟨y, hy⟩ := exists_switchSides_lt R R' hπ (heuler x) (Γ.touching_mono hS) hoff hx.1
    (key R' x hx)
  exact hR y (R.uniform_of_index_pos hoff hy)

end LabelledGraph

end Canon
