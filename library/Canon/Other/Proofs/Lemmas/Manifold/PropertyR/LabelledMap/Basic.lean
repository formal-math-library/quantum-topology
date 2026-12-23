import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Labelled fat-vertex graphs on the sphere

The graph on one of two punctured spheres in a knot exterior has a signed vertex for each boundary
circle, and around each vertex the labels of the boundary circles of the other sphere, in the order
given by the sign. Only its combinatorics is kept: the pairing of the endpoints, the parity rule,
and the regions left by a set of edges with their Euler characteristics.

## Main definitions

* `Canon.LabelledGraph`: signed vertices, labels and edges obeying the parity rule.
* `Canon.LabelledGraph.Regions`: regions of the sphere left by some of the edges.

## Main results

* `Canon.LabelledGraph.Regions.exists_coarsening`: forgetting edges merges regions.
* `Canon.LabelledGraph.Regions.index_count`: the index count of a type.
-/

open Finset

namespace Canon

/-- The endpoints of the edges of a labelled graph on vertices `V`: a vertex with a label. The
same pairs serve as corners, `(v, i)` being the corner between the labels `i` and `i + 1`. -/
abbrev GraphDart (V : Type*) (m : ℕ) := V × ZMod m

/-- A graph with signed fat vertices, each carrying `m` labels in the cyclic order of its sign,
whose edges pair the endpoints and obey the parity rule. -/
structure LabelledGraph (V : Type*) (m : ℕ) where
  /-- The other end of an edge. -/
  edge : GraphDart V m → GraphDart V m
  edge_edge : ∀ d, edge (edge d) = d
  edge_ne : ∀ d, edge d ≠ d
  /-- The sign of a vertex: `true` when the labels increase counterclockwise. -/
  sign : V → Bool
  /-- The sign of a boundary circle of the other sphere. -/
  parity : ZMod m → Bool
  parity_rule : ∀ d, (sign d.1 == parity d.2) ≠ (sign (edge d).1 == parity (edge d).2)

namespace LabelledGraph

variable {V : Type*} {m : ℕ} (Γ : LabelledGraph V m)

/-- The corner which follows an endpoint counterclockwise. -/
def after : Equiv.Perm (GraphDart V m) where
  toFun d := (d.1, if Γ.sign d.1 then d.2 else d.2 - 1)
  invFun d := (d.1, if Γ.sign d.1 then d.2 else d.2 + 1)
  left_inv d := by cases h : Γ.sign d.1 <;> simp [h]
  right_inv d := by cases h : Γ.sign d.1 <;> simp [h]

/-- The corner which precedes an endpoint counterclockwise. -/
def before : Equiv.Perm (GraphDart V m) where
  toFun d := (d.1, if Γ.sign d.1 then d.2 - 1 else d.2)
  invFun d := (d.1, if Γ.sign d.1 then d.2 + 1 else d.2)
  left_inv d := by cases h : Γ.sign d.1 <;> simp [h]
  right_inv d := by cases h : Γ.sign d.1 <;> simp [h]

/-- The edge pairing as a permutation. -/
def edgePerm : Equiv.Perm (GraphDart V m) :=
  ⟨Γ.edge, Γ.edge, Γ.edge_edge, Γ.edge_edge⟩

@[simp] theorem edgePerm_apply (d : GraphDart V m) : Γ.edgePerm d = Γ.edge d := rfl

/-- The value of a type at a corner: the type of its interval, read with the sign of the
vertex. -/
def value (τ : ZMod m → Bool) (c : GraphDart V m) : Bool := Γ.sign c.1 == τ c.2

/-- A type switches at a label when the two intervals there have different values. -/
def Switches (τ : ZMod m → Bool) (i : ZMod m) : Prop := τ (i - 1) ≠ τ i

instance (τ : ZMod m → Bool) : DecidablePred (Switches τ) :=
  fun _ => inferInstanceAs (Decidable (_ ≠ _))

theorem switches_iff (τ : ZMod m → Bool) (d : GraphDart V m) :
    Switches τ d.2 ↔ Γ.value τ (Γ.after d) ≠ Γ.value τ (Γ.before d) := by
  cases hs : Γ.sign d.1 <;> cases h₁ : τ d.2 <;> cases h₂ : τ (d.2 - 1) <;>
    simp [Switches, value, after, before, hs, h₁, h₂]

/-- At a switch the following corner has the value of the type, whatever the sign of the
vertex. -/
theorem value_after_of_switches {τ : ZMod m → Bool} {d : GraphDart V m} (h : Switches τ d.2) :
    Γ.value τ (Γ.after d) = τ d.2 := by
  revert h
  cases hs : Γ.sign d.1 <;> cases h₁ : τ d.2 <;> cases h₂ : τ (d.2 - 1) <;>
    simp [Switches, value, after, hs, h₁, h₂]

/-- The side of an edge on the left of an endpoint switches when its two corners differ. -/
def SideSwitches (h : GraphDart V m → Bool) (d : GraphDart V m) : Prop :=
  h (Γ.after d) ≠ h (Γ.before (Γ.edge d))

/-- An edge is bad for a type when both its ends are switches in the same direction. -/
def Bad (τ : ZMod m → Bool) (d : GraphDart V m) : Prop :=
  Switches τ d.2 ∧ Switches τ (Γ.edge d).2 ∧ τ d.2 = τ (Γ.edge d).2

/-- An edge is flat for a type when its four corners have equal values. -/
def Flat (τ : ZMod m → Bool) (d : GraphDart V m) : Prop :=
  ¬ Switches τ d.2 ∧ ¬ Switches τ (Γ.edge d).2 ∧
    Γ.value τ (Γ.after d) = Γ.value τ (Γ.after (Γ.edge d))

open scoped Classical in
/-- The four corners of an edge: switches along its sides and at its ends number at most two,
but four for a bad edge and none for a flat one. -/
theorem edge_count (τ : ZMod m → Bool) (d : GraphDart V m) :
    (if Γ.SideSwitches (Γ.value τ) d then (1 : ℤ) else 0) +
      (if Γ.SideSwitches (Γ.value τ) (Γ.edge d) then 1 else 0) +
      (if Switches τ d.2 then 1 else 0) + (if Switches τ (Γ.edge d).2 then 1 else 0) +
      2 * (if Γ.Flat τ d then 1 else 0) ≤ 2 + 2 * (if Γ.Bad τ d then 1 else 0) := by
  have key : ∀ a b c e t u : Bool, (a ≠ b → a = t) → (e ≠ c → e = u) →
      (if a ≠ c then (1 : ℤ) else 0) + (if e ≠ b then 1 else 0) + (if a ≠ b then 1 else 0) +
        (if e ≠ c then 1 else 0) + 2 * (if ¬ a ≠ b ∧ ¬ e ≠ c ∧ a = e then 1 else 0) ≤
      2 + 2 * (if a ≠ b ∧ e ≠ c ∧ t = u then 1 else 0) := by decide
  have h1 := fun h => Γ.value_after_of_switches (τ := τ) (d := d) ((Γ.switches_iff τ d).2 h)
  have h2 := fun h => Γ.value_after_of_switches (τ := τ) (d := Γ.edge d)
    ((Γ.switches_iff τ (Γ.edge d)).2 h)
  have := key _ _ _ _ _ _ h1 h2
  simp only [SideSwitches, Flat, Bad, Γ.switches_iff, Γ.edge_edge]
  grind

variable [Fintype V] [NeZero m]

/-- The regions of the sphere left by the edges with endpoints in `K`: the region of each corner
and the Euler characteristic of each region, which is at most one, and is one only for discs,
whose corners are joined through their boundary. -/
structure Regions (K : Finset (GraphDart V m)) (G : Type*) [Fintype G] where
  /-- The region of a corner. -/
  region : GraphDart V m → G
  /-- The Euler characteristic of a region. -/
  euler : G → ℤ
  mem_edge : ∀ d, Γ.edge d ∈ K ↔ d ∈ K
  region_side : ∀ d, region (Γ.after d) = region (Γ.before (Γ.edge d))
  region_removed : ∀ d, d ∉ K → region (Γ.after d) = region (Γ.before d)
  euler_le_one : ∀ x, euler x ≤ 1
  euler_formula : 2 * (Fintype.card V : ℤ) - K.card + 2 * ∑ x, euler x = 4
  eq_of_euler_eq_one : ∀ x, euler x = 1 → ∀ h : GraphDart V m → Bool,
    (∀ d ∉ K, region (Γ.after d) = x → h (Γ.after d) = h (Γ.before d)) →
    (∀ d ∈ K, region (Γ.after d) = x → ¬ Γ.SideSwitches h d) →
      ∀ c c', region c = x → region c' = x → h c = h c'

variable {Γ} {K : Finset (GraphDart V m)} {G : Type*} [Fintype G]

namespace Regions

variable (R : Γ.Regions K G)

/-- A region is uniform for a type when it is a disc all whose corners have one value. -/
def Uniform (τ : ZMod m → Bool) (x : G) : Prop :=
  R.euler x = 1 ∧ ∀ c c', R.region c = x → R.region c' = x → Γ.value τ c = Γ.value τ c'

open scoped Classical in
/-- The kept sides of a region at which a function of the corners switches. -/
noncomputable def switchSides (h : GraphDart V m → Bool) (x : G) : Finset (GraphDart V m) :=
  {d ∈ K | R.region (Γ.after d) = x ∧ Γ.SideSwitches h d}

/-- Around each region a function of the corners switches evenly. -/
theorem even_card_switchSides {h : GraphDart V m → Bool} {x : G}
    (hh : ∀ d ∉ K, R.region (Γ.after d) = x → h (Γ.after d) = h (Γ.before d)) :
    Even (R.switchSides h x).card := by
  classical
  set Z := {c : GraphDart V m | R.region c = x ∧ h c = true} with hZ
  set A := ({d ∈ K | Γ.after d ∈ Z} : Finset _) with hA
  set B := ({d ∈ K | Γ.before (Γ.edge d) ∈ Z} : Finset _) with hB
  have hrest : ∀ d ∉ K, Γ.after d ∈ Z ↔ Γ.before d ∈ Z := fun d hd => by
    simp only [hZ, Set.mem_ofPred_eq, R.region_removed d hd]
    constructor <;> rintro ⟨hx, h1⟩ <;> refine ⟨hx, ?_⟩
    · rwa [← hh d hd ((R.region_removed d hd).trans hx)]
    · rwa [hh d hd ((R.region_removed d hd).trans hx)]
  have hcard : A.card = B.card := by
    have e1 : ({d | Γ.after d ∈ Z} : Finset _).card = ({d | Γ.before d ∈ Z} : Finset _).card :=
      (card_equiv Γ.after (t := {c | c ∈ Z}) (by simp)).trans
        (card_equiv Γ.before (t := {c | c ∈ Z}) (by simp)).symm
    rw [← card_filter_add_card_filter_not (p := (· ∈ K)),
      ← card_filter_add_card_filter_not (p := (· ∈ K)) (s := {d | Γ.before d ∈ Z})] at e1
    have e2 : ({d ∈ ({d | Γ.after d ∈ Z} : Finset _) | d ∉ K} : Finset _) =
        ({d ∈ ({d | Γ.before d ∈ Z} : Finset _) | d ∉ K} : Finset _) := by
      ext d
      simp only [mem_filter, mem_univ, true_and, and_congr_left_iff]
      exact hrest d
    have e3 : B.card = ({d ∈ ({d | Γ.before d ∈ Z} : Finset _) | d ∈ K} : Finset _).card :=
      card_equiv Γ.edgePerm (by simp [hB, and_comm, R.mem_edge])
    have e4 : A = ({d ∈ ({d | Γ.after d ∈ Z} : Finset _) | d ∈ K} : Finset _) := by
      ext d; simp [hA, and_comm]
    rw [e2] at e1
    rw [e3, e4]
    omega
  have hsw : R.switchSides h x = (A \ B) ∪ (B \ A) := by
    ext d
    rw [switchSides, mem_filter, hA, hB, mem_union, mem_sdiff, mem_sdiff, mem_filter, mem_filter,
      hZ, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← R.region_side d, SideSwitches]
    cases h (Γ.after d) <;> cases h (Γ.before (Γ.edge d)) <;> simp +contextual
  rw [hsw, card_union_of_disjoint disjoint_sdiff_sdiff, card_sdiff_comm hcard]
  exact ⟨_, rfl⟩

/-- A disc region with fewer than two switches on its boundary is uniform for the type. -/
theorem uniform_of_index_pos {τ : ZMod m → Bool} {x : G}
    (hτ : ∀ d ∉ K, ¬ Switches τ d.2)
    (h : ((R.switchSides (Γ.value τ) x).card : ℤ) < 2 * R.euler x) : R.Uniform τ x := by
  classical
  have hh : ∀ d ∉ K, R.region (Γ.after d) = x → Γ.value τ (Γ.after d) = Γ.value τ (Γ.before d) :=
    fun d hd _ => not_not.1 ((Γ.switches_iff τ d).not.1 (hτ d hd))
  obtain ⟨k, hk⟩ := R.even_card_switchSides hh
  have h1 := R.euler_le_one x
  refine ⟨by omega, R.eq_of_euler_eq_one x (by omega) _ hh fun d hd hx hs => ?_⟩
  have : d ∈ R.switchSides (Γ.value τ) x := by simp [switchSides, hd, hx, hs]
  have := card_pos.2 ⟨d, this⟩
  omega

open scoped Classical in
/-- If no region is uniform for a type, the bad edges outnumber the switches and the flat edges,
up to twice the number of vertices. -/
theorem index_count {τ : ZMod m → Bool} (hτ : ∀ d ∉ K, ¬ Switches τ d.2)
    (hno : ∀ x, ¬ R.Uniform τ x) :
    4 + ({d ∈ K | Switches τ d.2} : Finset _).card + ({d ∈ K | Γ.Flat τ d} : Finset _).card ≤
      2 * Fintype.card V + ({d ∈ K | Γ.Bad τ d} : Finset _).card := by
  set g : GraphDart V m → ℤ := fun d => if Γ.SideSwitches (Γ.value τ) d then 1 else 0
  set w : GraphDart V m → ℤ := fun d => if Switches τ d.2 then 1 else 0
  have hle : ∀ x, 2 * R.euler x ≤ (R.switchSides (Γ.value τ) x).card :=
    fun x => not_lt.1 fun h => hno x (R.uniform_of_index_pos hτ h)
  have hsum : (∑ x, ((R.switchSides (Γ.value τ) x).card : ℤ)) = ∑ d ∈ K, g d := by
    rw [← sum_fiberwise K (fun d => R.region (Γ.after d))]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_boole, switchSides, filter_filter]
  have h4 : 2 * ∑ x, R.euler x ≤ ∑ d ∈ K, g d := by
    rw [← hsum, mul_sum]
    exact sum_le_sum fun x _ => hle x
  have hinv : ∀ f : GraphDart V m → ℤ, ∑ d ∈ K, f (Γ.edge d) = ∑ d ∈ K, f d := fun f =>
    sum_equiv Γ.edgePerm (fun d => (R.mem_edge d).symm) fun d _ => rfl
  have h2 : ∑ d ∈ K, (g d + g (Γ.edge d) + w d + w (Γ.edge d) +
      2 * (if Γ.Flat τ d then 1 else 0)) ≤
      ∑ d ∈ K, (2 + 2 * (if Γ.Bad τ d then 1 else 0)) :=
    sum_le_sum fun d _ => Γ.edge_count τ d
  simp only [sum_add_distrib, hinv g, hinv w] at h2
  simp only [← mul_sum, sum_boole, sum_const, nsmul_eq_mul, w] at h2
  have he := R.euler_formula
  omega

open scoped Classical in
/-- A merged disc keeps its boundary in one piece. -/
private theorem eq_of_merge {d₀ : GraphDart V m} (hd : d₀ ∈ K) {π : G → G}
    (hπ : ∀ y, π y = if y = R.region (Γ.before d₀) then R.region (Γ.after d₀) else y)
    (hfib : ∀ x ≠ R.region (Γ.after d₀), ∀ y, π y = x → y = x ∧ y ≠ R.region (Γ.before d₀))
    (hfiba : ({y | π y = R.region (Γ.after d₀)} : Finset G) =
      {R.region (Γ.after d₀), R.region (Γ.before d₀)})
    (hfibne : ∀ x ≠ R.region (Γ.after d₀), ({y | π y = x} : Finset G) ⊆ {x}) (x : G)
    (hx : ((∑ y with π y = x, R.euler y) - if x = R.region (Γ.after d₀) then 1 else 0) = 1)
    (h : GraphDart V m → Bool) :
    (∀ d ∉ (K.erase d₀).erase (Γ.edge d₀), π (R.region (Γ.after d)) = x →
        h (Γ.after d) = h (Γ.before d)) →
      (∀ d ∈ (K.erase d₀).erase (Γ.edge d₀), π (R.region (Γ.after d)) = x →
        ¬ Γ.SideSwitches h d) →
      ∀ c c', π (R.region c) = x → π (R.region c') = x → h c = h c' := by
  set a := R.region (Γ.after d₀) with ha
  set b := R.region (Γ.before d₀) with hb
  have hb' : R.region (Γ.after (Γ.edge d₀)) = b := by rw [R.region_side, Γ.edge_edge]
  have hπa : π a = a := by by_cases h : a = b <;> simp [hπ, h]
  have hπb : π b = a := by simp [hπ]
  have hmem : ∀ d, d ∈ (K.erase d₀).erase (Γ.edge d₀) ↔ d ∈ K ∧ d ≠ d₀ ∧ d ≠ Γ.edge d₀ :=
    fun d => by simp only [mem_erase]; tauto
  intro hrem hkept c c' hc hc'
  by_cases hxa : x = a
  · subst hxa
    have hx' : R.euler a = 1 ∧ R.euler b = 1 ∧ a ≠ b := by
      by_cases hab : a = b
      · rw [hfiba] at hx
        simp [hab] at hx
        linarith [R.euler_le_one b]
      · simp only [if_true, hfiba, sum_pair hab] at hx
        exact ⟨by linarith [R.euler_le_one a, R.euler_le_one b],
          by linarith [R.euler_le_one a, R.euler_le_one b], hab⟩
    obtain ⟨h1, h2, hab⟩ := hx'
    have key : ∀ z, π z = a → R.euler z = 1 → (∀ d, R.region (Γ.after d) = z →
        d = d₀ ∨ d = Γ.edge d₀ → ∀ d', R.region (Γ.after d') = z →
          d' = d₀ ∨ d' = Γ.edge d₀ → d = d') →
        ∀ c c', R.region c = z → R.region c' = z → h c = h c' := by
      intro z hz hz1 huniq
      have hrem' : ∀ d ∉ K, R.region (Γ.after d) = z → h (Γ.after d) = h (Γ.before d) :=
        fun d hK hdz => hrem d (fun hm => hK ((hmem d).1 hm).1)
          (show π _ = a by rw [hdz, hz])
      refine R.eq_of_euler_eq_one z hz1 h hrem' fun d hK hdz hs => ?_
      have hsub : ∀ d' ∈ R.switchSides h z, d' = d₀ ∨ d' = Γ.edge d₀ := by
        intro d' hd'
        obtain ⟨hK', hdz', hs'⟩ := by simpa [switchSides] using hd'
        by_contra hn
        push Not at hn
        exact hkept d' ((hmem d').2 ⟨hK', hn⟩) (show π _ = a by rw [hdz', hz]) hs'
      have hin : ∀ d' ∈ R.switchSides h z, R.region (Γ.after d') = z := fun d' hd' =>
        (mem_filter.1 hd').2.1
      have hmd : d ∈ R.switchSides h z := by simp [switchSides, hK, hdz, hs]
      have h0 : (R.switchSides h z).card = 1 := card_eq_one.2 ⟨d, eq_singleton_iff_unique_mem.2
        ⟨hmd, fun d' hd' => huniq d' (hin d' hd') (hsub d' hd') d hdz (hsub d hmd)⟩⟩
      exact Nat.not_even_one (h0 ▸ R.even_card_switchSides hrem')
    have ka := key a hπa h1 fun d hdz hd1 d' hdz' hd2 => by
      rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl
      exacts [rfl, (hab (hdz'.symm.trans hb')).elim, (hab (hdz.symm.trans hb')).elim, rfl]
    have kb := key b hπb h2 fun d hdz hd1 d' hdz' hd2 => by
      rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl
      exacts [rfl, (hab hdz).elim, (hab hdz').elim, rfl]
    have hlink : h (Γ.after d₀) = h (Γ.before d₀) :=
      hrem d₀ (fun hm => ((hmem d₀).1 hm).2.1 rfl) (by show π _ = a; rw [← ha, hπa])
    have hall : ∀ c, π (R.region c) = a → h c = h (Γ.after d₀) := fun c hc => by
      by_cases hcb : R.region c = b
      · rw [hlink]; exact kb _ _ hcb hb.symm
      · exact ka _ _ (by simpa [hπ, hcb] using hc) ha.symm
    rw [hall c hc, hall c' hc']
  · have hx1 : R.euler x = 1 := by
      rcases subset_singleton_iff.1 (hfibne x hxa) with h | h
      · simp [hxa, h] at hx
      · simpa [hxa, h] using hx
    refine R.eq_of_euler_eq_one x hx1 h (fun d hK hdz => hrem d
      (fun hm => hK ((hmem d).1 hm).1) ?_) (fun d hK hdz => hkept d ((hmem d).2 ⟨hK, ?_, ?_⟩) ?_)
      c c' (hfib x hxa _ hc).1 (hfib x hxa _ hc').1
    · show π _ = x
      have hxb : x ≠ b := ((hfib x hxa _ hc).1 ▸ (hfib x hxa _ hc).2)
      simp [hπ, hdz, hxb]
    · exact fun h' => hxa (by rw [← hdz, h', ← ha])
    · exact fun h' => (hfib x hxa _ hc).2 ((hfib x hxa _ hc).1.trans (by rw [← hdz, h', hb']))
    · show π _ = x
      have hxb : x ≠ b := ((hfib x hxa _ hc).1 ▸ (hfib x hxa _ hc).2)
      simp [hπ, hdz, hxb]

open scoped Classical in
/-- Forgetting one edge merges the regions on its two sides. -/
private theorem exists_erase {d₀ : GraphDart V m} (hd : d₀ ∈ K) :
    ∃ (R' : Γ.Regions ((K.erase d₀).erase (Γ.edge d₀)) G) (π : G → G),
      (∀ c, R'.region c = π (R.region c)) ∧
      ∀ x, 2 * R'.euler x = 2 * (∑ y with π y = x, R.euler y) -
        ({d ∈ K | (d = d₀ ∨ d = Γ.edge d₀) ∧ π (R.region (Γ.after d)) = x} : Finset _).card := by
  set a := R.region (Γ.after d₀) with ha
  set b := R.region (Γ.before d₀) with hb
  have hb' : R.region (Γ.after (Γ.edge d₀)) = b := by rw [R.region_side, Γ.edge_edge]
  have ha' : R.region (Γ.before (Γ.edge d₀)) = a := (R.region_side d₀).symm
  set π : G → G := fun y => if y = b then a else y with hπ
  have hπa : π a = a := by by_cases h : a = b <;> simp [hπ, h]
  have hπb : π b = a := by simp [hπ]
  have hne := Γ.edge_ne d₀
  have hmem : ∀ d, d ∈ (K.erase d₀).erase (Γ.edge d₀) ↔ d ∈ K ∧ d ≠ d₀ ∧ d ≠ Γ.edge d₀ :=
    fun d => by simp only [mem_erase]; tauto
  have hfib : ∀ x ≠ a, ∀ y, π y = x → y = x ∧ y ≠ b := by
    intro x hx y hy
    by_cases h : y = b
    · exact absurd ((congrArg π h).symm.trans hy) (hπb ▸ hx.symm)
    · exact ⟨by simpa [hπ, h] using hy, h⟩
  have hfiba : ({y | π y = a} : Finset G) = {a, b} := by
    ext y
    by_cases h : y = b <;> simp [hπ, h, eq_comm]
  have hfibne : ∀ x ≠ a, ({y | π y = x} : Finset G) ⊆ {x} := fun x hx y hy => by
    simp [(hfib x hx y (by simpa using hy)).1]
  let e : G → ℤ := fun x => (∑ y with π y = x, R.euler y) - if x = a then 1 else 0
  have he1 : ∀ x, e x ≤ 1 := fun x => by
    by_cases hx : x = a
    · simp only [e, hx, if_true, hfiba]
      by_cases hab : a = b
      · simp [hab]; linarith [R.euler_le_one b]
      · rw [sum_pair hab]; linarith [R.euler_le_one a, R.euler_le_one b]
    · simp only [e, hx, if_false, sub_zero]
      rcases subset_singleton_iff.1 (hfibne x hx) with h | h <;> simp [h, R.euler_le_one]
  refine ⟨
    { region := fun c => π (R.region c)
      euler := e
      mem_edge := fun d => by
        rw [hmem, hmem, R.mem_edge]
        constructor <;> rintro ⟨h, h1, h2⟩ <;> refine ⟨h, ?_, ?_⟩ <;> intro h'
        · exact h2 (congrArg Γ.edge h')
        · exact h1 (by rw [h', Γ.edge_edge])
        · exact h2 (by rw [← h', Γ.edge_edge])
        · exact h1 (Function.LeftInverse.injective Γ.edge_edge h')
      region_side := fun d => congrArg π (R.region_side d)
      region_removed := fun d h => by
        by_cases h1 : d = d₀
        · rw [h1, ← ha, ← hb, hπa, hπb]
        by_cases h2 : d = Γ.edge d₀
        · rw [h2, hb', ha', hπa, hπb]
        · exact congrArg π (R.region_removed d fun hK => h ((hmem d).2 ⟨hK, h1, h2⟩))
      euler_le_one := he1
      euler_formula := ?_
      eq_of_euler_eq_one := ?_ }, π, fun c => rfl, ?_⟩
  · have hc : ((K.erase d₀).erase (Γ.edge d₀)).card + 2 = K.card := by
      have h2 : Γ.edge d₀ ∈ K.erase d₀ := mem_erase.2 ⟨hne, (R.mem_edge d₀).2 hd⟩
      have := card_erase_add_one h2
      have := card_erase_add_one hd
      omega
    have hs : ∑ x, e x = (∑ y, R.euler y) - 1 := by
      simp only [e, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
      rw [← sum_fiberwise (univ : Finset G) π R.euler]
    have := R.euler_formula
    rw [hs]
    omega
  · exact fun x hx h => R.eq_of_merge hd (fun y => rfl) hfib hfiba hfibne x hx h
  · intro x
    show 2 * e x = _
    have : ({d ∈ K | (d = d₀ ∨ d = Γ.edge d₀) ∧ π (R.region (Γ.after d)) = x} : Finset _) =
        if x = a then {d₀, Γ.edge d₀} else ∅ := by
      split_ifs with hx
      · ext d
        simp only [mem_filter, mem_insert, mem_singleton]
        refine ⟨fun h => h.2.1, ?_⟩
        rintro (rfl | rfl)
        · exact ⟨hd, Or.inl rfl, by rw [← ha, hπa, hx]⟩
        · exact ⟨(R.mem_edge d₀).2 hd, Or.inr rfl, by rw [hb', hπb, hx]⟩
      · refine filter_eq_empty_iff.2 fun d _ h => hx ?_
        obtain ⟨rfl | rfl, h2⟩ := h
        · rw [← h2, ← ha, hπa]
        · rw [← h2, hb', hπb]
    simp only [e, this]
    split_ifs
    · rw [card_pair hne.symm]; push_cast; ring
    · simp

open scoped Classical in
/-- Forgetting edges merges regions: the Euler characteristic of a merged region is the sum of
those of its parts, less one for each forgotten edge inside it. -/
theorem exists_coarsening {K' : Finset (GraphDart V m)} (hsub : K' ⊆ K)
    (hK' : ∀ d, Γ.edge d ∈ K' ↔ d ∈ K') :
    ∃ (R' : Γ.Regions K' G) (π : G → G), (∀ c, R'.region c = π (R.region c)) ∧
      ∀ x, 2 * R'.euler x = 2 * (∑ y with π y = x, R.euler y) -
        ({d ∈ K | d ∉ K' ∧ π (R.region (Γ.after d)) = x} : Finset _).card := by
  induction hn : K.card using Nat.strong_induction_on generalizing K with
  | _ n ih =>
  by_cases h : K = K'
  · subst h
    exact ⟨R, id, fun c => rfl, fun x => by
      have e : ({d ∈ K | d ∉ K ∧ id (R.region (Γ.after d)) = x} : Finset _) = ∅ :=
        filter_eq_empty_iff.2 fun d hd h => h.1 hd
      rw [e]
      simp [sum_filter]⟩
  obtain ⟨d₀, hd, hd'⟩ := exists_of_ssubset (hsub.ssubset_of_ne (Ne.symm h))
  have hR₁ := R.exists_erase hd
  set K₁ := (K.erase d₀).erase (Γ.edge d₀) with hK₁
  obtain ⟨R₁, π₁, hr₁, he₁⟩ := hR₁
  have hsub₁ : K' ⊆ K₁ := fun d hm => mem_erase.2 ⟨fun h => hd' ((hK' d₀).1 (h ▸ hm)),
    mem_erase.2 ⟨fun h => hd' (h ▸ hm), hsub hm⟩⟩
  obtain ⟨R₂, π₂, hr₂, he₂⟩ := ih K₁.card (hn ▸ ((card_le_card (erase_subset _ _)).trans_lt
    (card_erase_lt_of_mem hd))) R₁ hsub₁ rfl
  refine ⟨R₂, π₂ ∘ π₁, fun c => by rw [hr₂, hr₁]; rfl, fun x => ?_⟩
  rw [he₂]
  have hA : ∑ z with π₂ z = x, ∑ y with π₁ y = z, R.euler y =
      ∑ y with π₂ (π₁ y) = x, R.euler y := by
    rw [← sum_fiberwise_of_maps_to (s := {y | π₂ (π₁ y) = x}) (t := {z | π₂ z = x}) (g := π₁)
      (fun y hy => by simpa using hy)]
    refine sum_congr rfl fun z hz => ?_
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨by rw [h]; simpa using hz, h⟩, fun h => h.2⟩
  have hB : ({d ∈ K | d ∉ K' ∧ (π₂ ∘ π₁) (R.region (Γ.after d)) = x} : Finset _).card =
      ({d ∈ K₁ | d ∉ K' ∧ π₂ (R₁.region (Γ.after d)) = x} : Finset _).card +
      ∑ z with π₂ z = x,
        ({d ∈ K | (d = d₀ ∨ d = Γ.edge d₀) ∧ π₁ (R.region (Γ.after d)) = z} : Finset _).card := by
    rw [← card_biUnion, ← card_union_of_disjoint]
    · congr 1
      ext d
      simp only [hK₁, mem_filter, mem_union, mem_biUnion, mem_erase, hr₁, Function.comp_apply,
        mem_univ, true_and]
      constructor
      · rintro ⟨hK, hn', hx⟩
        by_cases h1 : d = d₀ ∨ d = Γ.edge d₀
        · exact Or.inr ⟨_, hx, hK, h1, rfl⟩
        · push Not at h1
          exact Or.inl ⟨⟨h1.2, h1.1, hK⟩, hn', hx⟩
      · rintro (⟨⟨-, -, hK⟩, hn', hx⟩ | ⟨z, hz, hK, h1, rfl⟩)
        · exact ⟨hK, hn', hx⟩
        · refine ⟨hK, ?_, hz⟩
          rcases h1 with rfl | rfl
          · exact hd'
          · exact fun hm => hd' ((hK' d₀).1 hm)
    · simp only [disjoint_left, mem_biUnion, mem_filter, hK₁, mem_erase]
      rintro d ⟨⟨h1, h2, -⟩, -⟩ ⟨z, -, -, h | h, -⟩
      exacts [h2 h, h1 h]
    · intro z _ z' _ hzz
      simp only [Function.onFun, disjoint_left, mem_filter]
      exact fun d h1 h2 => hzz (h1.2.2.symm.trans h2.2.2)
  have hC : 2 * ∑ z with π₂ z = x, R₁.euler z =
      2 * (∑ y with π₂ (π₁ y) = x, R.euler y) - ∑ z with π₂ z = x,
        ((({d ∈ K | (d = d₀ ∨ d = Γ.edge d₀) ∧ π₁ (R.region (Γ.after d)) = z} : Finset _).card :
          ℕ) : ℤ) := by
    rw [← hA, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun z _ => he₁ z
  rw [hC, hB]
  simp only [Function.comp_apply]
  push_cast
  ring

end Regions

end LabelledGraph

end Canon
