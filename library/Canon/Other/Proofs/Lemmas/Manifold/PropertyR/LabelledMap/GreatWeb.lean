import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Logic.Relation
import Mathlib.Order.Minimal
import Mathlib.Tactic.LinearCombination

/-!
# A great web contains a Scharlemann cycle

A web is a set of vertices of one sign with fewer exits than there are labels. It is great when
the vertices outside it lie in one region of the sphere cut along its edges. Some label then has
no exit, so following that label gives a cycle with only vertices of the web on one side. A least
set of faces bounded in this way, by edges leaving by one label, with connected outside, is a face
bounded by a Scharlemann cycle.

Of the sphere only two things are used: the face of each corner, and that every simple cycle
separates the faces.

## Main definitions

* `Canon.LabelledGraph.CyclesSeparate`: every simple cycle separates the faces.
* `Canon.LabelledGraph.Cross`: two faces on the two sides of an edge.

## Main results

* `Canon.LabelledGraph.exists_scharlemann_cycle_of_inner`,
  `Canon.LabelledGraph.exists_scharlemann_cycle`
-/

open Function Relation Set

namespace Canon

namespace LabelledGraph

variable {V : Type*} {m : ℕ} (Γ : LabelledGraph V m) {G : Type*} (reg : GraphDart V m → G)

/-- Every simple cycle separates the faces into two sides, which switch exactly across its
edges. -/
def CyclesSeparate : Prop :=
  ∀ (p : ℕ) [NeZero p] (d : ZMod p → GraphDart V m), Injective (fun i => (d i).1) →
    (∀ i, (Γ.edge (d i)).1 = (d (i + 1)).1) → (∀ i, Γ.edge (d i) ≠ d (i + 1)) →
      ∃ h : G → Bool, ∀ e, h (reg (Γ.after e)) ≠ h (reg (Γ.before e)) ↔
        ∃ i, e = d i ∨ e = Γ.edge (d i)

/-- Two faces on the two sides of one of the given edges. -/
def Cross (A : Set (GraphDart V m)) (a b : G) : Prop :=
  ∃ d ∈ A, (a = reg (Γ.after d) ∧ b = reg (Γ.before d)) ∨
    (a = reg (Γ.before d) ∧ b = reg (Γ.after d))

/-- The corner of an endpoint on the side of the increasing or of the decreasing labels. -/
private def corner (β : Bool) (d : GraphDart V m) : GraphDart V m :=
  (d.1, if β then d.2 else d.2 - 1)

@[simp] private theorem corner_fst (β : Bool) (d : GraphDart V m) : (corner β d).1 = d.1 := rfl

private theorem corner_true (d : GraphDart V m) : corner true d = d := rfl

private theorem after_eq (d : GraphDart V m) : Γ.after d = corner (Γ.sign d.1) d := rfl

private theorem before_eq (d : GraphDart V m) : Γ.before d = corner (!Γ.sign d.1) d := by
  cases h : Γ.sign d.1 <;> simp [before, corner, h]

/-- The faces on the two sides of an edge, seen from one endpoint. -/
private theorem cross_iff {A : Set (GraphDart V m)} {a b : G} :
    Γ.Cross reg A a b ↔ ∃ d ∈ A, ∃ β, a = reg (corner β d) ∧ b = reg (corner (!β) d) := by
  refine exists_congr fun d => and_congr_right fun _ => ?_
  rw [after_eq, before_eq, Bool.exists_bool]
  cases Γ.sign d.1 <;> simp [or_comm]

private theorem ne_iff {h : G → Bool} (d : GraphDart V m) :
    h (reg (Γ.after d)) ≠ h (reg (Γ.before d)) ↔
      h (reg (corner true d)) ≠ h (reg (corner false d)) := by
  rw [after_eq, before_eq]
  cases Γ.sign d.1 <;> simp [ne_comm]

variable {Γ reg}

section Sides

variable (hreg : ∀ d, reg (Γ.after d) = reg (Γ.before (Γ.edge d)))
include hreg

/-- Each side of an edge is seen from both endpoints. -/
private theorem exists_corner_edge (β : Bool) (d : GraphDart V m) :
    ∃ β', reg (corner β' (Γ.edge d)) = reg (corner β d) := by
  have h₁ := hreg d
  have h₂ := hreg (Γ.edge d)
  rw [after_eq, before_eq] at h₁ h₂
  rw [Γ.edge_edge] at h₂
  by_cases h : β = Γ.sign d.1
  · exact ⟨_, h ▸ h₁.symm⟩
  · rw [Bool.eq_not_of_ne h]
    exact ⟨_, h₂⟩

/-- An edge between vertices of one sign reverses the order of the labels. -/
private theorem corner_edge {d : GraphDart V m} (hd : Γ.sign d.1 = Γ.sign (Γ.edge d).1)
    (β : Bool) : reg (corner (!β) (Γ.edge d)) = reg (corner β d) := by
  have h₁ := hreg d
  have h₂ := hreg (Γ.edge d)
  rw [after_eq, before_eq] at h₁ h₂
  rw [Γ.edge_edge] at h₂
  rw [← hd] at h₁ h₂
  cases β <;> cases hs : Γ.sign d.1 <;> simp only [hs, Bool.not_true, Bool.not_false] at h₁ h₂ ⊢
  exacts [h₁.symm, h₂, h₂, h₁.symm]

end Sides

/-- Around a circle a property which passes to the next point is constant. -/
private theorem iff_of_step {k : ℕ} [NeZero k] {f : ZMod k → Prop} (h : ∀ i, f i → f (i + 1))
    (i j : ZMod k) : f i ↔ f j := by
  have key : ∀ i j, f i → f j := fun i j hi => by
    have : ∀ n : ℕ, f (i + n) := fun n => by
      induction n with
      | zero => simpa using hi
      | succ n ih => simpa [add_assoc] using h _ ih
    simpa using this (j - i).val
  exact ⟨key i j, key j i⟩

/-- A vertex with corners inside and outside a set has a switch in each direction. -/
private theorem exists_switch [NeZero m] (P : GraphDart V m → Prop) {v : V} {i j : ZMod m}
    (hi : P (v, i)) (hj : ¬ P (v, j)) (β : Bool) :
    ∃ k, P (corner β (v, k)) ∧ ¬ P (corner (!β) (v, k)) := by
  by_contra hn
  push Not at hn
  cases β with
  | true =>
    have := iff_of_step (f := fun k => ¬ P (v, k)) (fun k hk h' => hk ?_) j i
    · exact this.1 hj hi
    · simpa [corner] using hn (k + 1) (by simpa [corner] using h')
  | false =>
    have := iff_of_step (f := fun k => P (v, k)) (fun k hk => ?_) i j
    · exact hj (this.1 hi)
    · simpa [corner] using hn (k + 1) (by simpa [corner] using hk)

/-- The labels leading round inside a web make a cycle. -/
private theorem exists_cycle [Finite V] {L U : Set V}
    (hsign : ∀ v ∈ L, ∀ w ∈ L, Γ.sign v = Γ.sign w) (hUL : U ⊆ L) (hU : U.Nonempty) (z : ZMod m)
    (hz : ∀ v ∈ U, (Γ.edge (v, z)).1 ∈ U) :
    ∃ (p : ℕ) (_ : NeZero p) (d : ZMod p → GraphDart V m), Injective (fun i => (d i).1) ∧
      (∀ i, (Γ.edge (d i)).1 = (d (i + 1)).1) ∧ (∀ i, Γ.edge (d i) ≠ d (i + 1)) ∧
      ∀ i, (d i).1 ∈ U ∧ (d i).2 = z := by
  obtain ⟨v₀, hv₀⟩ := hU
  let φ : U → U := fun v => ⟨_, hz v v.2⟩
  obtain ⟨a, b, hab, heq⟩ : ∃ a b : ℕ, a < b ∧ φ^[a] ⟨v₀, hv₀⟩ = φ^[b] ⟨v₀, hv₀⟩ := by
    obtain ⟨a, b, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ => φ^[k] ⟨v₀, hv₀⟩
    rcases lt_or_gt_of_ne hne with h | h
    exacts [⟨a, b, h, heq⟩, ⟨b, a, h, heq.symm⟩]
  set v := φ^[a] ⟨v₀, hv₀⟩
  have hper : IsPeriodicPt φ (b - a) v := by
    show φ^[b - a] v = v
    rw [← iterate_add_apply, Nat.sub_add_cancel hab.le, ← heq]
  have : NeZero (minimalPeriod φ v) := ⟨(hper.minimalPeriod_pos (Nat.sub_pos_of_lt hab)).ne'⟩
  have hnext : ∀ i : ZMod (minimalPeriod φ v), φ^[(i + 1).val] v = φ (φ^[i.val] v) := fun i => by
    rw [← iterate_succ_apply' φ, ← iterate_mod_minimalPeriod_eq (n := i.val + 1),
      ← ZMod.val_natCast]
    simp
  refine ⟨minimalPeriod φ v, inferInstance, fun i => ((φ^[i.val] v).1, z), fun i j h => ?_,
    fun i => (congrArg Subtype.val (hnext i)).symm, fun i h => ?_, fun i => ⟨(φ^[i.val] v).2, rfl⟩⟩
  · exact ZMod.val_injective _ (iterate_injOn_Iio_minimalPeriod (ZMod.val_lt i) (ZMod.val_lt j)
      (Subtype.ext h))
  · have h₁ : (Γ.edge ((φ^[i.val] v).1, z)).1 ∈ L := hUL (hz _ (φ^[i.val] v).2)
    have := Γ.parity_rule ((φ^[i.val] v).1, z)
    rw [hsign _ (hUL (φ^[i.val] v).2) _ h₁, congrArg Prod.snd h] at this
    exact this rfl

/-- Along a cycle of a web which leaves by one label the two sides do not change over. -/
private theorem side_eq (hreg : ∀ d, reg (Γ.after d) = reg (Γ.before (Γ.edge d))) [NeZero m]
    {p : ℕ} [NeZero p] {d : ZMod p → GraphDart V m} (hinj : Injective fun i => (d i).1)
    (hnext : ∀ i, (Γ.edge (d i)).1 = (d (i + 1)).1)
    (hd : ∀ i, Γ.sign (d i).1 = Γ.sign (Γ.edge (d i)).1) {h : G → Bool}
    (hh : ∀ e, h (reg (Γ.after e)) ≠ h (reg (Γ.before e)) ↔ ∃ i, e = d i ∨ e = Γ.edge (d i))
    (i j : ZMod p) : h (reg (d i)) = h (reg (d j)) := by
  have step : ∀ i, h (reg (d i)) = h (reg (d (i + 1))) := fun i => by
    by_contra hne
    have h₁ : h (reg (corner true (d (i + 1)))) ≠ h (reg (corner false (d (i + 1)))) :=
      (ne_iff Γ reg _).1 ((hh _).2 ⟨i + 1, .inl rfl⟩)
    have h₂ : h (reg (corner true (Γ.edge (d i)))) ≠ h (reg (corner false (Γ.edge (d i)))) :=
      (ne_iff Γ reg _).1 ((hh _).2 ⟨i, .inr rfl⟩)
    have h₃ := corner_edge hreg (hd i) true
    simp only [Bool.not_true, corner_true] at h₃ h₁
    set w := (d (i + 1)).1
    -- both switches at the vertex would go one way
    obtain ⟨k, hk, hk'⟩ := exists_switch (fun c => h (reg c) = !h (reg (d (i + 1))))
      (v := w) (i := (d (i + 1)).2 - 1) (j := (d (i + 1)).2)
      (Bool.eq_not_of_ne h₁.symm) (by simp [w]) true
    rw [Bool.not_true] at hk'
    obtain ⟨l, hl | hl⟩ := (hh (w, k)).1 ((ne_iff Γ reg _).2 fun e => hk' (e ▸ hk))
    · obtain rfl : i + 1 = l :=
        hinj (show w = (d l).1 from (congrArg Prod.fst hl :))
      rw [corner_true, hl] at hk
      exact (Bool.eq_not_self _).1 hk
    · obtain rfl : i = l := add_right_cancel
        (hinj (show w = _ from (congrArg Prod.fst hl).trans (hnext l)))
      rw [hl] at hk
      rw [← h₃] at hne
      exact h₂ (hk.trans (Bool.eq_not_of_ne hne).symm)
  have := iff_of_step (f := fun k => h (reg (d k)) = h (reg (d i)))
    (fun k hk => (step k).symm.trans hk) i j
  exact (this.1 rfl).symm

/-- The faces inside: every vertex there is in the web, the boundary leaves by one label, and the
outside is connected. -/
private structure IsPocket (Γ : LabelledGraph V m) (reg : GraphDart V m → G) (L : Set V) (r₀ : G)
    (S : Set G) : Prop where
  seed : r₀ ∉ S
  exists_corner : ∃ c, reg c ∈ S
  mem_of_reg : ∀ c, reg c ∈ S → c.1 ∈ L
  exists_label : ∃ x β, ∀ e, reg (corner β e) ∈ S → reg (corner (!β) e) ∉ S → e.2 = x
  connected : ∀ r ∉ S,
    ReflTransGen (Γ.Cross reg {e | reg (Γ.after e) ∉ S ∧ reg (Γ.before e) ∉ S}) r₀ r

variable {L : Set V} {r₀ : G}

/-- A cycle of a web with all other vertices on one side encloses a pocket, whose boundary lies
on the cycle. -/
private theorem isPocket_of_cycle [NeZero m] (hsep : Γ.CyclesSeparate reg)
    (hreg : ∀ d, reg (Γ.after d) = reg (Γ.before (Γ.edge d)))
    (hsign : ∀ v ∈ L, ∀ w ∈ L, Γ.sign v = Γ.sign w) {p : ℕ} [NeZero p]
    {d : ZMod p → GraphDart V m} (hinj : Injective fun i => (d i).1)
    (hnext : ∀ i, (Γ.edge (d i)).1 = (d (i + 1)).1) (hne : ∀ i, Γ.edge (d i) ≠ d (i + 1))
    {z : ZMod m} (hd : ∀ i, (d i).1 ∈ L ∧ (d i).2 = z)
    (hout : ∀ c : GraphDart V m, c.1 ∉ L →
      ReflTransGen (Γ.Cross reg {e | ¬ ∃ i, e = d i ∨ e = Γ.edge (d i)}) r₀ (reg c)) :
    ∃ S, Γ.IsPocket reg L r₀ S ∧
      (∀ r ∈ S, ¬ ReflTransGen (Γ.Cross reg {e | ¬ ∃ i, e = d i ∨ e = Γ.edge (d i)}) r₀ r) ∧
      ∀ e β, reg (corner β e) ∈ S → reg (corner (!β) e) ∉ S →
        ∃ i, e = d i ∨ e = Γ.edge (d i) := by
  obtain ⟨h, hh⟩ := hsep p d hinj hnext hne
  set R := Γ.Cross reg {e | ¬ ∃ i, e = d i ∨ e = Γ.edge (d i)} with hR
  have hd' : ∀ i, Γ.sign (d i).1 = Γ.sign (Γ.edge (d i)).1 := fun i =>
    hsign _ (hd i).1 _ (hnext i ▸ (hd (i + 1)).1)
  have hconst : ∀ r, ReflTransGen R r₀ r → h r = h r₀ := fun r hr => by
    induction hr with
    | refl => rfl
    | tail _ hs ih =>
      obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hs
      · exact (not_not.1 fun hc => he ((hh e).1 (Ne.symm hc))).trans ih
      · exact (not_not.1 fun hc => he ((hh e).1 hc)).trans ih
  have hcorner : ∀ i, ∀ β, h (reg (corner β (d i))) = h r₀ →
      h (reg (corner (!β) (d i))) ≠ h r₀ := fun i β hβ hβ' => by
    have := (ne_iff Γ reg _).1 ((hh (d i)).2 ⟨i, .inl rfl⟩)
    cases β <;> simp_all
  -- the side of the cycle which looks inside
  obtain ⟨δ, hδ⟩ : ∃ δ, ∀ i, h (reg (corner δ (d i))) ≠ h r₀ := by
    by_cases h0 : h (reg (d 0)) = h r₀
    · exact ⟨false, fun i => hcorner i true ((side_eq hreg hinj hnext hd' hh i 0).trans h0)⟩
    · exact ⟨true, fun i => (side_eq hreg hinj hnext hd' hh i 0).symm ▸ h0⟩
  have hcut : ∀ e β, ¬ ReflTransGen R r₀ (reg (corner β e)) →
      ReflTransGen R r₀ (reg (corner (!β) e)) → ∃ i, e = d i ∨ e = Γ.edge (d i) := by
    intro e β hβ hβ'
    by_contra he
    exact hβ (hβ'.tail ((cross_iff Γ reg).2 ⟨e, he, !β, rfl, by rw [Bool.not_not]⟩))
  refine ⟨{r | ¬ ReflTransGen R r₀ r},
    ⟨not_not.2 ReflTransGen.refl, ⟨corner δ (d 0), fun hr => hδ 0 (hconst _ hr)⟩,
      fun c hc => not_not.1 fun hL => hc (hout c hL), ⟨z, δ, fun e he he' => ?_⟩, fun r hr => ?_⟩,
    fun r hr => hr, fun e β he he' => hcut e β he (not_not.1 he')⟩
  · obtain ⟨i, rfl | rfl⟩ := hcut e δ he (not_not.1 he')
    · exact (hd i).2
    · have := hconst _ (not_not.1 he')
      rw [corner_edge hreg (hd' i)] at this
      exact absurd this (hδ i)
  · have hr' : ReflTransGen R r₀ r := not_not.1 hr
    clear hr
    induction hr' with
    | refl => rfl
    | tail hb hs ih =>
      refine ih.tail ?_
      obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hs
      · exact ⟨e, ⟨not_not.2 hb, not_not.2 (hb.tail ⟨e, he, .inl ⟨rfl, rfl⟩⟩)⟩, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨e, ⟨not_not.2 (hb.tail ⟨e, he, .inr ⟨rfl, rfl⟩⟩), not_not.2 hb⟩, .inr ⟨rfl, rfl⟩⟩

/-- An edge with both sides outside a pocket is not on a cycle inside it. -/
private theorem not_mem_of_outside (hreg : ∀ d, reg (Γ.after d) = reg (Γ.before (Γ.edge d)))
    {S : Set G} {p : ℕ} {d : ZMod p → GraphDart V m}
    (hd : ∀ i, ∃ γ, reg (corner γ (d i)) ∈ S) :
    {e | reg (Γ.after e) ∉ S ∧ reg (Γ.before e) ∉ S} ⊆
      {e | ¬ ∃ i, e = d i ∨ e = Γ.edge (d i)} := by
  rintro e ⟨he, he'⟩ ⟨i, hi⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, reg (corner γ e) ∈ S := by
    obtain ⟨γ, hγ⟩ := hd i
    rcases hi with rfl | rfl
    · exact ⟨γ, hγ⟩
    · obtain ⟨γ', h⟩ := exists_corner_edge hreg γ (d i)
      exact ⟨γ', h.symm ▸ hγ⟩
  rw [after_eq] at he
  rw [before_eq] at he'
  revert he he'
  cases γ <;> cases Γ.sign e.1 <;> simp [hγ]

/-- The boundary of a least pocket has one corner at each vertex, and so it bounds a face. -/
private theorem IsPocket.exists_scharlemann_cycle [Finite V] [NeZero m]
    (hsep : Γ.CyclesSeparate reg) (hreg : ∀ d, reg (Γ.after d) = reg (Γ.before (Γ.edge d)))
    (hconn : ∀ c, ReflTransGen (Γ.Cross reg univ) r₀ (reg c))
    (hsign : ∀ v ∈ L, ∀ w ∈ L, Γ.sign v = Γ.sign w) {S : Set G}
    (hS : Minimal (Γ.IsPocket reg L r₀) S) :
    ∃ (p : ℕ) (_ : NeZero p) (v : ZMod p → V) (i : ZMod m), Injective v ∧ (∀ k, v k ∈ L) ∧
      (∀ k, Γ.edge (v k, i + 1) = (v (k + 1), i)) ∧
      ∀ c, reg c = reg (v 0, i) ↔ ∃ k, c = (v k, i) := by
  obtain ⟨x, β, hx⟩ := hS.prop.exists_label
  -- the next label inside
  set z : ZMod m := if β then x + 1 else x - 1 with hz
  have hzx : ∀ v : V, corner (!β) (v, z) = corner β (v, x) := fun v => by
    cases β <;> simp [corner, hz]
  have hbx : ∀ {v i j}, reg (v, i) ∈ S → reg (v, j) ∉ S →
      reg (corner β (v, x)) ∈ S ∧ reg (corner (!β) (v, x)) ∉ S := by
    intro v i j hi hj
    obtain ⟨k, hk, hk'⟩ := exists_switch (fun c => reg c ∈ S) hi hj β
    obtain rfl : k = x := hx (v, k) hk hk'
    exact ⟨hk, hk'⟩
  have hLd : ∀ e γ, reg (corner γ e) ∈ S → Γ.sign e.1 = Γ.sign (Γ.edge e).1 := fun e γ he => by
    obtain ⟨γ', hγ'⟩ := exists_corner_edge hreg γ e
    exact hsign _ (hS.prop.mem_of_reg _ he) _
      (hS.prop.mem_of_reg (corner γ' (Γ.edge e)) (hγ'.symm ▸ he))
  -- a cycle inside carries the whole boundary
  have hcut : ∀ (p : ℕ) [NeZero p] (d : ZMod p → GraphDart V m), Injective (fun i => (d i).1) →
      (∀ i, (Γ.edge (d i)).1 = (d (i + 1)).1) → (∀ i, Γ.edge (d i) ≠ d (i + 1)) →
      (∀ i, reg (corner (!β) (d i)) ∈ S ∧ (d i).2 = z) →
      ∀ e γ, reg (corner γ e) ∈ S → reg (corner (!γ) e) ∉ S →
        ∃ i, e = d i ∨ e = Γ.edge (d i) := by
    intro p _ d hinj hnext hne hd
    have hmono : ∀ r ∉ S,
        ReflTransGen (Γ.Cross reg {e | ¬ ∃ i, e = d i ∨ e = Γ.edge (d i)}) r₀ r := fun r hr =>
      have hle : Γ.Cross reg {e | reg (Γ.after e) ∉ S ∧ reg (Γ.before e) ∉ S} ≤
          Γ.Cross reg {e | ¬ ∃ i, e = d i ∨ e = Γ.edge (d i)} := fun a b ⟨e, he, hab⟩ =>
        ⟨e, not_mem_of_outside hreg (fun i => ⟨_, (hd i).1⟩) he, hab⟩
      ReflTransGen.mono hle _ _ (hS.prop.connected r hr)
    obtain ⟨S', hS', hT, hb⟩ := isPocket_of_cycle hsep hreg hsign hinj hnext hne
      (fun i => ⟨hS.prop.mem_of_reg (corner (!β) (d i)) (hd i).1, (hd i).2⟩)
      (fun c hc => hmono _ fun h => hc (hS.prop.mem_of_reg c h))
    obtain rfl : S' = S :=
      hS.eq_of_le hS' fun r hr => not_not.1 fun hn => hT r hr (hmono r hn)
    exact hb
  set U := {v | ∃ i, reg (v, i) ∈ S}
  have hUL : U ⊆ L := fun v ⟨_, hi⟩ => hS.prop.mem_of_reg _ hi
  have hUz : ∀ v ∈ U, reg (corner (!β) (v, z)) ∈ S := fun v ⟨i, hi⟩ => by
    by_cases hall : ∀ j, reg (v, j) ∈ S
    · exact hall _
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      exact hzx v ▸ (hbx hi hj).1
  have hUedge : ∀ v ∈ U, (Γ.edge (v, z)).1 ∈ U := fun v hv => by
    refine ⟨(corner β (Γ.edge (v, z))).2, ?_⟩
    show reg (corner β (Γ.edge (v, z))) ∈ S
    rw [← Bool.not_not β, corner_edge hreg (hLd _ _ (hUz v hv)) (!β)]
    exact hUz v hv
  obtain ⟨p, hp, d, hinj, hnext, hne, hd⟩ := exists_cycle hsign hUL
    (let ⟨c, hc⟩ := hS.prop.exists_corner; ⟨c.1, c.2, hc⟩) z hUedge
  have hdz : ∀ i, d i = ((d i).1, z) := fun i => Prod.ext rfl (hd i).2
  have hdS : ∀ i, reg (corner (!β) (d i)) ∈ S ∧ (d i).2 = z := fun i =>
    ⟨(hdz i).symm ▸ hUz _ (hd i).1, (hd i).2⟩
  -- at a vertex on the boundary the cycle runs in by the label and out by the next one
  have hboth : ∀ {v i j}, reg (v, i) ∈ S → reg (v, j) ∉ S → ∃ k, (d k).1 = v ∧
      ∀ e γ, reg (corner γ e) ∈ S → reg (corner (!γ) e) ∉ S → e.1 = v → e.2 = x ∨ e.2 = z := by
    intro v i j hi hj
    obtain ⟨h₁, h₂⟩ := hbx hi hj
    obtain ⟨k, hk | hk⟩ := hcut p d hinj hnext hne hdS (v, x) β h₁ h₂
    · have hxz : x = z := (congrArg Prod.snd hk).trans (hd k).2
      have := hzx v
      rw [← hxz] at this
      exact absurd (this.symm ▸ h₁) h₂
    refine ⟨k + 1, ((congrArg Prod.fst hk).trans (hnext k)).symm, fun e γ he he' hev => ?_⟩
    obtain ⟨l, hl | hl⟩ := hcut p d hinj hnext hne hdS e γ he he'
    · exact .inr (hl ▸ (hd l).2)
    · obtain rfl : l = k := add_right_cancel (hinj ((hnext l).symm.trans
        (((congrArg Prod.fst hl).symm.trans hev).trans
          ((congrArg Prod.fst hk).trans (hnext k)))))
      exact .inl (congrArg Prod.snd (hl.trans hk.symm))
  have hA : ∀ e, reg (corner (!β) e) ∈ S → reg (corner β e) ∉ S → e.2 = z := fun e he he' => by
    obtain ⟨k, -, hk⟩ := hboth (i := (corner (!β) e).2) (j := (corner β e).2) he he'
    refine (hk e (!β) he (by rwa [Bool.not_not]) rfl).resolve_left fun hex => he' ?_
    exact (Prod.ext rfl hex : e = (e.1, x)) ▸
      (hbx (v := e.1) (i := (corner (!β) e).2) (j := (corner β e).2) he he').1
  have hone : ∀ {v i j}, reg (v, i) ∈ S → reg (v, j) ∉ S → (v, i) = corner β (v, x) := by
    intro v i j hi hj
    by_contra hne
    obtain ⟨k, ⟨hk, hk₁⟩, hk₂⟩ := exists_switch
      (fun c => reg c ∈ S ∧ c ≠ corner β (v, x)) (v := v) (i := i) (j := (corner β (v, x)).2)
      ⟨hi, hne⟩ (fun h => h.2 rfl) β
    by_cases hk' : reg (corner (!β) (v, k)) ∈ S
    · have heq : corner (!β) (v, k) = corner (!β) (v, z) :=
        (not_not.1 fun h => hk₂ ⟨hk', h⟩).trans (hzx v).symm
      obtain rfl : k = z := by
        have := congrArg Prod.snd heq
        cases β <;> simpa [corner] using this
      obtain ⟨l, hl, hl'⟩ := exists_switch (fun c => reg c ∈ S) hi hj (!β)
      rw [Bool.not_not] at hl'
      obtain rfl : l = z := hA (v, l) hl hl'
      exact hl' hk
    · exact hk₁ (hx (v, k) hk hk' ▸ rfl)
  -- so there is no vertex inside
  have hinner : ∀ v, ∃ j, reg (v, j) ∉ S := by
    intro v
    by_contra hv
    push Not at hv
    set U' := {w | ∀ j, reg (w, j) ∈ S}
    have hU'L : U' ⊆ L := fun w hw => hS.prop.mem_of_reg (w, 0) (hw 0)
    have hU' : ∀ w ∈ U', (Γ.edge (w, z)).1 ∈ U' := by
      intro w hw j
      by_contra hj
      have hmem : ∀ γ, reg (corner γ (Γ.edge (w, z))) ∈ S := fun γ => by
        rw [← Bool.not_not γ, corner_edge hreg (hLd (w, z) true (hw _)) (!γ)]
        exact hw _
      have heq := (hone (i := (corner true (Γ.edge (w, z))).2) (hmem true) hj).trans
        (hone (i := (corner false (Γ.edge (w, z))).2) (hmem false) hj).symm
      have : Subsingleton (ZMod m) :=
        subsingleton_of_zero_eq_one (by
          have h := congrArg Prod.snd heq
          simp only [corner, if_true, Bool.false_eq_true, if_false] at h
          linear_combination -1 * h)
      exact hj (Subsingleton.elim (corner true (Γ.edge (w, z))).2 j ▸ hmem true)
    obtain ⟨q, hq, d', hinj', hnext', hne', hd'⟩ := exists_cycle hsign hU'L ⟨v, hv⟩ z hU'
    have hnoswitch : ∀ e, reg (Γ.after e) ∈ S ↔ reg (Γ.before e) ∈ S := by
      have hall : ∀ γ e, reg (corner γ e) ∈ S → reg (corner (!γ) e) ∈ S := by
        intro γ e he
        by_contra he'
        obtain ⟨i, rfl | rfl⟩ :=
          hcut q d' hinj' hnext' hne' (fun i => ⟨(hd' i).1 _, (hd' i).2⟩) e γ he he'
        · exact he' ((hd' i).1 _)
        · exact he' ((hnext' i ▸ (hd' (i + 1)).1 :) _)
      intro e
      rw [after_eq, before_eq]
      exact ⟨hall _ e, fun h => by simpa using hall _ e h⟩
    refine hS.prop.seed ?_
    have hrev : ∀ r, ReflTransGen (Γ.Cross reg univ) r₀ r → r ∈ S → r₀ ∈ S := fun r hr => by
      induction hr with
      | refl => exact id
      | tail _ hs ih =>
        obtain ⟨e, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hs
        · exact fun h => ih ((hnoswitch e).2 h)
        · exact fun h => ih ((hnoswitch e).1 h)
    exact hrev _ (hconn (v, 0)) (hv 0)
  -- the ends of the boundary edges
  have hlast : ∀ i, Γ.edge (d i) = ((d (i + 1)).1, x) := fun i => by
    have hin : reg (corner β (Γ.edge (d i))) ∈ S := by
      rw [← Bool.not_not β, corner_edge hreg (hLd _ _ (hdS i).1) (!β)]
      exact (hdS i).1
    obtain ⟨j, hj⟩ := hinner (Γ.edge (d i)).1
    have := congrArg Prod.snd (hone (i := (corner β (Γ.edge (d i))).2) hin hj)
    refine Prod.ext (hnext i) ?_
    cases β <;> simpa [corner] using this
  have hside : ∀ i j, reg (corner β ((d i).1, x)) = reg (corner β ((d j).1, x)) := by
    have step : ∀ i, reg (corner β ((d (i + 1)).1, x)) = reg (corner β ((d i).1, x)) := fun i => by
      rw [← hlast i, ← Bool.not_not β, corner_edge hreg (hLd _ _ (hdS i).1) (!β), Bool.not_not,
        ← hzx, ← hdz i]
    exact fun i j => ((iff_of_step (f := fun k => reg (corner β ((d k).1, x)) =
      reg (corner β ((d i).1, x))) (fun k hk => (step k).trans hk) i j).1 rfl).symm
  -- every corner of that face is on the cycle
  have hface : ∀ c, reg c = reg (corner β ((d 0).1, x)) → ∃ i, c = corner β ((d i).1, x) := by
    rintro ⟨w, j⟩ hc
    have hy : reg (corner β ((d 0).1, x)) ∈ S := hzx _ ▸ hUz _ (hd 0).1
    obtain ⟨j', hj'⟩ := hinner w
    obtain ⟨k, rfl, -⟩ := hboth (hc.symm ▸ hy) hj'
    exact ⟨k, hone (hc.symm ▸ hy) hj'⟩
  cases β with
  | true =>
    refine ⟨p, hp, fun k => (d k).1, x, hinj, fun k => hUL (hd k).1, fun k => ?_,
      fun c => ⟨hface c, ?_⟩⟩
    · rw [← hlast k]
      exact congrArg Γ.edge (hdz k).symm
    · rintro ⟨k, rfl⟩
      exact hside k 0
  | false =>
    refine ⟨p, hp, fun k => (d (-k)).1, x - 1, hinj.comp neg_injective,
      fun k => hUL (hd (-k)).1, fun k => ?_, fun c => ?_⟩
    · rw [sub_add_cancel, show ((d (-k)).1, x) = Γ.edge (d (-(k + 1))) from
        (by rw [hlast, show -(k + 1) + 1 = -k by ring]), Γ.edge_edge]
      exact hdz _
    · simp only [neg_zero]
      constructor
      · intro hc
        obtain ⟨k, hk⟩ := hface c hc
        exact ⟨-k, by simpa [corner] using hk⟩
      · rintro ⟨k, rfl⟩
        exact hside (-k) 0

open scoped Classical in
/-- **A great web contains a Scharlemann cycle.** Let the faces be separated by every simple cycle
and connected across the edges, and let some edges between vertices of one sign, the inner ones,
leave fewer endpoints at these vertices than there are labels, such that the other vertices lie in
one class of faces under crossing the other edges. Then a face is bounded by a cycle of edges that
run from one label to the next one, at these vertices. -/
theorem exists_scharlemann_cycle_of_inner [Finite V] [Finite G] [NeZero m]
    (hsep : Γ.CyclesSeparate reg) (hreg : ∀ d, reg (Γ.after d) = reg (Γ.before (Γ.edge d)))
    (hconn : ∀ c c', ReflTransGen (Γ.Cross reg univ) (reg c) (reg c'))
    (hL : L.Nonempty) (hsign : ∀ v ∈ L, ∀ w ∈ L, Γ.sign v = Γ.sign w)
    {A : Set (GraphDart V m)} (hA : ∀ d ∈ A, Γ.edge d ∈ A) (hAL : ∀ d ∈ A, d.1 ∈ L)
    (hexit : {d : GraphDart V m | d.1 ∈ L ∧ d ∉ A}.ncard < m)
    (hgreat : ∀ c c' : GraphDart V m, c.1 ∉ L → c'.1 ∉ L →
      ReflTransGen (Γ.Cross reg Aᶜ) (reg c) (reg c')) :
    ∃ (p : ℕ) (_ : NeZero p) (v : ZMod p → V) (i : ZMod m), Injective v ∧ (∀ k, v k ∈ L) ∧
      (∀ k, Γ.edge (v k, i + 1) = (v (k + 1), i)) ∧
      ∀ c, reg c = reg (v 0, i) ↔ ∃ k, c = (v k, i) := by
  obtain ⟨z, hz⟩ : ∃ z : ZMod m, ∀ v ∈ L, (v, z) ∈ A := by
    by_contra hno
    push Not at hno
    choose f hfL hf using hno
    have := Set.ncard_le_ncard_of_injOn (s := univ) (fun z => (f z, z))
      (t := {d : GraphDart V m | d.1 ∈ L ∧ d ∉ A}) (fun z _ => ⟨hfL z, hf z⟩)
      (fun _ _ _ _ h => congrArg Prod.snd h)
    rw [Set.ncard_univ, Nat.card_zmod] at this
    omega
  obtain ⟨v₀, hv₀⟩ := hL
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : GraphDart V m, ∀ c : GraphDart V m, c.1 ∉ L → c₀.1 ∉ L := by
    by_cases h : ∃ c : GraphDart V m, c.1 ∉ L
    · exact ⟨h.choose, fun _ _ => h.choose_spec⟩
    · exact ⟨(v₀, 0), fun c hc => absurd ⟨c, hc⟩ h⟩
  obtain ⟨p, hp, d, hinj, hnext, hne, hd⟩ := exists_cycle hsign subset_rfl ⟨v₀, hv₀⟩ z
    fun v hv => hAL _ (hA _ (hz v hv))
  have hle : Γ.Cross reg Aᶜ ≤
      Γ.Cross reg {e | ¬ ∃ i, e = d i ∨ e = Γ.edge (d i)} := fun a b ⟨e, he, hab⟩ =>
    ⟨e, fun ⟨i, hi⟩ => by
      have h₁ : d i ∈ A := by
        have := hz _ (hd i).1
        rwa [show ((d i).1, z) = d i from Prod.ext rfl (hd i).2.symm] at this
      rcases hi with rfl | rfl
      exacts [he h₁, he (hA _ h₁)],
      hab⟩
  obtain ⟨S, hS, -⟩ := isPocket_of_cycle (r₀ := reg c₀) hsep hreg hsign hinj hnext hne hd
    fun c hc => ReflTransGen.mono hle _ _ (hgreat c₀ c (hc₀ c hc) hc)
  obtain ⟨S', hS'⟩ := exists_minimal_of_wellFoundedLT (Γ.IsPocket reg L (reg c₀)) ⟨S, hS⟩
  exact IsPocket.exists_scharlemann_cycle hsep hreg (hconn c₀) hsign hS'

/-- A web whose inner edges are all the edges within it. -/
theorem exists_scharlemann_cycle [Finite V] [Finite G] [NeZero m]
    (hsep : Γ.CyclesSeparate reg) (hreg : ∀ d, reg (Γ.after d) = reg (Γ.before (Γ.edge d)))
    (hconn : ∀ c c', ReflTransGen (Γ.Cross reg univ) (reg c) (reg c'))
    (hL : L.Nonempty) (hsign : ∀ v ∈ L, ∀ w ∈ L, Γ.sign v = Γ.sign w)
    (hexit : {d : GraphDart V m | d.1 ∈ L ∧ (Γ.edge d).1 ∉ L}.ncard < m)
    (hgreat : ∀ c c' : GraphDart V m, c.1 ∉ L → c'.1 ∉ L →
      ReflTransGen (Γ.Cross reg {e | e.1 ∉ L ∨ (Γ.edge e).1 ∉ L}) (reg c) (reg c')) :
    ∃ (p : ℕ) (_ : NeZero p) (v : ZMod p → V) (i : ZMod m), Injective v ∧ (∀ k, v k ∈ L) ∧
      (∀ k, Γ.edge (v k, i + 1) = (v (k + 1), i)) ∧
      ∀ c, reg c = reg (v 0, i) ↔ ∃ k, c = (v k, i) := by
  refine exists_scharlemann_cycle_of_inner hsep hreg hconn hL hsign
    (A := {e | e.1 ∈ L ∧ (Γ.edge e).1 ∈ L}) (fun d hd => ⟨hd.2, ?_⟩) (fun d hd => hd.1)
    (lt_of_le_of_lt (ncard_le_ncard ?_) hexit) fun c c' hc hc' => ?_
  · rw [Γ.edge_edge]; exact hd.1
  · exact fun d hd => ⟨hd.1, fun h => hd.2 ⟨hd.1, h⟩⟩
  · have := hgreat c c' hc hc'
    simpa only [compl_def, mem_ofPred_eq, not_and_or] using this

end LabelledGraph

end Canon
