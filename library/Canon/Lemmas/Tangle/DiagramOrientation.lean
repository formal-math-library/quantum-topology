import Canon.Tangle.PlanarDiagram
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Orientations of tangle diagrams

An oriented tangle has a direction on each of its components.  The code of an orientation of a
tangle diagram has one bit for every dart.  Here it is shown to be the same as a direction on each
component of the diagram.

## Main results

* `TangleB.PD.SameStrand`: two darts lie on one strand.
* `TangleB.PD.bijective_orientation`: an orientation is a direction on each component.
-/

namespace TangleB.PD

/-- Two fixed-point-free involutions have a common function to `Bool` whose values they exchange. -/
theorem exists_alternating {X : Type*} {a b : Equiv.Perm X} (ha : a * a = 1) (hb : b * b = 1)
    (ha' : ∀ x, a x ≠ x) (hb' : ∀ x, b x ≠ x) :
    ∃ f : X → Bool, (∀ x, f (a x) = !f x) ∧ ∀ x, f (b x) = !f x := by
  have hs : SemiconjBy a (a * b) (a * b)⁻¹ := by
    rw [SemiconjBy, mul_inv_rev, ← mul_assoc, ha, one_mul, inv_mul_cancel_right,
      inv_eq_of_mul_eq_one_left hb]
  have hm (m : ℤ) (x : X) : a (((a * b) ^ m) x) = ((a * b) ^ (-m)) (a x) := by
    have h := (hs.zpow_right m).eq
    rw [inv_zpow'] at h
    exact congrArg (· x) h
  have key (x : X) : ¬ (a * b).SameCycle x (a x) := by
    rintro ⟨n, hn⟩
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · refine ha' (((a * b) ^ m) x) ?_
      rw [hm, ← hn, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      ring
    · refine hb' (((a * b) ^ m) x) (a.injective ?_)
      rw [hm, ← hn, ← Equiv.Perm.mul_apply a b, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        ← zpow_add, ← zpow_one_add]
      congr 2
      ring
  classical
  let s := Equiv.Perm.SameCycle.setoid (a * b)
  have hq {x y : X} (h : (a * b).SameCycle x y) : (⟦a x⟧ : Quotient s) = ⟦a y⟧ := by
    obtain ⟨n, rfl⟩ := h
    exact Quotient.sound ⟨-n, (hm n x).symm⟩
  let := linearOrderOfSTO (WellOrderingRel (α := Quotient s))
  have hlt (x : X) : ((⟦a x⟧ : Quotient s) < ⟦x⟧) ↔ ¬ (⟦x⟧ : Quotient s) < ⟦a x⟧ :=
    ⟨fun h => h.asymm, fun h => (not_lt.1 h).lt_of_ne fun e => key x (Quotient.exact e.symm)⟩
  have haa (x : X) : a (a x) = x := congrArg (· x) ha
  refine ⟨fun x => decide ((⟦x⟧ : Quotient s) < ⟦a x⟧), fun x => ?_, fun x => ?_⟩
  · simp only [haa, hlt, decide_not]
  · have h₁ : (⟦a (b x)⟧ : Quotient s) = ⟦x⟧ :=
      Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)
    have h₂ : (⟦b x⟧ : Quotient s) = ⟦a x⟧ := by
      rw [← haa (b x)]
      exact hq (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)
    simp only [h₁, h₂, hlt, decide_not]

variable {a b : ℕ} (D : PD a b)

/-- The darts `d` and `d'` lie on the same strand: one is reached from the other along arcs and
across crossings. -/
def SameStrand : D.Dart → D.Dart → Prop :=
  Relation.EqvGen fun d d' => d' = D.edge d ∨ ∃ x, d = .inl x ∧ d' = .inl (D.opp x)

/-- Every diagram has a direction at each dart that makes its strands oriented. -/
theorem exists_out : ∃ f : D.Dart → Bool, (∀ d, f (D.edge d) = !f d) ∧
    ∀ x, f (.inl (D.opp x)) = !f (.inl x) := by
  have ho : ∀ x : D.Crossing × ZMod 4, D.opp (D.opp x) = x := fun x => by
    have h : ∀ y : ZMod 4, y + 2 + 2 = y := by decide
    exact Prod.ext rfl (h _)
  have ho' : ∀ x : D.Crossing × ZMod 4, D.opp x ≠ x := fun x hx => by
    have h : ∀ y : ZMod 4, y + 2 ≠ y := by decide
    exact h _ (congrArg Prod.snd hx)
  let o : D.Dart × Bool → D.Dart × Bool
    | (.inl x, i) => (.inl (D.opp x), i)
    | (.inr p, i) => (.inr p, !i)
  have hoo : Function.Involutive o := by
    rintro ⟨x | p, i⟩
    · simp [o, ho]
    · simp [o]
  obtain ⟨f, h₁, h₂⟩ := exists_alternating (a := Equiv.prodCongr D.edgePerm (Equiv.refl Bool))
    (b := hoo.toPerm) (Equiv.ext fun x => Prod.ext (D.edge_edge _) rfl) (Equiv.ext hoo)
    (fun x h => D.edge_ne _ (congrArg Prod.fst h)) (by
      rintro ⟨x | p, i⟩ h
      · exact ho' x (Sum.inl_injective (congrArg Prod.fst h))
      · exact Bool.not_ne_self i (congrArg Prod.snd h))
  exact ⟨fun d => f (d, false), fun d => h₁ (d, false), fun x => h₂ (.inl x, false)⟩

/-- **An orientation of a tangle diagram is an orientation of each component**: if `s` marks one
dart on each strand, then a direction at every marked dart and one for every closed component
without crossings are those of exactly one orientation. -/
theorem bijective_orientation {ι : Type*} {s : ι → D.Dart} (hs : ∀ d, ∃! i, D.SameStrand (s i) d) :
    Function.Bijective fun o : D.Orientation => (fun i => o.out (s i), o.loopDir) := by
  constructor
  · intro o o' h
    have h₁ (i) : o.out (s i) = o'.out (s i) := congrFun (congrArg Prod.fst h) i
    have h₂ {d d' : D.Dart} (e : D.SameStrand d d') :
        o.out d = o'.out d ↔ o.out d' = o'.out d' := by
      induction e with
      | rel d d' e =>
        obtain rfl | ⟨x, rfl, rfl⟩ := e
        · simp [o.out_edge, o'.out_edge]
        · simp [o.out_opp, o'.out_opp]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    have h₃ : o.out = o'.out := funext fun d =>
      have ⟨i, hi, _⟩ := hs d
      (h₂ hi).1 (h₁ i)
    obtain ⟨f, _, _, l⟩ := o
    obtain ⟨f', _, _, l'⟩ := o'
    obtain rfl : f = f' := h₃
    obtain rfl : l = l' := congrArg Prod.snd h
    rfl
  · rintro ⟨f, l⟩
    obtain ⟨g, hg, hg'⟩ := D.exists_out
    choose t ht ht' using hs
    have hst {d d' : D.Dart} (e : D.SameStrand d d') : t d = t d' :=
      ht' d' _ (.trans _ _ _ (ht d) e)
    refine ⟨⟨fun d => g d ^^ g (s (t d)) ^^ f (t d), fun d => ?_, fun x => ?_, l⟩,
      Prod.ext (funext fun i => ?_) rfl⟩
    · rw [← hst (.rel _ _ (.inl rfl)), hg]
      simp
    · rw [← hst (.rel _ _ (.inr ⟨x, rfl, rfl⟩)), hg']
      simp
    · have e : t (s i) = i := (ht' (s i) i (.refl _)).symm
      simp [e]

end TangleB.PD
