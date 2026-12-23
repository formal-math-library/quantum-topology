/-
The corners of a polygon with paired sides, in cyclic order round the vertices.
-/
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Cyclic orders of corners

A polygon has two half sides at each corner `c`, the pairs `(c, e)` with `e` a truth value, and its
sides are glued in pairs by an involution `α` of the half sides.  The corners which meet at one
vertex of the surface come in a cyclic order in which glued half sides are neighbours.

## Main results

* `Published3.Links.PolygonSchemes.exists_cornerOrder`
-/

open Function Equiv.Perm

namespace Published3.Links.PolygonSchemes

variable {C : Type*} {α : C × Bool → C × Bool}

/-- The change to the other half side at the same corner. -/
def twin : Equiv.Perm (C × Bool) :=
  Involutive.toPerm (fun x => (x.1, !x.2)) fun x => Prod.ext rfl (Bool.not_not x.2)

/-- The walk round a vertex: to the glued half side, then to the other one at its corner. -/
def walk (hα : Involutive α) : Equiv.Perm (C × Bool) := twin * Involutive.toPerm α hα

variable (hα : Involutive α)

/-- The change of half sides reverses the walk. -/
theorem twin_walk_zpow (i : ℤ) (x : C × Bool) :
    twin ((walk hα ^ i) x) = (walk hα ^ (-i)) (twin x) := by
  have h1 : (twin : Equiv.Perm (C × Bool))⁻¹ = twin := rfl
  have h2 : (Involutive.toPerm α hα)⁻¹ = Involutive.toPerm α hα := rfl
  have h3 : twin * walk hα * twin⁻¹ = (walk hα)⁻¹ := by
    rw [walk, mul_inv_rev, h2, ← mul_assoc]
    nth_rw 1 [← h1]
    rw [inv_mul_cancel, one_mul]
  rw [zpow_neg, ← inv_zpow, ← h3, conj_zpow, mul_apply, mul_apply]
  exact congrArg (fun y => twin ((walk hα ^ i) y)) (twin.symm_apply_apply x).symm

/-- The walk does not come to both half sides of a corner. -/
theorem not_sameCycle_twin (hne : ∀ x, α x ≠ x) (x : C × Bool) :
    ¬SameCycle (walk hα) x (twin x) := by
  rintro ⟨i, hi⟩
  obtain ⟨j, rfl | rfl⟩ := i.even_or_odd'
  · have h := twin_walk_zpow hα j x
    rw [← hi, ← mul_apply (walk hα ^ _), ← zpow_add, show -j + 2 * j = j by ring] at h
    exact Bool.not_ne_self _ (congrArg Prod.snd h)
  · have h := twin_walk_zpow hα j x
    rw [← hi, ← mul_apply (walk hα ^ _), ← zpow_add, show -j + (2 * j + 1) = 1 + j by ring,
      zpow_add, zpow_one, mul_apply] at h
    exact hne _ (twin.injective h).symm

include hα in
/-- **Corners come in cyclic orders.**  Let `α` glue the half sides of a finite set of corners in
pairs.  Then the corners are divided into classes `cls`, and those of one class have the different
places `0, 1, …, deg - 1` on a cycle of as many rays, every corner lying between two rays, so that
glued half sides lie on the same ray.  A corner is reversed if `mirror` is true.  Corners of
one class are connected by glued half sides. -/
theorem exists_cornerOrder [Finite C] (hne : ∀ x, α x ≠ x) :
    ∃ (cls : C → C × Bool) (deg : C × Bool → ℕ) (place : C → ℕ) (mirror : C → Bool),
      (∀ c, place c < deg (cls c)) ∧
      (∀ c d, cls c = cls d → place c = place d → c = d) ∧
      (∀ c, ∀ j < deg (cls c), ∃ d, cls d = cls c ∧ place d = j) ∧
      (∀ x, cls x.1 = cls (α x).1 ∧
        (place x.1 + ((!x.2) ^^ mirror x.1).toNat) % deg (cls x.1) =
          (place (α x).1 + ((!(α x).2) ^^ mirror (α x).1).toNat) % deg (cls (α x).1)) ∧
      ∀ r : C → C → Prop, Equivalence r → (∀ x, r x.1 (α x).1) →
        ∀ c d, cls c = cls d → r c d := by
  classical
  have htw : ∀ {x y : C × Bool}, SameCycle (walk hα) x y → SameCycle (walk hα) (twin x) (twin y) :=
    fun {x y} ⟨i, hi⟩ => ⟨-i, by rw [← twin_walk_zpow, hi]⟩
  have htt : ∀ x : C × Bool, twin (twin x) = x := twin.symm_apply_apply
  let s : Setoid (C × Bool) :=
    { r := fun x y => SameCycle (walk hα) x y ∨ SameCycle (walk hα) x (twin y)
      iseqv := ⟨fun x => .inl (.refl _ x), fun {x y} h => h.imp SameCycle.symm fun h =>
          (htt y ▸ htw h).symm, fun {x y z} h h' => by
        rcases h with h | h <;> rcases h' with h' | h'
        exacts [.inl (h.trans h'), .inr (h.trans h'), .inr (h.trans (htw h')),
          .inl (h.trans (htt z ▸ htw h'))]⟩ }
  let r : C → C × Bool := fun c => (Quotient.mk s (c, false)).out
  have hr : ∀ x, SameCycle (walk hα) (r x.1) x ∨ SameCycle (walk hα) (r x.1) (twin x) :=
    fun ⟨c, e⟩ => by
      have h : SameCycle (walk hα) (r c) (c, false) ∨ SameCycle (walk hα) (r c) (c, true) :=
        Quotient.mk_out (s := s) (c, false)
      cases e
      exacts [h, h.symm]
  have hr' : ∀ {x y}, SameCycle (walk hα) x y → r x.1 = r y.1 := fun {x y} h => by
    refine congrArg Quotient.out (Quotient.sound (s := s) ?_)
    have h1 : ∀ x : C × Bool, s (x.1, false) x := fun ⟨c, e⟩ => by
      cases e
      exacts [.inl (.refl _ _), .inr (.refl _ _)]
    exact s.trans (h1 x) (s.trans (.inl h) (s.symm (h1 y)))
  let m : C → Bool := fun c => !decide (SameCycle (walk hα) (r c) (c, false))
  have hm : ∀ c, SameCycle (walk hα) (r c) (c, m c) := fun c => by
    by_cases h : SameCycle (walk hα) (r c) (c, false)
    · rwa [show m c = false by simp [m, h]]
    · rw [show m c = true by simp [m, h]]
      exact (hr (c, false)).resolve_left h
  have hu : ∀ {x}, SameCycle (walk hα) (r x.1) x → m x.1 = x.2 := fun {x} h => by
    by_contra hx
    have h1 : twin x = (x.1, m x.1) := Prod.ext rfl (Bool.eq_not.2 hx).symm
    exact not_sameCycle_twin hα hne x (h1 ▸ h.symm.trans (hm x.1))
  have hmem : ∀ x, x ∈ periodicPts (walk hα) := (walk hα).injective.mem_periodicPts
  have hex : ∀ c, ∃ i < minimalPeriod (walk hα) (r c), (walk hα)^[i] (r c) = (c, m c) := fun c => by
    obtain ⟨i, hi⟩ := (hm c).exists_nat_pow_eq
    exact ⟨i % _, Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (hmem _)), by
      rwa [iterate_mod_minimalPeriod_eq, iterate_eq_pow]⟩
  choose p hlt hp using hex
  have hpeq : ∀ {c i}, (walk hα)^[i] (r c) = (c, m c) → p c = i % minimalPeriod (walk hα) (r c) :=
    fun {c i} h => iterate_injOn_Iio_minimalPeriod (hlt c)
      (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (hmem _)))
      ((hp c).trans (h.symm.trans iterate_mod_minimalPeriod_eq.symm))
  have hstep : ∀ c, r (α (c, m c)).1 = r c ∧ m (α (c, m c)).1 = (!(α (c, m c)).2) ∧
      p (α (c, m c)).1 = (p c + 1) % minimalPeriod (walk hα) (r c) := fun c => by
    have h1 : SameCycle (walk hα) (c, m c) (twin (α (c, m c))) := ⟨1, by rw [zpow_one]; rfl⟩
    have h2 : r c = r (α (c, m c)).1 := hr' h1
    have h3 : m (α (c, m c)).1 = (!(α (c, m c)).2) :=
      hu (x := twin (α (c, m c))) (h2 ▸ (hm c).trans h1)
    refine ⟨h2.symm, h3, ?_⟩
    rw [h2]
    refine hpeq ?_
    rw [← h2, iterate_succ_apply', hp, h3]
    rfl
  have hray : ∀ x : C × Bool, m x.1 = x.2 → r x.1 = r (α x).1 ∧
      (p x.1 + ((!x.2) ^^ m x.1).toNat) % minimalPeriod (walk hα) (r x.1) =
        (p (α x).1 + ((!(α x).2) ^^ m (α x).1).toNat) % minimalPeriod (walk hα) (r (α x).1) := by
    rintro ⟨c, e⟩ h
    obtain rfl : e = m c := h.symm
    obtain ⟨h1, h2, h3⟩ := hstep c
    exact ⟨h1.symm, by simp [h1, h2, h3]⟩
  refine ⟨r, fun x => minimalPeriod (walk hα) x, p, m, hlt, fun c d h h' => ?_, fun c j hj => ?_,
    fun x => ?_, fun R hR h c d hcd => ?_⟩
  · have h1 := hp c
    rw [h, h', hp d] at h1
    exact (congrArg Prod.fst h1).symm
  · set x := (walk hα)^[j] (r c) with hx
    have h1 : SameCycle (walk hα) (r c) x := ⟨j, by rw [hx, zpow_natCast, iterate_eq_pow]⟩
    have h2 : r c = r x.1 := hr' ((hm c).symm.trans h1)
    refine ⟨x.1, h2.symm, (hpeq ?_).trans (Nat.mod_eq_of_lt (h2 ▸ hj))⟩
    rw [hu (h2 ▸ h1), ← h2]
  · by_cases hx : m x.1 = x.2
    · exact hray x hx
    · have h1 : SameCycle (walk hα) (α x) (x.1, m x.1) := ⟨1, by
        rw [zpow_one]
        exact (congrArg twin (hα x)).trans (Prod.ext rfl (Bool.eq_not.2 hx).symm)⟩
      have h2 := hray (α x) (hu ((hr' h1) ▸ (hm x.1).trans h1.symm))
      rw [hα x] at h2
      exact ⟨h2.1.symm, h2.2.symm⟩
  · have h1 : ∀ x i, R x.1 ((walk hα)^[i] x : C × Bool).1 := fun x i => by
      induction i with
      | zero => exact hR.refl _
      | succ i ih =>
        rw [iterate_succ_apply']
        exact hR.trans ih (h _)
    have h2 : ∀ c, R (r c).1 c := fun c => by
      have := h1 (r c) (p c)
      rwa [hp] at this
    exact hR.trans (hR.symm (h2 c)) (hcd ▸ h2 d)

end Published3.Links.PolygonSchemes
