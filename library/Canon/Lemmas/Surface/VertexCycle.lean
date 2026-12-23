/-
The corners round a vertex of a pattern without boundary sides.
-/
import Canon.Lemmas.Surface.CentralLattice
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The corners round a vertex

On a pattern of triangles without boundary sides the vertices are the cycles of the permutation
of the corners that passes to the next corner round the vertex.  A product over one period of a
cycle is a product over the corners of the vertex, and, for a function of the edge at which the
corner begins, each edge occurs as often as it has ends at the vertex.

## Main results

* `Surface.mk_eq_mk_iff_sameCycle`: vertices are the cycles.
* `Surface.prod_range_cornerPerm_eq`: one period runs once through the corners of the vertex.
* `Surface.sum_corners_eq_sum_ends`, `Surface.prod_corners_eq_prod_ends`: each edge occurs with
  its number of ends.
-/

namespace Surface

open IdealRealization Function

variable {F E : Type*} {side : F → Fin 3 → E}

open scoped Classical

/-- Two corners are at one vertex exactly when they are in one cycle of the passage to the next
corner round a vertex. -/
theorem mk_eq_mk_iff_sameCycle [Finite F] (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) (a b : F × Fin 3) :
    (Quot.mk (CornerGlued side) a : Quot (CornerGlued side)) = Quot.mk _ b ↔
      (cornerPerm hs hb).SameCycle a b := by
  constructor
  · intro h
    induction Quot.eqvGen_exact h with
    | rel x y hxy =>
      have h1 := (cornerGlued_iff hs hb x y).1 hxy
      exact (h1 ▸ (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ y))).symm
    | refl x => exact Equiv.Perm.SameCycle.refl _ x
    | symm x y _ ih => exact (ih (Quot.eqvGen_sound ‹_›)).symm
    | trans x y z hxy hyz ih ih' =>
      exact (ih (Quot.eqvGen_sound hxy)).trans (ih' (Quot.eqvGen_sound hyz))
  · intro h
    obtain ⟨n, -, hn⟩ := h.exists_pow_eq'
    rw [← hn]
    clear hn h
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ih, pow_succ', Equiv.Perm.mul_apply]
      exact (Quot.sound ((cornerGlued_iff hs hb _ _).2 rfl)).symm

/-- A product over one period of the cycle of a corner is the product over the corners at its
vertex. -/
theorem prod_range_cornerPerm_eq [Fintype F] {M : Type*} [CommMonoid M] (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) (c : F × Fin 3) (g : F × Fin 3 → M) :
    ∏ i ∈ Finset.range (minimalPeriod (cornerPerm hs hb) c), g ((cornerPerm hs hb)^[i] c) =
      ∏ a with (Quot.mk (CornerGlued side) a : Quot (CornerGlued side)) = Quot.mk _ c, g a := by
  set σ := cornerPerm hs hb
  have hmem : c ∈ periodicPts σ := by
    refine mk_mem_periodicPts (orderOf_pos σ) ?_
    change σ^[orderOf σ] c = c
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  have hpos := minimalPeriod_pos_of_mem_periodicPts hmem
  refine Finset.prod_bij (fun i _ => σ^[i] c) (fun i _ => ?_) (fun i hi j hj h => ?_)
    (fun a ha => ?_) fun i _ => rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mk_eq_mk_iff_sameCycle hs hb, Equiv.Perm.iterate_eq_pow]
    exact (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ c))
  · exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (Finset.mem_range.1 hi)
      (Finset.mem_range.1 hj)).1 h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨n, -, hn⟩ := ((mk_eq_mk_iff_sameCycle hs hb c a).1 ha.symm).exists_pow_eq'
    refine ⟨n % minimalPeriod σ c, Finset.mem_range.2 (Nat.mod_lt _ hpos), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hn]

variable [Fintype F] [Fintype E] {v : Quot (CornerGlued side)} {K : E → ℤ}

/-- A sum over the corners at a vertex of a function of the edge at which the corner begins takes
each edge as many times as it has ends at the vertex. -/
theorem sum_corners_eq_sum_ends {M : Type*} [AddCommGroup M] (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) (hsur : ∀ e : E, ∃ f j, side f j = e)
    (hK : ∀ f j, K (side f j) = (if Quot.mk (CornerGlued side) (f, j) = v then 1 else 0) +
      if Quot.mk (CornerGlued side) (f, j + 1) = v then 1 else 0)
    (X : E → M) :
    ∑ a with (Quot.mk (CornerGlued side) a : Quot (CornerGlued side)) = v, X (side a.1 a.2) =
      ∑ e, K e • X e := by
  rw [Finset.sum_filter, sum_eq_sum_sum_ite_side (side := side)]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨f, j, rfl⟩ := hsur e
  rw [sum_ite_side_eq hs hb (f, j)]
  simp only [side_partner hb (f, j), mk_partner hs hb (f, j), hK f j, add_smul, ite_smul,
    one_smul, zero_smul]

/-- A product over the corners at a vertex of a function of the edge at which the corner begins
takes each edge as many times as it has ends at the vertex. -/
theorem prod_corners_eq_prod_ends {M : Type*} [CommGroup M] (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) (hsur : ∀ e : E, ∃ f j, side f j = e)
    (hK : ∀ f j, K (side f j) = (if Quot.mk (CornerGlued side) (f, j) = v then 1 else 0) +
      if Quot.mk (CornerGlued side) (f, j + 1) = v then 1 else 0)
    (X : E → M) :
    ∏ a with (Quot.mk (CornerGlued side) a : Quot (CornerGlued side)) = v, X (side a.1 a.2) =
      ∏ e, X e ^ K e := by
  apply Additive.ofMul.injective
  rw [ofMul_prod, ofMul_prod]
  simpa [ofMul_zpow] using sum_corners_eq_sum_ends hs hb hsur hK fun e => Additive.ofMul (X e)

end Surface
