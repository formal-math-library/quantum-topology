import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ComponentVisits
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.UnderPairing
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.SurgeredGroup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Longitudes read from different visits, and in commutative groups

The longitude of a component read from the next visit is the conjugate by the upper arc passed at
that visit. In a commutative group, with one label for each component, it is given by the framing
and by the numbers of passages under the other components.

## Main results

* `Canon.LinkDiagram.framedLongitude_eq_one_iff`
* `Canon.LinkDiagram.framedLongitude_eq_prod`
-/

noncomputable section

namespace Canon.LinkDiagram

open Function Finset

variable (D : LinkDiagram) {G : Type*}

theorem minimalPeriod_nextVisit_pos (v : Fin D.numCrossings × Bool) :
    0 < minimalPeriod D.nextVisit v :=
  minimalPeriod_pos_of_mem_periodicPts (D.nextVisit.injective.mem_periodicPts v)

/-- Within one period a visit does not come back. -/
theorem iterate_nextVisit_ne {v : Fin D.numCrossings × Bool} {j : ℕ} (hj : j ≠ 0)
    (hj' : j < minimalPeriod D.nextVisit v) : D.nextVisit^[j] v ≠ v :=
  not_isPeriodicPt_of_pos_of_lt_minimalPeriod hj hj'

theorem injOn_iterate_nextVisit (v : Fin D.numCrossings × Bool) :
    Set.InjOn (fun i => D.nextVisit^[i + 1] v) (range (minimalPeriod D.nextVisit v)) :=
  fun i hi j hj h => by
    simp only [iterate_succ_apply'] at h
    exact iterate_injOn_Iio_minimalPeriod (mem_range.1 hi) (mem_range.1 hj)
      (D.nextVisit.injective h)

/-- The visits met in one period are those on the component. -/
theorem image_iterate_nextVisit (v : Fin D.numCrossings × Bool) :
    (range (minimalPeriod D.nextVisit v)).image (fun i => D.nextVisit^[i + 1] v) =
      univ.filter fun w => D.componentAt w = D.componentAt v := by
  ext w
  simp only [mem_image, mem_range, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact D.componentAt_iterate_nextVisit (i + 1) v
  · intro hw
    have hw' : D.componentAt v = D.componentAt (D.nextVisit.symm w) := by
      rw [← D.componentAt_nextVisit (D.nextVisit.symm w), Equiv.apply_symm_apply, hw]
    obtain ⟨n, hn⟩ := D.exists_iterate_nextVisit hw'
    refine ⟨n % minimalPeriod D.nextVisit v, Nat.mod_lt _ (D.minimalPeriod_nextVisit_pos v), ?_⟩
    rw [iterate_succ_apply', iterate_mod_minimalPeriod_eq, hn, Equiv.apply_symm_apply]

variable {D}

section Group

variable [Group G] {g : Fin D.numCrossings × Fin 4 → G}

/-- The arc that leaves a visit is the conjugate of the one that enters by the upper arc. -/
theorem IsWirtingerLabelling.outSlot_eq_conj (hg : D.IsWirtingerLabelling g)
    (w : Fin D.numCrossings × Bool) :
    g (w.1, D.outSlot w.1 w.2) = g (w.1, 1) ^ D.longitudeExponent w *
      g (w.1, D.inSlot w.1 w.2) * (g (w.1, 1) ^ D.longitudeExponent w)⁻¹ := by
  obtain ⟨c, _ | _⟩ := w
  · cases h : D.isPositive c <;>
      simp [outSlot, inSlot, longitudeExponent, sign, h, hg.lower c]
  · cases h : D.isPositive c <;> simp [outSlot, inSlot, longitudeExponent, h, hg.upper c]

/-- The arc that enters the next visit is the one that leaves this one. -/
theorem IsWirtingerLabelling.inSlot_nextVisit (hg : D.IsWirtingerLabelling g)
    (v : Fin D.numCrossings × Bool) :
    g ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2) =
      g (v.1, D.outSlot v.1 v.2) := by
  rw [show D.nextVisit v = D.visitOfSlot (D.edge (v.1, D.outSlot v.1 v.2)) from rfl,
    D.inSlot_visitOfSlot (by rw [isOutgoing_edge, isOutgoing_outSlot]; rfl), hg.edge]

/-- The first upper arc can be split off at the right. -/
theorem upperProduct_succ_right (g : Fin D.numCrossings × Fin 4 → G)
    (v : Fin D.numCrossings × Bool) (j : ℕ) :
    D.upperProduct g v (j + 1) = D.upperProduct g (D.nextVisit v) j *
      g ((D.nextVisit v).1, 1) ^ D.longitudeExponent (D.nextVisit v) := by
  induction j with
  | zero => simp [upperProduct_succ]
  | succ j ih =>
    rw [upperProduct_succ, ih, upperProduct_succ, mul_assoc, ← iterate_succ_apply]

/-- The longitude from the next visit is conjugate to that from this one. -/
theorem framedLongitude_nextVisit (hg : D.IsWirtingerLabelling g) (f : D.Component → ℤ)
    (v : Fin D.numCrossings × Bool) :
    D.framedLongitude g f (D.nextVisit v) =
      g ((D.nextVisit v).1, 1) ^ D.longitudeExponent (D.nextVisit v) * D.framedLongitude g f v *
        (g ((D.nextVisit v).1, 1) ^ D.longitudeExponent (D.nextVisit v))⁻¹ := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (D.minimalPeriod_nextVisit_pos v).ne'
  have hm' : minimalPeriod D.nextVisit (D.nextVisit v) = m + 1 := by
    rw [minimalPeriod_apply (D.nextVisit.injective.mem_periodicPts v), hm]
  have hlast : D.nextVisit^[m + 1] (D.nextVisit v) = D.nextVisit v := by
    rw [← hm']; exact iterate_minimalPeriod
  rw [framedLongitude, framedLongitude, hm, hm', D.componentAt_nextVisit, hg.outSlot_eq_conj,
    hg.inSlot_nextVisit, upperProduct_succ_right g v m, upperProduct_succ, hlast, conj_zpow]
  group

/-- Whether the longitude is trivial does not depend on the visit from which it is read. -/
theorem framedLongitude_eq_one_iff (hg : D.IsWirtingerLabelling g) (f : D.Component → ℤ)
    {v w : Fin D.numCrossings × Bool} (h : D.componentAt v = D.componentAt w) :
    D.framedLongitude g f v = 1 ↔ D.framedLongitude g f w = 1 := by
  obtain ⟨n, rfl⟩ := D.exists_iterate_nextVisit h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ih (D.componentAt_iterate_nextVisit n v).symm, iterate_succ_apply',
      framedLongitude_nextVisit hg, mul_inv_eq_one, mul_eq_left]

end Group

section CommGroup

variable [CommGroup G]

/-- In a commutative group the upper arcs passed by a component make the powers of the labels of
the components over it, with the numbers of passages under them as exponents. -/
theorem upperProduct_minimalPeriod_eq_prod {g : Fin D.numCrossings × Fin 4 → G}
    {m : D.Component → G} (hg : ∀ x, g x = m (D.componentOf x))
    (v : Fin D.numCrossings × Bool) :
    D.upperProduct g v (minimalPeriod D.nextVisit v) =
      ∏ d, m d ^ D.underMatrix (D.componentAt v) d := by
  have hrange : ∀ j, D.upperProduct g v j =
      ∏ i ∈ range j,
        m (D.componentAt ((D.nextVisit^[i + 1] v).1, true)) ^
          D.longitudeExponent (D.nextVisit^[i + 1] v) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [upperProduct_succ, ih, prod_range_succ, hg, mul_comm, ← D.componentAt_visitOfSlot]
      rfl
  rw [hrange, ← prod_image (f := fun w => m (D.componentAt (w.1, true)) ^ D.longitudeExponent w)
    (D.injOn_iterate_nextVisit v), D.image_iterate_nextVisit v,
    ← prod_fiberwise _ (fun w => D.componentAt (w.1, true))]
  refine prod_congr rfl fun d _ => ?_
  rw [prod_congr rfl (g := fun w => m d ^ D.longitudeExponent w)
    fun w hw => by rw [(mem_filter.1 hw).2]]
  have hφ : ∀ (s : Finset (Fin D.numCrossings × Bool)) (k : Fin D.numCrossings × Bool → ℤ),
      ∏ w ∈ s, m d ^ k w = m d ^ ∑ w ∈ s, k w := fun s k => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add]
  rw [hφ, filter_filter, sum_filter, Fintype.sum_prod_type, underMatrix]
  refine congrArg _ (sum_congr rfl fun c _ => ?_)
  simp [longitudeExponent]

/-- The longitude in a commutative group. -/
theorem framedLongitude_eq_prod {g : Fin D.numCrossings × Fin 4 → G} {m : D.Component → G}
    (hg : ∀ x, g x = m (D.componentOf x)) (f : D.Component → ℤ)
    (v : Fin D.numCrossings × Bool) :
    D.framedLongitude g f v =
      m (D.componentAt v) ^ (f (D.componentAt v) - D.selfWrithe (D.componentAt v)) *
        ∏ d, m d ^ D.underMatrix (D.componentAt v) d := by
  rw [framedLongitude, upperProduct_minimalPeriod_eq_prod hg, hg, ← D.componentAt_visitOfSlot,
    visitOfSlot_outSlot]

/-- In a commutative group, when no component passes algebraically under another, the longitude
is the power of the label of the component by its framing. -/
theorem framedLongitude_eq_zpow {g : Fin D.numCrossings × Fin 4 → G} {m : D.Component → G}
    (hg : ∀ x, g x = m (D.componentOf x)) (f : D.Component → ℤ)
    (hlk : ∀ i j, i ≠ j → D.underMatrix i j = 0) (v : Fin D.numCrossings × Bool) :
    D.framedLongitude g f v = m (D.componentAt v) ^ f (D.componentAt v) := by
  rw [framedLongitude_eq_prod hg, prod_eq_single (D.componentAt v)
    (fun d _ hd => by rw [hlk _ _ hd.symm, zpow_zero]) (fun h => absurd (mem_univ _) h),
    ← zpow_add, underMatrix, selfWrithe, sum_filter, sub_add_cancel]

end CommGroup

/-- For a planar diagram vanishing linking numbers are vanishing numbers of passages under. -/
theorem underMatrix_eq_zero (hD : D.IsPlanar) {i j : D.Component}
    (h : D.doubledLinkingMatrix i j = 0) : D.underMatrix i j = 0 := by
  rw [doubledLinkingMatrix_eq_two_smul hD, Matrix.smul_apply, smul_eq_mul] at h
  linarith

end Canon.LinkDiagram
