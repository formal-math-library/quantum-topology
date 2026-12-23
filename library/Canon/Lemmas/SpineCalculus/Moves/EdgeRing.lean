/-
The ring of tetrahedra around an edge.
-/
import Canon.Lemmas.SpineCalculus.Moves.LinkedIsotopy
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The ring of tetrahedra around an edge

A flag is a tetrahedron with its four vertices in an order. The first two are the ends of an
edge; turning takes the flag to the tetrahedron across the side opposite the third vertex, with
the fourth vertex in the third place. Repeated turning runs once around the edge and closes up;
in a quasi-regular triangulation it meets every tetrahedron once in a period.

## Main definitions

* `SpineCalculus.EdgeStar.flagNext`: turning a flag around its edge.
* `SpineCalculus.EdgeStar.flagRev`: exchanging the last two vertices.
* `SpineCalculus.EdgeStar.flagPoint`: a point with coordinates in the order of a flag.

## Main results

* `SpineCalculus.EdgeStar.flagNext_injective`, `SpineCalculus.EdgeStar.period_pos`: the ring
  closes up.
* `SpineCalculus.EdgeStar.flagPoint_flagNext`: the gluing of consecutive flags.
* `SpineCalculus.EdgeStar.flagAt_eq_of_tet_eq`: a tetrahedron is met once in a period.
-/

open TuraevViro Equiv

noncomputable section

namespace SpineCalculus.EdgeStar

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- Turn a flag around the edge of its first two vertices. -/
def flagNext (T : GluedTetrahedra M) (φ : T.Tet × Perm (Fin 4)) : T.Tet × Perm (Fin 4) :=
  ((otherSide T (φ.1, φ.2 2)).1, sideGluing T (φ.1, φ.2 2) * φ.2 * swap 2 3)

/-- Exchange the last two vertices of a flag. -/
def flagRev (T : GluedTetrahedra M) (φ : T.Tet × Perm (Fin 4)) : T.Tet × Perm (Fin 4) :=
  (φ.1, φ.2 * swap 2 3)

/-- Exchanging twice changes nothing. -/
theorem flagRev_flagRev (φ : T.Tet × Perm (Fin 4)) : flagRev T (flagRev T φ) = φ := by
  simp [flagRev, mul_assoc]

/-- Turning, exchanging and turning again is exchanging. -/
theorem flagNext_flagRev_flagNext (φ : T.Tet × Perm (Fin 4)) :
    flagNext T (flagRev T (flagNext T φ)) = flagRev T φ := by
  have h : (flagRev T (flagNext T φ)).2 = sideGluing T (φ.1, φ.2 2) * φ.2 := by
    simp [flagRev, flagNext, mul_assoc]
  have hs : ((flagRev T (flagNext T φ)).1, (flagRev T (flagNext T φ)).2 2) =
      otherSide T (φ.1, φ.2 2) := by
    rw [h]
    exact Prod.ext rfl (sideGluing_apex T _)
  show (_, _) = (_, _)
  rw [hs, otherSide_otherSide, sideGluing_otherSide, h]
  refine Prod.ext rfl (Equiv.ext fun i => ?_)
  simp

/-- Turning can be undone. -/
theorem flagNext_injective : Function.Injective (flagNext T) := by
  intro φ ψ h
  have := congrArg (fun χ => flagRev T (flagNext T (flagRev T χ))) h
  simpa [flagNext_flagRev_flagNext, flagRev_flagRev] using this

variable (φ₀ : T.Tet × Perm (Fin 4))

/-- The flags of the ring, repeating with the period. -/
def flagAt (i : ℕ) : T.Tet × Perm (Fin 4) :=
  (flagNext T)^[i] φ₀

/-- The length of the ring. -/
def ringLength : ℕ :=
  Function.minimalPeriod (flagNext T) φ₀

/-- The ring closes up. -/
theorem period_pos : 0 < ringLength φ₀ :=
  Function.minimalPeriod_pos_of_mem_periodicPts (flagNext_injective.mem_periodicPts φ₀)

/-- The next flag of the ring. -/
theorem flagAt_succ (i : ℕ) : flagAt φ₀ (i + 1) = flagNext T (flagAt φ₀ i) :=
  Function.iterate_succ_apply' _ _ _

/-- Flags of the ring repeat exactly with the period. -/
theorem flagAt_eq_iff {i j : ℕ} : flagAt φ₀ i = flagAt φ₀ j ↔ i ≡ j [MOD ringLength φ₀] := by
  unfold flagAt ringLength Nat.ModEq
  rw [← Function.iterate_mod_minimalPeriod_eq (n := i),
    ← Function.iterate_mod_minimalPeriod_eq (n := j)]
  exact ⟨fun h => Function.iterate_injOn_Iio_minimalPeriod (Nat.mod_lt _ (period_pos φ₀))
    (Nat.mod_lt _ (period_pos φ₀)) h, fun h => by rw [h]⟩

/-- The flag before one in the ring. -/
theorem exists_flagAt_succ (i : ℕ) : ∃ j, flagAt φ₀ (j + 1) = flagAt φ₀ i := by
  refine ⟨i + (ringLength φ₀ - 1), (flagAt_eq_iff φ₀).2 ?_⟩
  rw [add_assoc, Nat.sub_add_cancel (period_pos φ₀)]
  exact Nat.add_modEq_right

variable {φ₀} (hT : T.IsQuasiRegular)

/-- The point of the tetrahedron of a flag with given coordinates in the order of the flag. -/
def flagPoint (φ : T.Tet × Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) : M :=
  tetMap hT φ.1 (renamePoint φ.2 x)

/-- The maps of flags are continuous. -/
theorem continuous_flagPoint (φ : T.Tet × Perm (Fin 4)) : Continuous (flagPoint hT φ) :=
  (continuous_tetMap hT _).comp <| continuous_induced_rng.2 <| continuous_pi fun a =>
    (continuous_apply (φ.2.symm a)).comp
      (continuous_subtype_val : Continuous fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ))

/-- A point on the side opposite the third vertex in the coordinates of the next flag. -/
theorem flagPoint_flagNext (φ : T.Tet × Perm (Fin 4)) {x : stdSimplex ℝ (Fin 4)}
    (hx : (x : Fin 4 → ℝ) 2 = 0) :
    flagPoint hT (flagNext T φ) (renamePoint (swap 2 3) x) = flagPoint hT φ x := by
  refine tetrahedronMap_sideGluing T (φ.1, φ.2 2) (simplexPoint hT φ.1 (renamePoint φ.2 x))
    (simplexPoint hT (flagNext T φ).1 (renamePoint (flagNext T φ).2 (renamePoint (swap 2 3) x)))
    ?_ (funext fun a => ?_)
  · show (x : Fin 4 → ℝ) (φ.2.symm (φ.2 2)) = 0
    rwa [Equiv.symm_apply_apply]
  · show (x : Fin 4 → ℝ) ((swap 2 3).symm ((flagNext T φ).2.symm a)) =
      (x : Fin 4 → ℝ) (φ.2.symm ((sideGluing T (φ.1, φ.2 2)).symm a))
    simp [flagNext, Equiv.Perm.mul_def]

/-- The ends of the edge are the same points in the next flag. -/
theorem cornerPoint_flagNext (φ : T.Tet × Perm (Fin 4)) {k : Fin 4} (h2 : k ≠ 2) (h3 : k ≠ 3) :
    cornerPoint hT (flagNext T φ).1 ((flagNext T φ).2 k) = cornerPoint hT φ.1 (φ.2 k) := by
  have h := flagPoint_flagNext hT φ (x := ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩)
    (Pi.single_eq_of_ne h2.symm _)
  rw [renamePoint_vertex, swap_apply_of_ne_of_ne h2 h3, flagPoint, flagPoint, renamePoint_vertex,
    renamePoint_vertex] at h
  exact h

/-- The edge is the same in the next flag. -/
theorem edgeOf_flagNext (φ : T.Tet × Perm (Fin 4)) :
    edgeOf T (flagNext T φ).1 ((flagNext T φ).2 0) ((flagNext T φ).2 1) =
      edgeOf T φ.1 (φ.2 0) (φ.2 1) := by
  obtain ⟨t, π⟩ := φ
  obtain ⟨f, h | h⟩ := exists_eq_side T (t, π 2)
  · obtain ⟨rfl, h2⟩ : (T.side (f, false)).1 = t ∧ (T.side (f, false)).2 = π 2 := by simp [← h]
    simp only [flagNext, Equiv.Perm.mul_apply, h, otherSide_first, sideGluing_first]
    simpa [swap_apply_of_ne_of_ne] using edgeOf_perm f
      (π.injective.ne (by decide : (0 : Fin 4) ≠ 1))
      (by rw [h2]; exact π.injective.ne (by decide))
      (by rw [h2]; exact π.injective.ne (by decide))
  · obtain ⟨rfl, h2⟩ : (T.side (f, true)).1 = t ∧ (T.side (f, true)).2 = π 2 := by simp [← h]
    simp only [flagNext, Equiv.Perm.mul_apply, h, otherSide_second, sideGluing_second]
    have key : ∀ k : Fin 4, k ≠ 2 → (T.perm f).symm (π k) ≠ (T.side (f, false)).2 := fun k hk e =>
      hk (π.injective (by rw [← h2, ← T.perm_apex f, ← e, Equiv.apply_symm_apply]))
    simpa [swap_apply_of_ne_of_ne] using (edgeOf_perm f
      ((T.perm f).symm.injective.ne (π.injective.ne (by decide : (0 : Fin 4) ≠ 1)))
      (key 0 (by decide)) (key 1 (by decide))).symm

variable (φ₀)

/-- All flags of the ring have the same ends. -/
theorem cornerPoint_flagAt (i : ℕ) {k : Fin 4} (h2 : k ≠ 2) (h3 : k ≠ 3) :
    cornerPoint hT (flagAt φ₀ i).1 ((flagAt φ₀ i).2 k) = cornerPoint hT φ₀.1 (φ₀.2 k) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [flagAt_succ, cornerPoint_flagNext hT _ h2 h3, ih]

/-- All flags of the ring are at the same edge. -/
theorem edgeOf_flagAt (i : ℕ) :
    edgeOf T (flagAt φ₀ i).1 ((flagAt φ₀ i).2 0) ((flagAt φ₀ i).2 1) =
      edgeOf T φ₀.1 (φ₀.2 0) (φ₀.2 1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [flagAt_succ, edgeOf_flagNext, ih]

include hT in
/-- No turning reverses a flag. -/
theorem iterate_flagNext_ne_flagRev : ∀ (m : ℕ) (φ : T.Tet × Perm (Fin 4)),
    (flagNext T)^[m] φ ≠ flagRev T φ
  | 0, φ, h => by
    have := congrArg (fun χ : T.Tet × Perm (Fin 4) => χ.2 2) h
    simp [flagRev] at this
  | 1, φ, h => otherSide_fst_ne hT (φ.1, φ.2 2)
      (congrArg Prod.fst h : (flagNext T φ).1 = (flagRev T φ).1)
  | m + 2, φ, h => by
    refine iterate_flagNext_ne_flagRev m (flagNext T φ) (flagNext_injective ?_)
    rw [flagNext_flagRev_flagNext, ← Function.iterate_succ_apply' (flagNext T),
      ← Function.iterate_succ_apply (flagNext T)]
    exact h

private theorem perm_eq_or_swap : ∀ p q : Perm (Fin 4), p 0 = q 0 → p 1 = q 1 →
    p = q ∨ p = q * swap 2 3 := by decide

include hT in
/-- A tetrahedron is met once in a period. -/
theorem flagAt_eq_of_tet_eq {i j : ℕ} (h : (flagAt φ₀ i).1 = (flagAt φ₀ j).1) :
    flagAt φ₀ i = flagAt φ₀ j := by
  have hk : ∀ k : Fin 4, k ≠ 2 → k ≠ 3 → (flagAt φ₀ i).2 k = (flagAt φ₀ j).2 k := fun k h2 h3 => by
    refine cornerPoint_injective hT (flagAt φ₀ j).1 ?_
    rw [cornerPoint_flagAt φ₀ hT j h2 h3, ← cornerPoint_flagAt φ₀ hT i h2 h3, h]
  rcases perm_eq_or_swap _ _ (hk 0 (by decide) (by decide)) (hk 1 (by decide) (by decide)) with
    e | e
  · exact Prod.ext h e
  · have hrev : flagAt φ₀ i = flagRev T (flagAt φ₀ j) := Prod.ext h e
    exfalso
    refine iterate_flagNext_ne_flagRev hT (i + (ringLength φ₀ * (j + 1) - j)) (flagAt φ₀ j) ?_
    rw [← hrev, flagAt, flagAt, ← Function.iterate_add_apply]
    refine (flagAt_eq_iff φ₀).2 ?_
    have hle : j ≤ ringLength φ₀ * (j + 1) :=
      (Nat.le_mul_of_pos_left _ (period_pos φ₀)).trans' (Nat.le_succ j)
    rw [add_assoc, Nat.sub_add_cancel hle]
    exact Nat.add_modulus_mul_modEq_iff.2 rfl

end SpineCalculus.EdgeStar

end
