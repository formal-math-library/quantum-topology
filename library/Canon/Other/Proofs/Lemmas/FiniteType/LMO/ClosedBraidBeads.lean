import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Labels
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Renumber
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.StrandBeads
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.FramedInvariance
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ClosedBraidSeries

/-!
# The series of a closed braid on any numbering of its circles

The series of a closed braid is stated on the circles of the model, each starting at a chosen
position. With the circles numbered and started in any other way its class under `ι_n` is that of
the same glued series with the same powers of the correction by the hump and framing factors.

## Main results

* `Canon.FiniteType.LMO.bijective_closedBraidCircle_comp`
* `Canon.FiniteType.LMO.iotaSeries_closedBraidSeries`
* `Canon.FiniteType.LMO.glueCircle_eq_humpInverse_deframe`
-/

noncomputable section

open Function

namespace Canon.FiniteType.LMO

open _root_.Canon.FiniteType.Gluing CupTree Kontsevich Kontsevich.ClosedBraid

variable {n k N : ℕ} {w : BraidWord n} {x : Fin k → Fin n}

/-- The pieces of a circle lie at the positions of its orbit. -/
theorem mem_closureGluing_iff {π : Equiv.Perm (Fin n)} (c : Fin k) (q : Fin n) :
    (leftStrand q, false) ∈ closureGluing π x c ↔ π.SameCycle (x c) q := by
  constructor
  · intro h
    simp only [closureGluing, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, Bool.false_eq_true, and_false, and_true] at h
    obtain ⟨j, -, hj⟩ := h
    exact ⟨j, by rw [zpow_natCast]; exact (Fin.castAdd_injective n n hj).symm⟩
  · intro h
    obtain ⟨j, hj⟩ := h.exists_nat_pow_eq
    rw [closureGluing, List.mem_flatMap]
    refine ⟨j % minimalPeriod π (x c), List.mem_range.2 (Nat.mod_lt _
      (minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts _))), ?_⟩
    rw [← Equiv.Perm.iterate_eq_pow, iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hj]
    exact List.mem_cons_self

/-- The starts of the circles of a gluing of the closure meet every circle once. -/
theorem bijective_closedBraidCircle_comp
    (hp : IsGluing (closureGluing (BraidWord.track w).perm x)) :
    Bijective (closedBraidCircle w ∘ x) := by
  refine ⟨fun c d h => ?_, fun a => ?_⟩
  · have h' : (BraidWord.track w).perm.SameCycle (x c) (x d) :=
      Equiv.Perm.sameCycle_inv.2 ((closedBraidCircle_eq_iff w _ _).1 h)
    exact hp.eq_of_mem ((mem_closureGluing_iff c (x d)).2 h')
      ((mem_closureGluing_iff d (x d)).2 (Equiv.Perm.SameCycle.refl _ _))
  · obtain ⟨c, hc⟩ : ∃ c, leftStrand (startPos w a) ∈
        (closureGluing (BraidWord.track w).perm x c).map Prod.fst := by
      by_contra hne
      simp only [not_exists] at hne
      simpa [List.count_eq_zero.2 (hne _)] using hp (leftStrand (startPos w a))
    obtain ⟨⟨s, b⟩, hm, rfl : s = _⟩ := List.mem_map.1 hc
    obtain rfl : b = false := by
      simp only [closureGluing, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hm
      obtain ⟨j, -, ⟨-, hb⟩ | ⟨h, -⟩⟩ := hm
      · exact hb
      · exact absurd h (by simp [leftStrand, rightStrand, Fin.ext_iff]; omega)
    refine ⟨c, Eq.trans ?_ (closedBraidCircle_startPos w a)⟩
    exact (closedBraidCircle_eq_iff w _ _).2
      (Equiv.Perm.sameCycle_inv.1 ((mem_closureGluing_iff c _).1 hm))

/-- A circle started at another position of its orbit. -/
theorem closureGluing_isRotated_of_sameCycle {π : Equiv.Perm (Fin n)} {l : ℕ} {y : Fin l → Fin n}
    {c : Fin k} {d : Fin l} (h : π.SameCycle (x c) (y d)) :
    minimalPeriod π (y d) = minimalPeriod π (x c) ∧
      closureGluing π y d ~r closureGluing π x c := by
  obtain ⟨j, hj⟩ := h.exists_nat_pow_eq
  have hx : x c ∈ periodicPts π := π.injective.mem_periodicPts _
  have hj' : π^[j] (x c) = y d := by rw [Equiv.Perm.iterate_eq_pow]; exact hj
  refine ⟨hj' ▸ minimalPeriod_apply_iterate hx j, ?_⟩
  have h₁ := periodicOrbit_apply_iterate_eq hx j
  rw [hj', periodicOrbit, periodicOrbit, Cycle.coe_eq_coe] at h₁
  have h₂ := isRotated_flatMap h₁ fun s => [(leftStrand s, false), (rightStrand s, true)]
  simpa only [closureGluing, List.flatMap_map, Equiv.Perm.iterate_eq_pow] using h₂

/-- The class under `ι_n` of the series of a closed braid, read on the circles that start at
given positions. -/
theorem iotaSeries_closedBraidSeries
    (hp : IsGluing (closureGluing (BraidWord.track w).perm x))
        (z : Fin (ClosedBraid.numCircles w) → ℤ) :
    iotaSeries N (closedBraidSeries w z) =
      iotaSeries N ((List.finRange k).foldr
        (fun c => CircleChordSeries.connectSumAt (.inl c)
          (humpInverse.deframe ^ (minimalPeriod (BraidWord.track w).perm (x c) + 1) *
            framingFactor (z (closedBraidCircle w (x c)) -
              closedBraidSelfWrithe w (closedBraidCircle w (x c)))))
        fun d => FramedChordSpace.glue hp
          (ChordSeries.component ℂ (n + n) d (braidValue kzAssociator w))) := by
  let e : Fin k ≃ Fin (ClosedBraid.numCircles w) :=
      Equiv.ofBijective _ (bijective_closedBraidCircle_comp hp)
  have hrot : ∀ c, minimalPeriod (BraidWord.track w).perm (startPos w (e c)) =
        minimalPeriod (BraidWord.track w).perm (x c) ∧
      closureGluing (BraidWord.track w).perm (startPos w) (e c) ~r
        closureGluing (BraidWord.track w).perm x c := fun c => by
    refine closureGluing_isRotated_of_sameCycle (Equiv.Perm.sameCycle_inv.2
      ((closedBraidCircle_eq_iff w _ _).1 ?_))
    rw [closedBraidCircle_startPos]
    rfl
  refine Eq.trans ?_ (iotaSeries_mapCircles e _)
  refine congrArg _ (Eq.symm ?_)
  refine (foldr_finRange_rename e
    (A := ∀ m, FramedChordSpace ℂ (Skeleton.circles k) m)
    (B := ∀ m, FramedChordSpace ℂ (Skeleton.circles (ClosedBraid.numCircles w)) m)
    (φ := fun Y d => FramedChordSpace.mapCircles e (Y d)) _
    (fun c => CircleChordSeries.connectSumAt (.inl c)
      (humpInverse.deframe ^ (turns w c + 1) *
        framingFactor (z c - closedBraidSelfWrithe w c)))
    (fun c Y => ?_) (fun a b hab W => CircleChordSeries.connectSumAt_comm
      (X := Skeleton.circles _) (by simpa using Ne.symm hab) _ _ W) _).trans ?_
  · rw [CircleChordSeries.mapCircles_connectSumAt e c, turns, (hrot c).1]
    rfl
  · rw [closedBraidSeries]
    refine congrArg (fun Y => List.foldr _ Y _) (funext fun d => ?_)
    exact FramedChordSpace.mapCircles_glue hp (isGluing_closureGluing w) e (fun c => (hrot c).2) _

/-- The inverse of the zigzag closes to `humpInverse`, deframed. -/
theorem glueCircle_eq_humpInverse_deframe {ν₁ : ChordSeries ℂ 1}
    (hν₁ : ν₁ * zigzagSeries kzSeries = 1) :
    ChordSeries.glueCircle (isGluing_single true) ν₁ = humpInverse.deframe := by
  obtain ⟨H, ν, hH, hν⟩ := SpatialFramedLink.exists_nu
  rw [glueCircle_eq_deframe_of_mul_zigzagSeries hH hν hν₁, eq_humpInverse hH hν]

end Canon.FiniteType.LMO

end
