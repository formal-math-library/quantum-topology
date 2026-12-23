import Canon.Other.Proofs.Lemmas.FiniteType.Zigzag.Doubled
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.GluedKinks
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.KinkSeries
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.ZigzagBead
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.Junction

/-!
# Series on single strands as actions on circles

Under gluing, series on single strands placed among a series act on the circles of their strands
by connected sum with their closures, and several multiply circle by circle. An exponential of a
kink closes to a framing factor, and the inverse of the zigzag of the KZ associator to the deframed
correction by the hump.

## Main results

* `Canon.FiniteType.ChordSeries.glue_component_strand_mul_of_mem`
* `Canon.FiniteType.ChordSeries.glue_component_prod_strands_mul`
* `Canon.FiniteType.glueCircle_exp_kink`
* `Canon.FiniteType.glueCircle_eq_deframe_of_mul_zigzagSeries`
* `Canon.FiniteType.deframe_mul_glueCircle_join_kink`
-/

noncomputable section

namespace Canon.FiniteType

open Gluing StrandBlocks

variable {R : Type*} [CommRing R] {N k : ℕ} {p : Fin k → List (Fin N × Bool)}

/-- A piece of a circle can be read first. -/
theorem Gluing.exists_isRotated_cons {c : Fin k} {y : Fin N × Bool} (hy : y ∈ p c) :
    ∃ Q, p c ~r y :: Q := by
  obtain ⟨A, B, h⟩ := List.append_of_mem hy
  exact ⟨B ++ A, h ▸ List.isRotated_append⟩

namespace ChordSeries

open FramedChordSpace

variable {c : Fin k} {b : Bool} {ι : Fin 1 ↪ Fin N}

/-- A series on a strand in front of another acts on the circle of the strand. -/
theorem glue_component_strand_mul_of_mem (hp : IsGluing p) (hc : (ι 0, b) ∈ p c)
    (z : ChordSeries R 1) (x : ChordSeries R N) :
    (fun n => glue hp (component R N n (extendStrands ι z * x))) =
      CircleChordSeries.connectSumAt (.inl c) (glueCircle (isGluing_single b) z)
        fun n => glue hp (component R N n x) := by
  obtain ⟨Q, hQ⟩ := exists_isRotated_cons hc
  exact funext (glue_component_strand_mul hp hQ z x)

/-- Series on single strands in front of another act on every circle by the product of the
closures of those on its strands. -/
theorem glue_component_prod_strands_mul {β : Type*} (hp : IsGluing p) (ι : β → Fin 1 ↪ Fin N)
    (g : β → Fin k) (ε : β → Bool) (hg : ∀ s, (ι s 0, ε s) ∈ p (g s))
    (z : β → ChordSeries R 1) (L : List β) (x : ChordSeries R N) :
    (fun n => glue hp (component R N n
        ((L.map fun s => extendStrands (ι s) (z s)).prod * x))) =
      (List.finRange k).foldr (fun i => CircleChordSeries.connectSumAt (.inl i)
        ((L.filter fun s => g s = i).map fun s =>
          glueCircle (isGluing_single (ε s)) (z s)).prod)
        fun n => glue hp (component R N n x) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul, List.filter_nil]
    induction List.finRange k with
    | nil => rfl
    | cons i l ih => rw [List.foldr_cons, ← ih, CircleChordSeries.connectSumAt_one]
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [glue_component_strand_mul_of_mem hp (hg a), ih,
      CircleChordSeries.connectSumAt_foldr (X := Skeleton.circles k) (ι := Fin k)
        (fun i => Sum.inl i) Sum.inl_injective (g a) _ _ (List.nodup_finRange _)
        (List.mem_finRange _)]
    refine List.foldr_ext _ _ _ fun i _ W => ?_
    congr 1
    by_cases hi : i = g a
    · subst hi
      rw [if_pos rfl, List.filter_cons_of_pos (by simp), List.map_cons, List.prod_cons, mul_comm]
    · simp [hi, Ne.symm hi]

/-- Closing a strand turns powers into powers. -/
theorem glueCircle_single_pow (z : ChordSeries R 1) (n : ℕ) :
    glueCircle (isGluing_single true) (z ^ n) = glueCircle (isGluing_single true) z ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, DoubledZigzag.glueCircle_one]
  | succ n ih => rw [pow_succ, glueCircle_single_mul, ih, pow_succ]

end ChordSeries

open ChordSeries Kontsevich

/-- An exponential of a kink on one strand closes to the framing factor. -/
theorem glueCircle_exp_kink (w : ℤ)
    (h0 : GradedCompletion.component 0 (((w : ℂ) / 2) • singleChord (R := ℂ) (0 : Fin 1) 0) = 0) :
    glueCircle (isGluing_single true)
        (GradedCompletion.exp (((w : ℂ) / 2) • singleChord 0 0) h0) = framingFactor w := by
  refine CircleChordSeries.ext fun n => ?_
  have h := FramedChordSpace.glue_component_exp_kink_mul (p := single true)
    (c := fun _ => 0) (ε := fun _ => true)
    (fun s => by simp [single, Subsingleton.elim s 0]) (isGluing_single true) 0 w 1 n h0
  rw [mul_one, CircleChordSeries.connectSumAt_circle] at h
  rw [component_glueCircle, h,
    show CircleChordSeries.mk (fun i => FramedChordSpace.glue (isGluing_single true)
      (component ℂ 1 i 1)) = (1 : CircleChordSeries ℂ) from
    DoubledZigzag.glueCircle_one (R := ℂ) (isGluing_single true), one_mul]

section Zigzag

variable [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)}

/-- The zigzag is invertible. -/
theorem exists_mul_zigzagSeries_eq_one (hΦ : IsDrinfeldSeries Φ) :
    ∃ ν : ChordSeries R 1, ν * zigzagSeries Φ = 1 := by
  have h : IsUnit (zigzagSeries Φ : ChordSeries R 1) :=
    GradedCompletion.isUnit_of_component_zero_eq_one (component_zero_join _ (by
      rw [toChordSeries, GradedCompletion.component_map, component_zero_assoc hΦ, map_one]))
  exact ⟨_, h.val_inv_mul⟩

omit [Algebra ℚ R] in
/-- The zigzag read from either end. -/
theorem zigzagSeries_eq_join_zigzagLoop :
    zigzagSeries Φ = join zigzagLoop.isGluing_path (toChordSeries (assoc {0} {1} {2} Φ)) := by
  let ι : Fin 3 ↪ Fin 3 := ⟨![2, 1, 0], by decide⟩
  rw [zigzagSeries, show toChordSeries (assoc ({2} : Finset (Fin 3)) {1} {0} Φ) =
    extendStrands ι (toChordSeries (assoc {0} {1} {2} Φ)) from
      (DoubledZigzag.extendStrands_assoc Φ ι (by decide)).symm]
  exact join_extendStrands_of_comp isGluing_zigzagPath zigzagLoop.isGluing_path ι
    (fun c => by fin_cases c; decide) _

end Zigzag

variable {H : ∀ m, ChordSpace ℂ Skeleton.circle m} {ν : UnframedCircleSeries ℂ}
  {ν₁ : ChordSeries ℂ 1}

/-- The inverse of the zigzag closes to the deframed correction by the hump. -/
theorem glueCircle_eq_deframe_of_mul_zigzagSeries (hH : hump.IsKontsevichIntegral H)
    (hν : ν * UnframedCircleSeries.mk H = 1) (hν₁ : ν₁ * zigzagSeries kzSeries = 1) :
    glueCircle (isGluing_single true) ν₁ = ν.deframe := by
  have h := deframe_mul_glueCircle_single_join_kzZigzag hH hν
  rw [← zigzagSeries_eq_join_zigzagLoop] at h
  have h₁ := congrArg (glueCircle (isGluing_single true)) hν₁
  rw [glueCircle_single_mul, DoubledZigzag.glueCircle_one] at h₁
  exact left_inv_eq_right_inv h₁ ((mul_comm _ _).trans h)

/-- A zigzag with a crossing closes to the inverse of the correction by the hump with the
framing changed by its sign. -/
theorem deframe_mul_glueCircle_join_kink (hH : hump.IsKontsevichIntegral H)
    (hν : ν * UnframedCircleSeries.mk H = 1) {c : ℤ} (hc : c = 1 ∨ c = -1) :
    ν.deframe * glueCircle (isGluing_single true) (join isGluing_zigzagPath
        (toChordSeries (assoc {2} {0} {1} kzSeries * halfBraid {0} {2} c *
          assoc {1} {2} {0} kzSeries))) = framingFactor c := by
  obtain ⟨ν₁, hν₁⟩ := exists_mul_zigzagSeries_eq_one isDrinfeldSeries_kzSeries
  have e : algebraMap ℚ ℂ ((c : ℚ) / 2) = (c : ℂ) / 2 := by simp
  have h0 : GradedCompletion.component 0
      (algebraMap ℚ ℂ ((c : ℚ) / 2) • singleChord (R := ℂ) (0 : Fin 1) 0) = 0 := by
    simp [component_zero_singleChord]
  rw [join_kink isDrinfeldSeries_kzSeries hc h0, glueCircle_single_mul, ← mul_assoc,
    ← glueCircle_eq_deframe_of_mul_zigzagSeries hH hν hν₁, ← glueCircle_single_mul, hν₁,
    DoubledZigzag.glueCircle_one, one_mul,
    GradedCompletion.exp_congr (congrArg (· • singleChord (R := ℂ) (0 : Fin 1) 0) e) h0,
    glueCircle_exp_kink]

end Canon.FiniteType

end
