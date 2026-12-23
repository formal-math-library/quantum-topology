import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.NestedTurns
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Stabilisation
import Canon.Other.Proofs.Lemmas.FiniteType.Doubling.Strand
import Canon.Other.Proofs.Lemmas.FiniteType.DoubledZigzag.Blocks
import Canon.Other.Proofs.Lemmas.FiniteType.DoubledZigzag.Paths
import Canon.Other.Proofs.Lemmas.FiniteType.DoubledZigzag.Slide
import Canon.Other.Proofs.Lemmas.FiniteType.Zigzag.Value

/-!
# The glued values of doubled and nested zigzags

On the circle through the eight strands of a doubled zigzag, the doubled regrouping between the
nested turns and any series on the two free strands glue to two zigzags and that series on two
strands one after the other. On the circle of nested turns, the regroupings with one crossing glue
to one zigzag.

## Main definitions

* `Canon.FiniteType.DoubledZigzag.freeStrands`: the two free strands.

## Main results

* `Canon.FiniteType.DoubledZigzag.glueUnframed_two_zigzags`
* `Canon.FiniteType.DoubledZigzag.glueUnframed_doubled_regrouping`
* `Canon.FiniteType.DoubledZigzag.glueUnframed_nested_crossing`
-/

noncomputable section

namespace Canon.FiniteType.DoubledZigzag

open Gluing StrandBlocks HorizontalChordAlgebra ChordSeries

variable {R : Type*} [CommRing R] (Φ : FreeSeries R (Fin 2))

/-- The two strands outside the caps and cups. -/
def freeStrands : Fin 2 ↪ Fin 8 := ⟨![6, 7], by decide⟩

/-- The regrouping of three strands glued along the zigzag is its value. -/
theorem glueUnframed_zigzagLoop :
    glueUnframed zigzagLoop.isGluing_path (toChordSeries (assoc {0} {1} {2} Φ)) =
      zigzagValue Φ :=
  glueUnframed_toChordSeries _ _

/-- The regrouping of three strands placed on three of more. -/
theorem extendStrands_assoc {n : ℕ} (ι : Fin 3 ↪ Fin n)
    (h : ∀ a i, blockMap {ι 0} {ι 1} {ι 2} a = some i ↔ ι i = a) :
    extendStrands ι (toChordSeries (assoc {0} {1} {2} Φ)) =
      toChordSeries (assoc {ι 0} {ι 1} {ι 2} Φ) := by
  rw [extendStrands_toChordSeries ι (blockMap {ι 0} {ι 1} {ι 2}) h, assoc, assoc,
    strandMapSeries_strandMapSeries]
  refine congrArg (fun f => toChordSeries (strandMapSeries f _)) (funext fun a => ?_)
  cases blockMap {ι 0} {ι 1} {ι 2} a with
  | none => rfl
  | some i => fin_cases i <;> rfl

/-- Two zigzags side by side and the free strands. -/
theorem glueUnframed_two_zigzags (w : ChordSeries R 2) :
    glueUnframed isGluing_doublePath
        (toChordSeries (assoc {1} {2} {5} Φ * assoc {0} {3} {4} Φ) * extendStrands freeStrands w) =
      zigzagValue Φ * zigzagValue Φ * glueUnframed isGluing_concat w := by
  let ι₁ : Fin 3 ↪ Fin 8 := ⟨![0, 3, 4], by decide⟩
  let κ : Fin 5 ↪ Fin 8 := ⟨![1, 2, 5, 6, 7], by decide⟩
  let ι₂ : Fin 3 ↪ Fin 5 := ⟨![0, 1, 2], by decide⟩
  let ρ : Fin 2 ↪ Fin 5 := ⟨![3, 4], by decide⟩
  let p₂ : Fin 1 → List (Fin 5 × Bool) :=
    fun _ => [(2, true), (1, false), (0, true), (4, true), (3, true)]
  let p₅ : Fin 1 → List (Fin 5 × Bool) :=
    fun _ => [(3, true), (2, true), (1, false), (0, true), (4, true)]
  let q : Fin 1 → List (Fin 2 × Bool) := fun _ => [(1, true), (0, true)]
  have hp₂ : IsGluing p₂ := fun s => by fin_cases s <;> rfl
  have hp₅ : IsGluing p₅ := fun s => by fin_cases s <;> rfl
  have hq : IsGluing q := fun s => by fin_cases s <;> rfl
  set Z := toChordSeries (assoc ({0} : Finset (Fin 3)) {1} {2} Φ)
  have h1 : toChordSeries (assoc {0} {3} {4} Φ) = extendStrands ι₁ Z :=
    (extendStrands_assoc Φ ι₁ (by decide)).symm
  have h2 : toChordSeries (assoc {1} {2} {5} Φ) * extendStrands freeStrands w =
      extendStrands κ (extendStrands ι₂ Z * extendStrands ρ w) := by
    rw [map_mul, extendStrands_extendStrands ι₂ κ (ι₂.trans κ) fun _ => rfl,
      extendStrands_extendStrands ρ κ freeStrands (by decide)]
    exact congrArg (· * _) (extendStrands_assoc Φ (ι₂.trans κ) (by decide)).symm
  have hc : Commute (toChordSeries (assoc ({1} : Finset (Fin 8)) {2} {5} Φ))
      (toChordSeries (assoc {0} {3} {4} Φ)) := by
    rw [h1, show toChordSeries (assoc ({1} : Finset (Fin 8)) {2} {5} Φ) =
      extendStrands (ι₂.trans κ) Z from (extendStrands_assoc Φ (ι₂.trans κ) (by decide)).symm]
    exact commute_extendStrands_of_disjoint _ _ (by decide) _ _
  rw [map_mul toChordSeries, hc.eq, mul_assoc, h2, h1,
    glueUnframed_extendStrands_mul isGluing_doublePath zigzagLoop.isGluing_path hp₅ ι₁ κ
      (by decide) ⟨0, by decide⟩,
    show glueUnframed hp₅ = glueUnframed hp₂ from LinearMap.ext fun x => by
      rw [ChordSeries.glueUnframed, ChordSeries.glueUnframed, LinearMap.comp_apply,
        LinearMap.comp_apply, glueCircle_eq_of_isRotated hp₅ hp₂ ⟨1, rfl⟩],
    glueUnframed_extendStrands_mul hp₂ zigzagLoop.isGluing_path hq ι₂ ρ (by decide)
      ⟨0, by decide⟩,
    show glueUnframed hq w = glueUnframed isGluing_concat w by
      rw [ChordSeries.glueUnframed, ChordSeries.glueUnframed, LinearMap.comp_apply,
        LinearMap.comp_apply, glueCircle_eq_of_isRotated hq isGluing_concat ⟨1, rfl⟩],
    glueUnframed_zigzagLoop, mul_assoc]

/-- The regrouping of nested turns after the crossing: one zigzag. -/
theorem glueUnframed_nested_zigzag :
    glueUnframed isGluing_nestedTurnsPath (toChordSeries (assoc {3} {1} {2} Φ)) =
      zigzagValue Φ := by
  let ι : Fin 3 ↪ Fin 4 := ⟨![3, 1, 2], by decide⟩
  let κ : Fin 1 ↪ Fin 4 := ⟨![0], by decide⟩
  let L : StrandLoop 1 := ⟨[0], by decide, by decide, ![false]⟩
  rw [show toChordSeries (assoc ({3} : Finset (Fin 4)) {1} {2} Φ) =
      extendStrands ι (toChordSeries (assoc {0} {1} {2} Φ)) *
        extendStrands κ (toChordSeries 1) by
    rw [map_one, map_one, mul_one]
    exact (extendStrands_assoc Φ ι (by decide)).symm,
    glueUnframed_extendStrands_mul isGluing_nestedTurnsPath zigzagLoop.isGluing_path
      L.isGluing_path ι κ (by decide) ⟨2, by decide⟩,
    glueUnframed_zigzagLoop, glueUnframed_toChordSeries]
  refine Eq.trans (congrArg _ (GradedCompletion.ext fun n => ?_)) (mul_one _)
  rw [StrandLoop.component_glueSeries, GradedCompletion.component_one,
    GradedCompletion.component_one]
  split_ifs
  · exact StrandBlocks.glue_one L
  · exact map_zero _

variable [Algebra ℚ R] {Φ}

/-- Between the nested turns and behind anything that avoids them, the doubled regrouping glues
as two zigzags side by side. -/
theorem glueUnframed_doubled_regrouping (hΦ : IsDrinfeldSeries Φ)
    {e : gradedCompletion (degree R 8)} (he : e ∈ seriesInside (R := R) {0, 1})
    (w : ChordSeries R 2) :
    glueUnframed isGluing_doublePath (toChordSeries (e *
        (assoc {5} {4} {3} Φ * assoc {2} {3} {4, 5} Φ * assoc {0, 1} {2, 3} {4, 5} Φ *
          (assoc {2, 3} {1} {0} Φ * assoc {1} {2} {3} Φ))) * extendStrands freeStrands w) =
      glueUnframed isGluing_doublePath (toChordSeries (e *
        (assoc {1} {2} {5} Φ * assoc {0} {3} {4} Φ)) * extendStrands freeStrands w) := by
  let G : gradedCompletion (degree R 8) →+ UnframedCircleSeries R :=
    AddMonoidHom.mk' (fun x => glueUnframed isGluing_doublePath
      (toChordSeries (e * x) * extendStrands freeStrands w)) fun x y => by
        rw [mul_add, map_add, add_mul, map_add]
  refine capPart_middle_cupPart hΦ G (fun u v h => ?_) (fun u v h => ?_)
    (fun u v _ _ h => ?_) fun u v _ _ h => ?_
  · exact glueUnframed_capEq isGluing_doublePath ⟨_, .refl _⟩
      (h.mul_left (seriesInside_mono (by decide) he)) _
  · exact glueUnframed_capEq isGluing_doublePath ⟨_, ⟨4, rfl⟩⟩
      (h.mul_left (seriesInside_mono (by decide) he)) _
  · show glueUnframed isGluing_doublePath (toChordSeries (e * u) * _) =
      glueUnframed isGluing_doublePath (toChordSeries (e * v) * _)
    rw [map_mul toChordSeries, map_mul toChordSeries]
    exact glueUnframed_cupEq isGluing_doublePath ⟨_, ⟨1, rfl⟩⟩ _ (by decide) (by decide) h _ _
  · show glueUnframed isGluing_doublePath (toChordSeries (e * u) * _) =
      glueUnframed isGluing_doublePath (toChordSeries (e * v) * _)
    rw [map_mul toChordSeries, map_mul toChordSeries]
    exact glueUnframed_cupEq isGluing_doublePath ⟨_, ⟨5, rfl⟩⟩ _ (by decide) (by decide) h _ _

/-- Nested turns with one crossing between them glue to one zigzag. -/
theorem glueUnframed_nested_crossing (hΦ : IsDrinfeldSeries Φ) :
    glueUnframed isGluing_nestedTurnsPath (toChordSeries
        (assoc ({3} : Finset (Fin 4)) {2} {1} Φ * assoc {0} {1} {2, 3} Φ * halfBraid {3} {2} 1 *
          (assoc {0, 1} {2} {3} Φ * assoc {2} {0} {1} Φ))) = zigzagValue Φ := by
  let G : gradedCompletion (degree R 4) →+ UnframedCircleSeries R :=
    (glueUnframed isGluing_nestedTurnsPath ∘ₗ toChordSeries.toLinearMap).toAddMonoidHom
  let ι : Fin 0 ↪ Fin 4 := ⟨Fin.elim0, fun a => a.elim0⟩
  refine (map_nested_crossing hΦ G (fun u v h => ?_) (fun u v h => ?_) fun u v h => ?_).trans
    (glueUnframed_nested_zigzag Φ)
  · have := glueUnframed_capEq isGluing_nestedTurnsPath ⟨_, ⟨2, rfl⟩⟩ h 1
    simpa [G] using this
  · have := glueUnframed_cupEq isGluing_nestedTurnsPath ⟨_, ⟨3, rfl⟩⟩ ι (fun i => i.elim0)
      (fun i => i.elim0) h 1 1
    simpa [G] using this
  · have := glueUnframed_cupEq isGluing_nestedTurnsPath ⟨_, ⟨1, rfl⟩⟩ ι (fun i => i.elim0)
      (fun i => i.elim0) h 1 1
    simpa [G] using this

end Canon.FiniteType.DoubledZigzag
