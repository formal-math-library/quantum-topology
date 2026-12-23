import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.StrandBeads
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.BracketSeries
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ClosedBraidBeads
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ClosedBraidValue
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Linking
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.LinkingClass

/-!
# The value of closed braids as a linear form in the series of the braid

The corrections by the hump and the framing factors of a closed braid are beads on its braided
strands, so for fixed permutation and self-writhes the class under `ι_n` is a linear form in the
series of the braid, and it kills series with more than `2n` brackets. Braids that differ by
commutators of pure braids share this form.

## Main results

* `Canon.FiniteType.LMO.exists_glue_mul_eq_foldr_connectSumAt`
* `Canon.FiniteType.LMO.exists_linearMap_isIotaValue`
-/

noncomputable section

open scoped commutatorElement

namespace Canon.FiniteType.LMO

open Kontsevich Kontsevich.ClosedBraid CupTree FiniteType.Gluing BraidGroup

variable {n : ℕ}

/-- A series on one strand closes to any power of the correction by the hump times any framing
factor. -/
theorem exists_glueCircle_eq_humpInverse_pow (t : ℕ) (z : ℤ) :
    ∃ x : ChordSeries ℂ 1, ChordSeries.glueCircle (isGluing_single true) x =
      humpInverse.deframe ^ t * framingFactor z := by
  obtain ⟨ν₁, hν₁⟩ := exists_mul_zigzagSeries_eq_one isDrinfeldSeries_kzSeries
  have h0 : GradedCompletion.component 0
      (((z : ℂ) / 2) • ChordSeries.singleChord (R := ℂ) (0 : Fin 1) 0) = 0 := by
    simp [ChordSeries.component_zero_singleChord]
  exact ⟨ν₁ ^ t * GradedCompletion.exp _ h0, by
    rw [ChordSeries.glueCircle_single_mul, ChordSeries.glueCircle_single_pow,
      glueCircle_eq_humpInverse_deframe hν₁,
      glueCircle_exp_kink]⟩

/-- Such factors acting on all circles of a gluing are one series on strands put in front. -/
theorem exists_glue_mul_eq_foldr_connectSumAt {N k : ℕ} {p : Fin k → List (Fin N × Bool)}
    (hp : IsGluing p) (s : Fin k → Fin N) (hs : ∀ c, (s c, true) ∈ p c) (t : Fin k → ℕ)
    (z : Fin k → ℤ) : ∃ B : ChordSeries ℂ N, ∀ y : ChordSeries ℂ N,
      (fun m => FramedChordSpace.glue hp (ChordSeries.component ℂ N m (B * y))) =
        (List.finRange k).foldr (fun c => CircleChordSeries.connectSumAt (.inl c)
          (humpInverse.deframe ^ t c * framingFactor (z c)))
          fun m => FramedChordSpace.glue hp (ChordSeries.component ℂ N m y) := by
  choose x hx using fun c => exists_glueCircle_eq_humpInverse_pow (t c) (z c)
  let ι : Fin k → Fin 1 ↪ Fin N := fun c =>
    ⟨fun _ => s c, Function.injective_of_subsingleton _⟩
  refine ⟨((List.finRange k).map fun c => ChordSeries.extendStrands (ι c) (x c)).prod, fun y =>
    (ChordSeries.glue_component_prod_strands_mul hp ι id (fun _ => true) hs x _ y).trans ?_⟩
  refine List.foldr_ext _ _ _ fun c _ Y => ?_
  congr 1
  rw [filter_finRange_eq_singleton (s := c) fun t => by simp]
  simp [hx]

/-- The self-writhe of a circle as a count of crossings of its strands. -/
theorem closedBraidSelfWrithe_eq_crossingCount (w : BraidWord n) (p : Fin n) :
    closedBraidSelfWrithe w (closedBraidCircle w p) =
      crossingCount (ofWord w) (fun q => decide (closedBraidCircle w q = closedBraidCircle w p))
        s(true, true) := by
  rw [crossingCount_ofWord, closedBraidSelfWrithe, BraidWord.crossingLabelSum_eq_sum,
    BraidWord.crossingLabelSum_eq_sum]
  refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
  simp [pairIndicator]

/-- Commutators of pure braids keep the self-writhes. -/
theorem closedBraidSelfWrithe_eq_of_commutator {u v : BraidWord n} {q : BraidGroup n}
    (hq : q ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆) (hv : ofWord v = ofWord u * q) (p : Fin n) :
    closedBraidSelfWrithe v (closedBraidCircle v p) =
      closedBraidSelfWrithe u (closedBraidCircle u p) := by
  have hπ : toPerm (ofWord v) = toPerm (ofWord u) := by
    rw [hv, map_mul, toPerm_eq_one_of_mem_commutator hq, mul_one]
  simp only [closedBraidSelfWrithe_eq_crossingCount, closedBraidCircle_eq_iff, hπ]
  rw [hv, crossingCount_mul, crossingCount_eq_zero_of_mem_commutator hq, add_zero]

/-- Framed closed braids that differ by commutators of pure braids have their classes by one
linear form in the series of the braid, and it kills series with more than `2n` brackets. -/
theorem exists_linearMap_isIotaValue (N : ℕ) (u : BraidWord n) (φ : Fin n → ℤ) :
    ∃ T : ChordSeries ℂ (n + n) →ₗ[ℂ] TruncatedTrivalentAlgebra ℂ N,
      (∀ d, 2 * N < d → ∀ x ∈ bracketSeries ℂ (n + n) d, T x = 0) ∧
      ∀ (v : BraidWord n) (q : BraidGroup n), q ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆ →
        ofWord v = ofWord u * q →
        ∀ (a : Fin v.closedLink.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
          (ha : ∀ i, IsFraming (v.closedLink.curve i) (a i)),
          (∀ p, SpatialFramedLink.framingNumber ⟨v.closedLink, a, ha⟩ (v.componentAt p) = φ p) →
            IsIotaValue N ⟨v.closedLink, a, ha⟩ (T (braidValue kzAssociator v)) := by
  set π := (BraidWord.track u).perm with hπu
  have hg : IsGluing (closureGluing π (startPos u)) := isGluing_closureGluing u
  obtain ⟨B, hB⟩ := exists_glue_mul_eq_foldr_connectSumAt hg
    (fun c => rightStrand (startPos u c)) (fun c => List.mem_flatMap.2
      ⟨0, List.mem_range.2 (turns_pos u c), by simp⟩)
    (fun c => Function.minimalPeriod π (startPos u c) + 1)
    fun c => φ (startPos u c) - closedBraidSelfWrithe u (closedBraidCircle u (startPos u c))
  let T : ChordSeries ℂ (n + n) →ₗ[ℂ] TruncatedTrivalentAlgebra ℂ N :=
    { toFun := fun y => iotaSeries N fun m =>
        FramedChordSpace.glue hg (ChordSeries.component ℂ (n + n) m (B * y))
      map_add' := fun y y' => by
        simp [iotaSeries, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        simp only [iotaSeries, Algebra.mul_smul_comm, map_smul, ← Finset.smul_sum,
          RingHom.id_apply]
        rfl }
  refine ⟨T, fun d hd x hx => iotaSeries_glue_eq_zero hg hd (mul_mem_bracketSeries_left B hx),
    fun v q hq hv a ha hφ => ?_⟩
  have hπ : toPerm (ofWord v) = toPerm (ofWord u) := by
    rw [hv, map_mul, toPerm_eq_one_of_mem_commutator hq, mul_one]
  have hπv : (BraidWord.track v).perm = π := congrArg (·⁻¹) hπ
  have hφv : ∀ x, φ (startPos v (closedBraidCircle v x)) = φ x := fun x => by
    refine (hφ _).symm.trans (Eq.trans ?_ (hφ x))
    refine congrArg _ ((v.componentAt_eq_iff _ _).2 ?_)
    rw [← closedBraidCircle_eq_iff, closedBraidCircle_startPos]
  have h := isIotaValue_closedBraidSeries (G := ⟨v.closedLink, a, ha⟩)
    (Link.isIsotopicMatching_refl _ v.componentAt) N
  rw [iotaSeries_closedBraidSeries (x := startPos u) (hπv.symm ▸ hg)] at h
  simp only [hφ, hφv, closedBraidSelfWrithe_eq_of_commutator hq hv] at h
  convert h using 1
  refine (congrArg (iotaSeries N) (hB _)).trans ?_
  simp only [hπv]

end Canon.FiniteType.LMO

end
