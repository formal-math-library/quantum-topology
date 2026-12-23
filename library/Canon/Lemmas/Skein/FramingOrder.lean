/-
The total framing of framed links of Euclidean 3-space is a finite type invariant of order 1.
-/
import Canon.Lemmas.Skein.CrossingFlipFraming
import Canon.Lemmas.Skein.FiniteTypeInvariant

/-!
# The total framing is a finite type invariant of order one

The total framing of a framed link of `ℝ³` changes under a change of crossing by a number that
depends only on the crossing: on its ball and on the two pieces of bands which cross there
(`Skein.IsCrossingAt.framing_sub`).  A change of crossing in another ball does not alter these, so
the second difference of the total framing over the four resolutions of a singular link with two
double points vanishes: the linear extension of the total framing vanishes on `V_2(ℝ³)`.  On the
singular kink the first difference is `2` or `-2`, so it does not vanish on `V_1(ℝ³)`.  Hence the
total framing is a finite type invariant of order exactly `1`.

## Main definitions and results

* `Skein.DecoratedSingularLink.coe_resolution_update`: changing the choice at one double point
  changes a resolution in the ball of that double point only.
* `Skein.DecoratedSingularLink.framing_second_difference`: the second difference of the total
  framing.
* `Skein.framingClass`: the total framing on the isotopy classes of framed links of `ℝ³`.
* `Skein.finiteTypeOrder_framingClass`: its order is `1`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open KauffmanSphere (E3)

namespace DecoratedSingularLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] {n : ℕ}

/-- Changing the choice at the `j`-th double point changes a resolution only in the ball of
that double point, where it puts the crossing of the new choice. -/
theorem coe_resolution_update (K : DecoratedSingularLink I M n) (ε : Fin n → Bool) (j : Fin n)
    (a : Bool) :
    (K.resolution (Function.update ε j a) : Set M) =
      ((K.resolution ε : Set M) \ K.ball j '' standardBall) ∪
        K.ball j '' ((if a then crossingTangle else oppositeCrossingTangle) ∩ standardBall) := by
  have h1 := K.resolution_inter_ball (Function.update ε j a) j
  rw [Function.update_self] at h1
  ext x
  by_cases hx : x ∈ K.ball j '' standardBall
  · constructor
    · intro h
      have h2 : x ∈ (K.resolution (Function.update ε j a) : Set M) ∩ K.ball j '' standardBall :=
        ⟨h, hx⟩
      rw [h1] at h2
      exact Or.inr h2
    · rintro (⟨-, h⟩ | h)
      · exact absurd hx h
      · have h2 : x ∈ (K.resolution (Function.update ε j a) : Set M) ∩
            K.ball j '' standardBall := by
          rw [h1]
          exact h
        exact h2.1
  · constructor
    · rintro (⟨hS, hU⟩ | hU)
      · exact Or.inl ⟨Or.inl ⟨hS, hU⟩, hx⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hU
        have hij : i ≠ j := fun e => hx (e ▸ image_mono inter_subset_right hi)
        rw [Function.update_of_ne hij] at hi
        exact Or.inl ⟨Or.inr (mem_iUnion.2 ⟨i, hi⟩), hx⟩
    · rintro (⟨h | h, -⟩ | h)
      · exact Or.inl h
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        have hij : i ≠ j := fun e => hx (e ▸ image_mono inter_subset_right hi)
        refine Or.inr (mem_iUnion.2 ⟨i, ?_⟩)
        rw [Function.update_of_ne hij]
        exact hi
      · exact absurd (image_mono inter_subset_right h) hx

/-- **The second difference of the total framing vanishes.**  For a decorated singular link of
`ℝ³` with two double points, the change of the total framing at the first double point is the
same for both resolutions of the second. -/
theorem framing_second_difference (K : DecoratedSingularLink 𝓘(ℝ, E3) E3 2) :
    (((K.resolution ![true, true]).framing : ℤ) : ℝ) - (K.resolution ![false, true]).framing =
      (K.resolution ![true, false]).framing - (K.resolution ![false, false]).framing := by
  obtain ⟨m, b, hb, hS, hstrips⟩ := K.exists_bands ![true, true]
  have hL : (K.resolution ![true, true] : Set E3) = bandSet b := hS
  have htt : ∀ j : Fin 2, (![true, true] : Fin 2 → Bool) j = true := fun j => by
    fin_cases j <;> rfl
  have hinter : ∀ j, bandSet b ∩ K.ball j '' standardBall =
      K.ball j '' (crossingTangle ∩ standardBall) := fun j => by
    have h1 := K.resolution_inter_ball ![true, true] j
    rwa [hL, htt, if_pos rfl] at h1
  have hs : ∀ j, IsCrossStrip b (K.ball j) overStrip ∧ IsCrossStrip b (K.ball j) underStrip :=
    fun j => by
      have h1 := hstrips j
      rwa [htt, if_pos rfl, if_pos rfl] at h1
  obtain ⟨i₁, t₁, c₁, e₁, i₂, t₂, c₂, e₂, h0⟩ :=
    exists_isCrossingAt hb (hs 0).1 (hs 0).2 (hinter 0)
  obtain ⟨j₁, s₁, d₁, f₁, j₂, s₂, d₂, f₂, h1⟩ :=
    exists_isCrossingAt hb (hs 1).1 (hs 1).2 (hinter 1)
  obtain ⟨Ψ0, hΨ0⟩ := (K.isCoordinateBall 0).exists_isCrossingFlip
  obtain ⟨Ψ1, hΨ1⟩ := (K.isCoordinateBall 1).exists_isCrossingFlip
  have hd : Disjoint (K.ball 1 '' standardBall) (K.ball 0 '' standardBall) :=
    K.pairwise_disjoint (by decide)
  have h0' := h1.flip_of_disjoint hΨ1 h0 hd
  have u1 : Function.update (![true, true] : Fin 2 → Bool) 0 false = ![false, true] := by
    funext i
    fin_cases i <;> rfl
  have u2 : Function.update (![true, true] : Fin 2 → Bool) 1 false = ![true, false] := by
    funext i
    fin_cases i <;> rfl
  have u3 : Function.update (![true, false] : Fin 2 → Bool) 0 false = ![false, false] := by
    funext i
    fin_cases i <;> rfl
  have hL1 : (K.resolution ![false, true] : Set E3) =
      (bandSet b \ K.ball 0 '' standardBall) ∪
        K.ball 0 '' (oppositeCrossingTangle ∩ standardBall) := by
    rw [← u1, K.coe_resolution_update, hL]
    simp
  have hL2 : (K.resolution ![true, false] : Set E3) = bandSet (fun i q => Ψ1 (-1) (b i q)) := by
    rw [h1.bandSet_flip hΨ1, ← u2, K.coe_resolution_update, hL]
    simp
  have hL3 : (K.resolution ![false, false] : Set E3) =
      (bandSet (fun i q => Ψ1 (-1) (b i q)) \ K.ball 0 '' standardBall) ∪
        K.ball 0 '' (oppositeCrossingTangle ∩ standardBall) := by
    rw [← hL2, ← u3, K.coe_resolution_update]
    simp
  rw [h0.framing_sub hΨ0 hL hL1, h0'.framing_sub hΨ0 hL2 hL3]

end DecoratedSingularLink

/-! ### The two kinks -/

open Kink in
/-- **The two kinks have different total framings**: the kink and the kink with the other
strand on top differ by a change of a crossing of one band with itself. -/
theorem framing_kink_ne_framing_kinkMirror : kink.framing ≠ kinkMirror.framing := by
  obtain ⟨i₁, t₁, c₁, e₁, i₂, t₂, c₂, e₂, h⟩ := exists_isCrossingAt isBandFamily_kinkBands
    isCrossStrip_kinkBands_over isCrossStrip_kinkBands_under
    (by rw [← coe_kink_eq_bandSet]; exact kink_inter_cover)
  obtain ⟨Ψ, hΨ⟩ := isCoordinateBall_cover.exists_isCrossingFlip
  have hL' : (kinkMirror : Set E3) = (bandSet kinkBands \ cover '' standardBall) ∪
      cover '' (oppositeCrossingTangle ∩ standardBall) := by
    rw [← coe_kink_eq_bandSet, kink_diff_cover_eq_kinkMirror, ← kinkMirror_inter_cover,
      sdiff_union_inter]
  have e := h.framing_sub hΨ coe_kink_eq_bandSet hL'
  intro heq
  rw [heq, sub_self, crossingJump, if_pos (Subsingleton.elim _ _)] at e
  have hA : 0 < ballDet cover (-e₂ / 4, e₁ / 4, 0) := isOrientedBall_cover.det3_pos _
  have hB : 0 < ballDet cover (e₂ / 4, -e₁ / 4, 0) := isOrientedBall_cover.det3_pos _
  have hcc : c₁⁻¹ * c₂⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero h.2.1.1) (inv_ne_zero h.2.2.1.1)
  rcases lt_or_gt_of_ne hcc with hneg | hpos
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hneg hA),
      Real.sign_of_neg (mul_neg_of_neg_of_pos hneg hB)] at e
    norm_num at e
  · rw [Real.sign_of_pos (mul_pos hpos hA), Real.sign_of_pos (mul_pos hpos hB)] at e
    norm_num at e

/-! ### The total framing on the isotopy classes -/

/-- The total framing as a function on the isotopy classes of framed links of `ℝ³`. -/
def framingClass : LinkClass 𝓘(ℝ, E3) E3 → ℂ :=
  Quotient.lift (fun L : FramedLink 𝓘(ℝ, E3) E3 => ((L.framing : ℤ) : ℂ))
    fun _ _ h => congrArg _ (FramedLink.IsotopicB.framing_eq h)

/-- The total framing of the class of a framed link. -/
theorem framingClass_isotopyClass (L : FramedLink 𝓘(ℝ, E3) E3) :
    framingClass L.isotopyClass = L.framing :=
  rfl

/-- The total framing of the empty link is `0`. -/
theorem framingClass_empty : framingClass (∅ : FramedLink 𝓘(ℝ, E3) E3).isotopyClass = 0 := by
  rw [framingClass_isotopyClass, FramedLink.framing_empty, Int.cast_zero]

/-- A positive twist of the framing adds `1` to the total framing. -/
theorem framingClass_twist {L L' : FramedLink 𝓘(ℝ, E3) E3}
    (h : IsFramingTwist (Manifold.Orientation.euclidean 3) L L') :
    framingClass L'.isotopyClass = framingClass L.isotopyClass + 1 := by
  rw [framingClass_isotopyClass, framingClass_isotopyClass,
    KauffmanSphere.IsFramingTwist.framing_eq h]
  push_cast
  rfl

/-- The total framing tells the kink from the kink with the other strand on top. -/
theorem framingClass_kink_ne :
    framingClass Kink.kink.isotopyClass ≠ framingClass Kink.kinkMirror.isotopyClass := by
  rw [framingClass_isotopyClass, framingClass_isotopyClass]
  exact fun h => framing_kink_ne_framing_kinkMirror (by exact_mod_cast h)

open DecoratedSingularLink in
/-- The linear extension of the total framing vanishes on every decorated singular link with two
double points. -/
theorem linearCombination_framingClass_resolutionSum
    (K : DecoratedSingularLink 𝓘(ℝ, E3) E3 2) :
    Finsupp.linearCombination ℂ framingClass K.resolutionSum = 0 := by
  have hins : ∀ a c : Bool,
      ((0 : Fin 2).insertNth a (fun _ : Fin 1 => c) : Fin 2 → Bool) = ![a, c] := by
    intro a c
    funext i
    fin_cases i <;> rfl
  have hz : (K.resolution ![true, true]).framing - (K.resolution ![false, true]).framing =
      (K.resolution ![true, false]).framing - (K.resolution ![false, false]).framing := by
    exact_mod_cast K.framing_second_difference
  have hc := congrArg (Int.cast : ℤ → ℂ) hz
  push_cast at hc
  have hdot : (K.resolveAt 0 true).dot 0 = (K.resolveAt 0 false).dot 0 := rfl
  rw [K.resolutionSum_eq_resolveAt 0, resolutionSum_of_one, resolutionSum_of_one, hdot]
  simp only [resolution_resolveAt, hins, map_smul, map_sub, Finsupp.linearCombination_single,
    framingClass_isotopyClass, smul_eq_mul]
  linear_combination (if K.dot 0 = true then (1 : ℂ) else -1) *
    (if (K.resolveAt 0 false).dot 0 = true then (1 : ℂ) else -1) * hc

/-- The linear extension of the total framing vanishes on `V_2(ℝ³)`. -/
theorem vassilievFiltration_two_le_ker_framingClass :
    vassilievFiltration 𝓘(ℝ, E3) E3 2 ≤
      LinearMap.ker (Finsupp.linearCombination ℂ framingClass) :=
  Submodule.span_le.2 (by
    rintro _ ⟨K, rfl⟩
    exact linearCombination_framingClass_resolutionSum K)

/-- The total framing is a finite type invariant of the framed links of `ℝ³`. -/
theorem isFiniteTypeInvariant_framingClass : IsFiniteTypeInvariant 𝓘(ℝ, E3) E3 framingClass :=
  ⟨1, vassilievFiltration_two_le_ker_framingClass⟩

/-- **The total framing is a finite type invariant of order exactly `1`**: its second
differences vanish, and it tells the kink from the kink with the other strand on top. -/
theorem finiteTypeOrder_framingClass : finiteTypeOrder 𝓘(ℝ, E3) E3 framingClass = 1 := by
  have hle : finiteTypeOrder 𝓘(ℝ, E3) E3 framingClass ≤ ((1 : ℕ) : ℕ∞) :=
    finiteTypeOrder_le_iff.2 vassilievFiltration_two_le_ker_framingClass
  rw [Nat.cast_one] at hle
  refine le_antisymm hle (Order.one_le_iff_ne_zero.2 fun h0 => ?_)
  have h1 := finiteTypeOrder_eq_zero_iff.1 h0 Kink.singularKink
  rw [Kink.resolution_singularKink_true, Kink.resolution_singularKink_false] at h1
  exact framingClass_kink_ne h1

end Skein
