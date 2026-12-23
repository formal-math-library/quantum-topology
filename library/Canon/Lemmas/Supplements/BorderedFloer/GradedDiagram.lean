/-
The grading of the holomorphic type D structure by a map to the circle.
-/
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.TorusPart.TypeD
import Canon.Lemmas.FloerTheory.BorderedExamples.TypeDCoefficient
import Canon.Lemmas.Supplements.BorderedFloer.CurveBalance
import Canon.Lemmas.Supplements.BorderedFloer.GradedTypeD

/-!
# The holomorphic type D structure is graded

On a bordered diagram with torus boundary, let a map to the circle have logarithms on the β-circles
and on the α-curves.  The sums of their differences at the points of a generator grade the type D
structure of the diagram, by the balance of the holomorphic curves that it counts.

## Main results

* `Supplements.TypeDGrading.exists_isGrading`: the grading.
-/

open Set BorderedFloer BorderedFloer.TorusPart Supplements.SurfaceLogs
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open BorderedFloer.AnalyticBorderedDiagram (reversedChordProduct)
open scoped Real

noncomputable section

namespace Supplements.TypeDGrading

/-- The element of a chord has an entry only between the ends of the chord. -/
theorem eq_of_chordElement_ne_zero {c : Fin (4 * 1) × Fin (4 * 1)} {i j : Fin 4}
    (h : (algebraPart (MatchedAlgebra.chordElement torusCircle.reverse {c})).1 i j ≠ 0) :
    i = c.1 ∧ j = c.2 := by
  rw [algebraPart_apply] at h
  split_ifs at h with hij
  · have hm : (oneStrand i j).moving = {c} := by_contra fun hm => h (if_neg fun h' => hm h'.2)
    rw [moving_oneStrand hij] at hm
    split_ifs at hm with he
    · exact (Finset.singleton_ne_empty _ hm.symm).elim
    · rw [← Finset.singleton_inj.1 hm]
      exact ⟨rfl, rfl⟩
  · exact absurd rfl h

/-- **The weights of a sequence of chords.**  If the product of the elements of the reversed chords
has an entry, the changes of a function along the chords add up to its change between the ends. -/
theorem sum_eq_of_reversedChordProduct (κ : Fin (4 * 1) → ℤ)
    (ρ : List (Fin (4 * 1) × Fin (4 * 1))) {i j : Fin 4}
    (h : (algebraPart (reversedChordProduct torusCircle ρ)).1 i j ≠ 0) :
    (ρ.map fun c => κ c.1 - κ c.2).sum = κ (Fin.rev j) - κ (Fin.rev i) := by
  induction ρ generalizing i with
  | nil =>
    have hij : i = j := by
      by_contra hne
      refine h ?_
      rw [show reversedChordProduct torusCircle [] = 1 from rfl, map_one]
      exact Matrix.one_apply_ne hne
    simp [hij]
  | cons c ρ ih =>
    rw [FloerTheory.BorderedExamples.reversedChordProduct_cons, map_mul] at h
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ l, (algebraPart _).1 i l * (algebraPart _).1 l j ≠ 0 from h)
    obtain ⟨rfl, rfl⟩ := eq_of_chordElement_ne_zero (left_ne_zero_of_mul hl)
    rw [List.map_cons, List.sum_cons, ih (right_ne_zero_of_mul hl)]
    simp

variable {H : AnalyticBorderedDiagram torusCircle} {J : H.StructureFamily}
  {N : TypeDStructure (borderedDGA torusCircle.reverse)} {F : C(H.Surface, Circle)}
  {A B : H.Surface → ℝ} {κ : Fin (4 * 1) → ℤ}

/-- The difference of the logarithms at the points of a generator is a multiple of `2π`. -/
theorem exists_sum_eq (hL : IsLog H F A B κ) (x : H.Generator) :
    ∃ m : ℤ, ∑ᶠ a ∈ x.1, (B a - A a) = m * (2 * π) := by
  refine finsum_mem_induction (fun s : ℝ => ∃ m : ℤ, s = m * (2 * π)) ⟨0, by simp⟩ ?_ fun a ha =>
    Circle.exp_eq_one.1 ?_
  · rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, by push_cast; ring⟩
  · rw [Circle.exp_sub, hL.beta.2 a (x.2.1 ha).2, hL.alpha.2 a (x.2.1 ha).1, div_self']

/-- **The type D structure of a diagram is graded** by the logarithms of a map to the circle. -/
theorem exists_isGrading (hN : H.IsTypeDStructure J N) (hL : IsLog H F A B κ) :
    ∃ h, IsGrading (typeDPart N) (fun i => κ (Fin.rev i)) h := by
  obtain ⟨hJ, e, -, hδ⟩ := hN
  choose m hm using exists_sum_eq hL
  refine ⟨fun a => -m (e a.1), fun a z i j h => ?_⟩
  -- the idempotents
  have hι : ∀ (s : Finset (Fin (2 * 1))) (i l : Fin 4),
      (algebraPart (MatchedAlgebra.idempotent torusCircle.reverse s)).1 i l ≠ 0 → i = l :=
    fun s i l h => by
      rw [algebraPart_apply] at h
      split_ifs at h with hil
      · rw [idempotent_oneStrand _ _ hil] at h
        exact (of_not_not fun hne => h (if_neg hne)).1
      · exact absurd rfl h
  have h : (algebraPart (H.typeDCoefficient J (e a.1) (e z.1))).1 i j ≠ 0 := hδ a.1 z.1 ▸ h
  rw [AnalyticBorderedDiagram.typeDCoefficient, map_mul, map_mul] at h
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ l, (algebraPart _ * algebraPart _).1 i l * (algebraPart _).1 l j ≠ 0 from h)
  obtain rfl := hι _ _ _ (right_ne_zero_of_mul hl)
  obtain ⟨l', -, hl'⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ l', (algebraPart _).1 i l' * (algebraPart _).1 l' l ≠ 0 from left_ne_zero_of_mul hl)
  obtain rfl := hι _ _ _ (left_ne_zero_of_mul hl')
  -- a sequence of chords
  obtain ⟨ρ, hρ⟩ : ∃ ρ : List (Fin (4 * 1) × Fin (4 * 1)), (algebraPart
      (H.curveCount J (e a.1) (e z.1) (ρ.map fun c => {c}) •
        reversedChordProduct torusCircle ρ)).1 i l ≠ 0 := by
    by_contra! hall
    refine right_ne_zero_of_mul hl' (finsum_induction (fun b => (algebraPart b).1 i l = 0) ?_ ?_
      hall)
    · rw [map_zero]; rfl
    · intro b b' hb hb'
      rw [map_add]
      exact (congrArg₂ (· + ·) hb hb').trans (add_zero 0)
  rw [map_smul] at hρ
  have hρ : H.curveCount J (e a.1) (e z.1) (ρ.map fun c => {c}) *
    (algebraPart (reversedChordProduct torusCircle ρ)).1 i l ≠ 0 := hρ
  -- a curve with these chords
  obtain ⟨c, n, -, hc⟩ := nonempty_of_ncard_ne_zero fun h0 => left_ne_zero_of_mul hρ <| by
    rw [AnalyticBorderedDiagram.curveCount, h0, Nat.cast_zero]
  obtain ⟨⟨V, hV, hJV⟩, S, _, u, v, -, -, hcurve, -⟩ :=
    AnalyticBorderedDiagram.exists_isEmbeddedCurve hc
  have key := CurveBalance.balance (Strips.isSimpleCurve_of_isCurve hcurve) hV
    (fun s hs a ha w => (hJV.2 s hs).2 a ha w) hL
  have hsum : ((ρ.map fun c => ({c} : Finset (Fin (4 * 1) × Fin (4 * 1)))).map
      fun σ => ∑ c ∈ σ, (κ c.1 - κ c.2)).sum = κ (Fin.rev l) - κ (Fin.rev i) := by
    rw [← sum_eq_of_reversedChordProduct κ ρ (right_ne_zero_of_mul hρ), List.map_map]
    exact congrArg List.sum (List.map_congr_left fun c _ => Finset.sum_singleton _ _)
  rw [hm, hm, hsum, ← sub_mul] at key
  have key := mul_right_cancel₀ Real.two_pi_pos.ne' key
  have key : m (e z.1) - m (e a.1) = κ (Fin.rev l) - κ (Fin.rev i) := by exact_mod_cast key
  show -m (e a.1) + κ (Fin.rev i) = -m (e z.1) + κ (Fin.rev l)
  linarith

end Supplements.TypeDGrading
