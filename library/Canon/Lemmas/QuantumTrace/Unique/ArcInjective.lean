/-
The states of a parametrised stated tangle are determined by the tangle.
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcSystem

/-!
# The states of an arc system are determined by its stated tangle

A stated boundary tangle is a pair of sets: the points of its bands, and the points of the ends
that carry each label.  For one parametrisation of the bands, the labels of the ends can be read
off from these sets, because the ends of the rectangles are pairwise disjoint: two states of the
same parametrisation which give the same stated tangle are equal.  In particular the stated
tangle of an arc system with given heights determines the states of the ends.

## Main statements

* `Skein.StatedTangle.ofParam_injective`: the stated tangle of a parametrisation determines the
  state.
* `Skein.arcSystemTangle_injective`: the stated tangle of an arc system determines the state.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

section Param

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Two states of one parametrisation of a boundary tangle which give the same stated tangle are
equal: the middle point of an end of a rectangle lies on no other end. -/
theorem StatedTangle.ofParam_injective {X : Set S} {L : Type*} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) :
    Function.Injective (StatedTangle.ofParam (L := L) h) := by
  intro σ σ' hσ
  have he : bandEnds a σ = bandEnds a σ' :=
    congrArg (fun T : StatedTangle I X L => T.1.2) hσ
  have hinj := h.1.2.2.2.1
  have hend : ∀ b : Bool, ((endParam b, 0) : ℝ × ℝ) ∈ bandRect := fun b =>
    ⟨by cases b <;> simp [endParam], by simp⟩
  funext j b
  have hmem : a j (endParam b, 0) ∈ bandEnds a σ (σ j b) := by
    refine ⟨j, 0, ⟨by norm_num, by norm_num⟩, ?_⟩
    cases b
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  rw [he] at hmem
  obtain ⟨j', s, hs, ⟨hl, hp⟩ | ⟨hl, hp⟩⟩ := hmem
  · obtain ⟨rfl, hpp⟩ := hinj j' j (0, s) ⟨by simp, hs⟩ (endParam b, 0) (hend b) hp
    have hb : endParam b = 0 := (congrArg Prod.fst hpp).symm
    cases b
    · exact hl.symm
    · simp [endParam] at hb
  · obtain ⟨rfl, hpp⟩ := hinj j' j (1, s) ⟨by simp, hs⟩ (endParam b, 0) (hend b) hp
    have hb : endParam b = 1 := (congrArg Prod.fst hpp).symm
    cases b
    · simp [endParam] at hb
    · exact hl.symm

end Param

/-- Two states of an arc system with the same stated tangle are equal. -/
theorem arcSystemTangle_injective {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}
    {lam : Surface.IdealTriangulation S F E} {m : ℕ} {f : Fin m → F}
    {x : Fin m → ℝ → Fin 3 → ℝ} {η : Fin m → ℝ → ℝ} {r : ℝ} (hη : IsArcParam lam f x η r) :
    Function.Injective (arcSystemTangle hη) :=
  StatedTangle.ofParam_injective hη.2.2

end Skein
