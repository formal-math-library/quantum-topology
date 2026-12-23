/-
Sub-arcs of all framed points of a relative skein module at once, and shrinking.
-/
import Canon.Lemmas.Skein.Relative.SubBandEquiv
import Canon.Lemmas.Skein.Relative.Rails.SubArc

/-!
# Sub-arcs of all framed points at once

The passage from one framed point to a sub-arc identifies the relative skein modules through
sub-bands (`Skein.SubBandEquivalent`).  This file passes from one arc to all arcs
(`Skein.subBandEquivalent_subArcs_of`) and draws the case used for moving framed points along
the boundary: the framed points may be shrunk about their centres, and the classes of the
framings of a system of curves go to classes of framings of the same system
(`Skein.exists_linearEquiv_shrink_of`).  The passage for one arc is a hypothesis of both.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k : ℕ}

/-- **Sub-arcs of all framed points at once.**  Suppose that the relative skein module of a
system of framed points is always identified through sub-bands with that of the system in which
one arc is replaced by a sub-arc.  Then the same holds for the system in which every arc is
replaced by a sub-arc: the arcs are replaced one after the other. -/
theorem subBandEquivalent_subArcs_of (o : Manifold.Orientation I W) (R : Type*) [CommRing R]
    (A : Rˣ)
    (hsub : ∀ ξ : Fin k → ℝ → W, IsFramedPoints I univ ξ → ∀ (i : Fin k) (φ : ℝ → ℝ),
      IsSubArcParam φ → SubBandEquivalent I o ξ (Function.update ξ i (ξ i ∘ φ)) R A)
    {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) {φ : Fin k → ℝ → ℝ}
    (hφ : ∀ i, IsSubArcParam (φ i)) :
    SubBandEquivalent I o ξ (fun i => ξ i ∘ φ i) R A := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- no framed points: no rectangles, and the identity does it
    have hξφ : (fun i => ξ i ∘ φ i) = ξ := funext fun i => i.elim0
    rw [hξφ]
    refine ⟨LinearEquiv.refl R _, fun n m b a ν hp _ => ?_⟩
    have : arcSet (subRect a ν) = arcSet a := by
      ext x
      constructor
      · rintro ⟨j, -⟩
        obtain ⟨i, -⟩ := hp.2.2.2.2.2.2.2.1 j
        exact i.elim0
      · rintro ⟨j, -⟩
        obtain ⟨i, -⟩ := hp.2.2.2.2.2.2.2.1 j
        exact i.elim0
    rw [this, LinearEquiv.refl_apply]
  -- the sub-arcs of the arcs with index in `S`
  set ψ : Finset (Fin k) → Fin k → ℝ → ℝ := fun S i => if i ∈ S then φ i else fun t => t with hψ
  have hψs : ∀ S i, IsSubArcParam (ψ S i) := fun S i => by
    by_cases hi : i ∈ S
    · simpa [hψ, hi] using hφ i
    · simpa [hψ, hi] using isSubArcParam_id
  have key : ∀ S : Finset (Fin k), SubBandEquivalent I o ξ (fun i => ξ i ∘ ψ S i) R A := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h := hsub ξ hξ ⟨0, hk⟩ (fun t => t) isSubArcParam_id
      have h' : Function.update ξ ⟨0, hk⟩ (ξ ⟨0, hk⟩ ∘ fun t => t) = fun i => ξ i ∘ ψ ∅ i := by
        funext i
        simp [hψ, Function.comp_def]
      rwa [h'] at h
    | insert a S ha ih =>
      have h1 := hsub _ (hξ.comp_univ (hψs S)) a (φ a) (hφ a)
      have h2 : Function.update (fun i => ξ i ∘ ψ S i) a ((ξ a ∘ ψ S a) ∘ φ a) =
          fun i => ξ i ∘ ψ (insert a S) i := by
        funext i
        by_cases hi : i = a
        · subst hi
          simp [hψ, ha, Function.comp_def]
        · simp [hψ, Finset.mem_insert, hi]
      rw [h2] at h1
      refine ih.trans h1 hξ (hψs S) (φ' := fun i => if i = a then φ a else fun t => t)
        (fun i => ?_) (fun i t _ => rfl) fun i t _ => ?_
      · by_cases hi : i = a
        · simpa [hi] using hφ a
        · simpa [hi] using isSubArcParam_id
      · by_cases hi : i = a
        · subst hi
          simp [hψ, ha]
        · simp [hψ, Finset.mem_insert, hi]
  have h := key Finset.univ
  have h' : (fun i => ξ i ∘ ψ Finset.univ i) = fun i => ξ i ∘ φ i := by
    funext i
    simp [hψ]
  rwa [h'] at h

/-- **Shrinking the framed points.**  Suppose that the relative skein module of a system of
framed points is always identified through sub-bands with that of the system in which one arc
is replaced by a sub-arc.  Then for factors `0 < δ i ≤ 1` there is a linear equivalence from the
relative skein module of the framed points `ξ` onto that of the shrunk framed points
`t ↦ ξ i (δ i * t)` which takes the class of every framing of a system of curves `K` to the
class of a framing of `K`. -/
theorem exists_linearEquiv_shrink_of (o : Manifold.Orientation I W) (R : Type*) [CommRing R]
    (A : Rˣ)
    (hsub : ∀ ξ : Fin k → ℝ → W, IsFramedPoints I univ ξ → ∀ (i : Fin k) (φ : ℝ → ℝ),
      IsSubArcParam φ → SubBandEquivalent I o ξ (Function.update ξ i (ξ i ∘ φ)) R A)
    {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) {δ : Fin k → ℝ}
    (hδ : ∀ i, 0 < δ i ∧ δ i ≤ 1) :
    ∃ e : Directed.RelSkeinModule o univ ξ R A ≃ₗ[R]
      Directed.RelSkeinModule o univ (fun i t => ξ i (δ i * t)) R A,
      ∀ L K : Set W, Directed.IsRelFramingOf I univ ξ L K →
        ∃ L', Directed.IsRelFramingOf I univ (fun i t => ξ i (δ i * t)) L' K ∧
          e (Directed.RelSkeinModule.mk o univ ξ R A L) =
            Directed.RelSkeinModule.mk o univ (fun i t => ξ i (δ i * t)) R A L' := by
  have hφ : ∀ i, IsSubArcParam fun t => δ i * t := fun i => by
    have := IsSubArcParam.affine (c := δ i) (d := 0) (hδ i).1 (by linarith [(hδ i).2])
      (by linarith [(hδ i).2])
    simpa using this
  obtain ⟨e, he⟩ := subBandEquivalent_subArcs_of o R A hsub hξ hφ
  exact ⟨e, fun L K hL => SubBandEquivalent.exists_isRelFramingOf hξ hφ (fun i => mul_zero _)
    (fun i t _ => rfl) he hL⟩

end Skein
