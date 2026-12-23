import Canon.Lemmas.Manifold.SeamDiffeomorph
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# The diffeomorphism between two gluings along a face preserves orientation

Let an oriented manifold `X` be glued from two oriented pieces `A` and `B` along a face `F`, by
maps `j₁ : A → X` and `j₂ : B → X` that preserve orientation off the face, and let `X'` be glued
from the same pieces by `j₁'` and `j₂'` in the same way. A local diffeomorphism of `X` to `X'`
that matches the pieces preserves orientation: off the face because the inclusions do, and on
the face because each of its points is joined to a point off the face by a segment of the collar.

## Main results

* `Manifold.Orientation.preserves_of_seam`: the map matching two gluings of the same oriented
  pieces preserves orientation.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I 1 B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I 1 X']
  {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
  {j₁ : A → X} {j₂ : B → X} {j₁' : A → X'} {j₂' : B → X'}
  {oA : Orientation I A} {oB : Orientation I B} {oX : Orientation I X} {oX' : Orientation I X'}

/-- **The map between two gluings of the same oriented pieces preserves orientation.** Let `c₁`
be an injective collar of a face `F` in `A`, and let `j₁ : A → X` and `j₂ : B → X` cover `X`,
agree on the face, be orientation-preserving local diffeomorphisms off the face, and be such
that the map `ℝ × F → X` made of `j₁ ∘ c₁` on `s ≤ 0` and of `j₂ ∘ c₂` on `0 < s` is a local
diffeomorphism at the points `(0, y)`. If `j₁' : A → X'` and `j₂' : B → X'` preserve orientation
off the face as well, then a local diffeomorphism `Φ : X → X'` which matches `j₁` with `j₁'`
and `j₂` with `j₂'` preserves orientation. -/
theorem Orientation.preserves_of_seam {Φ : X → X'} (hΦ : IsLocalDiffeomorph I I ∞ Φ)
    (h₁ : ∀ a, Φ (j₁ a) = j₁' a) (h₂ : ∀ b, Φ (j₂ b) = j₂' b)
    (hcov : range j₁ ∪ range j₂ = univ)
    (hface : ∀ y : F, j₁ (c₁ (halfLineMk 0, y)) = j₂ (c₂ (halfLineMk 0, y)))
    (hc₁ : Injective c₁)
    (hoff₁ : ∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt I I ∞ j₁ a ∧ oA.PreservesAt oX j₁ a)
    (hoff₂ : ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt I I ∞ j₂ b ∧ oB.PreservesAt oX j₂ b)
    (hseam : ∀ y : F, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞
      (fun p : ℝ × F => if p.1 ≤ 0 then j₁ (c₁ (halfLineMk (-p.1), p.2))
        else j₂ (c₂ (halfLineMk p.1, p.2))) (0, y))
    (hoff₁' : ∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} → oA.PreservesAt oX' j₁' a)
    (hoff₂' : ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} → oB.PreservesAt oX' j₂' b) :
    oX.Preserves oX' Φ := by
  have hd : ∀ x, MDifferentiableAt I I Φ x := fun x => (hΦ x).mdifferentiableAt (by simp)
  have off₁ : ∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} → oX.PreservesAt oX' Φ (j₁ a) := fun a ha =>
    Orientation.PreservesAt.of_comp_right (hoff₁ a ha).2
      (by rw [show Φ ∘ j₁ = j₁' from funext h₁]; exact hoff₁' a ha) (hd _)
      ((hoff₁ a ha).1.mdifferentiableAt (by simp))
  have off₂ : ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} → oX.PreservesAt oX' Φ (j₂ b) := fun b hb =>
    Orientation.PreservesAt.of_comp_right (hoff₂ b hb).2
      (by rw [show Φ ∘ j₂ = j₂' from funext h₂]; exact hoff₂' b hb) (hd _)
      ((hoff₂ b hb).1.mdifferentiableAt (by simp))
  have key : ∀ y : F, oX.PreservesAt oX' Φ (j₁ (c₁ (halfLineMk 0, y))) := by
    intro y
    obtain ⟨Ψ, hp, hΨ⟩ := hseam y
    have hopen : IsOpen {s : ℝ | (s, y) ∈ Ψ.source} :=
      Ψ.open_source.preimage (continuous_id.prodMk continuous_const)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 hp
    have hmem : ∀ s ∈ Icc (-(δ / 2)) (0 : ℝ), (s, y) ∈ Ψ.source := fun s hs =>
      hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;>
        linarith [hs.1, hs.2])
    have hγ : ContinuousOn (fun s : ℝ => j₁ (c₁ (halfLineMk (-s), y))) (Icc (-(δ / 2)) 0) := by
      have hc : ContinuousOn (fun s : ℝ => Ψ (s, y)) (Icc (-(δ / 2)) 0) :=
        Ψ.contMDiffOn.continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn hmem
      refine hc.congr fun s hs => ?_
      have h := hΨ (hmem s hs)
      simp only [if_pos hs.2] at h
      exact h
    have hU : IsPreconnected ((fun s : ℝ => j₁ (c₁ (halfLineMk (-s), y))) '' Icc (-(δ / 2)) 0) :=
      isPreconnected_Icc.image _ hγ
    have hoff : c₁ (halfLineMk (δ / 2), y) ∉ c₁ '' {p | p.1.1 0 = 0} := by
      rintro ⟨p, hp0, hpe⟩
      have hp1 : p.1 = halfLineMk (δ / 2) := congrArg Prod.fst (hc₁ hpe)
      have h2 : halfLineCoord (halfLineMk (δ / 2)) = 0 := by rw [← hp1]; exact hp0
      rw [halfLineCoord_mk_of_nonneg (by linarith)] at h2
      linarith
    have h0 := Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (o := oX) (o' := oX') (by simp) hU (fun x _ => hΦ x)
      (x₀ := j₁ (c₁ (halfLineMk (δ / 2), y)))
      ⟨-(δ / 2), left_mem_Icc.2 (by linarith), by simp⟩ (off₁ _ hoff)
      (x := j₁ (c₁ (halfLineMk 0, y))) ⟨0, right_mem_Icc.2 (by linarith), by simp⟩
    exact h0
  intro x
  rcases (mem_union x _ _).1 (hcov ▸ mem_univ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · by_cases ha : a ∈ c₁ '' {p | p.1.1 0 = 0}
    · obtain ⟨p, hp, rfl⟩ := ha
      rw [eq_halfLineMk_zero_prod hp]
      exact key p.2
    · exact off₁ a ha
  · by_cases hb : b ∈ c₂ '' {p | p.1.1 0 = 0}
    · obtain ⟨p, hp, rfl⟩ := hb
      rw [eq_halfLineMk_zero_prod hp, ← hface]
      exact key p.2
    · exact off₂ b hb

end Manifold

end
