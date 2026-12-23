/-
Monopole Floer groups with signs over the field with two elements.
-/
import Canon.Lemmas.MonopoleFloer.ModTwo.Complex

/-!
# Monopole Floer groups over the field with two elements

The monopole Floer groups over a commutative ring are defined with the signs of trajectories.  Each
trajectory that the complexes count has exactly one sign, and the critical classes have
orientations.  So over the field with two elements the groups are those of the numbers of
trajectories modulo two.

## Main results

* `Supplements.Monopole.isCheckHomology_zmodTwo_iff`: the “to” homology.
* `Supplements.Monopole.isHatCohomology_zmodTwo_iff`: the “from” cohomology.
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold MonopoleFloer

noncomputable section

namespace Supplements.Monopole

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The “to” homology with signs**, over the field with two elements, is that of the numbers of
trajectories modulo two. -/
theorem isCheckHomology_zmodTwo_iff {V : ModuleCat.{0} (ZMod 2)[X]} :
    IsCheckHomology o s V ↔ IsCheckHomologyModTwo o s V := by
  borelize Y
  have key {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
      (h : IsFloerDatum o s he u q) (d : OrientationData he u q) {p : Y}
      (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ}) :=
    have hn := funext₂ fun a b => intCast_integralRigid h.2.2.2.1 h.2.2.2.2 d (a := a) (b := b)
    have hb := funext₂ fun a b =>
      intCast_integralRigidReducible h.2.2.2.1 h.2.2.2.2 d (a := a) (b := b)
    have hm := funext₂ fun a b => intCast_integralCut h.2.2.2.1 h.2.2.2.2 d σ (a := a) (b := b)
    have hr := funext₂ fun a b =>
      intCast_integralCutReducible h.2.2.2.1 h.2.2.2.2 d σ (a := a) (b := b)
    And.intro (congrArg₂ (checkMatrix (irreducibleClasses he u q) (stableClasses he u q)
        (unstableClasses he u q)) hn hb)
      (congr (congr (congrArg₂ (checkMapMatrix (irreducibleClasses he u q) (stableClasses he u q)
        (unstableClasses he u q)) hn hb) hm) hr)
  constructor
  · rintro ⟨hY, e, he, u, q, h, d, p, σ, g⟩
    dsimp only at g
    rw [(key h d σ).1, (key h d σ).2] at g
    exact ⟨hY, e, he, u, q, h, p, σ, σ.2, g⟩
  · rintro ⟨hY, e, he, u, q, h, p, σ, hσ, g⟩
    obtain ⟨d⟩ := h.nonempty_orientationData
    refine ⟨hY, e, he, u, q, h, d, p, ⟨σ, hσ⟩, ?_⟩
    dsimp only
    rw [(key h d ⟨σ, hσ⟩).1, (key h d ⟨σ, hσ⟩).2]
    exact g

/-- **The “from” cohomology with signs**, over the field with two elements, is that of the numbers of
trajectories modulo two. -/
theorem isHatCohomology_zmodTwo_iff {V : ModuleCat.{0} (ZMod 2)} :
    IsHatCohomology o s V ↔ IsHatCohomologyModTwo o s V := by
  borelize Y
  have key {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
      (h : IsFloerDatum o s he u q) (d : OrientationData he u q) :=
    congrArg₂ (hatMatrix (irreducibleClasses he u q) (stableClasses he u q)
      (unstableClasses he u q))
      (funext₂ fun a b => intCast_integralRigid h.2.2.2.1 h.2.2.2.2 d (a := a) (b := b))
      (funext₂ fun a b => intCast_integralRigidReducible h.2.2.2.1 h.2.2.2.2 d (a := a) (b := b))
  constructor
  · rintro ⟨hY, e, he, u, q, h, d, g⟩
    dsimp only at g
    rw [key h d] at g
    exact ⟨hY, e, he, u, q, h, g⟩
  · rintro ⟨hY, e, he, u, q, h, g⟩
    obtain ⟨d⟩ := h.nonempty_orientationData
    refine ⟨hY, e, he, u, q, h, d, ?_⟩
    dsimp only
    rw [key h d]
    exact g

end Supplements.Monopole
