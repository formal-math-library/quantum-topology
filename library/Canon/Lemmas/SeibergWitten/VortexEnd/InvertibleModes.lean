/-
The modes of the clocks along an invertible surface.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.InvertibleSurface
import Canon.Lemmas.SeibergWitten.VortexSurface.ConcentratedModes
import Canon.Lemmas.SeibergWitten.VortexSurface.DualBound

/-!
# The modes of the clocks along an invertible surface

The linearised equations along an invertible surface, together with the modes of the clocks, bound
variations near the surface. So do their adjoints.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasInverse.isConcentrated_hasCurveBound`
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

omit [T2Space Y] [CompactSpace Y] in
/-- No fields at all are concentrated. -/
theorem isConcentrated_of_isEmpty {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {σ : ℝ → Y → ℍ[ℝ]} {Z : Set (ℝ × Y)} {ι : Type*} [IsEmpty ι]
    {G : ι → ℝ → ℝ → Y → SpinorPair} : IsConcentrated e σ Z G :=
  ⟨isEmptyElim, ⟨0, isEmptyElim⟩, fun _ _ _ => ⟨0, isEmptyElim⟩⟩

/-- The modes of the clocks are concentrated on the zeros that the clocks see. With them the
linearised equations along an invertible surface bound variations, and so do their adjoints. -/
theorem StillSet.HasInverse.isConcentrated_hasCurveBound
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type} {N : StillSet he u J} {χ : J → Y → ℝ}
    {v : ℝ → Y → Fin 3 → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {n : ℕ} {b : Fin n → ℝ → ℝ}
    {η : Fin n → Y → Fin 3 → ℝ} {S l L r d κ K : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
    {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {W : Set Y} {Z Z' : Set (ℝ × Y)} {f : ℂ → ℝ} (hκ : 0 < κ)
    (hf : IsProfile κ f) (h : N.HasInverse χ v T k m m' b η S l L r σ P B d foot W Z Z' K)
    (hS : IsCurveSetting he u v
      (simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}) σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) (hη : ∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i)) :
    let q := fun i => clockNormal he u v σ (b i) (η i)
    let G := fun i ρ => unitMode he u v κ f σ d foot (q i) ρ
    IsConcentrated e σ {p | σ p.1 p.2 = 0 ∧ ∃ i, q i p.1 p.2 ≠ 0} G ∧ IsConcentrated e σ Z' G ∧
      HasCurveBound he u v κ f σ P B d foot (-1) G (fun (_ : Fin 0) _ _ _ => 0) Z Z' (2 * K)
        (1 / 4) ∧
      HasCurveBound he u v κ f σ P B d foot 1 (fun (_ : Fin 0) _ _ _ => 0) G Z Z' K (1 / 4) := by
  intro q G
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hq (i : Fin n) : IsTestField univ (q i) ∧
      (∀ t y, imQ (v t y) * q i t y = q i t y * imQ (direction he u y)) ∧
      ∀ t y, σ t y = 0 → q i t y ≠ 0 → (t, y) ∈ Z' :=
    ⟨isTestField_clockNormal hσ.contMDiff hn hS.contMDiff (hη i).1 (hη i).2.1 (hη i).2.2,
      imQ_mul_clockNormal hn1 hS.dotProduct_self,
      fun t y h1 h2 => (h.mem_of_clockNormal_ne_zero (t, y) h1 i h2).1.1⟩
  have hZ : closure {p : ℝ × Y | σ p.1 p.2 = 0 ∧ ∃ i, q i p.1 p.2 ≠ 0} ⊆ Z' :=
    closure_minimal (fun p hp => hp.2.elim fun i hi => (hq i).2.2 _ _ hp.1 hi) h.isClosed
  have h1 := isConcentrated_unitMode hS hσ ⟨isClosed_closure, hZ.trans h.subset_interior⟩ hf hκ
    fun i => ⟨(hq i).1, fun t y h0 hi => subset_closure ⟨h0, i, hi⟩⟩
  refine ⟨⟨h1.isTestField, h1.exists_pathMean_le, fun χ hχ h0 => h1.exists_pathMean_smul_le χ hχ
    fun t y hp _ => ?_⟩, isConcentrated_unitMode hS hσ ⟨h.isClosed, h.subset_interior⟩ hf hκ
      fun i => ⟨(hq i).1, (hq i).2.2⟩, ?_, h.isDualSolvable.hasCurveBound hS h.subset
        ⟨h.isClosed, h.subset_interior⟩ hq hf hκ h.nonneg (by norm_num)⟩
  · exact closure_minimal (t := {p : ℝ × Y | χ p.1 p.2 = 0}) (fun p hp => h0 _ _ hp hp.1)
      (isClosed_eq hχ.contMDiff.continuous continuous_const) hp
  · have h2 := h.isSolvableWith.hasCurveBound hS hq hf hκ h.nonneg (by norm_num) (by norm_num)
      (H := fun (_ : Fin 0) _ _ _ => 0)
    norm_num at h2
    exact h2

end SeibergWitten.VortexEnd
