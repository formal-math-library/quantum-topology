/-
The complexes of a contact form from trajectories for the given orientation.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.Complexes
import Canon.Lemmas.SeibergWitten.VortexSurface.HighReducibles

/-!
# The complex of the opposite data

The complexes of “from” monopole Floer cohomology belong to the opposite orientation.  Up to signs,
their differential counts the trajectories for the given one.

## Main result

* `SeibergWitten.VortexSurface.IsReebPath.exists_mem_reebComplexes`
-/

open scoped ContDiff Quaternion
open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

/-- The data of the opposite path. -/
theorem FurtherProofs.MonopoleKnot.DataPath.datum_opposite {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] (P : DataPath Y) (t : ℝ) : P.opposite.datum t = (P.datum t).opposite := by
  unfold datum SliceDatum.opposite
  congr 1
  · funext y
    simp [DataPath.opposite]
  · funext x
    simp [DataPath.opposite, oppositeField]

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ} {P : DataPath Y}

/-- **The complex of the opposite data**, with the signs of the degrees.  It has all monopoles of
degree at least `-r`. -/
theorem IsReebPath.exists_mem_reebComplexes {R : Type*} [CommRing R]
    (hR : SliceDatum.HasOppositeCounts R) (hP : IsReebPath P o α v) {N : ℕ}
    (hN : (P.datum 0).HasDegreePeriod N) (c : ℝ) : ∀ᶠ r in atTop, ∀ δ > 0, ∃ ρ > 0,
      ∀ (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)
        (hq : IsTame (P.datum r).isLocalFrameOn (P.datum r).field q),
        (P.datum r).IsSmallChange ρ q →
        IsAdmissiblePerturbation (P.datum r).isLocalFrameOn (P.datum r).field q →
        ∀ (d : ((P.datum r).perturb hq).OrientationData) {s : ZMod N → ℤˣ}
          (hs : ∀ k, s (k - 1) = -s k), ∃ K ∈ reebComplexes P N c r δ,
          ∃ (i : K.Generator → ((P.datum r).perturb hq).BlownUpClass) (ε : K.Generator → Rˣ),
            Function.Injective i ∧
            (∀ a, ∃ x, FurtherProofs.MonopoleKnot.IsMonopole (P.datum r).isLocalFrameOn
              (P.datum r).field q x ∧ (i a).IsRepresentedBy _ _ _ (blowUp (P.datum r).frame x)) ∧
            (∀ x k, FurtherProofs.MonopoleKnot.IsMonopole (P.datum r).isLocalFrameOn
                (P.datum r).field q x → ((P.datum r).perturb hq).HasDegree x k → -r ≤ k →
              ∃ a, (i a).IsRepresentedBy _ _ _ (blowUp (P.datum r).frame x)) ∧
            (∀ a b,
              ((K.twist (LevelComplex.periodic_two hs)).differential (Finsupp.single a 1) b : R) =
                ε a * ε b * integralRigid d (i b) (i a)) ∧
            ∀ a x k, (i a).IsRepresentedBy _ _ _ (blowUp (P.datum r).frame x) →
              ((P.datum r).perturb hq).HasDegree x k → K.degree a = ((-k : ℤ) : ZMod N) ∧
                ∀ l : ℤ, K.level a l =
                  (Real.pi * r)⁻¹ * -((P.datum r).perturb hq).value x (k + l) + c := by
  filter_upwards [hP.eventually_hasHighReducibles] with r hr δ hδ
  have hN' : (P.opposite.datum r).HasDegreePeriod N :=
    hasPeriod_of_conjugate (h := 1) contMDiff_const (by simp) (fun y => by
      simp [DataPath.opposite]) hN
  rw [P.datum_opposite] at hr hN'
  refine ⟨min δ (3 + ‖imQCLM‖)⁻¹, by positivity, fun q hq hqs ha d s hs => ?_⟩
  obtain ⟨K, hK, d', p, σ, j, h⟩ := hr.exists_mem_complexes rfl hN' (Real.pi * r)⁻¹ c
    (min_le_right _ _) hq hqs ha
  obtain ⟨i, ε, hi, him, hiA, hε⟩ := h.exists_of_opposite (D := (P.datum r).perturb hq) hR ha d hs
  refine ⟨K, ?_, i, ε, hi, him, fun x k hx hk hkr => hiA x k hx hk ?_, hε⟩
  · rw [reebComplexes, DataPath.complexes, P.datum_opposite]
    exact SliceDatum.monotone_complexes _ _ _ _ _ _ (min_le_left _ _) hK
  · have := Int.le_floor.2 (show ((-k : ℤ) : ℝ) ≤ r by push_cast; linarith)
    omega

end SeibergWitten.VortexSurface
