/-
Fields of a given class that are opposite to the flow near closed orbits.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.ChernExists
import Canon.Lemmas.SeibergWitten.ConjugationHomologous
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeTurn

/-!
# Fields that are opposite to the flow near closed orbits

A unit field is homotopic to a constant in a tube, so it is conjugate to the constant by a map to
the unit quaternions. As this map extends, each class has a field that is opposite to the flow near
given closed orbits.

## Main results

* `SeibergWitten.VortexSurface.exists_direction_eq`: this statement.
-/

open Filter Manifold Set
open scoped ContDiff Manifold Quaternion Matrix

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {ι : Type*} [Finite ι] {T : ι → LinearTube e}

/-- **Fields that are opposite to the flow** near closed orbits exist in each class. -/
theorem exists_direction_eq (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ (u : (y : Y) → TangentSpace (𝓡 3) y)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y)) ∧
      Manifold.VectorFieldClass.mk u hu = t ∧
      ∃ d > 0, ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < d → direction he u (T i p) = ![-1, 0, 0] := by
  obtain ⟨⟨w, hw⟩, rfl⟩ := Quotient.exists_rep t
  obtain ⟨u, hu, hus, huw⟩ := FloerAnalysis.SpinAdmissible.exists_contMDiff_field he hw
  choose ρ g hρ hg hgp hg1 using fun i => exists_turn_near (T i).period_pos (T i).radius_pos
    (T i).contMDiffOn (fun t z hz => (((T i).eq_iff (t, z) (t + (T i).period, z) hz hz).2
      ⟨rfl, 1, by simp⟩).symm)
    (contMDiff_direction he u hus hu.2.1) fun y => dotProduct_direction_self he u (hu.2.1 y)
  obtain ⟨G, d, hd0, hG, hG1, hGT, -⟩ :=
    exists_unit_eq_tube he hd hρ hg hgp fun i p hp => (hg1 i p hp).1
  obtain ⟨u', hu0', hus', hu'⟩ := exists_conjugate_field (he := he) hu.2.1 hus hG hG1
  refine ⟨u', isRelativeVectorField_of_contMDiff hus' hu0', hus', ?_, ?_⟩
  · have h := homologous_of_conjugation he hus hu.2.1 hus' hu0' hG.continuous hG1 hu'
    have h1 : Manifold.VectorFieldClass.mk u' (isRelativeVectorField_of_contMDiff hus' hu0') =
        Manifold.VectorFieldClass.mk u hu := Quotient.sound h
    exact h1.trans huw
  · obtain ⟨δ, hδ, hδ0⟩ := ((eventually_all.2 fun i => Ioo_mem_nhdsGT (hρ i).1).and
      (Ioo_mem_nhdsGT hd0)).exists
    refine ⟨δ, hδ0.1, fun i p hp => ?_⟩
    have h := hu' (T i p)
    rw [hGT i p (hp.trans hδ0.2), ← (hg1 i p (hp.trans (hδ i).2)).2] at h
    simpa only [imVec_imQ] using congrArg imVec h

end SeibergWitten.VortexSurface
