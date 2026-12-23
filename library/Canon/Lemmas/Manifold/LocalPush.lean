/-
Images of vector fields under local diffeomorphisms.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Images of vector fields under local diffeomorphisms

Near the image of a point at which a map is a local diffeomorphism there is a smooth vector field
that consists of images of the vectors of a given one.

## Main results

* `Manifold.exists_localPush`
-/

open Set
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E E' H H' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- **The image of a vector field** near the image of a point. -/
theorem exists_localPush {c : M → M'} {q₀ : M} (hc : IsLocalDiffeomorphAt I I' ∞ c q₀)
    {Y : (q : M) → TangentSpace I q}
    (hY : ContMDiff I I.tangent ∞ fun q => (⟨q, Y q⟩ : TangentBundle I M)) {O : Set M}
    (hO : O ∈ 𝓝 q₀) :
    ∃ U ∈ 𝓝 (c q₀), ∃ Z : (w : M') → TangentSpace I' w,
      ContMDiffOn I' I'.tangent ∞ (fun w => (⟨w, Z w⟩ : TangentBundle I' M')) U ∧
        ∀ w ∈ U, ∃ q ∈ O, c q = w ∧ Z w = (mfderiv I I' c q (Y q) : E') := by
  obtain ⟨Φ, hΦ, hEq⟩ := hc
  set e := Φ.toOpenPartialHomeomorph
  have hu : UniqueMDiffOn I e.source := e.open_source.uniqueMDiffOn
  have hT : ContMDiffOn I.tangent I'.tangent ∞ (tangentMapWithin I I' e e.source)
      (Bundle.TotalSpace.proj ⁻¹' e.source) :=
    Φ.contMDiffOn_toFun.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hu
  have hinv : ContMDiffOn I' I ∞ e.symm e.target := Φ.contMDiffOn_invFun
  have hd : ∀ q ∈ e.source, MDifferentiableAt I I' e q := fun q hq =>
    (Φ.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hU : IsOpen (e.target ∩ e.symm ⁻¹' interior O) :=
    e.symm.isOpen_inter_preimage isOpen_interior
  refine ⟨e.target ∩ e.symm ⁻¹' interior O, hU.mem_nhds ?_,
    fun w => (mfderiv I I' e (e.symm w) (Y (e.symm w)) : E'), ?_, fun w hw => ?_⟩
  · have h1 : c q₀ = e q₀ := hEq hΦ
    rw [h1]
    refine ⟨e.map_source hΦ, ?_⟩
    rw [mem_preimage, e.left_inv hΦ]
    exact mem_interior_iff_mem_nhds.2 hO
  · refine ((hT.comp (hY.comp_contMDiffOn hinv) fun w hw => e.map_target hw).mono
      inter_subset_left).congr fun w hw => ?_
    have hs := e.map_target hw.1
    change _ = tangentMapWithin I I' e e.source ⟨e.symm w, Y (e.symm w)⟩
    rw [tangentMapWithin_eq_tangentMap (hu _ hs) (hd _ hs)]
    have h2 : ∀ (w' : M') (v : E'), w = w' →
        (⟨w, v⟩ : TangentBundle I' M') = ⟨w', v⟩ := fun w' v h => by rw [h]
    exact h2 _ _ (e.right_inv hw.1).symm
  · have hs := e.map_target hw.1
    have h1 : c =ᶠ[𝓝 (e.symm w)] e := Filter.eventually_of_mem (e.open_source.mem_nhds hs) hEq
    exact ⟨e.symm w, interior_subset hw.2, h1.eq_of_nhds.trans (e.right_inv hw.1),
      by rw [h1.mfderiv_eq]; rfl⟩

end Manifold
