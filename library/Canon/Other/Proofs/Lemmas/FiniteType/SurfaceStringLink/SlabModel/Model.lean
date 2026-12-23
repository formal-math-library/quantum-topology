import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Exists
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.MapImage
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Sides
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Surjective

/-!
# The slab model of string links in a surface

String links in a compact connected oriented thickened surface come, up to isotopy, from tangles
in a slab off finitely many vertical lines, and composition on either side comes from gluing into
a side of the slab.

## Main results

* `Canon.exists_slabModel`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [CompactSpace S] [ConnectedSpace S]

/-- A compact connected oriented thickened surface has a slab map through which every string link
comes from a tangle up to isotopy and with two sides that realise composition. -/
theorem exists_slabModel (o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval))
    {n : ℕ} (x : Fin n → S) (hx : ∀ i, I.IsInteriorPoint (x i)) (hxi : Function.Injective x) :
    ∃ (h : ℕ) (F : SlabMap o x h),
      (∀ L : SurfaceStringLink I x, ∃ γ L', F.IsImage γ L' ∧ L.IsIsotopic L') ∧
      ∃ top bot : SlabSide n h, F.Realises top (fun L C L' => L.IsComposite C L') ∧
        F.Realises bot fun L C L' => C.IsComposite L L' := by
  obtain ⟨B, hB, hdisj⟩ := exists_bandSurface_isCompressible o x hx hxi
  obtain ⟨R⟩ := BandSurface.exists_squeeze hdisj
  obtain ⟨F, hT, ψ, hψ, hmono, hid, hline⟩ := B.exists_slabMap o
  exact ⟨_, F, fun L => BandSurface.exists_isImage_isotopic hB R F hT L,
    F.exists_slabSides hT R hψ hmono hid hline⟩

end Canon
