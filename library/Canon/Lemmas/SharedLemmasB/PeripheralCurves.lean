/-
Peripheral loops of a surface of finite type, in the surface and in its completion.
-/
import Canon.Lemmas.Skein.Centre.PeripheralCentral
import Canon.Lemmas.Surface.PeripheralAroundLoop
import Canon.Lemmas.Surface.PolygonHausdorff
import Canon.Skein.Surface.SimpleDiagram

/-!
# Peripheral loops of surfaces of finite type

A peripheral loop of a punctured surface bounds, in the surface itself, a closed disc without its
centre.  In the closed surface that has the punctures filled in, it bounds a closed disc with
exactly one puncture.  For a surface of finite type these are the same loops.

## Main result

* `SharedLemmasB.PeripheralCurves.isPeripheralCurve_iff`.
-/

open Set

namespace SharedLemmasB.PeripheralCurves

/-- **Peripheral loops are seen in the surface and in its completion.**  A subset of a surface of
finite type bounds in the closed surface a disc with exactly one puncture if and only if it bounds
in the surface of finite type a closed disc without its centre. -/
theorem isPeripheralCurve_iff {g : ℕ} {V : Finset (ClosedSurface g)}
    {C : Set (FiniteTypeSurface g V)} :
    FiniteTypeSurface.IsPeripheralCurve C ↔ Surface.IsPeripheralLoop C := by
  have hV : (range (Subtype.val : FiniteTypeSurface g V → ClosedSurface g))ᶜ = V := by
    ext x
    simp
  have : T2Space (ClosedSurface g) := Canon.Skein.ClosedSurface.t2Space g
  constructor
  · rintro ⟨e, he, hC, v, ⟨hvV, hv⟩, huniq⟩
    refine Surface.IsPeripheralLoopAround.isPeripheralLoop (v := v) Topology.IsEmbedding.subtypeVal
      (Surface.isPeripheralLoopAround_iff.2 ⟨?_, e, he, hC, ?_⟩)
    · rintro ⟨x, -, rfl⟩
      exact x.2 hvV
    · rw [hV]
      exact eq_singleton_iff_unique_mem.2 ⟨⟨hv, hvV⟩, fun w hw => huniq w ⟨hw.2, hw.1⟩⟩
  · intro h
    have hopen : Topology.IsOpenEmbedding (Subtype.val : FiniteTypeSurface g V → ClosedSurface g) :=
      V.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
    obtain ⟨v, -, h'⟩ := h.exists_isPeripheralLoopAround hopen (by rw [hV]; exact V.finite_toSet)
    obtain ⟨-, e, he, hC, hv⟩ := Surface.isPeripheralLoopAround_iff.1 h'
    rw [hV] at hv
    have hv' := eq_singleton_iff_unique_mem.1 hv
    exact ⟨e, he, hC, v, ⟨hv'.1.2, hv'.1.1⟩, fun w hw => hv'.2 w ⟨hw.2, hw.1⟩⟩

end SharedLemmasB.PeripheralCurves
