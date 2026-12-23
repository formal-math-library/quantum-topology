/-
Frames of a closed three-manifold with given lengths on a part of it.
-/
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GivenLengths

/-!
# Frames of closed three-manifolds with given lengths

A closed oriented three-manifold has a smooth positive frame with given lengths on a closed set, if
the lengths are given near this set by frames that agree.  If these frames fit to a two-form and a
one-form whose product is positive, the new frame fits on the whole manifold.

## Main results

* `SeibergWitten.HeegaardPlug.exists_frame`: the frame.
-/

open Manifold Module Set
open scoped ContDiff Manifold

namespace SeibergWitten.HeegaardPlug

/-- **Frames with given lengths** near a closed set, which fit to a two-form and a one-form. -/
theorem exists_frame {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [T2Space M] [CompactSpace M]
    {α η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 3) α)
    (hη : IsSmoothForm (𝓡 3) η) {κ : Type*} {U : κ → Set M} (hU : ∀ i, IsOpen (U i))
    {f : κ → Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hf : ∀ i, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f i) (U i))
    (hff : ∀ i j, ∀ x ∈ U i ∩ U j, HasSameLengths (f i) (f j) x) {K V H : Set M} (hK : IsClosed K)
    (hKU : K ⊆ ⋃ i, U i) (hV : IsClosed V) (hVH : V ⊆ interior H)
    (hu : ∀ i, ∀ x ∈ U i, x ∉ V → IsUnitAt α η (f i) x)
    (hpos : ∀ x ∉ V, ∀ v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x),
      (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x →
        0 < ∑ k, η x (fun _ => v k) * extDeriv (𝓡 3) α x ![v (k + 1), v (k + 2)]) :
    ∃ e, IsPositiveFrame o e ∧ (∀ i, ∀ x ∈ K ∩ U i, HasSameLengths e (f i) x) ∧
      ∀ x ∉ H, IsUnitAt α η e x := by
  obtain ⟨e⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace o
  obtain ⟨e', h, h', h'', -⟩ := IsPositiveFrame.exists_frame ⟨e.isFrame, e.positive⟩ hα hη hU hf hff
    hK hKU hV hVH hu fun x hx => by
      simpa only [IsLocalFrameOn.toBasisAt_coe] using
        hpos x hx (e.isFrame.toBasisAt (mem_univ x)) (e.positive x)
  exact ⟨e', h, h', h''⟩

end SeibergWitten.HeegaardPlug
