/-
Frames of a manifold with a Heegaard plug that give an exact field with small handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FrameRealisation
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Rotations

/-!
# Frames for small handles

The exact field of an ellipsoid with a plug depends on a metric. Its quarter turn is the one of the
ellipsoid outside the plug, and the one of the surface on the lines of the plug off a thin set. Near
the zeros it is a multiple of a given frame. These conditions are about the lengths of vectors only.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsThinFrame`: frames with these lengths.

## Main results

* `SeibergWitten.HeegaardPlug.IsThinFrame.congr`: the conditions are about lengths.
-/

open Complex Filter Manifold Matrix Metric Module Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T u : ℝ} {E : Ellipsoid o' T} {P : Plug o ι a b c μ β}
  {α η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e f f' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {x : M}

/-- Metrics that fit do so in each of their positive frames. -/
theorem IsUnitAt.congr (hu : IsUnitAt α η f x) (hf : IsPositiveFrame o f)
    (hf' : IsPositiveFrame o f') (h : HasSameLengths f f' x) : IsUnitAt α η f' x := by
  have h1 : frameMatrix hf.isFrame f x = 1 :=
    frameMatrix_eq_of_forall_eq_sum_smul hf.isFrame fun i => by simp [Matrix.one_apply]
  have h2 : IsRotation (frameMatrix hf.isFrame f' x) :=
    hf.isRotation_of_basis one_pos _ (hf'.orientation x) (fun k => by
      rw [one_smul, IsLocalFrameOn.toBasisAt_coe, sum_frameMatrix_smul]) fun a =>
        h _ _ (sum_smul_eq hf.isFrame a).symm
  have h3 := (isUnitAt_iff hf.isFrame (by simp [h1]) α η).1 hu
  refine (isUnitAt_iff hf.isFrame (by simp [h2.2]) α η).2 ?_
  rw [h1, transpose_one, Matrix.one_mul, det_one] at h3
  rwa [h2.2, mul_eq_one_comm.1 h2.1]

/-- On a line of the plug there is one metric with the turn of the surface. -/
theorem IsPlugPair.hasSameLengths_strip (h : IsPlugPair E P u α η) {q : S × ℝ}
    (hq : q ∈ P.strip.source) (hu : IsUnitAt α η f (P.strip q)) (hu' : IsUnitAt α η f' (P.strip q))
    (ht : ∀ w : ℂ, TurnsTo η f (P.strip q)
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q (w, (0 : ℝ)))
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q (I * w, (0 : ℝ))))
    (ht' : ∀ w : ℂ, TurnsTo η f' (P.strip q)
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q (w, (0 : ℝ)))
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q (I * w, (0 : ℝ)))) :
    HasSameLengths f f' (P.strip q) := by
  refine hu.hasSameLengths hu' (fun h0 => ?_) ?_ (ht 1) (ht' 1)
  · have h1 := P.isSmoothChart_strip.mdifferentiable.mfderiv_injective hq
      (h0.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst h1)
  · exact (h.coform_apply (interior_subset (P.strip_target (P.strip.map_source hq))) _).trans
      (P.mfderiv_time_strip hq (1, 0))

/-- The metric of the frame `F` is the one of an exact field on `M` with handles `H` in the part
`thin` of the plug. Near the zeros it is a multiple of the one of `e`, in balls of radius `r`. -/
structure IsThinFrame (E : Ellipsoid o' T) (P : Plug o ι a b c μ β) (u : ℝ)
    (α η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (thin : Set (S × ℝ)) (r : ℝ) (H : Set M)
    (F : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) : Prop where
  isPositiveFrame : IsPositiveFrame o F
  size_pos : 0 < r
  isClosed_handles : IsClosed H
  handles_subset : H ⊆ interior (core β P.outer) ∩ P.time ⁻¹' Ioo (3 / 4) (9 / 4)
  strip_preimage_handles : P.strip.source ∩ P.strip ⁻¹' H ⊆ thin
  isUnitAt (x : M) (hx : x ∉ H) : IsUnitAt α η F x
  notMem_handles (x : X) (hx : x ∈ P.outer.source)
    (hx' : x ∉ β '' cylinder (2 / 3) (2 / 3) (7 / 3)) : P.outer x ∉ H
  hasSameLengths_outer (x : X) (hx : x ∈ P.outer.source)
    (hx' : x ∉ β '' cylinder (2 / 3) (2 / 3) (7 / 3)) :
    HasSameLengths (pushedFrame (𝓡 3) (𝓡 3) P.outer E.frame) F (P.outer x)
  turnsTo_strip (q : S × ℝ) (hq : q ∈ P.strip.source) (ht : q.2 ∈ Ioo (3 / 4) (9 / 4))
    (hq' : q ∉ thin) (w : ℂ) : TurnsTo η F (P.strip q)
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q (w, (0 : ℝ)))
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q (I * w, (0 : ℝ)))
  ball (i : Fin g) (f : OpenPartialHomeomorph (ℂ × ℝ) M) (hf : f = P.lower i ∨ f = P.upper i)
    (p : ℂ × ℝ) (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 < r ^ 2) : p ∈ f.source ∧ f p ∈ H ∧
      (∀ k, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (![(1, 0), (I, 0), (0, 1)] k) = e k (f p)) ∧
        HasSameLengths F (fun k x => (r / √(2 * u * r ^ 3)) • e k x) (f p)

/-- **The conditions are about lengths.** -/
theorem IsThinFrame.congr {thin : Set (S × ℝ)} {r : ℝ} {H : Set M}
    (h : IsThinFrame E P u α η e thin r H f) (hf' : IsPositiveFrame o f')
    (hl : ∀ x, HasSameLengths f f' x) : IsThinFrame E P u α η e thin r H f' where
  isPositiveFrame := hf'
  size_pos := h.size_pos
  isClosed_handles := h.isClosed_handles
  handles_subset := h.handles_subset
  strip_preimage_handles := h.strip_preimage_handles
  isUnitAt x hx := (h.isUnitAt x hx).congr h.isPositiveFrame hf' (hl x)
  notMem_handles := h.notMem_handles
  hasSameLengths_outer x hx hx' :=
    (h.hasSameLengths_outer x hx hx').trans h.isPositiveFrame.isFrame (mem_univ _) (hl _)
  turnsTo_strip q hq ht hq' w :=
    have hqH : P.strip q ∉ H := fun h' => hq' (h.strip_preimage_handles ⟨hq, h'⟩)
    (hl _).turnsTo h.isPositiveFrame.isFrame (mem_univ _) hf'.isFrame (mem_univ _)
      (h.isUnitAt _ hqH) ((h.isUnitAt _ hqH).congr h.isPositiveFrame hf' (hl _))
      (h.turnsTo_strip q hq ht hq' w)
  ball i f hf p hp :=
    have hb := h.ball i f hf p hp
    ⟨hb.1, hb.2.1, hb.2.2.1,
      (hl _).symm.trans h.isPositiveFrame.isFrame (mem_univ _) hb.2.2.2⟩

end SeibergWitten.HeegaardPlug
