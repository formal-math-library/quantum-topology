import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeFrame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TurnedFieldCrossing

/-!
# The charge of adapted fields as a difference of two invariants

Read in space, adapted fields are independent off the link and the circles of zeros, and turn
transversely at these: on a chain with boundary off the zeros they make a turn whose degree is
the linking with the circles of zeros.

## Main results

* `Canon.Link.IsChargeField.isTurn_of_eventuallyEq_one`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.Link

open FieldDegree

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L C : Link} {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {v : NonsingularVectorField 3 M}
  {w : ∀ x : M, TangentSpace (𝓡 3) x} {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The zeros of adapted fields lie in the complement of the link. -/
theorem IsChargeField.image_subset_complement (hc : L.IsChargeField τ ψ σ v w C) :
    C.image ⊆ L.complement := fun x hx => by
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
  exact hc.2.2.2.1 j t

/-- Adapted fields read in space make a turn off the link, for any weight equal to one near the
zeros. -/
theorem IsChargeField.isTurn_of_eventuallyEq_one (hg : L.IsSurgeryGluing o τ ψ σ)
    (hc : L.IsChargeField τ ψ σ v w C) (hρ : ContinuousOn ρ L.complement)
    (hρC : ∀ x ∈ C.image, ρ =ᶠ[𝓝 x] fun _ => 1) :
    IsTurn L.complement C.image (pullVector (ψ ∘ toSphereThree) fun q => v q)
      (pullVector (ψ ∘ toSphereThree) w) ρ where
  continuousOn_left x hx := (continuousAt_pullVector (hg.isLocalDiffeomorphAt_exterior hx)
    v.continuous_toFun).continuousWithinAt
  continuousOn_right x hx := (continuousAt_pullVector (hg.isLocalDiffeomorphAt_exterior hx)
    hc.1).continuousWithinAt
  continuousOn_weight := hρ
  ne_zero x hx h0 := v.ne_zero (ψ (toSphereThree x)) <| by
    have := differential_pullVector (s := fun q => v q) (hg.isLocalDiffeomorphAt_exterior hx)
    rw [h0, map_zero] at this
    exact this.symm
  independent x hx hxC := hc.linearIndependent_pullVector hg hx hxC
  weight_eq_one := hρC

/-- The degree of the turn of adapted fields on a chain with boundary off the zeros. -/
theorem IsChargeField.turn_degree_eq (hg : L.IsSurgeryGluing o τ ψ σ)
    (hc : L.IsChargeField τ ψ σ v w C) (hρ : ContinuousOn ρ L.complement)
    (hρC : ∀ x ∈ C.image, ρ =ᶠ[𝓝 x] fun _ => 1) (S : singularChains ↥L.complement 2)
    {y : singularChains ↥C.complement 1}
    (hy : pushChain (subtypeInclusion C.complement) 1 y =
      pushChain (subtypeInclusion L.complement) 1 (singularBoundary _ 1 S)) :
    (hc.isTurn_of_eventuallyEq_one hg hρ hρC).degree S =
      -∑ j, evalChain (C.linkingCocycle j) (pushChain C.complementMap 1 y) := by
  refine (hc.isTurn_of_eventuallyEq_one hg hρ hρC).degree_eq_neg_sum_linkingCocycle
    L.isCompact_image.isClosed.isOpen_compl
    hc.image_subset_complement (fun j t => ?_) (fun j t => ?_) S hy
  · exact pullVector_eq_of_differential (hg.isLocalDiffeomorphAt_exterior (hc.2.2.2.1 j t))
      (by rw [map_zero]; exact (hc.2.2.2.2.1 j t).symm)
  · obtain ⟨v₀, W, hv₀, hW, hWd, hpos⟩ := hc.2.2.2.2.2.2 j t
    have hev : pullVector (ψ ∘ toSphereThree) w =ᶠ[𝓝 (C.curve j t)] W := by
      filter_upwards [hW, L.isCompact_image.isClosed.isOpen_compl.mem_nhds (hc.2.2.2.1 j t)]
        with x hx hxL
      exact pullVector_eq_of_differential (hg.isLocalDiffeomorphAt_exterior hxL) hx
    refine ⟨fderiv ℝ W (C.curve j t), hWd.hasFDerivAt.congr_of_eventuallyEq hev,
      fun a b hab => ?_⟩
    rw [pullVector_eq_of_differential (hg.isLocalDiffeomorphAt_exterior (hc.2.2.2.1 j t)) hv₀]
    exact hpos a b hab

/-- A longitude in a thin part of a tube links the zeros as its component does. -/
theorem linkingNumber_longitude_eq_of_thin (hτ : L.IsOpenTubeFamily τ) {i : Fin L.numComponents}
    {z : ℂ} {j : Fin C.numComponents}
    (hthin : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, τ i (t, (s : ℂ) * z) ∉ C.image)
    (h : AreDisjointLoops (C.curve j) (L.curve i))
    (h' : AreDisjointLoops (C.curve j) fun t => τ i (t, z)) :
    Canon.linkingNumber h' = Canon.linkingNumber h := by
  refine (GridPolygon.linkingNumber_eq_of_deformation h h'
    (H := fun u t => τ i (t, ((max 0 (min 1 u) : ℝ) : ℂ) * z))
    ((hτ.smooth i).continuous.comp (by fun_prop)) (fun u => ?_) (fun t => ?_) (fun t => ?_)
    fun u t s e => ?_).symm
  · simpa using hτ.periodic i 0 (((max 0 (min 1 u) : ℝ) : ℂ) * z)
  · simp [hτ.core]
  · simp
  · refine hthin t (max 0 (min 1 u)) ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ ?_
    rw [← e]
    exact mem_iUnion.2 ⟨j, s, rfl⟩

end Canon.Link

end
