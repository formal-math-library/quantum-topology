import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.GluedFlow
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleSides
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.SplittingNode

/-!
# Images of flows and middle surfaces under diffeomorphisms

An orientation-preserving diffeomorphism carries a flow with one source and one sink, its middle
surface and the side below it to those of the target manifold, keeping the genus and the surface.

## Main definitions

* `HeegaardFlow.map H φ`, `HeegaardFlow.MiddleSurface.map`, `SplittingNode.map`.

## Main results

* `SplittingNode.lowSide_map`, `SplittingNode.genus_map`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The image of a vector field under a diffeomorphism. -/
def fieldImage (φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) (X : M → EuclideanSpace ℝ (Fin n)) :
    N → EuclideanSpace ℝ (Fin n) :=
  fun y => differential (𝓡 n) (𝓡 n) φ (φ.symm y) (X (φ.symm y))

/-- The image of a smooth field is smooth. -/
theorem contMDiff_fieldImage (φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) {X : M → EuclideanSpace ℝ (Fin n)}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun y => (⟨y, fieldImage φ X y⟩ : TangentBundle (𝓡 n) N) := by
  have h := (φ.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp (hX.comp φ.symm.contMDiff)
  refine h.congr fun y => ?_
  refine Bundle.TotalSpace.ext (φ.apply_symm_apply y).symm (HEq.refl _)

/-- The conjugate of a flow is the flow of the image field. -/
theorem IsFlowOf.map {f : ℝ → M → M} {X : M → EuclideanSpace ℝ (Fin n)} (hf : IsFlowOf f X)
    (φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) :
    IsFlowOf (fun t y => φ (f t (φ.symm y))) (fieldImage φ X) where
  contMDiff := φ.contMDiff.comp (hf.contMDiff.comp
    (contMDiff_fst.prodMk (φ.symm.contMDiff.comp contMDiff_snd)))
  map_zero y := by rw [hf.map_zero, φ.apply_symm_apply]
  map_add s t y := by rw [φ.symm_apply_apply, hf.map_add]
  isIntegralCurve y t := by
    have h := ((φ.mdifferentiable (by simp) (f t (φ.symm y))).hasMFDerivAt).comp t
      (hf.isIntegralCurve (φ.symm y) t)
    refine h.congr_mfderiv (ContinuousLinearMap.ext fun (r : ℝ) => ?_)
    refine ((mfderiv (𝓡 n) (𝓡 n) φ (f t (φ.symm y))).map_smul r (X (f t (φ.symm y)))).trans ?_
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) => r • v)
      (congrArg (fun w => differential (𝓡 n) (𝓡 n) φ w (X w))
        (φ.symm_apply_apply (f t (φ.symm y)))).symm

omit [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- Limits of orbits of the conjugate flow are the images of the limits. -/
theorem tendsto_conjugate_iff {f : ℝ → M → M} (φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) {l : Filter ℝ} {y q : N} :
    Tendsto (fun t => φ (f t (φ.symm y))) l (𝓝 q) ↔
      Tendsto (fun t => f t (φ.symm y)) l (𝓝 (φ.symm q)) := by
  constructor
  · intro h
    simpa [comp_def] using (φ.symm.contMDiff.continuous.tendsto q).comp h
  · intro h
    simpa [comp_def] using (φ.contMDiff.continuous.tendsto (φ.symm q)).comp h

variable {M M' : ClosedOrientedManifold 3}

/-- The image of a flow with linear zeros. -/
def LinearZeroFlow.map (H : LinearZeroFlow M) (φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'.carrier) :
    LinearZeroFlow M' where
  field := fieldImage φ H.field
  flow t y := φ (H.flow t (φ.symm y))
  zeros i := (H.zeros i).map φ.toEquiv.toEmbedding
  isFlow := H.isFlow.map φ
  contMDiff_field := contMDiff_fieldImage φ H.contMDiff_field
  isLinearZero i p hp := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
    refine (H.isLinearZero i q hq).map (e := φ) isOpen_univ (mem_univ _)
      (φ.isLocalDiffeomorph q) fun x _ => ?_
    rw [fieldImage, φ.symm_apply_apply]
  exists_mem_zeros y hy := by
    have h0 : H.field (φ.symm y) = 0 :=
      (bijective_differential (φ.isLocalDiffeomorph _) (by simp)).1
        (hy.trans (map_zero _).symm)
    obtain ⟨i, hi⟩ := H.exists_mem_zeros _ h0
    exact ⟨i, Finset.mem_map.2 ⟨_, hi, φ.apply_symm_apply y⟩⟩
  exists_tendsto_atBot y := by
    obtain ⟨p, hp, h⟩ := H.exists_tendsto_atBot (φ.symm y)
    refine ⟨φ p, ?_, (tendsto_conjugate_iff φ).2 (by rwa [φ.symm_apply_apply])⟩
    rw [fieldImage, φ.symm_apply_apply, hp, map_zero]
  exists_tendsto_atTop y := by
    obtain ⟨p, hp, h⟩ := H.exists_tendsto_atTop (φ.symm y)
    refine ⟨φ p, ?_, (tendsto_conjugate_iff φ).2 (by rwa [φ.symm_apply_apply])⟩
    rw [fieldImage, φ.symm_apply_apply, hp, map_zero]

namespace LinearZeroFlow

variable (H : LinearZeroFlow M) (φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'.carrier)

/-- A point is a zero of the image exactly when it comes from one. -/
theorem mem_zeros_map {i : ℕ} {y : M'.carrier} :
    y ∈ (H.map φ).zeros i ↔ φ.symm y ∈ H.zeros i := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 h
    change φ.symm (φ q) ∈ _
    rwa [φ.symm_apply_apply]
  · exact fun h => Finset.mem_map.2 ⟨_, h, φ.apply_symm_apply y⟩

/-- The lower graph of the image is the image of the lower graph. -/
theorem lowGraph_map : (H.map φ).lowGraph = φ '' H.lowGraph := by
  rw [show (⇑φ : M.carrier → M'.carrier) = ⇑φ.toEquiv from rfl, φ.toEquiv.image_eq_preimage_symm]
  ext y
  · simp only [lowGraph, mem_union, Finset.mem_coe, mem_zeros_map, mem_preimage, mem_ofPred_eq]
    refine or_congr_right ⟨fun ⟨q, hq, h⟩ => ⟨_, hq, (tendsto_conjugate_iff φ).1 h⟩,
      fun ⟨q, hq, h⟩ => ⟨φ q, ?_, (tendsto_conjugate_iff φ).2 ?_⟩⟩
    · simpa using hq
    · rwa [φ.symm_apply_apply]

/-- The upper graph of the image is the image of the upper graph. -/
theorem highGraph_map : (H.map φ).highGraph = φ '' H.highGraph := by
  rw [show (⇑φ : M.carrier → M'.carrier) = ⇑φ.toEquiv from rfl, φ.toEquiv.image_eq_preimage_symm]
  ext y
  · simp only [highGraph, mem_union, Finset.mem_coe, mem_zeros_map, mem_preimage, mem_ofPred_eq]
    refine or_congr_right ⟨fun ⟨q, hq, h⟩ => ⟨_, hq, (tendsto_conjugate_iff φ).1 h⟩,
      fun ⟨q, hq, h⟩ => ⟨φ q, ?_, (tendsto_conjugate_iff φ).2 ?_⟩⟩
    · simpa using hq
    · rwa [φ.symm_apply_apply]

end LinearZeroFlow

/-- The image of a flow with one source and one sink. -/
def HeegaardFlow.map (H : HeegaardFlow M) (φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'.carrier) :
    HeegaardFlow M' where
  toLinearZeroFlow := H.toLinearZeroFlow.map φ
  hasBranchesToExtrema := by
    obtain ⟨h1, h2⟩ := H.hasBranchesToExtrema
    constructor <;> intro y q hq hne h <;> rw [LinearZeroFlow.mem_zeros_map] at hq
    · obtain ⟨p, hp, hlim⟩ := h1 (φ.symm y) _ hq (φ.symm.injective.ne hne)
        ((tendsto_conjugate_iff φ).1 h)
      exact ⟨φ p, (LinearZeroFlow.mem_zeros_map _ φ).2 (by rwa [φ.symm_apply_apply]),
        (tendsto_conjugate_iff φ).2 (by rwa [φ.symm_apply_apply])⟩
    · obtain ⟨p, hp, hlim⟩ := h2 (φ.symm y) _ hq (φ.symm.injective.ne hne)
        ((tendsto_conjugate_iff φ).1 h)
      exact ⟨φ p, (LinearZeroFlow.mem_zeros_map _ φ).2 (by rwa [φ.symm_apply_apply]),
        (tendsto_conjugate_iff φ).2 (by rwa [φ.symm_apply_apply])⟩
  card_zeros_zero := (Finset.card_map _).trans H.card_zeros_zero
  card_zeros_three := (Finset.card_map _).trans H.card_zeros_three

/-- The image of a middle surface under an orientation-preserving diffeomorphism. -/
def HeegaardFlow.MiddleSurface.map {H : HeegaardFlow M} (m : H.MiddleSurface)
    (φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'.carrier)
    (hφ : IsOrientationPreserving M.orientation M'.orientation φ) : (H.map φ).MiddleSurface where
  surface := m.surface
  collar := φ ∘ m.collar
  connectedSpace := m.connectedSpace
  isLocalDiffeomorph z := (m.isLocalDiffeomorph z).comp _ _ (φ.isLocalDiffeomorph _)
  injective := φ.injective.comp m.injective
  range_eq := by
    change range (φ ∘ m.collar) =
      ((H.toLinearZeroFlow.map φ).lowGraph ∪ (H.toLinearZeroFlow.map φ).highGraph)ᶜ
    rw [LinearZeroFlow.lowGraph_map, LinearZeroFlow.highGraph_map, ← image_union,
      ← image_compl_eq (f := ⇑φ) φ.bijective, range_comp, m.range_eq]
  flow_collar p s t := by
    change φ (H.flow t (φ.symm (φ (m.collar (p, s))))) = _
    rw [φ.symm_apply_apply, m.flow_collar]
    rfl
  preservesOrientation z := by
    rw [show differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (φ ∘ m.collar) z =
      (differential (𝓡 3) (𝓡 3) φ (m.collar z)).comp
        (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) m.collar z) from
      mfderiv_comp z (φ.mdifferentiable (by simp) _)
        ((m.isLocalDiffeomorph z).mdifferentiableAt (by simp))]
    exact (m.preservesOrientation z).comp (hφ _)

namespace SplittingNode

/-- The image of a node. -/
def map (N : SplittingNode M) (φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'.carrier)
    (hφ : IsOrientationPreserving M.orientation M'.orientation φ) : SplittingNode M' :=
  ⟨N.flow.map φ, N.middle.map φ hφ⟩

variable (N : SplittingNode M) {φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'.carrier}
  (hφ : IsOrientationPreserving M.orientation M'.orientation φ)

/-- The image has the same genus. -/
theorem genus_map : (N.map φ hφ).genus = N.genus :=
  Finset.card_map _

/-- The side below the image is the image of the side below. -/
theorem lowSide_map : (N.map φ hφ).middle.lowSide = φ '' N.middle.lowSide := by
  change (N.flow.toLinearZeroFlow.map φ).lowGraph ∪ (φ ∘ N.middle.collar) '' _ = _
  rw [LinearZeroFlow.lowGraph_map, HeegaardFlow.MiddleSurface.lowSide, image_union]
  exact congrArg (φ '' _ ∪ ·) (image_comp φ N.middle.collar _)

end SplittingNode

end Canon

end
