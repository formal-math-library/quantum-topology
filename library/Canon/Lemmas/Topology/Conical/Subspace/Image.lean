/-
Embeddings of conically smooth stratified spaces as isomorphisms onto their images.
-/
import Canon.Lemmas.Topology.Conical.Subspace.Embedding

/-!
# Embeddings are isomorphisms onto their images

An embedding of conically smooth stratified spaces is an isomorphism onto its image, which is a
subspace of the target as a submanifold is: in charts the inclusion is the product of an injective
linear map and the cone on an embedding of the links.

## Main results

* `Topology.isConicallySmoothEmbedding_iff_charts`
* `Topology.isConicallySmoothEmbedding_iff_isomorphism_onto_image`
-/

open Set

noncomputable section

namespace Topology

variable {X Y : ConicallySmoothStratifiedSpace}

/-- **An embedding is a standard inclusion in charts.** A map of conically smooth stratified spaces
is an embedding exactly when it is a stratified embedding of topological spaces which reflects the
order of the strata and which in charts centred at any point is the product of an injective linear
map and the cone on an embedding of the links. The links have smaller depth, so this is a recursion.
-/
theorem isConicallySmoothEmbedding_iff_charts {f : X.carrier → Y.carrier} :
    IsConicallySmoothEmbedding f ↔
      (∃ F : StratifiedHom X.toStratifiedSpace.strat Y.toStratifiedSpace.strat,
        ⇑F.toContinuousMap = f) ∧ IsEmbedding f ∧
      (∀ x x', Y.toStratifiedSpace.strat (f x) ≤ Y.toStratifiedSpace.strat (f x') →
        X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x') ∧
      ∀ x, ∃ φ ∈ X.charts, ∃ ψ ∈ Y.charts,
        ∃ (l : EuclideanSpace ℝ (Fin φ.dim) →L[ℝ] EuclideanSpace ℝ (Fin ψ.dim))
          (j : φ.link.carrier → ψ.link.carrier),
          φ.map (0, OpenCone.apex) = x ∧ ψ.map (0, OpenCone.apex) = f x ∧ Function.Injective l ∧
            f ∘ φ.map = ψ.map ∘ Prod.map l (OpenCone.map j) ∧
            ψ.map ⁻¹' range f = range (Prod.map l (OpenCone.map j)) ∧
            @IsConicallySmoothEmbedding ⟨φ.link, φ.str⟩ ⟨ψ.link, ψ.str⟩ j := by
  rw [isConicallySmoothEmbedding_iff_isStratifiedInclusion, IsStratifiedInclusion]
  simp only [isConicallySmoothEmbedding_iff_isStratifiedInclusion, exists_prop]
  rfl

/-- An isomorphism followed by an embedding is an embedding. -/
theorem IsConicallySmoothEmbedding.comp_equiv {S : ConicallySmoothStratifiedSpace}
    {i : S.carrier → Y.carrier} (hi : IsConicallySmoothEmbedding i) {h : X.carrier ≃ S.carrier}
    (hh : IsConicallySmoothMap h) (hh' : IsConicallySmoothMap h.symm) :
    IsConicallySmoothEmbedding (i ∘ h) := by
  obtain ⟨H, hH⟩ := hh.1
  obtain ⟨K, hK⟩ := hh'.1
  have hc : Continuous h := hH ▸ H.toContinuousMap.continuous
  have hc' : Continuous h.symm := hK ▸ K.toContinuousMap.continuous
  refine ⟨hi.1.comp hh, hi.2.1.comp (.of_leftInverse h.left_inv hc' hc), fun x x' hxx => ?_,
    fun W g ⟨G, hG⟩ hg => ?_, h.surjective.range_comp i ▸ hi.2.2.2.2⟩
  · have hk : ∀ y, X.toStratifiedSpace.strat (h.symm y) = K.base (S.toStratifiedSpace.strat y) :=
      fun y => (congrArg _ (congrFun hK y).symm).trans (K.comm y)
    have := monotone_of_continuous_withUpper K.base.continuous (hi.2.2.1 _ _ hxx)
    rwa [← hk, ← hk, h.symm_apply_apply, h.symm_apply_apply] at this
  · have hs := hh'.comp (hi.2.2.2.1 W (h ∘ g) ⟨⟨H.toContinuousMap.comp G.toContinuousMap,
      H.base.comp G.base, fun w => ?_⟩, by rw [← hH, ← hG]; rfl⟩ hg)
    · rwa [← Function.comp_assoc, h.symm_comp_self] at hs
    · exact (H.comm _).trans (congrArg H.base (G.comm w))

/-- **An embedding is an isomorphism onto its image.** A map `f : X → Y` of conically smooth
stratified spaces is an embedding exactly when its image has a conically smooth structure `S` as a
subspace of `Y` such that `X → S` is conically smooth with a conically smooth inverse. That `S` is a
subspace of `Y` means: its strata are ordered as in `Y`, and in charts centred at any of its points
the inclusion is the product of an injective linear map and the cone on an embedding of the links,
which have smaller depth. -/
theorem isConicallySmoothEmbedding_iff_isomorphism_onto_image {f : X.carrier → Y.carrier} :
    IsConicallySmoothEmbedding f ↔
      ∃ (S : ConicallySmoothStratifiedSpace) (e : S.carrier ≃ₜ range f) (h : X.carrier ≃ S.carrier),
        ((∃ F : StratifiedHom S.toStratifiedSpace.strat Y.toStratifiedSpace.strat,
          ∀ s, F.toContinuousMap s = e s) ∧
        (∀ s t, Y.toStratifiedSpace.strat (e s) ≤ Y.toStratifiedSpace.strat (e t) →
          S.toStratifiedSpace.strat s ≤ S.toStratifiedSpace.strat t) ∧
        ∀ s, ∃ φ ∈ S.charts, ∃ ψ ∈ Y.charts,
          ∃ (l : EuclideanSpace ℝ (Fin φ.dim) →L[ℝ] EuclideanSpace ℝ (Fin ψ.dim))
            (j : φ.link.carrier → ψ.link.carrier),
            φ.map (0, OpenCone.apex) = s ∧ ψ.map (0, OpenCone.apex) = e s ∧ Function.Injective l ∧
              (∀ z, (e (φ.map z) : Y.carrier) = ψ.map (l z.1, OpenCone.map j z.2)) ∧
              ψ.map ⁻¹' range f = range (Prod.map l (OpenCone.map j)) ∧
              @IsConicallySmoothEmbedding ⟨φ.link, φ.str⟩ ⟨ψ.link, ψ.str⟩ j) ∧
        (∀ x, e (h x) = f x) ∧ IsConicallySmoothMap h ∧ IsConicallySmoothMap h.symm := by
  refine ⟨fun hf => ?_, fun ⟨S, e, h, ⟨⟨F, hF⟩, hle, hs⟩, hfe, hh, hh'⟩ => ?_⟩
  · obtain ⟨⟨F, hF⟩, he, hle, hs⟩ := isConicallySmoothEmbedding_iff_charts.1 hf
    refine ⟨X, he.toHomeomorph, .refl _, ⟨⟨F, congrFun hF⟩, hle, fun s => ?_⟩, fun _ => rfl,
      isConicallySmoothMap_id, isConicallySmoothMap_id⟩
    obtain ⟨φ, hφ, ψ, hψ, l, j, h₁, h₂, hl, hi, hr, hj⟩ := hs s
    exact ⟨φ, hφ, ψ, hψ, l, j, h₁, h₂, hl, congrFun hi, hr, hj⟩
  · have hr : range (fun s => (e s : Y.carrier)) = range f :=
      (e.surjective.range_comp Subtype.val).trans Subtype.range_coe
    have hi : IsConicallySmoothEmbedding (X := S) fun s => (e s : Y.carrier) := by
      refine isConicallySmoothEmbedding_iff_charts.2 ⟨⟨F, funext hF⟩,
        IsEmbedding.subtypeVal.comp e.isEmbedding, hle, fun s => ?_⟩
      obtain ⟨φ, hφ, ψ, hψ, l, j, h₁, h₂, hl, hi, hr', hj⟩ := hs s
      exact ⟨φ, hφ, ψ, hψ, l, j, h₁, h₂, hl, funext hi, hr.symm ▸ hr', hj⟩
    rw [show f = (fun s => (e s : Y.carrier)) ∘ h from funext fun x => (hfe x).symm]
    exact hi.comp_equiv hh hh'

end Topology
