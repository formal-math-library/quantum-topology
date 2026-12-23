/-
Every punctured surface of negative Euler characteristic has a smooth ideal triangulation.
-/
import Canon.Lemmas.Surface.ComplFinset
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.IdealRealization.ModelPatternExists
import Canon.Lemmas.Surface.IdealRealization.PuncturedBordered
import Canon.Lemmas.Surface.IdealTriangulation.CongrDiffeomorph
import Canon.Lemmas.Surface.IdealTriangulation.GlueSide
import Canon.Lemmas.Surface.PuncturedBorderedType
import Canon.Lemmas.Surface.PuncturedClassification

/-!
# Existence of smooth ideal triangulations

A smooth oriented surface of type `(g, 0, n)` with `n > 0` punctures and `2 g + n > 2` has an
ideal triangulation which is smooth and compatible with the orientation.  The triangulation is
carried over from a model: a glued space of ideal triangles with `n` vertices and the Euler
characteristic `2 - 2 g - n` (`Surface.IdealRealization.exists_modelPattern`) is a compact
oriented surface minus `n` points (`Surface.IdealRealization.exists_isOpenEmbedding_compl`), so
it has the type `(g, 0, n)` as well, and two smooth oriented surfaces of that type are
diffeomorphic by an orientation-preserving diffeomorphism
(`Surface.exists_diffeomorph_of_isOfType_punctured`).

## Main results

* `Surface.exists_isOfType_of_isOpenEmbedding_compl`: a connected space which is the complement
  of a finite set `P` in a compact oriented surface without boundary is of type
  `(γ, 0, |P|)` for some genus `γ`.
* `Surface.IsOfType.exists_idealTriangulation_isSmooth`: the existence of smooth ideal
  triangulations.
-/

open Set Function TopologicalSpace Topology

open scoped Manifold ContDiff

universe u

noncomputable section

namespace Surface

section Closed

variable {K : Type u} [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [ChartedSpace (EuclideanHalfSpace 2) K] [IsManifold (𝓡∂ 2) ∞ K]

/-- **A connected complement of finitely many points in a closed oriented surface.**  Let `K` be
a compact Hausdorff oriented smooth surface without boundary and `P` a finite subset of `K`.  A
connected space `X` with an open embedding into `K` whose image is the complement of `P` is a
surface of some genus without boundary and with as many punctures as `P` has points: the
surface `K` is connected, because each of its components is infinite and so meets the image
of `X`. -/
theorem exists_isOfType_of_isOpenEmbedding_compl (oK : Manifold.Orientation (𝓡∂ 2) K)
    (hK : (𝓡∂ 2).boundary K = ∅) {P : Set K} (hP : P.Finite) {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] {j : X → K} (hj : IsOpenEmbedding j) (hr : range j = Pᶜ) :
    ∃ γ : ℕ, IsOfType X γ 0 P.ncard := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨γ, hγ⟩ := exists_isOfType_connectedComponent_of_boundary_eq_empty oK hK (j x)
  -- the image of `X` lies in one component of `K`
  have hsub : range j ⊆ connectedComponent (j x) :=
    (isPreconnected_range hj.continuous).subset_connectedComponent (mem_range_self x)
  -- and every component of `K` meets it
  have huniv : ∀ y : K, y ∈ connectedComponent (j x) := by
    intro y
    obtain ⟨γ', hγ'⟩ := exists_isOfType_connectedComponent_of_boundary_eq_empty oK hK y
    have hinf : (connectedComponent y).Infinite := infinite_coe_iff.1 hγ'.infinite
    obtain ⟨z, hz, hzP⟩ := (hinf.sdiff hP).nonempty
    have hzr : z ∈ range j := hr ▸ hzP
    rw [connectedComponent_eq (hsub hzr), ← connectedComponent_eq hz]
    exact mem_connectedComponent
  let P' : Set ↥(connectedComponent (j x)) := Subtype.val ⁻¹' P
  have hP' : P'.Finite := hP.preimage Subtype.val_injective.injOn
  have htype : IsOfType ↥(P'ᶜ) γ 0 P'.ncard := hγ.compl_of_closed hP'
  have hcard : P'.ncard = P.ncard := by
    have himg : Subtype.val '' P' = P := by
      rw [Subtype.image_preimage_coe]
      exact inter_eq_right.2 fun y _ => huniv y
    rw [← himg, ncard_image_of_injective _ Subtype.val_injective]
  rw [hcard] at htype
  -- the complement of `P'` in the component is the image of `X`
  have hmem : ∀ z : ↥(P'ᶜ), z.1.1 ∈ range j := fun z => by
    rw [hr]
    exact z.2
  have hmem' : ∀ w : ↥(range j),
      (⟨w.1, huniv w.1⟩ : ↥(connectedComponent (j x))) ∈ P'ᶜ := fun w => by
    have hw : w.1 ∈ Pᶜ := hr ▸ w.2
    exact hw
  let h₁ : ↥(P'ᶜ) ≃ₜ ↥(range j) :=
    { toFun := fun z => ⟨z.1.1, hmem z⟩
      invFun := fun w => ⟨⟨w.1, huniv w.1⟩, hmem' w⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk hmem
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk hmem' }
  exact ⟨γ, htype.of_homeomorph (h₁.trans hj.isEmbedding.toHomeomorph.symm)⟩

end Closed

/-- **Existence of smooth ideal triangulations.**  A smooth oriented surface of type `(g, 0, n)`
with at least one puncture and with `2 g + n > 2`, that is, of negative Euler characteristic,
has an ideal triangulation, with finitely many faces and edges, which is smooth and compatible
with the orientation. -/
theorem IsOfType.exists_idealTriangulation_isSmooth {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {g n : ℕ} (hS : IsOfType S g 0 n) (hn : 0 < n)
    (h : 2 < 2 * g + n) :
    ∃ (F E : Type) (_ : Fintype F) (_ : Fintype E) (lam : IdealTriangulation S F E),
      lam.IsSmooth (𝓡∂ 2) o := by
  obtain ⟨F, E, hF, hE, side, hs, hsurj, hnb, hconn, hcusp, hcardF, -, hχ⟩ :=
    IdealRealization.exists_modelPattern g n hn h
  have : Fact (SideLeTwo side) := ⟨hs⟩
  have : Nonempty F := Fintype.card_pos_iff.1 (by omega)
  -- no side of the model is a boundary side
  have hb : ∀ f k, ¬ IdealRealization.IsBoundarySide side f k := by
    intro f k hfk
    obtain ⟨q, hq, hqs⟩ := hnb (f, k)
    exact hq (hfk q hqs)
  -- the model is a compact oriented surface minus `n` points
  obtain ⟨K, _, _, _, oK, P, j, _, _, hbd, hP, hj, hr, hPcard⟩ :=
    IdealRealization.exists_isOpenEmbedding_compl (side := side) hb
  obtain ⟨γ, hR⟩ := exists_isOfType_of_isOpenEmbedding_compl oK hbd hP hj hr
  rw [hPcard, hcusp] at hR
  -- its genus is read off the Euler characteristic
  obtain rfl : g = γ := hS.genus_eq_of_punctured hR (by
    rw [hS.eulerCharacteristic_eq_of_punctured, hχ])
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_isOfType_punctured
    (IdealRealization.orientation (side := side)) o hR hS
  exact ⟨F, E, hF, hE,
    (IdealTriangulation.ofSideEquiv side (Equiv.refl F) inferInstance hsurj hs).congr
      Φ.toHomeomorph,
    (IdealTriangulation.isSmooth_ofSideEquiv (ε := Equiv.refl F) inferInstance
      hsurj).congr_diffeomorph Φ hΦ⟩

end Surface
