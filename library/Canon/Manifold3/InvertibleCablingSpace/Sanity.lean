/-
Tests for invertible cabling spaces.
-/
import Canon.Manifold3.InvertibleCablingSpace
import Canon.Manifold3.DehnFilling.Sanity
import Canon.Lemmas.Manifold3.PantsProduct
import Canon.Lemmas.Manifold3.ThickenedTorusEnds
import Canon.Lemmas.Manifold3.ThickenedTorusVolume

/-!
# Tests for invertible cabling spaces

* Example: the thickened torus `T² × [0, 1]` with either end is an invertible cabling space; its
  simplicial volume is proved to vanish and nothing is filled.
* Example with a filling: a pair of pants times the circle, with the torus over its inner circle;
  the torus over one of the other circles is filled along a curve which meets the fibre once.
  This space is not homeomorphic to `T × [0, 1]`.
* Non-examples: a closed manifold; the middle torus of the thickened torus; every space whose
  boundary is connected, such as the solid torus.
* Properties: the torus is a torus, and it is never the whole boundary.
-/

namespace Manifold3

open Set Topology TopManifold

noncomputable section

open ThickenedTorusEnds

/-- **Example.** The thickened torus with either of its ends is an invertible cabling space: its
simplicial volume is zero and nothing has to be filled. -/
theorem isInvertibleCablingSpace_thickenedTorus {a : unitInterval} (ha : a = 0 ∨ a = 1) :
    IsInvertibleCablingSpace ((Circle × Circle) × unitInterval) {p | p.2 = a} := by
  have hM : IsTopologicalManifold 3 ((Circle × Circle) × unitInterval) :=
    isTopologicalManifold_torus.prod_one isTopologicalManifold_unitInterval
  refine ⟨hM, inferInstance, ?_,
    ⟨((1, 1), a), ?_, (connectedComponentIn_boundary_thickenedTorus _ ha).symm⟩,
    ThickenedTorusVolume.exists_rOrientation_simplicialVolume_eq_zero,
    Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, ?_⟩
  · rintro ⟨q, b⟩ hb
    have hb' := hb
    rw [boundary_torus_prod_unitInterval] at hb'
    rw [connectedComponentIn_boundary_thickenedTorus q hb']
    exact ⟨endHomeomorph b⟩
  · rw [boundary_torus_prod_unitInterval]
    exact ha
  · exact isDehnFilling_iff_nonempty_homeomorph_of_isEmpty.2
      ⟨hM, ⟨((endHomeomorph a).prodCongr (Homeomorph.refl unitInterval)).symm⟩⟩

/-- **Example with a filling.** The pair of pants times the circle, with the torus over the inner
circle, is an invertible cabling space: its simplicial volume is zero, and filling the torus over
the small circle along a curve meeting the fibre once gives a torus times the interval. -/
theorem isInvertibleCablingSpace_pantsProduct :
    IsInvertibleCablingSpace (PantsProduct.pants × Circle) (PantsProduct.torus 0 1) := by
  have h1 : ((⟨_, PantsProduct.circle_mem_pants_one 1⟩, 1) : PantsProduct.pants × Circle) ∈
      PantsProduct.torus 0 1 := by simp [PantsProduct.torus]
  refine ⟨PantsProduct.isTopologicalManifold, inferInstance,
    PantsProduct.nonempty_homeomorph_component,
    ⟨_, ?_, (PantsProduct.connectedComponentIn_eq.1 _ h1).symm⟩,
    PantsProduct.exists_rOrientation_simplicialVolume_eq_zero,
    Unit, inferInstance, _, _, fun _ h => ?_, PantsProduct.isDehnFilling⟩
  · rw [PantsProduct.boundary_eq]
    exact Or.inl (Or.inl h1)
  · exact Set.disjoint_left.1 PantsProduct.disjoint_torus.2.1 h1 (h ▸ h1)

/-- The example with a filling is not itself a torus times the interval: it has three boundary
tori. -/
theorem isEmpty_homeomorph_pantsProduct :
    IsEmpty (PantsProduct.pants × Circle ≃ₜ (Circle × Circle) × unitInterval) :=
  PantsProduct.isEmpty_homeomorph_thickenedTorus

/-- **Non-example.** A space with empty boundary, such as a closed manifold, is no invertible
cabling space. -/
theorem not_isInvertibleCablingSpace_of_boundary_eq_empty {S : Type*} [TopologicalSpace S]
    (hS : boundary 3 S = ∅) (T : Set S) : ¬ IsInvertibleCablingSpace S T := by
  rintro ⟨-, -, -, ⟨x, hx, -⟩, -⟩
  rw [hS] at hx
  exact hx

/-- **Non-example.** The middle torus of the thickened torus will not do, although `T² × [0, 1]`
is the product of this torus with the interval: it is not a component of the boundary. -/
theorem not_isInvertibleCablingSpace_middle :
    ¬ IsInvertibleCablingSpace ((Circle × Circle) × unitInterval) {p | (p.2 : ℝ) = 1 / 2} := by
  rintro ⟨-, -, -, ⟨x, -, hx⟩, -⟩
  have hmid : (((1 : Circle), (1 : Circle)),
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) ∈ {p : (Circle × Circle) × unitInterval
          | (p.2 : ℝ) = 1 / 2} := rfl
  rw [hx] at hmid
  have h := connectedComponentIn_subset (boundary 3 ((Circle × Circle) × unitInterval)) x hmid
  rw [boundary_torus_prod_unitInterval] at h
  rcases h with h | h <;>
  · have h2 := congrArg (fun t : unitInterval => (t : ℝ)) h
    norm_num at h2

/-- **Property.** The chosen component is a torus. -/
theorem IsInvertibleCablingSpace.nonempty_homeomorph {S : Type*} [TopologicalSpace S] {T : Set S}
    (h : IsInvertibleCablingSpace S T) : Nonempty (T ≃ₜ Circle × Circle) := by
  obtain ⟨-, -, htori, ⟨x, hx, rfl⟩, -⟩ := h
  exact htori x hx

/-- **Property.** The boundary has a component besides `T`: were `T` the whole boundary, nothing
could be filled and `S` would be `T × [0, 1]`, whose boundary is not connected. So the solid
torus, and every manifold with one boundary torus, is no invertible cabling space. -/
theorem IsInvertibleCablingSpace.ne_boundary {S : Type*} [TopologicalSpace S] {T : Set S}
    (h : IsInvertibleCablingSpace S T) : T ≠ boundary 3 S := by
  rintro rfl
  obtain ⟨e₁⟩ := h.nonempty_homeomorph
  obtain ⟨-, -, -, ⟨x, hx, hTx⟩, -, ι, _, U, c, hU, hfill⟩ := h
  have hι : IsEmpty ι := by
    refine ⟨fun i => ?_⟩
    obtain ⟨y, hy, hUy⟩ := hfill.2.1 i
    refine hU i (hUy.trans ?_)
    conv_rhs => rw [hTx]
    exact (connectedComponentIn_eq (hTx ▸ hy)).symm
  obtain ⟨-, ⟨e₂⟩⟩ := isDehnFilling_iff_nonempty_homeomorph_of_isEmpty.1 hfill
  let e : S ≃ₜ ((Circle × Circle) × unitInterval) := e₂.trans (e₁.prodCongr (Homeomorph.refl
      unitInterval))
  have hpre : e ⁻¹' boundary 3 ((Circle × Circle) × unitInterval) = boundary 3 S :=
      TopManifold.preimage_boundary e
  have hconn : IsPreconnected (boundary 3 S) := by
    rw [hTx]
    exact isPreconnected_connectedComponentIn
  have himg : e '' boundary 3 S = boundary 3 ((Circle × Circle) × unitInterval) := by
    rw [← hpre, image_preimage_eq _ e.surjective]
  have hB : IsPreconnected (boundary 3 ((Circle × Circle) × unitInterval)) := himg ▸ hconn.image
      _ e.continuous.continuousOn
  have h0 : (((1 : Circle), (1 : Circle)), (0 : unitInterval)) ∈ boundary 3 ((Circle × Circle) ×
      unitInterval) := by
    rw [boundary_torus_prod_unitInterval]
    exact Or.inl rfl
  have h1 : (((1 : Circle), (1 : Circle)), (1 : unitInterval)) ∈ boundary 3 ((Circle × Circle) ×
      unitInterval) := by
    rw [boundary_torus_prod_unitInterval]
    exact Or.inr rfl
  have h2 := hB.subset_connectedComponentIn h0 Subset.rfl h1
  rw [connectedComponentIn_boundary_thickenedTorus _ (Or.inl rfl)] at h2
  exact zero_ne_one (Eq.symm h2 : (0 : unitInterval) = 1)

/-- **Non-example.** A space with connected boundary, such as the solid torus, is no invertible
cabling space for any subset. -/
theorem not_isInvertibleCablingSpace_of_isPreconnected_boundary {S : Type*} [TopologicalSpace S]
    (hS : IsPreconnected (boundary 3 S)) (T : Set S) : ¬ IsInvertibleCablingSpace S T := by
  intro h
  obtain ⟨-, -, -, ⟨x, hx, hT⟩, -⟩ := id h
  exact h.ne_boundary (hT.trans (hS.connectedComponentIn hx))

end

end Manifold3
