/-
An annulus whose core cuts a bordered surface into pieces of given genera.
-/
import Canon.Lemmas.StableMappingClass.SeparatingCurve.SeamAnnulus
import Canon.Lemmas.Surface.BorderedClassification

/-!
# Separating annuli of every genus

A disc with `h` handles glued to an annulus with `k` handles is a surface of type `(h + k, 1, 0)`;
the bicollar of the seam gives an annulus whose core cuts it into pieces of types `(h, 1, 0)` and
`(k, 2, 0)`, and a diffeomorphism carries all of it to any surface of that type.

## Main results

* `StableMappingClass.exists_annulus_sides`: the annulus and its two sides.
-/

open Set Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open BordismB BordismB.ClosedOrientedManifold Surface

/-- A disc with `h` handles and an annulus with `k` handles, of the right types, whose gluing has
type `(h + k, 1, 0)`. -/
private theorem exists_model (h k : ℕ) :
    ∃ (W₁ : BordismB (ClosedOrientedManifold.empty 1) circle) (W₂ : BordismB circle circle),
      IsOfType W₁.carrier h 1 0 ∧ IsOfType W₂.carrier k 2 0 ∧
      IsOfType (glue W₁ W₂).carrier (h + k) 1 0 := by
  obtain ⟨W₁, h₁⟩ := Hom.exists_rep
    ((Hom.mk disc : 𝟙_ (BordismB.ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow h)
  obtain ⟨W₂, h₂⟩ := Hom.exists_rep (handlePow k)
  refine ⟨W₁, W₂, ?_, ?_, ?_⟩
  · exact isOfType_carrier_of_hom (m := 0) (n := 1) W₁
      (by rw [h₁]; exact compCount_mk_disc_comp_handlePow h)
      (by rw [h₁]; exact genusSum_mk_disc_comp_handlePow h) card_circles_unit card_circles_circle
  · exact isOfType_carrier_of_hom (m := 1) (n := 1) W₂ (by rw [h₂]; exact compCount_handlePow k)
      (by rw [h₂]; exact genusSum_handlePow k) card_circles_circle card_circles_circle
  · have hX : (Hom.mk (glue W₁ W₂) : 𝟙_ (BordismB.ClosedOrientedManifold 1) ⟶ circle) =
        (Hom.mk disc : 𝟙_ (BordismB.ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow (h + k) := by
      rw [handlePow_add, ← Category.assoc, ← h₁, ← h₂]
      exact (Hom.comp_eq_of_isComp
        ⟨W₁, W₂, _, _, _, rfl, rfl, rfl, isGluing_glue W₁ W₂⟩).symm
    exact isOfType_carrier_of_hom (m := 0) (n := 1) (glue W₁ W₂)
      (by rw [hX]; exact compCount_mk_disc_comp_handlePow _)
      (by rw [hX]; exact genusSum_mk_disc_comp_handlePow _) card_circles_unit card_circles_circle

/-- **Separating annuli of every genus.**  A surface of type `(h + k, 1, 0)` contains an annulus
whose core cuts it into closed pieces of types `(h, 1, 0)`, the lower side, and `(k, 2, 0)`, the
upper side, the boundary of the surface in the latter off the former. -/
theorem exists_annulus_sides {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {h k : ℕ} (hS : IsOfType S (h + k) 1 0) :
    ∃ (e : Circle × Icc (0 : ℝ) 1 → S) (A B : Set S), IsEmbedding e ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o e ∧
      IsClosed A ∧ IsClosed B ∧ A ∪ B = univ ∧ A ∩ B = e '' {p | (p.2 : ℝ) = 1 / 2} ∧
      (∀ p, ((e p ∈ A ↔ (p.2 : ℝ) - 1 / 2 ≤ 0) ∧ (e p ∈ B ↔ 0 ≤ (p.2 : ℝ) - 1 / 2))) ∧
      IsOfType ↥A h 1 0 ∧ IsOfType ↥B k 2 0 ∧
      (∀ x : ↥A, (x : S) ∈ e '' {p | (p.2 : ℝ) = 1 / 2} → ¬ IsPlanarAt x) ∧
      (∀ x : ↥B, (x : S) ∈ e '' {p | (p.2 : ℝ) = 1 / 2} ∪ (𝓡∂ 2).boundary S → ¬ IsPlanarAt x) ∧
      (∀ x ∈ (𝓡∂ 2).boundary S, x ∉ A) ∧
      IsOpen (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) := by
  obtain ⟨W₁, W₂, hW₁, hW₂, hX⟩ := exists_model h k
  obtain ⟨Φ, -⟩ := exists_diffeomorph_of_isOfType_bordered (glue W₁ W₂).orientation o hX hS
  have hg := isGluing_glue W₁ W₂
  let f₁ : W₁.carrier → S := fun w => Φ (glueInl W₁ W₂ w)
  let f₂ : W₂.carrier → S := fun w => Φ (glueInr W₁ W₂ w)
  have hf₁ : IsEmbedding f₁ := ((Φ.continuous.comp hg.continuous_left).isClosedEmbedding
    (Φ.injective.comp hg.injective_left)).isEmbedding
  have hf₂ : IsEmbedding f₂ := ((Φ.continuous.comp hg.continuous_right).isClosedEmbedding
    (Φ.injective.comp hg.injective_right)).isEmbedding
  have hΦb : ∀ x, Φ x ∈ (𝓡∂ 2).boundary S ↔ x ∈ (𝓡∂ 2).boundary (glue W₁ W₂).carrier := by
    intro x
    change (𝓡∂ 2).IsBoundaryPoint (Φ x) ↔ (𝓡∂ 2).IsBoundaryPoint x
    rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
      ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
      (Φ.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)]
  obtain ⟨e, hemb, hsm, hor, hside', -, hmid, hopen⟩ := exists_annulus_of_seam W₁ W₂ o Φ
    (i := (id : Circle → circle.carrier)) injective_id contMDiff_id
    fun z => by
      have h : mfderiv (𝓡 1) (𝓡 1) (id : Circle → circle.carrier) z =
          ContinuousLinearMap.id ℝ _ := mfderiv_id
      exact h ▸ bijective_id
  have hside : ∀ p, ((e p ∈ range f₁ ↔ (p.2 : ℝ) - 1 / 2 ≤ 0) ∧
      (e p ∈ range f₂ ↔ 0 ≤ (p.2 : ℝ) - 1 / 2)) := fun p =>
    ⟨(hside' p).1.trans sub_nonpos.symm, (hside' p).2.trans sub_nonneg.symm⟩
  have hcap : range f₁ ∩ range f₂ = e '' {p | (p.2 : ℝ) = 1 / 2} := by
    rw [hmid]
    ext x
    constructor
    · rintro ⟨⟨w₁, rfl⟩, w₂, hw⟩
      obtain ⟨y, rfl, -⟩ := (hg.eq_iff w₁ w₂).1 (Φ.injective hw).symm
      refine ⟨y, mem_univ _, congrArg Φ ?_⟩
      refine (IsGluing.bicollar_of_nonpos (W₁ := W₁) (W₂ := W₂) (X := glue W₁ W₂)
        (j₁ := glueInl W₁ W₂) (j₂ := glueInr W₁ W₂) le_rfl y).trans ?_
      rw [neg_zero]
    · rintro ⟨z, -, rfl⟩
      obtain ⟨⟨w, hw⟩, w', hw'⟩ := (⟨(hg.bicollar_mem_range_left_iff (0, z)).2 le_rfl,
        (hg.bicollar_mem_range_right_iff (0, z)).2 le_rfl⟩ : _ ∧ _)
      exact ⟨⟨w, congrArg Φ hw⟩, w', congrArg Φ hw'⟩
  have hseam₁ : ∀ w, f₁ w ∈ range f₂ → w ∈ (𝓡∂ 2).boundary W₁.carrier := by
    rintro w ⟨w', hw⟩
    obtain ⟨y, rfl, -⟩ := (hg.eq_iff w w').1 (Φ.injective hw).symm
    rw [W₁.boundary_eq]
    exact Or.inr ((IsGluing.mem_outSeam_iff W₁ _).2 ⟨y, rfl⟩)
  refine ⟨e, range f₁, range f₂, hemb, hsm, hor,
    (isCompact_range hf₁.continuous).isClosed, (isCompact_range hf₂.continuous).isClosed, ?_,
    hcap, hside, hW₁.of_homeomorph hf₁.toHomeomorph, hW₂.of_homeomorph hf₂.toHomeomorph,
    ?_, ?_, ?_, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨y, rfl⟩ := Φ.surjective x
    rcases hg.range_union.symm.subset (mem_univ y) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact Or.inl ⟨w, rfl⟩
    · exact Or.inr ⟨w, rfl⟩
  · rintro ⟨_, w, rfl⟩ hx
    refine fun hp => not_isPlanarAt_of_mem_boundary (hseam₁ w ?_)
      ((isPlanarAt_homeomorph_iff hf₁.toHomeomorph).1 hp)
    exact (hcap.symm.subset hx).2
  · rintro ⟨_, w, rfl⟩ hx
    refine fun hp => not_isPlanarAt_of_mem_boundary ?_
      ((isPlanarAt_homeomorph_iff hf₂.toHomeomorph).1 hp)
    rcases hx with hx | hx
    · obtain ⟨w', hw⟩ := (hcap.symm.subset hx).1
      obtain ⟨y, -, rfl⟩ := (hg.eq_iff w' w).1 (Φ.injective hw)
      rw [W₂.boundary_eq]
      exact Or.inl ((IsGluing.mem_inSeam_iff W₂ _).2 ⟨y, rfl⟩)
    · exact ((hg.right_mem_boundary_iff w).1 ((hΦb _).1 hx)).1
  · rintro _ hx ⟨w, rfl⟩
    obtain ⟨hw, hw'⟩ := (hg.left_mem_boundary_iff w).1 ((hΦb _).1 hx)
    rw [W₁.boundary_eq] at hw
    rcases hw with ⟨p, -, -⟩ | hw
    · exact isEmptyElim p.2
    · exact hw' hw
  · exact hopen

end StableMappingClass
