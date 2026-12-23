/-
Two annuli whose cores cut a bordered surface into a torus with two holes and the rest.
-/
import Canon.Lemmas.StableMappingClass.SeparatingCurve.SeamAnnulus
import Canon.Lemmas.Surface.BorderedClassification

/-!
# A bounding pair of genus one in standard position

A torus with two holes glued along both circles to a surface of type `(k, 3, 0)` is a surface of
type `(k + 2, 1, 0)`; the bicollars of the two circles of the seam give two disjoint annuli, and a
diffeomorphism carries all of it to any surface of that type.

## Main results

* `StableMappingClass.exists_pair_sides`: the two annuli and the two sides.
-/

open Set Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open BordismB BordismB.ClosedOrientedManifold Surface

/-- A torus with two outgoing circles and a surface of genus `k` taking them to one circle, whose
gluing has type `(k + 2, 1, 0)`. -/
private theorem exists_model (k : ℕ) :
    ∃ (W₁ : BordismB (ClosedOrientedManifold.empty 1) (circle ⊗ circle))
      (W₂ : BordismB (circle ⊗ circle) circle),
      IsOfType W₁.carrier 1 2 0 ∧ IsOfType W₂.carrier k 3 0 ∧
      IsOfType (glue W₁ W₂).carrier (k + 2) 1 0 := by
  let f : 𝟙_ (BordismB.ClosedOrientedManifold 1) ⟶ circle ⊗ circle :=
    ((Hom.mk disc : 𝟙_ (BordismB.ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow 1) ≫ Hom.mk copants
  let g : circle ⊗ circle ⟶ circle :=
    (Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ handlePow k
  obtain ⟨W₁, h₁⟩ := Hom.exists_rep f
  obtain ⟨W₂, h₂⟩ := Hom.exists_rep g
  have hmid : Fintype.card (ConnectedComponents (circle ⊗ circle).carrier) = 2 := by
    rw [card_circles_tensorObj, card_circles_circle]
  have hgs : Hom.IsInSurjective g := isInSurjective_mk_pants.comp (isInSurjective_handlePow k)
  have hf : Hom.compCount f = 1 :=
    Hom.compCount_comp_eq_one (compCount_mk_disc_comp_handlePow 1) isInSurjective_mk_copants
  have hg : Hom.compCount g = 1 :=
    Hom.compCount_comp_eq_one compCount_mk_pants (isInSurjective_handlePow k)
  have hfg : Hom.compCount (f ≫ g) = 1 := Hom.compCount_comp_eq_one hf hgs
  have hfG : Hom.genusSum f = 1 := by
    have key : Hom.genusSum f + _ = _ + _ + _ + Hom.compCount f := Hom.genusSum_comp
      ((Hom.mk disc : 𝟙_ (BordismB.ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow 1)
      (Hom.mk copants : circle ⟶ circle ⊗ circle)
    rw [hf, compCount_mk_disc_comp_handlePow, compCount_mk_copants, genusSum_mk_disc_comp_handlePow,
      genusSum_mk_copants, card_circles_circle] at key
    omega
  have hgG : Hom.genusSum g = k := by
    have key : Hom.genusSum g + _ = _ + _ + _ + Hom.compCount g :=
      Hom.genusSum_comp (Hom.mk pants : circle ⊗ circle ⟶ circle) (handlePow k)
    rw [hg, compCount_mk_pants, compCount_handlePow, genusSum_mk_pants, genusSum_handlePow,
      card_circles_circle] at key
    omega
  have hfgG : Hom.genusSum (f ≫ g) = k + 2 := by
    have key := Hom.genusSum_comp f g
    rw [hfg, hf, hg, hfG, hgG, hmid] at key
    omega
  refine ⟨W₁, W₂, ?_, ?_, ?_⟩
  · exact isOfType_carrier_of_hom (m := 0) (n := 2) W₁ (by rw [h₁]; exact hf)
      (by rw [h₁]; exact hfG) card_circles_unit hmid
  · exact isOfType_carrier_of_hom (m := 2) (n := 1) W₂ (by rw [h₂]; exact hg)
      (by rw [h₂]; exact hgG) hmid card_circles_circle
  · have hX : (Hom.mk (glue W₁ W₂) : 𝟙_ (BordismB.ClosedOrientedManifold 1) ⟶ circle) = f ≫ g := by
      rw [← h₁, ← h₂]
      exact (Hom.comp_eq_of_isComp
        ⟨W₁, W₂, _, _, _, rfl, rfl, rfl, isGluing_glue W₁ W₂⟩).symm
    exact isOfType_carrier_of_hom (m := 0) (n := 1) (glue W₁ W₂) (by rw [hX]; exact hfg)
      (by rw [hX]; exact hfgG) card_circles_unit card_circles_circle

/-- **A bounding pair in standard position.**  A surface of type `(k + 2, 1, 0)` contains two
disjoint annuli whose cores together cut it into closed pieces of types `(1, 2, 0)`, on the lower
side of both, and `(k, 3, 0)`, on the upper side of both, the boundary of the surface in the latter
off the former. -/
theorem exists_pair_sides {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {k : ℕ} (hS : IsOfType S (k + 2) 1 0) :
    ∃ (e : Bool → Circle × Icc (0 : ℝ) 1 → S) (C D : Set S),
      (∀ i, IsEmbedding (e i) ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ (e i) ∧
        (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o (e i) ∧
        (∀ p, ((e i p ∈ C ↔ (p.2 : ℝ) ≤ 1 / 2) ∧ (e i p ∈ D ↔ 1 / 2 ≤ (p.2 : ℝ)))) ∧
        IsOpen (e i '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})) ∧
      Disjoint (range (e false)) (range (e true)) ∧
      IsClosed C ∧ IsClosed D ∧ C ∪ D = univ ∧
      C ∩ D = ⋃ i, e i '' {p | (p.2 : ℝ) = 1 / 2} ∧
      IsOfType ↥C 1 2 0 ∧ IsOfType ↥D k 3 0 ∧
      (∀ x : ↥C, (x : S) ∈ D → ¬ IsPlanarAt x) ∧
      (∀ x : ↥D, (x : S) ∈ C ∪ (𝓡∂ 2).boundary S → ¬ IsPlanarAt x) ∧
      ∀ x ∈ (𝓡∂ 2).boundary S, x ∉ C := by
  obtain ⟨W₁, W₂, hW₁, hW₂, hX⟩ := exists_model k
  obtain ⟨Φ, -⟩ := exists_diffeomorph_of_isOfType_bordered (glue W₁ W₂).orientation o hX hS
  have hg := isGluing_glue W₁ W₂
  let f₁ : W₁.carrier → S := Φ ∘ glueInl W₁ W₂
  let f₂ : W₂.carrier → S := Φ ∘ glueInr W₁ W₂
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
  let B₀ : ℝ × (circle ⊗ circle).carrier → (glue W₁ W₂).carrier :=
    bicollar W₁ W₂ (glueInl W₁ W₂) (glueInr W₁ W₂)
  -- the two circles of the seam
  let ι : Bool → Circle → (circle ⊗ circle).carrier := fun i z =>
    if i then (Sum.inr z : circle.carrier ⊕ circle.carrier)
    else (Sum.inl z : circle.carrier ⊕ circle.carrier)
  have hιi : ∀ i, Injective (ι i) := by
    rintro (_ | _)
    exacts [fun z z' h => Sum.inl_injective h, fun z z' h => Sum.inr_injective h]
  have hιs : ∀ i, ContMDiff (𝓡 1) (𝓡 1) ∞ (ι i) := by
    rintro (_ | _)
    exacts [(ContMDiff.inl : ContMDiff (𝓡 1) (𝓡 1) ∞ (@Sum.inl circle.carrier circle.carrier)),
      (ContMDiff.inr : ContMDiff (𝓡 1) (𝓡 1) ∞ (@Sum.inr circle.carrier circle.carrier))]
  have hιb : ∀ i z, Bijective (mfderiv (𝓡 1) (𝓡 1) (ι i) z) := by
    have hl : ∀ w : circle.carrier,
        Bijective (mfderiv (𝓡 1) (𝓡 1) (@Sum.inl circle.carrier circle.carrier) w) := fun w => by
      rw [mfderiv_sumInl (p := Sum.inl w)]; exact bijective_id
    have hr : ∀ w : circle.carrier,
        Bijective (mfderiv (𝓡 1) (𝓡 1) (@Sum.inr circle.carrier circle.carrier) w) := fun w => by
      rw [mfderiv_sumInr]; exact bijective_id
    rintro (_ | _) z
    exacts [hl z, hr z]
  choose e hemb hsm hor hside hval hmid hopen using fun i =>
    exists_annulus_of_seam W₁ W₂ o Φ (hιi i) (hιs i) (hιb i)
  have hcap : range f₁ ∩ range f₂ = ⋃ i, e i '' {p | (p.2 : ℝ) = 1 / 2} := by
    ext x
    constructor
    · rintro ⟨⟨w₁, rfl⟩, w₂, hw⟩
      obtain ⟨y, rfl, -⟩ := (hg.eq_iff w₁ w₂).1 (Φ.injective hw).symm
      obtain ⟨i, z, rfl⟩ : ∃ i z, ι i z = y := by
        rcases (y : Circle ⊕ Circle) with z | z
        exacts [⟨false, z, rfl⟩, ⟨true, z, rfl⟩]
      refine mem_iUnion.2 ⟨i, (hmid i).symm.subset ⟨z, mem_univ _, congrArg Φ ?_⟩⟩
      refine (IsGluing.bicollar_of_nonpos (W₁ := W₁) (W₂ := W₂) (X := glue W₁ W₂)
        (j₁ := glueInl W₁ W₂) (j₂ := glueInr W₁ W₂) le_rfl _).trans ?_
      rw [neg_zero]
    · intro hx
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
      have hp' : (p.2 : ℝ) = 1 / 2 := hp
      exact ⟨(hside i p).1.2 hp'.le, (hside i p).2.2 hp'.ge⟩
  have hseam₁ : ∀ w, f₁ w ∈ range f₂ → w ∈ (𝓡∂ 2).boundary W₁.carrier := by
    rintro w ⟨w', hw⟩
    obtain ⟨y, rfl, -⟩ := (hg.eq_iff w w').1 (Φ.injective hw).symm
    rw [W₁.boundary_eq]
    exact Or.inr ((IsGluing.mem_outSeam_iff W₁ _).2 ⟨y, rfl⟩)
  refine ⟨e, range f₁, range f₂, fun i => ⟨hemb i, hsm i, hor i, hside i, hopen i⟩, ?_,
    (isCompact_range hf₁.continuous).isClosed, (isCompact_range hf₂.continuous).isClosed, ?_,
    hcap, hW₁.of_homeomorph hf₁.toHomeomorph, hW₂.of_homeomorph hf₂.toHomeomorph, ?_, ?_, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    obtain ⟨z, hz⟩ := hval false p
    obtain ⟨z', hz'⟩ := hval true q
    rw [hz, hz'] at hq
    exact Sum.inl_ne_inr (congrArg Prod.snd (hg.injective_bicollar (Φ.injective hq))).symm
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨y, rfl⟩ := Φ.surjective x
    rcases hg.range_union.symm.subset (mem_univ y) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact Or.inl ⟨w, rfl⟩
    · exact Or.inr ⟨w, rfl⟩
  · rintro ⟨_, w, rfl⟩ hx
    exact fun hp => not_isPlanarAt_of_mem_boundary (hseam₁ w hx)
      ((isPlanarAt_homeomorph_iff hf₁.toHomeomorph).1 hp)
  · rintro ⟨_, w, rfl⟩ hx
    refine fun hp => not_isPlanarAt_of_mem_boundary ?_
      ((isPlanarAt_homeomorph_iff hf₂.toHomeomorph).1 hp)
    rcases hx with ⟨w', hw⟩ | hx
    · obtain ⟨y, -, rfl⟩ := (hg.eq_iff w' w).1 (Φ.injective hw)
      rw [W₂.boundary_eq]
      exact Or.inl ((IsGluing.mem_inSeam_iff W₂ _).2 ⟨y, rfl⟩)
    · exact ((hg.right_mem_boundary_iff w).1 ((hΦb _).1 hx)).1
  · rintro _ hx ⟨w, rfl⟩
    obtain ⟨hw, hw'⟩ := (hg.left_mem_boundary_iff w).1 ((hΦb _).1 hx)
    rw [W₁.boundary_eq] at hw
    rcases hw with ⟨p, -, -⟩ | hw
    · exact isEmptyElim p.2
    · exact hw' hw

end StableMappingClass
