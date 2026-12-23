/-
Excision of one piece of a gluing of bordisms.
-/
import Canon.Bordism.Ends
import Canon.Bordism.Gluing
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.FundamentalCycleGluing
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.RelativeCohomology.GluedSpace

/-!
# Excision in a gluing of bordisms

In a gluing each piece has, modulo the seam, the relative cohomology of the gluing modulo the
other piece, as the seam is collared on both sides.

## Main results

* `BordismB.IsGluing.bijective_relativeCohomology_left`,
  `BordismB.IsGluing.bijective_relativeCohomology_right`: excision of either piece.
-/

open scoped Manifold ContDiff NNReal
open Set Function Topology AlgebraicTopology

noncomputable section

/-- Excision for a compact Hausdorff space made of two pieces glued along a collared seam. -/
theorem GluedSpace.bijective_relativeCohomology_of_pieces {A B N X : Type} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace N] [TopologicalSpace X] [CompactSpace A]
    [CompactSpace B] [T2Space X] {R : Type} [CommRing R] {a : C(N, A)} {b : C(N, B)}
    (ha : IsClosedEmbedding a) (hb : IsClosedEmbedding b) {c₁ : C(ℝ≥0 × N, A)}
    {c₂ : C(ℝ≥0 × N, B)} (hc₁ : IsOpenEmbedding c₁) (hc₂ : IsOpenEmbedding c₂)
    (h₁ : ∀ y, c₁ (0, y) = a y) (h₂ : ∀ y, c₂ (0, y) = b y) {f : C(A, X)} {g : C(B, X)}
    (hf : Injective f) (hg : Injective g) (hu : range f ∪ range g = univ)
    (heq : ∀ x z, f x = g z ↔ ∃ y, x = a y ∧ z = b y) (k : ℕ)
    (hm : MapsTo f (range a) (range g)) :
    Bijective (relativeCohomology.map R R k f hm) := by
  have hd : ∀ y, f (a y) = g (b y) := fun y => (heq _ _).2 ⟨y, rfl, rfl⟩
  let E : C(GluedSpace a b, X) := ⟨GluedSpace.desc f g hd,
    GluedSpace.continuous_desc hd f.continuous g.continuous⟩
  have hE : Bijective E := by
    refine ⟨fun x z e => ?_, fun x => ?_⟩
    · rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
        rcases GluedSpace.exists_inl_or_inr z with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact congrArg _ (hf e)
      · exact (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).2 ((heq p q).1 e)
      · exact ((GluedSpace.inl_eq_inr_iff ha.injective hb.injective).2 ((heq q p).1 e.symm)).symm
      · exact congrArg _ (hg e)
    · rcases hu.ge (mem_univ x) with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨GluedSpace.inl a b p, rfl⟩
      · exact ⟨GluedSpace.inr a b q, rfl⟩
  let h : GluedSpace a b ≃ₜ X := E.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective E hE)
  let E' : C(X, GluedSpace a b) := h.symm
  have hEr : MapsTo E (range (GluedSpace.inr a b)) (range g) := by
    rintro _ ⟨q, rfl⟩
    exact ⟨q, rfl⟩
  have hEr' : MapsTo E' (range g) (range (GluedSpace.inr a b)) := by
    rintro _ ⟨q, rfl⟩
    exact ⟨q, (h.symm_apply_apply (GluedSpace.inr a b q)).symm⟩
  have hm' : MapsTo (⟨GluedSpace.inl a b, GluedSpace.continuous_inl⟩ : C(A, GluedSpace a b))
      (range a) (range (GluedSpace.inr a b)) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨b y, (GluedSpace.inl_seam y).symm⟩
  have hbij : Bijective (relativeCohomology.map R R k E hEr) := by
    refine bijective_iff_has_inverse.2 ⟨relativeCohomology.map R R k E' hEr', fun c => ?_,
      fun c => ?_⟩ <;> obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c <;>
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    · show singularCochainMap R R k E' (singularCochainMap R R k E φ.1) = φ.1
      rw [← LinearMap.comp_apply, ← singularCochainMap_comp,
        show E.comp E' = ContinuousMap.id X from ContinuousMap.ext h.apply_symm_apply,
        singularCochainMap_id, LinearMap.id_apply]
    · show singularCochainMap R R k E (singularCochainMap R R k E' φ.1) = φ.1
      rw [← LinearMap.comp_apply, ← singularCochainMap_comp,
        show E'.comp E = ContinuousMap.id _ from ContinuousMap.ext h.symm_apply_apply,
        singularCochainMap_id, LinearMap.id_apply]
  have e : ⇑(relativeCohomology.map R R k f hm) =
      ⇑(relativeCohomology.map R R k ⟨GluedSpace.inl a b, GluedSpace.continuous_inl⟩ hm') ∘
        ⇑(relativeCohomology.map R R k E hEr) := by
    funext c
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rfl
  rw [e]
  exact (GluedSpace.bijective_relativeCohomology_inl (R := R) (K := R) ha hb hc₁ hc₂ h₁ h₂ k
    hm').comp hbij

namespace BordismB.IsGluing

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- A collar read from `[0, ∞) × N`. -/
private theorem isOpenEmbedding_collar {W : Type} [TopologicalSpace W]
    {c : EuclideanHalfSpace 1 × N.carrier → W} (hc : IsOpenEmbedding c) :
    IsOpenEmbedding
      (c ∘ Manifold.halfLineHomeomorph.prodCongr (Homeomorph.refl N.carrier)) :=
  hc.comp (Homeomorph.isOpenEmbedding _)

variable (h : IsGluing W₁ W₂ X j₁ j₂) (R : Type) [CommRing R] (k : ℕ)
include h

/-- Excision of the second piece. -/
theorem bijective_relativeCohomology_left
    (hm : MapsTo (⟨j₁, h.continuous_left⟩ : C(W₁.carrier, X.carrier)) (range W₁.outEnd)
      (range j₂)) :
    Bijective (relativeCohomology.map R R k ⟨j₁, h.continuous_left⟩ hm) :=
  GluedSpace.bijective_relativeCohomology_of_pieces (a := W₁.outEnd) (b := W₂.inEnd)
    (g := ⟨j₂, h.continuous_right⟩) W₁.isClosedEmbedding_outCollar_zero
    W₂.isClosedEmbedding_inCollar_zero
    (c₁ := ⟨_, (isOpenEmbedding_collar W₁.isOpenEmbedding_outCollar).continuous⟩)
    (c₂ := ⟨_, (isOpenEmbedding_collar W₂.isOpenEmbedding_inCollar).continuous⟩)
    (isOpenEmbedding_collar W₁.isOpenEmbedding_outCollar)
    (isOpenEmbedding_collar W₂.isOpenEmbedding_inCollar) (fun _ => rfl) (fun _ => rfl)
    h.injective_left h.injective_right h.range_union h.eq_iff k hm

/-- Excision of the first piece. -/
theorem bijective_relativeCohomology_right
    (hm : MapsTo (⟨j₂, h.continuous_right⟩ : C(W₂.carrier, X.carrier)) (range W₂.inEnd)
      (range j₁)) :
    Bijective (relativeCohomology.map R R k ⟨j₂, h.continuous_right⟩ hm) :=
  GluedSpace.bijective_relativeCohomology_of_pieces (a := W₂.inEnd) (b := W₁.outEnd)
    (g := ⟨j₁, h.continuous_left⟩) W₂.isClosedEmbedding_inCollar_zero
    W₁.isClosedEmbedding_outCollar_zero
    (c₁ := ⟨_, (isOpenEmbedding_collar W₂.isOpenEmbedding_inCollar).continuous⟩)
    (c₂ := ⟨_, (isOpenEmbedding_collar W₁.isOpenEmbedding_outCollar).continuous⟩)
    (isOpenEmbedding_collar W₂.isOpenEmbedding_inCollar)
    (isOpenEmbedding_collar W₁.isOpenEmbedding_outCollar) (fun _ => rfl) (fun _ => rfl)
    h.injective_right h.injective_left (by rw [union_comm]; exact h.range_union)
    (fun x z => ⟨fun e => ((h.eq_iff z x).1 e.symm).imp fun _ hy => ⟨hy.2, hy.1⟩,
      fun ⟨y, hy₂, hy₁⟩ => ((h.eq_iff z x).2 ⟨y, hy₁, hy₂⟩).symm⟩) k hm

end BordismB.IsGluing

end
