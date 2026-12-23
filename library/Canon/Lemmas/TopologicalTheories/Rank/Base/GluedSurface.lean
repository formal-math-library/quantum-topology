/-
Framed surfaces made of two surfaces with boundary in the two pieces of a space.
-/
import Canon.Lemmas.TopologicalTheories.Rank.FramedSurfaces
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeUnion
import Canon.Lemmas.TopManifold.TwoPieceChart
import Canon.TopManifold.FramedSurface

/-!
# Glued framed surfaces

A space is covered by closed copies of two pieces.  Surfaces with one boundary circle and
trivialised tubes, one in each piece, that agree along the circle and meet the other piece only
there make a closed surface with a trivialised tube, a framed surface of depth `0`.

## Main results

* `FarTopology.Rank.Base.exists_tube_glued`: the tube.
* `FarTopology.Rank.Base.isFramedDerivedSurface_zero_glued`: the glued surface.
-/

open Set Function Topology TopManifold

noncomputable section

namespace FarTopology.Rank.Base

variable {W A B SA SB : Type*} [TopologicalSpace W] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace SA] [TopologicalSpace SB] {ιA : A → W} {ιB : B → W}
  {F : Type*} [TopologicalSpace F] [Zero F]

/-- Tubes of two compact surfaces in the two pieces that agree along the circles where they meet
make a tube of their union. -/
theorem exists_tube_glued [T2Space W] [CompactSpace SA] [CompactSpace SB]
    (hA : IsClosedEmbedding ιA) (hB : IsClosedEmbedding ιB) (hcov : range ιA ∪ range ιB = univ)
    {ΓA : SA × F → A} (hΓA : IsOpenEmbedding ΓA) {ΓB : SB × F → B} (hΓB : IsOpenEmbedding ΓB)
    {cA : Circle → SA} {cB : Circle → SB}
    (hglue : ∀ z v, ιA (ΓA (cA z, v)) = ιB (ΓB (cB z, v)))
    (mA : ∀ q v, ιA (ΓA (q, v)) ∈ range ιB → q ∈ range cA)
    (mB : ∀ u v, ιB (ΓB (u, v)) ∈ range ιA → u ∈ range cB) {L : Set W}
    (hL : L = (range fun q => ιA (ΓA (q, 0))) ∪ range fun u => ιB (ΓB (u, 0))) :
    ∃ ν : L × F → W, IsOpenEmbedding ν ∧ ∀ s : L, ν (s, 0) = s := by
  classical
  let a : C(SA, L) := ⟨fun q => ⟨ιA (ΓA (q, 0)), hL ▸ Or.inl ⟨q, rfl⟩⟩,
    (hA.continuous.comp (hΓA.continuous.comp (by fun_prop))).subtype_mk _⟩
  let b : C(SB, L) := ⟨fun u => ⟨ιB (ΓB (u, 0)), hL ▸ Or.inr ⟨u, rfl⟩⟩,
    (hB.continuous.comp (hΓB.continuous.comp (by fun_prop))).subtype_mk _⟩
  have hai : Injective a := fun q q' e =>
    congrArg Prod.fst (hΓA.injective (hA.injective (congrArg Subtype.val e)))
  have hbi : Injective b := fun u u' e =>
    congrArg Prod.fst (hΓB.injective (hB.injective (congrArg Subtype.val e)))
  have hmeet : ∀ q u, a q = b u → ∃ z, q = cA z ∧ u = cB z := fun q u e => by
    obtain ⟨z, hz⟩ := mA q 0 ⟨_, (congrArg Subtype.val e).symm⟩
    exact ⟨z, hz.symm, hbi (e.symm.trans (Subtype.ext (hz ▸ hglue z 0)))⟩
  have hae : IsClosedEmbedding a := a.continuous.isClosedEmbedding hai
  have hbe : IsClosedEmbedding b := b.continuous.isClosedEmbedding hbi
  let P₁ : Set (L × F) := range a ×ˢ univ
  let P₂ : Set (L × F) := range b ×ˢ univ
  let f₁ : P₁ ≃ₜ SA × F := (Homeomorph.Set.prod _ _).trans
    (hae.isEmbedding.toHomeomorph.symm.prodCongr (Homeomorph.Set.univ F))
  let f₂ : P₂ ≃ₜ SB × F := (Homeomorph.Set.prod _ _).trans
    (hbe.isEmbedding.toHomeomorph.symm.prodCongr (Homeomorph.Set.univ F))
  have hf₁ : ∀ p : P₁, a (f₁ p).1 = p.1.1 := fun p =>
    congrArg Subtype.val (hae.isEmbedding.toHomeomorph.apply_symm_apply ⟨p.1.1, p.2.1⟩)
  have hf₂ : ∀ p : P₂, b (f₂ p).1 = p.1.1 := fun p =>
    congrArg Subtype.val (hbe.isEmbedding.toHomeomorph.apply_symm_apply ⟨p.1.1, p.2.1⟩)
  have hmem : ∀ p : L × F, p ∉ P₁ → p ∈ P₂ := fun p hp => by
    rcases hL.subset p.1.2 with ⟨q, hq⟩ | ⟨u, hu⟩
    · exact absurd ⟨⟨q, Subtype.ext hq⟩, mem_univ _⟩ hp
    · exact ⟨⟨u, Subtype.ext hu⟩, mem_univ _⟩
  let ν : L × F → W := fun p =>
    if hp : p ∈ P₁ then ιA (ΓA (f₁ ⟨p, hp⟩)) else ιB (ΓB (f₂ ⟨p, hmem p hp⟩))
  have e₁ : ∀ p : P₁, ν p = ιA (ΓA (f₁ p)) := fun p => dif_pos p.2
  have e₂ : ∀ p : P₂, ν p = ιB (ΓB (f₂ p)) := fun p => by
    by_cases hp : p.1 ∈ P₁
    · obtain ⟨z, hq, hu⟩ := hmeet _ _ ((hf₁ ⟨p.1, hp⟩).trans (hf₂ p).symm)
      rw [e₁ ⟨p.1, hp⟩, show f₁ ⟨p.1, hp⟩ = (cA z, p.1.2) from Prod.ext hq rfl,
        show f₂ p = (cB z, p.1.2) from Prod.ext hu rfl]
      exact hglue z _
    · exact dif_neg hp
  refine ⟨ν, isOpenEmbedding_of_two_pieces hA hB hcov
    (hae.isClosed_range.prod isClosed_univ) (hbe.isClosed_range.prod isClosed_univ)
    (eq_univ_of_forall fun p => or_iff_not_imp_left.2 (hmem p))
    (hΓA.comp f₁.isOpenEmbedding) (hΓB.comp f₂.isOpenEmbedding) e₁ e₂
    (fun p hp => ?_) (fun p hp => ?_), fun s => ?_⟩
  · by_contra hn
    rw [e₂ ⟨p, hmem p hn⟩] at hp
    obtain ⟨z, hz⟩ := mB _ _ hp
    refine hn ⟨⟨cA z, ?_⟩, mem_univ _⟩
    rw [← hf₂ ⟨p, hmem p hn⟩, show (f₂ ⟨p, hmem p hn⟩).1 = cB z from hz.symm]
    exact Subtype.ext (hglue z 0)
  · by_cases hn : p ∈ P₁
    · rw [e₁ ⟨p, hn⟩] at hp
      obtain ⟨z, hz⟩ := mA _ _ hp
      refine ⟨⟨cB z, ?_⟩, mem_univ _⟩
      rw [← hf₁ ⟨p, hn⟩, show (f₁ ⟨p, hn⟩).1 = cA z from hz.symm]
      exact Subtype.ext (hglue z 0).symm
    · exact hmem p hn
  · by_cases hn : (s, (0 : F)) ∈ P₁
    · rw [e₁ ⟨_, hn⟩]
      exact congrArg Subtype.val (hf₁ ⟨_, hn⟩)
    · rw [e₂ ⟨_, hmem _ hn⟩]
      exact congrArg Subtype.val (hf₂ ⟨_, hmem _ hn⟩)

/-- **Two surfaces with one boundary circle glue to a framed surface of depth `0`.** -/
theorem isFramedDerivedSurface_zero_glued [T2Space W] (hA : IsClosedEmbedding ιA)
    (hB : IsClosedEmbedding ιB) (hcov : range ιA ∪ range ιB = univ) {gA gB : ℕ}
    (hSA : Surface.IsOfType SA gA 1 0) (hSB : Surface.IsOfType SB gB 1 0)
    {cA : Circle → SA} (hcA : Continuous cA) (hcAi : Injective cA)
    (hcAb : ∀ z, ¬ Surface.IsPlanarAt (cA z)) {cB : Circle → SB}
    (hcBb : ∀ z, ¬ Surface.IsPlanarAt (cB z))
    {ΓA : SA × EuclideanSpace ℝ (Fin 2) → A} (hΓA : IsOpenEmbedding ΓA)
    {ΓB : SB × EuclideanSpace ℝ (Fin 2) → B} (hΓB : IsOpenEmbedding ΓB)
    (hglue : ∀ z v, ιA (ΓA (cA z, v)) = ιB (ΓB (cB z, v)))
    (mA : ∀ q v, ιA (ΓA (q, v)) ∈ range ιB → q ∈ range cA)
    (mB : ∀ u v, ιB (ΓB (u, v)) ∈ range ιA → u ∈ range cB) :
    IsFramedDerivedSurface 0
      ((range fun q => ιA (ΓA (q, 0))) ∪ range fun u => ιB (ΓB (u, 0))) := by
  have := hSA.compactSpace
  have := hSB.compactSpace
  let a : SA → W := fun q => ιA (ΓA (q, 0))
  let b : SB → W := fun u => ιB (ΓB (u, 0))
  have hac : IsClosedEmbedding a :=
    (hA.continuous.comp (hΓA.continuous.comp (by fun_prop))).isClosedEmbedding fun q q' e =>
      congrArg Prod.fst (hΓA.injective (hA.injective e))
  have hbc : IsClosedEmbedding b :=
    (hB.continuous.comp (hΓB.continuous.comp (by fun_prop))).isClosedEmbedding fun u u' e =>
      congrArg Prod.fst (hΓB.injective (hB.injective e))
  have hab : range a ∩ range b = range (a ∘ cA) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨q, rfl⟩, u, hu⟩
      obtain ⟨z, hz⟩ := mA q 0 ⟨_, hu⟩
      exact ⟨z, congrArg a hz⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨mem_range_self _, cB z, (hglue z 0).symm⟩
  have htype : Surface.IsOfType ↥(range a ∪ range b) (gA + gB) (0 + 0) 0 := by
    refine (hSA.of_homeomorph hac.isEmbedding.toHomeomorph).union_of_inter_eq_range
      (hSB.of_homeomorph hbc.isEmbedding.toHomeomorph) (hac.continuous.comp hcA)
      (hac.injective.comp hcAi) hab ?_ ?_
    · rintro x ⟨z, hz⟩
      rw [show x = hac.isEmbedding.toHomeomorph (cA z) from Subtype.ext hz.symm,
        Surface.isPlanarAt_homeomorph_iff]
      exact hcAb z
    · rintro x ⟨z, hz⟩
      rw [show x = hbc.isEmbedding.toHomeomorph (cB z) from
        Subtype.ext (hz.symm.trans (hglue z 0)), Surface.isPlanarAt_homeomorph_iff]
      exact hcBb z
  exact isFramedDerivedSurface_zero ⟨gA + gB, htype⟩
    (exists_tube_glued hA hB hcov hΓA hΓB hglue mA mB rfl)

end FarTopology.Rank.Base

end
