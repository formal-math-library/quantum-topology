/-
Disjoint unions of open-closed cobordisms respect equivalence and gluing.
-/
import Canon.Bordism.OpenClosed.DisjointUnion
import Canon.Bordism.OpenClosed.Glue
import Canon.Bordism.OpenClosed.Relabel
import Canon.Lemmas.Manifold.Orientation.ProdSum
import Canon.Lemmas.Manifold.Sum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.OpenClosedBordism.Equiv

/-!
# Laws of disjoint unions of open-closed cobordisms

## Main results

* `OpenClosedBordism.Equiv.sum`, `OpenClosedBordism.IsGluing.sum`: disjoint union respects
  equivalence and gluing.
* `OpenClosedBordism.cylinder_sum_equiv`: the disjoint union of two cylinders is a cylinder.
* `OpenClosedBordism.relabelIn_cylinder_equiv`: the cobordism of a diffeomorphism may be built on
  the cylinder over its target.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace OpenClosedBordism

variable {X Y Z X' Y' Z' : CompactOrientedCurve}

/-- Disjoint unions of equivalent cobordisms are equivalent. -/
theorem Equiv.sum {W V : OpenClosedBordism X Y} {W' V' : OpenClosedBordism X' Y'}
    (h : W.Equiv V) (h' : W'.Equiv V') : (W.sum W').Equiv (V.sum V') := by
  obtain ⟨ψ, hψ, hin, hout⟩ := h
  obtain ⟨ψ', hψ', hin', hout'⟩ := h'
  refine ⟨Diffeomorph.sumCongr ψ ψ', Manifold.Orientation.Preserves.sumMap hψ hψ', ?_, ?_⟩
  · rintro (x | x)
    · exact congrArg Sum.inl (hin x)
    · exact congrArg Sum.inr (hin' x)
  · rintro (y | y)
    · exact congrArg Sum.inl (hout y)
    · exact congrArg Sum.inr (hout' y)

/-- A disjoint union of gluings is a gluing of the disjoint unions. -/
theorem IsGluing.sum {W₁ : OpenClosedBordism X Y} {W₂ : OpenClosedBordism Y Z}
    {V : OpenClosedBordism X Z} {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    {W₁' : OpenClosedBordism X' Y'} {W₂' : OpenClosedBordism Y' Z'}
    {V' : OpenClosedBordism X' Z'} {j₁' : W₁'.carrier → V'.carrier}
    {j₂' : W₂'.carrier → V'.carrier}
    (h : IsGluing W₁ W₂ V j₁ j₂) (h' : IsGluing W₁' W₂' V' j₁' j₂') :
    IsGluing (W₁.sum W₁') (W₂.sum W₂') (V.sum V') (Sum.map j₁ j₁') (Sum.map j₂ j₂') := by
  obtain ⟨⟨c₁, c₂, ⟨ha1, ha2, ha3⟩, ⟨hb1, hb2, hb3⟩, ⟨hc1, hc2⟩, ⟨hi1, hi2⟩, ⟨hcov, hmeet⟩,
    hl1, hl2, hbi, -, -⟩, he1, he2⟩ := h
  obtain ⟨⟨c₁', c₂', ⟨ha1', ha2', ha3'⟩, ⟨hb1', hb2', hb3'⟩, ⟨hc1', hc2'⟩, ⟨hi1', hi2'⟩,
    ⟨hcov', hmeet'⟩, hl1', hl2', hbi', -, -⟩, he1', he2'⟩ := h'
  have hL : ∀ {a}, Sum.inl a ∉ sumCollar c₁ c₁' '' {p | p.1.1 0 = 0} →
      a ∉ c₁ '' {p | p.1.1 0 = 0} := fun ha ⟨⟨t, y⟩, ht, hy⟩ =>
    ha ⟨(t, Sum.inl y), ht, congrArg Sum.inl hy⟩
  have hL' : ∀ {a}, Sum.inr a ∉ sumCollar c₁ c₁' '' {p | p.1.1 0 = 0} →
      a ∉ c₁' '' {p | p.1.1 0 = 0} := fun ha ⟨⟨t, y⟩, ht, hy⟩ =>
    ha ⟨(t, Sum.inr y), ht, congrArg Sum.inr hy⟩
  have hR : ∀ {a}, Sum.inl a ∉ sumCollar c₂ c₂' '' {p | p.1.1 0 = 0} →
      a ∉ c₂ '' {p | p.1.1 0 = 0} := fun ha ⟨⟨t, y⟩, ht, hy⟩ =>
    ha ⟨(t, Sum.inl y), ht, congrArg Sum.inl hy⟩
  have hR' : ∀ {a}, Sum.inr a ∉ sumCollar c₂ c₂' '' {p | p.1.1 0 = 0} →
      a ∉ c₂' '' {p | p.1.1 0 = 0} := fun ha ⟨⟨t, y⟩, ht, hy⟩ =>
    ha ⟨(t, Sum.inr y), ht, congrArg Sum.inr hy⟩
  have hA : IsEndCollar (W₁.sum W₁').outEnd (sumCollar c₁ c₁') :=
    ⟨isLocalDiffeomorph_sumCollar ha1 ha1', injective_sumCollar ha2 ha2', fun y => by
      rcases y with y | y
      · exact congrArg Sum.inl (ha3 y)
      · exact congrArg Sum.inr (ha3' y)⟩
  have hB : IsEndCollar (W₂.sum W₂').inEnd (sumCollar c₂ c₂') :=
    ⟨isLocalDiffeomorph_sumCollar hb1 hb1', injective_sumCollar hb2 hb2', fun y => by
      rcases y with y | y
      · exact congrArg Sum.inl (hb3 y)
      · exact congrArg Sum.inr (hb3' y)⟩
  refine ⟨⟨sumCollar c₁ c₁', sumCollar c₂ c₂', hA, hB, ⟨hc1.sumMap hc1', hc2.sumMap hc2'⟩,
      ⟨Sum.map_injective.2 ⟨hi1, hi1'⟩, Sum.map_injective.2 ⟨hi2, hi2'⟩⟩, ⟨?_, ?_⟩,
      ?_, ?_, ?_,
      BordismB.isFaceCollar_of_compactSpace hA.1 hA.2.1,
      BordismB.isFaceCollar_of_compactSpace hB.1 hB.2.1⟩, ?_, ?_⟩
  · refine Set.eq_univ_of_forall ?_
    rintro (x | x)
    · have hx : x ∈ range j₁ ∪ range j₂ := hcov ▸ mem_univ x
      rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl ⟨Sum.inl w, rfl⟩
      · exact Or.inr ⟨Sum.inl w, rfl⟩
    · have hx : x ∈ range j₁' ∪ range j₂' := hcov' ▸ mem_univ x
      rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl ⟨Sum.inr w, rfl⟩
      · exact Or.inr ⟨Sum.inr w, rfl⟩
  · rintro (a | a) (b | b) <;> constructor
    · intro hab
      obtain ⟨y, rfl, rfl⟩ := (hmeet a b).1 (Sum.inl_injective hab)
      exact ⟨Sum.inl y, rfl, rfl⟩
    · rintro ⟨y | y, h1, h2⟩
      · exact congrArg Sum.inl ((hmeet a b).2 ⟨y, Sum.inl_injective h1, Sum.inl_injective h2⟩)
      · exact absurd h1 Sum.inl_ne_inr
    · exact fun hab => absurd hab Sum.inl_ne_inr
    · rintro ⟨y | y, h1, h2⟩
      · exact absurd h2 Sum.inr_ne_inl
      · exact absurd h1 Sum.inl_ne_inr
    · exact fun hab => absurd hab Sum.inr_ne_inl
    · rintro ⟨y | y, h1, h2⟩
      · exact absurd h1 Sum.inr_ne_inl
      · exact absurd h2 Sum.inl_ne_inr
    · intro hab
      obtain ⟨y, rfl, rfl⟩ := (hmeet' a b).1 (Sum.inr_injective hab)
      exact ⟨Sum.inr y, rfl, rfl⟩
    · rintro ⟨y | y, h1, h2⟩
      · exact absurd h1 Sum.inr_ne_inl
      · exact congrArg Sum.inr ((hmeet' a b).2 ⟨y, Sum.inr_injective h1, Sum.inr_injective h2⟩)
  · rintro (a | a) ha
    · exact ⟨isLocalDiffeomorphAt_sumMap_inl_iff.2 (hl1 a (hL ha)).1,
        (Manifold.Orientation.preservesAt_sumMap_inl_iff _ _ _ _ _ _ _).2 (hl1 a (hL ha)).2⟩
    · exact ⟨isLocalDiffeomorphAt_sumMap_inr_iff.2 (hl1' a (hL' ha)).1,
        (Manifold.Orientation.preservesAt_sumMap_inr_iff _ _ _ _ _ _ _).2 (hl1' a (hL' ha)).2⟩
  · rintro (a | a) ha
    · exact ⟨isLocalDiffeomorphAt_sumMap_inl_iff.2 (hl2 a (hR ha)).1,
        (Manifold.Orientation.preservesAt_sumMap_inl_iff _ _ _ _ _ _ _).2 (hl2 a (hR ha)).2⟩
    · exact ⟨isLocalDiffeomorphAt_sumMap_inr_iff.2 (hl2' a (hR' ha)).1,
        (Manifold.Orientation.preservesAt_sumMap_inr_iff _ _ _ _ _ _ _).2 (hl2' a (hR' ha)).2⟩
  · intro y
    have key : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) quarterPlane ∞
        (sumCollar (BordismB.seamBicollar c₁ c₂ j₁ j₂)
          (BordismB.seamBicollar c₁' c₂' j₁' j₂')) (0, y) := by
      rcases y with y | y
      · exact isLocalDiffeomorphAt_sumCollar_inl (hbi y)
      · exact isLocalDiffeomorphAt_sumCollar_inr (hbi' y)
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq key (Filter.Eventually.of_forall ?_)
    rintro ⟨s, z | z⟩
    · by_cases hs : s ≤ 0
      · exact (congrArg Sum.inl (if_pos hs)).trans (if_pos hs).symm
      · exact (congrArg Sum.inl (if_neg hs)).trans (if_neg hs).symm
    · by_cases hs : s ≤ 0
      · exact (congrArg Sum.inr (if_pos hs)).trans (if_pos hs).symm
      · exact (congrArg Sum.inr (if_neg hs)).trans (if_neg hs).symm
  · rintro (x | x)
    · exact congrArg Sum.inl (he1 x)
    · exact congrArg Sum.inr (he1' x)
  · rintro (z | z)
    · exact congrArg Sum.inl (he2 z)
    · exact congrArg Sum.inr (he2' z)

/-- The distributivity of the product with `[0, 1]` over a disjoint union preserves
orientation. -/
theorem preserves_prodSumDistrib_symm (X X' : CompactOrientedCurve) :
    ((cylinder X).sum (cylinder X')).orientation.Preserves (cylinder (X.sum X')).orientation
      (Diffeomorph.prodSumDistrib (𝓡∂ 1) (𝓡∂ 1) X.carrier X'.carrier (Icc (0 : ℝ) 1) ∞).symm :=
  (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
    ⟨Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id _)
        (Manifold.Orientation.preserves_inl X.orientation X'.orientation) mdifferentiable_id
        (ContMDiff.inl.mdifferentiable (n := ∞) (by simp)),
      Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id _)
        (Manifold.Orientation.preserves_inr X.orientation X'.orientation) mdifferentiable_id
        (ContMDiff.inr.mdifferentiable (n := ∞) (by simp))⟩

/-- The disjoint union of two cylinders is equivalent to the cylinder over the disjoint union. -/
theorem cylinder_sum_equiv (X X' : CompactOrientedCurve) :
    ((cylinder X).sum (cylinder X')).Equiv (cylinder (X.sum X')) :=
  ⟨(Diffeomorph.prodSumDistrib (𝓡∂ 1) (𝓡∂ 1) X.carrier X'.carrier (Icc (0 : ℝ) 1) ∞).symm,
    preserves_prodSumDistrib_symm X X', by rintro (x | x) <;> rfl, by rintro (y | y) <;> rfl⟩

/-- The cylinder over the empty one-manifold has no points. -/
instance : IsEmpty (cylinder CompactOrientedCurve.empty).carrier :=
  inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × CompactOrientedCurve.empty.carrier))

/-- The cobordism attached to `f : X ≃ Y` is also the cylinder over `Y` with its incoming end
read through `f`. -/
theorem relabelIn_cylinder_equiv (f : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier)
    (hf : X.orientation.Preserves Y.orientation f) :
    (ofDiffeo f hf).Equiv ((cylinder Y).relabelIn f hf) :=
  ⟨(Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr f,
    Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id _) hf
      mdifferentiable_id (f.mdifferentiable (by simp)),
    fun _ => rfl, fun y => Prod.ext rfl (f.apply_symm_apply y)⟩

end OpenClosedBordism
