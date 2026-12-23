/-
The disjoint union of two punctured bordered surfaces is a punctured bordered surface.
-/
import Canon.Surface.PuncturedBordered
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Disjoint unions of punctured bordered surfaces

A punctured bordered surface need not be connected.  If `S₁` is the complement of the finite set
`P₁` in the compact surface `K₁` and `S₂` the complement of `P₂` in `K₂`, then the disjoint
union `S₁ ⊕ S₂` is the complement of `P₁ ⊔ P₂` in the compact surface `K₁ ⊕ K₂`.

## Main results

* `Surface.opensSumDiffeomorph`: the disjoint union of an open subset of `K₁` and an open subset
  of `K₂` is diffeomorphic to their union, an open subset of `K₁ ⊕ K₂`.
* `Surface.isPuncturedBordered_sum`: the disjoint union of two punctured bordered surfaces, with
  the sum of their orientations, is a punctured bordered surface.
-/

open scoped Manifold ContDiff Topology
open Set TopologicalSpace

universe u

namespace Surface

section OpensSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {K₁ K₂ : Type*} [TopologicalSpace K₁] [ChartedSpace H K₁]
  [TopologicalSpace K₂] [ChartedSpace H K₂]

/-- The union of an open subset of `K₁` and an open subset of `K₂`, as an open subset of the
disjoint union `K₁ ⊕ K₂`. -/
def opensSum (U₁ : Opens K₁) (U₂ : Opens K₂) : Opens (K₁ ⊕ K₂) :=
  ⟨Sum.inl '' (U₁ : Set K₁) ∪ Sum.inr '' (U₂ : Set K₂),
    (isOpenMap_inl _ U₁.isOpen).union (isOpenMap_inr _ U₂.isOpen)⟩

/-- A point of the first summand lies in the union `opensSum U₁ U₂` exactly when it lies in `U₁`. -/
theorem inl_mem_opensSum {U₁ : Opens K₁} {U₂ : Opens K₂} {k : K₁} :
    (Sum.inl k : K₁ ⊕ K₂) ∈ opensSum U₁ U₂ ↔ k ∈ U₁ := by
  constructor
  · rintro (⟨k', hk', e⟩ | ⟨k', -, e⟩)
    · exact Sum.inl_injective e ▸ hk'
    · exact absurd e Sum.inr_ne_inl
  · exact fun h => Or.inl ⟨k, h, rfl⟩

/-- A point of the second summand lies in the union `opensSum U₁ U₂` exactly when it lies in `U₂`.
-/
theorem inr_mem_opensSum {U₁ : Opens K₁} {U₂ : Opens K₂} {k : K₂} :
    (Sum.inr k : K₁ ⊕ K₂) ∈ opensSum U₁ U₂ ↔ k ∈ U₂ := by
  constructor
  · rintro (⟨k', -, e⟩ | ⟨k', hk', e⟩)
    · exact absurd e Sum.inl_ne_inr
    · exact Sum.inr_injective e ▸ hk'
  · exact fun h => Or.inr ⟨k, h, rfl⟩

/-- The map from the disjoint union of two open subsets onto their union. -/
def opensSumMap (U₁ : Opens K₁) (U₂ : Opens K₂) : U₁ ⊕ U₂ → opensSum U₁ U₂ :=
  Sum.elim (fun x => ⟨Sum.inl x.1, inl_mem_opensSum.2 x.2⟩)
    (fun x => ⟨Sum.inr x.1, inr_mem_opensSum.2 x.2⟩)

/-- The map from the union of two open subsets of `K₁` and `K₂` back to their disjoint union. -/
def opensSumInv (U₁ : Opens K₁) (U₂ : Opens K₂) : opensSum U₁ U₂ → U₁ ⊕ U₂
  | ⟨Sum.inl k, h⟩ => Sum.inl ⟨k, inl_mem_opensSum.1 h⟩
  | ⟨Sum.inr k, h⟩ => Sum.inr ⟨k, inr_mem_opensSum.1 h⟩

/-- The map from the disjoint union of two open subsets onto their union is smooth. -/
theorem contMDiff_opensSumMap (U₁ : Opens K₁) (U₂ : Opens K₂) :
    ContMDiff I I ∞ (opensSumMap U₁ U₂) := by
  refine ContMDiff.sumElim ?_ ?_
  · exact (ContMDiff.subtypeVal_comp_iff (opensSum U₁ U₂) _).1
      (ContMDiff.inl.comp contMDiff_subtype_val)
  · exact (ContMDiff.subtypeVal_comp_iff (opensSum U₁ U₂) _).1
      (ContMDiff.inr.comp contMDiff_subtype_val)

/-- The map from the union of two open subsets back to their disjoint union is smooth. -/
theorem contMDiff_opensSumInv (U₁ : Opens K₁) (U₂ : Opens K₂) :
    ContMDiff I I ∞ (opensSumInv U₁ U₂) := by
  classical
  rintro ⟨(k₀ | k₀), h⟩
  · set x₀ : U₁ := ⟨k₀, inl_mem_opensSum.1 h⟩ with hx₀
    set g : K₁ → U₁ := fun k => if hk : k ∈ U₁ then ⟨k, hk⟩ else x₀ with hg
    have hgs : ContMDiffAt I I ∞ g k₀ := by
      have e : (fun x : U₁ => g x) = id := funext fun x => by simp [hg, x.2]
      have h1 : ContMDiffAt I I ∞ (fun x : U₁ => g x) x₀ := by
        rw [e]
        exact contMDiffAt_id
      exact contMDiffAt_subtype_iff.1 h1
    set π : K₁ ⊕ K₂ → K₁ := Sum.elim id fun _ => k₀ with hπ
    have hπs : ContMDiff I I ∞ π := ContMDiff.sumElim contMDiff_id contMDiff_const
    have hF : ContMDiffAt I I ∞ (fun y : K₁ ⊕ K₂ => (Sum.inl (g (π y)) : U₁ ⊕ U₂))
        (Sum.inl k₀) :=
      ContMDiff.inl.contMDiffAt.comp _ (ContMDiffAt.comp (Sum.inl k₀ : K₁ ⊕ K₂) hgs
        hπs.contMDiffAt)
    have hF' : ContMDiffAt I I ∞
        (fun y : opensSum U₁ U₂ => (Sum.inl (g (π y)) : U₁ ⊕ U₂)) ⟨Sum.inl k₀, h⟩ :=
      (contMDiffAt_subtype_iff (U := opensSum U₁ U₂)
        (f := fun y : K₁ ⊕ K₂ => (Sum.inl (g (π y)) : U₁ ⊕ U₂)) (x := ⟨Sum.inl k₀, h⟩)).2 hF
    refine hF'.congr_of_eventuallyEq ?_
    have hopen : IsOpen {y : opensSum U₁ U₂ | (y : K₁ ⊕ K₂) ∈ range (Sum.inl : K₁ → K₁ ⊕ K₂)} :=
      isOpen_range_inl.preimage continuous_subtype_val
    filter_upwards [hopen.mem_nhds (show (Sum.inl k₀ : K₁ ⊕ K₂) ∈ range Sum.inl from ⟨k₀, rfl⟩)]
    rintro ⟨(k | k), hk⟩ hy
    · simp [opensSumInv, hg, hπ, inl_mem_opensSum.1 hk]
    · obtain ⟨k', hk'⟩ := hy
      exact absurd hk' Sum.inl_ne_inr
  · set x₀ : U₂ := ⟨k₀, inr_mem_opensSum.1 h⟩ with hx₀
    set g : K₂ → U₂ := fun k => if hk : k ∈ U₂ then ⟨k, hk⟩ else x₀ with hg
    have hgs : ContMDiffAt I I ∞ g k₀ := by
      have e : (fun x : U₂ => g x) = id := funext fun x => by simp [hg, x.2]
      have h1 : ContMDiffAt I I ∞ (fun x : U₂ => g x) x₀ := by
        rw [e]
        exact contMDiffAt_id
      exact contMDiffAt_subtype_iff.1 h1
    set π : K₁ ⊕ K₂ → K₂ := Sum.elim (fun _ => k₀) id with hπ
    have hπs : ContMDiff I I ∞ π := ContMDiff.sumElim contMDiff_const contMDiff_id
    have hF : ContMDiffAt I I ∞ (fun y : K₁ ⊕ K₂ => (Sum.inr (g (π y)) : U₁ ⊕ U₂))
        (Sum.inr k₀) :=
      ContMDiff.inr.contMDiffAt.comp _ (ContMDiffAt.comp (Sum.inr k₀ : K₁ ⊕ K₂) hgs
        hπs.contMDiffAt)
    have hF' : ContMDiffAt I I ∞
        (fun y : opensSum U₁ U₂ => (Sum.inr (g (π y)) : U₁ ⊕ U₂)) ⟨Sum.inr k₀, h⟩ :=
      (contMDiffAt_subtype_iff (U := opensSum U₁ U₂)
        (f := fun y : K₁ ⊕ K₂ => (Sum.inr (g (π y)) : U₁ ⊕ U₂)) (x := ⟨Sum.inr k₀, h⟩)).2 hF
    refine hF'.congr_of_eventuallyEq ?_
    have hopen : IsOpen {y : opensSum U₁ U₂ | (y : K₁ ⊕ K₂) ∈ range (Sum.inr : K₂ → K₁ ⊕ K₂)} :=
      isOpen_range_inr.preimage continuous_subtype_val
    filter_upwards [hopen.mem_nhds (show (Sum.inr k₀ : K₁ ⊕ K₂) ∈ range Sum.inr from ⟨k₀, rfl⟩)]
    rintro ⟨(k | k), hk⟩ hy
    · obtain ⟨k', hk'⟩ := hy
      exact absurd hk' Sum.inr_ne_inl
    · simp [opensSumInv, hg, hπ, inr_mem_opensSum.1 hk]

/-- The disjoint union of an open subset of `K₁` and an open subset of `K₂` is diffeomorphic to
their union, which is an open subset of the disjoint union `K₁ ⊕ K₂`. -/
def opensSumDiffeomorph (U₁ : Opens K₁) (U₂ : Opens K₂) :
    (U₁ ⊕ U₂) ≃ₘ^∞⟮I, I⟯ opensSum U₁ U₂ where
  toFun := opensSumMap U₁ U₂
  invFun := opensSumInv U₁ U₂
  left_inv := by
    rintro (x | x) <;> rfl
  right_inv := by
    rintro ⟨(k | k), h⟩ <;> rfl
  contMDiff_toFun := contMDiff_opensSumMap I U₁ U₂
  contMDiff_invFun := contMDiff_opensSumInv I U₁ U₂

end OpensSum

/-- **Disjoint unions.**  The disjoint union of two punctured bordered surfaces, with the sum of
their orientations, is a punctured bordered surface: it is the complement of the union of the
two sets of punctures in the disjoint union of the two compact surfaces. -/
theorem isPuncturedBordered_sum {S₁ S₂ : Type u} [TopologicalSpace S₁]
    [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂]
    [ChartedSpace (EuclideanHalfSpace 2) S₂] [IsManifold (𝓡∂ 2) ∞ S₂]
    {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o₂ : Manifold.Orientation (𝓡∂ 2) S₂}
    (h₁ : IsPuncturedBordered o₁) (h₂ : IsPuncturedBordered o₂) :
    IsPuncturedBordered (o₁.sum o₂) := by
  obtain ⟨K₁, tK₁, cK₁, mK₁, oK₁, P₁, U₁, e₁, hK₁, hT₁, hP₁, hP₁', hb₁, hU₁, ho₁⟩ := h₁
  obtain ⟨K₂, tK₂, cK₂, mK₂, oK₂, P₂, U₂, e₂, hK₂, hT₂, hP₂, hP₂', hb₂, hU₂, ho₂⟩ := h₂
  refine ⟨K₁ ⊕ K₂, inferInstance, inferInstance, inferInstance, oK₁.sum oK₂,
    Sum.inl '' P₁ ∪ Sum.inr '' P₂, opensSum U₁ U₂,
    (Diffeomorph.sumCongr e₁ e₂).trans (opensSumDiffeomorph (𝓡∂ 2) U₁ U₂),
    inferInstance, inferInstance, (hP₁.image _).union (hP₂.image _), ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hP₁'
    exact ⟨Sum.inl p, Or.inl ⟨p, hp, rfl⟩⟩
  · intro y hy
    rw [ModelWithCorners.boundary_disjointUnion] at hy
    rcases hy with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · obtain ⟨p, hp, hpP⟩ := hb₁ k hk
      refine ⟨Sum.inl p, ?_, Or.inl ⟨p, hpP, rfl⟩⟩
      have hpre : IsPreconnected
          (Sum.inl '' connectedComponentIn ((𝓡∂ 2).boundary K₁) k : Set (K₁ ⊕ K₂)) :=
        isPreconnected_connectedComponentIn.image _ continuous_inl.continuousOn
      refine hpre.subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hk)) ?_ (mem_image_of_mem _ hp)
      rw [ModelWithCorners.boundary_disjointUnion]
      exact (image_mono (connectedComponentIn_subset _ _)).trans subset_union_left
    · obtain ⟨p, hp, hpP⟩ := hb₂ k hk
      refine ⟨Sum.inr p, ?_, Or.inr ⟨p, hpP, rfl⟩⟩
      have hpre : IsPreconnected
          (Sum.inr '' connectedComponentIn ((𝓡∂ 2).boundary K₂) k : Set (K₁ ⊕ K₂)) :=
        isPreconnected_connectedComponentIn.image _ continuous_inr.continuousOn
      refine hpre.subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hk)) ?_ (mem_image_of_mem _ hp)
      rw [ModelWithCorners.boundary_disjointUnion]
      exact (image_mono (connectedComponentIn_subset _ _)).trans subset_union_right
  · have h1 : ∀ k : K₁, k ∈ U₁ ↔ k ∉ P₁ := fun k => by
      rw [← SetLike.mem_coe, hU₁]
      rfl
    have h2 : ∀ k : K₂, k ∈ U₂ ↔ k ∉ P₂ := fun k => by
      rw [← SetLike.mem_coe, hU₂]
      rfl
    ext (k | k)
    · rw [SetLike.mem_coe, inl_mem_opensSum, h1]
      simp
    · rw [SetLike.mem_coe, inr_mem_opensSum, h2]
      simp
  · have e : (fun x : S₁ ⊕ S₂ =>
        ((((Diffeomorph.sumCongr e₁ e₂).trans (opensSumDiffeomorph (𝓡∂ 2) U₁ U₂)) x :
          opensSum U₁ U₂) : K₁ ⊕ K₂)) =
        Sum.map (fun x => (e₁ x : K₁)) (fun x => (e₂ x : K₂)) := by
      funext x
      rcases x with x | x <;> rfl
    rw [e]
    exact Manifold.Orientation.Preserves.sumMap ho₁ ho₂

end Surface
