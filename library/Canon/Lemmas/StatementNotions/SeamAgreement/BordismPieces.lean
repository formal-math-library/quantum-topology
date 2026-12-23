/-
Bordisms as polarised manifolds, and the pieces of a gluing of bordisms.
-/
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Lemmas.Bordism.EndsBoundary
import Canon.Lemmas.SpinTQFT.Rigid.BordismGluing
import Canon.Manifold.CutAlong

/-!
# The pieces of a gluing of bordisms

A bordism is a polarised manifold, with the incoming end as part in the `A`-representation.  A
gluing of two bordisms cut along the middle end gives back the two bordisms.

## Main definitions

* `BVBFV.ofBordism W`: a bordism as a polarised manifold.
* `BVBFV.freeEnds`: the outer ends of two bordisms among their ends.

## Main results

* `BVBFV.isCutAlong_of_isGluing`: the pieces of a gluing are the glued bordism cut along the seam.
-/

open Set Function Topology Module
open scoped Manifold ContDiff
open BordismB (ClosedOrientedManifold)

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M N P : ClosedOrientedManifold n}

/-- A bordism as a polarised manifold: the incoming end is in the `A`-representation. -/
def ofBordism [NeZero n] (W : BordismB M N) : PolarisedManifold n where
  M := W.carrier
  orientation := W.orientation
  N := M.carrier ⊕ N.carrier
  boundaryOrientation := (-M.orientation).sum N.orientation
  incl := Sum.elim W.inEnd W.outEnd
  smooth_incl := W.contMDiff_sumElim_ends
  isBoundary := W.isBoundary_sumElim_ends
  aPart := range Sum.inl
  isClopen_aPart := isClopen_range_inl

variable {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
  {j₂ : W₂.carrier → X.carrier}

/-- The pieces of a gluing of bordisms are the glued bordism cut along the middle end. -/
theorem isCutAlong_of_isGluing (h : W₁.IsGluing W₂ X j₁ j₂) :
    Manifold.IsCutAlong (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (𝓡 n) (j₁ ∘ W₁.outEnd) (Sum.elim j₁ j₂)
      (Sum.inl ∘ W₁.outEnd) (Sum.inr ∘ W₂.inEnd) := by
  set I := 𝓡∂ (n + 1)
  have hseam : ∀ y, j₁ (W₁.outEnd y) = j₂ (W₂.inEnd y) := fun y => (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  have hinj₁ : Injective W₁.outEnd := fun a b hab =>
    Sum.inr_injective (W₁.isClosedEmbedding_sumElim_ends.injective (a₁ := Sum.inr a)
      (a₂ := Sum.inr b) hab)
  have hinj₂ : Injective W₂.inEnd := fun a b hab =>
    Sum.inl_injective (W₂.isClosedEmbedding_sumElim_ends.injective (a₁ := Sum.inl a)
      (a₂ := Sum.inl b) hab)
  have hbij : ∀ L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      Injective L → Bijective L := fun L hL =>
    ⟨hL, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hL⟩
  have hfold : ContMDiff I I ∞ (Sum.elim j₁ j₂) := h.contMDiff_left.sumElim h.contMDiff_right
  refine ⟨by simp, ⟨h.contMDiff_left.comp W₁.contMDiff_outEnd,
    ((h.continuous_left.comp W₁.outEnd.continuous).isClosedEmbedding
      (h.injective_left.comp hinj₁)).isEmbedding, fun y => ?_, ?_⟩,
    ⟨ContMDiff.inl.comp W₁.contMDiff_outEnd, IsEmbedding.inl.comp
      (W₁.outEnd.continuous.isClosedEmbedding hinj₁).isEmbedding, fun y => ?_⟩,
    ⟨ContMDiff.inr.comp W₂.contMDiff_inEnd, IsEmbedding.inr.comp
      (W₂.inEnd.continuous.isClosedEmbedding hinj₂).isEmbedding, fun y => ?_⟩,
    ?_, ⟨hfold, hfold.continuous.isProperMap, ?_, ?_⟩,
    ⟨rfl, funext fun y => (hseam y).symm, ?_, ?_⟩, ?_⟩
  · rw [mfderiv_comp y (h.contMDiff_left.mdifferentiableAt (by simp))
      (W₁.contMDiff_outEnd.mdifferentiableAt (by simp))]
    exact (h.injective_mfderiv_left _).comp (W₁.injective_mfderiv_outEnd y)
  · rintro _ ⟨y, rfl⟩
    exact h.isInteriorPoint_seam y
  · rw [Manifold.mfderiv_inl_comp]
    exact W₁.injective_mfderiv_outEnd y
  · rw [Manifold.mfderiv_inr_comp]
    exact W₂.injective_mfderiv_inEnd y
  · rw [disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact Sum.inr_ne_inl hb
  · intro x
    rcases h.range_union.ge (mem_univ x) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    exacts [⟨Sum.inl w, rfl⟩, ⟨Sum.inr w, rfl⟩]
  · rintro (w | w)
    · have h1 := Manifold.mfderiv_comp_inl (I := I) (I₂ := I) (Sum.elim j₁ j₂) w
      exact h1 ▸ hbij _ (h.injective_mfderiv_left w)
    · have h1 := Manifold.mfderiv_comp_inr (I := I) (I₂ := I) (Sum.elim j₁ j₂) w
      exact h1 ▸ hbij _ (h.injective_mfderiv_right w)
  · ext (w | w)
    · refine ⟨fun ⟨y, hy⟩ => Or.inl ⟨y, congrArg Sum.inl (h.injective_left hy)⟩, ?_⟩
      rintro (⟨y, hy⟩ | ⟨y, hy⟩)
      exacts [⟨y, congrArg j₁ (Sum.inl_injective hy)⟩, (Sum.inr_ne_inl hy).elim]
    · refine ⟨fun ⟨y, hy⟩ => ?_, ?_⟩
      · obtain ⟨y', -, rfl⟩ := (h.eq_iff _ _).1 hy
        exact Or.inr ⟨y', rfl⟩
      · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
        exacts [(Sum.inl_ne_inr hy).elim,
          ⟨y, (hseam y).trans (congrArg j₂ (Sum.inr_injective hy))⟩]
  · rintro (w | w) hw (w' | w') hw' hww'
    · exact congrArg Sum.inl (h.injective_left hww')
    · obtain ⟨y, rfl, -⟩ := (h.eq_iff _ _).1 hww'
      exact (hw ⟨y, rfl⟩).elim
    · obtain ⟨y, rfl, -⟩ := (h.eq_iff _ _).1 hww'.symm
      exact (hw' ⟨y, rfl⟩).elim
    · exact congrArg Sum.inr (h.injective_right hww')
  · rw [ModelWithCorners.boundary_disjointUnion]
    ext (w | w)
    · constructor
      · rintro (⟨w', hw, hw'⟩ | ⟨w', -, hw'⟩)
        · obtain rfl := Sum.inl_injective hw'
          by_cases hs : w' ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
          · obtain ⟨y, rfl⟩ := (BordismB.IsGluing.mem_outSeam_iff W₁ w').1 hs
            exact Or.inr (Or.inl ⟨y, rfl⟩)
          · exact Or.inl ((h.left_mem_boundary_iff w').2 ⟨hw, hs⟩)
        · exact (Sum.inr_ne_inl hw').elim
      · rintro (hw | ⟨y, hy⟩ | ⟨y, hy⟩)
        · exact Or.inl ⟨w, ((h.left_mem_boundary_iff w).1 hw).1, rfl⟩
        · exact Or.inl ⟨_, W₁.isBoundaryPoint_outEnd y, hy⟩
        · exact (Sum.inr_ne_inl hy).elim
    · constructor
      · rintro (⟨w', -, hw'⟩ | ⟨w', hw, hw'⟩)
        · exact (Sum.inl_ne_inr hw').elim
        · obtain rfl := Sum.inr_injective hw'
          by_cases hs : w' ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
          · obtain ⟨y, rfl⟩ := (BordismB.IsGluing.mem_inSeam_iff W₂ w').1 hs
            exact Or.inr (Or.inr ⟨y, rfl⟩)
          · exact Or.inl ((h.right_mem_boundary_iff w').2 ⟨hw, hs⟩)
      · rintro (hw | ⟨y, hy⟩ | ⟨y, hy⟩)
        · exact Or.inr ⟨w, ((h.right_mem_boundary_iff w).1 hw).1, rfl⟩
        · exact (Sum.inl_ne_inr hy).elim
        · exact Or.inr ⟨_, W₂.range_sumElim_ends.le ⟨Sum.inl y, rfl⟩, hy⟩

section Outer

variable {A B C D : Type*}

/-- The outer ends of two bordisms among their ends. -/
def freeEnds : A ⊕ D → (A ⊕ B) ⊕ (C ⊕ D) :=
  Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr)

/-- They are different. -/
theorem injective_freeEnds : Injective (freeEnds : A ⊕ D → (A ⊕ B) ⊕ (C ⊕ D)) :=
  (Sum.inl_injective.comp Sum.inl_injective).sumElim (Sum.inr_injective.comp Sum.inr_injective)
    fun _ _ => Sum.inl_ne_inr

/-- They are the ends that are not in the middle. -/
theorem range_freeEnds : range (freeEnds : A ⊕ D → (A ⊕ B) ⊕ (C ⊕ D)) =
    Sum.inl '' (range Sum.inr)ᶜ ∪ Sum.inr '' (range Sum.inl)ᶜ := by
  rw [freeEnds, Sum.elim_range, range_comp, range_comp, isCompl_range_inl_range_inr.compl_eq,
    isCompl_range_inl_range_inr.symm.compl_eq]

/-- The incoming ones are those that are an incoming end of a bordism. -/
theorem preimage_freeEnds : (freeEnds : A ⊕ D → (A ⊕ B) ⊕ (C ⊕ D)) ⁻¹'
    (Sum.inl '' range Sum.inl ∪ Sum.inr '' range Sum.inl) = range Sum.inl := by
  ext (a | d) <;> simp [freeEnds]

end Outer

end BVBFV
