/-
Counting on the boundary surface of a 3-manifold.
-/
import Canon.Manifold3.Fibration.Proofs.BoundaryClasses
import Canon.Manifold3.Fibration.Proofs.BoundaryEuler
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceTypes
import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.BoundaryCohomology
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BorderedEuler
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceDegree

/-!
# Counting on surfaces in a space

The type of a compact connected orientable surface gives its Euler characteristic and the
dimension of its classes; a closed orientable surface has at least twice as many classes, less
its Euler characteristic, as it has components; Euler characteristics of subsets glued along
circles add up; the boundary of an orientable 3-manifold is orientable.

## Main results

* `Canon.IsOrientableManifold.exists_type_eulerChar`
* `Canon.IsOrientableManifold.two_mul_card_sub_le_finrank`
* `Canon.HasEulerChar.union_sets`
* `Canon.IsOrientableManifold.manifoldBoundary_two`
-/

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A compact connected orientable surface is of a type `(g, b)` with Euler characteristic
`2 - 2 g - b` and `2 g + (b - 1)` independent classes, and `b` is zero exactly without boundary. -/
theorem IsOrientableManifold.exists_type_eulerChar {S : Type} [TopologicalSpace S] [CompactSpace S]
    [ConnectedSpace S] (h : IsOrientableManifold 2 S) :
    ∃ g b : ℕ, IsSurfaceOfType g b S ∧ HasEulerChar S (surfaceEulerChar g b) ∧
      Module.finrank ℝ (RealFirstCohomology S) = 2 * g + (b - 1) ∧
      (b = 0 ↔ manifoldBoundary 2 S = ∅) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨g, b, ht, hclosed, -⟩ := h.exists_isSurfaceOfType x
  have hb : b = 0 ↔ manifoldBoundary 2 S = ∅ := by
    obtain ⟨τ⟩ := ht.boundaryComponents
    refine ⟨fun h0 => eq_empty_of_forall_notMem fun y hy => ?_, fun h0 => ?_⟩
    · subst h0
      exact (τ (ConnectedComponents.mk ⟨y, hy⟩)).elim0
    · by_contra hne
      obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe (τ.symm ⟨0, Nat.pos_of_ne_zero hne⟩)
      exact h0.le y.2
  refine ⟨g, b, ht, ?_, ht.finrank_realFirstCohomology.2, hb⟩
  rcases Nat.eq_zero_or_pos b with hb0 | hpos
  · obtain ⟨g', hχ, hπ⟩ := h.exists_surfaceGroup (manifoldBoundary_eq_empty_iff.1 (hb.1 hb0))
    obtain ⟨d⟩ := hclosed hb0
    obtain ⟨e⟩ := nonempty_abelianized_of_surfaceGroup d
    obtain ⟨d'⟩ := hπ x
    obtain ⟨e'⟩ := nonempty_abelianized_of_surfaceGroup d'
    have hg := (e.symm.trans e').toIntLinearEquiv.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hg
    obtain rfl : g = g' := by omega
    simpa [surfaceEulerChar, hb0] using hχ
  · exact ht.hasEulerChar hpos

/-- A compact orientable surface without boundary has at least twice as many independent classes,
less its Euler characteristic, as it has components. -/
theorem IsOrientableManifold.two_mul_card_sub_le_finrank {B : Type} [TopologicalSpace B]
    [CompactSpace B] (h : IsOrientableManifold 2 B) (hb : manifoldBoundary 2 B = ∅) {χ : ℤ}
    (hχ : HasEulerChar B χ) [FiniteDimensional ℝ (RealFirstCohomology B)] :
    2 * (Nat.card (ConnectedComponents B) : ℤ) - χ ≤
      Module.finrank ℝ (RealFirstCohomology B) := by
  classical
  have := h.1.locallyPathConnectedSpace
  have := h.1.finite_connectedComponents
  let _ := Fintype.ofFinite (ConnectedComponents B)
  let A : ConnectedComponents B → Set B := fun c => ConnectedComponents.mk ⁻¹' {c}
  have hA : ∀ c, IsClopen (A c) ∧ IsConnected (A c) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [show A (ConnectedComponents.mk x) = connectedComponent x from
      connectedComponents_preimage_singleton]
    exact ⟨⟨isClosed_connectedComponent, isOpen_connectedComponent⟩, isConnected_connectedComponent⟩
  have hd : Pairwise (Disjoint on A) := fun c d hne =>
    Disjoint.preimage _ (disjoint_singleton.2 hne)
  have key : ∀ c, ∃ w : ℤ, HasEulerChar (A c) w ∧
      (Module.finrank ℝ (RealFirstCohomology (A c)) : ℤ) = 2 - w := fun c => by
    have hm := h.1.of_isOpenEmbedding (hA c).1.2.isOpenEmbedding_subtypeVal
    have hor : IsOrientableManifold 2 (A c) :=
      have : Nonempty (A c) := (hA c).2.nonempty.to_subtype
      isOrientableManifold_of_partialHomeomorph hm h
        ((hA c).1.2.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _) fun _ _ => trivial
    have : CompactSpace (A c) := isCompact_iff_compactSpace.1 (hA c).1.1.isCompact
    have : ConnectedSpace (A c) := isConnected_iff_connectedSpace.1 (hA c).2
    obtain ⟨g, b, -, hw, hr, hb0⟩ := hor.exists_type_eulerChar
    have : b = 0 := hb0.2 (eq_empty_of_forall_notMem fun y hy => hb.le
      ((mem_manifoldBoundary_iff_of_isOpenEmbedding (hA c).1.2.isOpenEmbedding_subtypeVal y).2 hy))
    subst this
    exact ⟨_, hw, by rw [hr]; simp [surfaceEulerChar]⟩
  choose w hw hr using key
  have hsum := HasEulerChar.iUnion_sum A (fun c => (hA c).1.2) Finset.univ
    (fun c _ d _ hne => hd hne) w fun c _ => hw c
  have huniv : (⋃ c ∈ (Finset.univ : Finset (ConnectedComponents B)), A c) = univ :=
    eq_univ_of_forall fun x => mem_iUnion₂.2 ⟨_, Finset.mem_univ _, rfl⟩
  have hχ' := (hsum.of_homeomorph
    ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ B))).unique hχ
  have hle := RealFirstCohomology.sum_finrank_le_of_isClopen A (fun c => (hA c).1)
    (fun c => (hA c).2.nonempty) hd
  refine le_trans (le_of_eq ?_) (Nat.cast_le.2 hle)
  push_cast
  simp only [hr, Finset.sum_sub_distrib, hχ', Finset.sum_const, Nat.card_eq_fintype_card,
    Finset.card_univ, nsmul_eq_mul]
  ring

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- The Euler characteristic of two surfaces in a space that meet in whole boundary circles. -/
theorem HasEulerChar.union_sets {A C D : Set X} (hA : IsClosed A) (hC : IsClosed C)
    (hD : IsClosed D) (hCD : Disjoint C D) (hAm : IsTopologicalManifoldWithBoundary 2 A)
    (hCm : IsTopologicalManifoldWithBoundary 2 C) (hAC : Subtype.val ⁻¹' C ⊆ manifoldBoundary 2 A)
    (hAD : manifoldBoundary 2 A ⊆ Subtype.val ⁻¹' (C ∪ D))
    (hCA : manifoldBoundary 2 C = Subtype.val ⁻¹' A) {a c : ℤ} (ha : HasEulerChar A a)
    (hc : HasEulerChar C c) : HasEulerChar ↥(A ∪ C) (a + c) := by
  have : CompactSpace ↥(A ∪ C) := isCompact_iff_compactSpace.1 (hA.union hC).isCompact
  let eA := subsetHomeomorph (subset_union_left (s := A) (t := C))
  let eC := subsetHomeomorph (subset_union_right (s := A) (t := C))
  refine HasEulerChar.union_of_boundaries (A := Subtype.val ⁻¹' A) (C := Subtype.val ⁻¹' C)
    (hA.preimage continuous_subtype_val) (hC.preimage continuous_subtype_val)
    (by rw [← preimage_union]; exact eq_univ_of_forall fun x => x.2)
    (hAm.of_isOpenEmbedding eA.symm.isOpenEmbedding) (hCm.of_isOpenEmbedding eC.symm.isOpenEmbedding)
    (fun x hx => (mem_manifoldBoundary_iff_of_isOpenEmbedding eA.symm.isOpenEmbedding x).1
      (hAC (show (eA.symm x : X) ∈ C from hx)))
    (fun x hx => (mem_manifoldBoundary_iff_of_isOpenEmbedding eC.symm.isOpenEmbedding x).1
      (hCA.ge (show (eC.symm x : X) ∈ A from hx)))
    ?_ ?_ (ha.of_homeomorph eA) (hc.of_homeomorph eC)
  · convert (hD.preimage ((continuous_subtype_val.comp continuous_subtype_val).comp
      continuous_subtype_val)).isOpen_compl using 1
    ext ⟨x, hx⟩
    refine ⟨fun h h' => disjoint_left.1 hCD h h', fun h => ?_⟩
    exact (hAD ((mem_manifoldBoundary_iff_of_isOpenEmbedding eA.symm.isOpenEmbedding x).2
      hx)).resolve_right h
  · convert isOpen_univ
    exact eq_univ_of_forall fun ⟨x, hx⟩ =>
      hCA.le ((mem_manifoldBoundary_iff_of_isOpenEmbedding eC.symm.isOpenEmbedding x).2 hx)

variable {M : Type} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- The boundary of a compact orientable 3-manifold is an orientable surface. -/
theorem IsOrientableManifold.manifoldBoundary_two (hor : IsOrientableManifold 3 M) :
    IsOrientableManifold 2 (manifoldBoundary 3 M) ∧
      manifoldBoundary 2 (manifoldBoundary 3 M) = ∅ := by
  have := hor.1.t2Space
  have := hor.1.secondCountable
  have hint := hor.1.manifoldInterior_boundary_eq_univ
  refine ⟨?_, manifoldBoundary_eq_empty_iff.2 hint⟩
  obtain ⟨c, ρ, τ, -, hcol, -, -⟩ := IsSmoothTwoSidedSurface.exists_boundaryCollar (M := M)
    (S := (∅ : Set M)) (U := ∅) (f := fun _ => 0) isClosed_empty isOpen_empty
    contMDiffOn_const (by simp) (by simp)
  let j : ℝ → Ico (0 : ℝ) 1 := fun t ↦
    ⟨(1 + ((orderIsoIooNegOneOne ℝ).toHomeomorph t : ℝ)) / 2,
      by linarith [((orderIsoIooNegOneOne ℝ).toHomeomorph t).2.1],
      by linarith [((orderIsoIooNegOneOne ℝ).toHomeomorph t).2.2]⟩
  have hj : IsOpenEmbedding j := by
    have h : IsOpenEmbedding (Subtype.val ∘ j) :=
      (((Homeomorph.addLeft (1 : ℝ)).trans (Homeomorph.mulRight₀ (2⁻¹ : ℝ)
          (by norm_num))).isOpenEmbedding.comp
        (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
          (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding) :)
    refine .of_continuous_injective_isOpenMap
      (IsInducing.subtypeVal.continuous_iff.2 h.continuous) h.injective.of_comp fun U hU ↦ ?_
    rw [← preimage_image_eq (j '' U) Subtype.val_injective, ← image_comp]
    exact (h.isOpenMap U hU).preimage continuous_subtype_val
  rcases isEmpty_or_nonempty (manifoldBoundary 3 M) with hB | hB
  · exact ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint, ∅,
      fun x => (hB.false x).elim, fun e he => he.elim⟩
  exact isOrientableManifold_two_of_prod_real
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint)
    (hor.of_isOpenEmbedding (hcol.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hj)))

end Canon
