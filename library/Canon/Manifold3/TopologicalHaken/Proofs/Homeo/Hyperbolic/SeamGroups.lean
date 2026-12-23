/-
Commuting elements of the groups of boundary components.
-/
import Canon.Lemmas.GroupTheory.SurfaceCommuting
import Canon.Manifold3.Fibration.Proofs.BoundarySurface
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceTypes
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs

/-!
# Groups of closed orientable surfaces at a point

The group of a closed orientable surface at a point is that of the component: it is commutative
in genus at most one, and in higher genus two commuting elements are dependent.

## Main results

* `LowDimensionalTopology.commutative_or_dependent_surface`
* `LowDimensionalTopology.commutative_or_dependent_boundary`
-/

open Set Function
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace LowDimensionalTopology

/-- The presented surface group of genus at most one is commutative. -/
theorem commute_orientableWord_of_le_one {g : ℕ} (hg : g ≤ 1)
    (a b : PresentedGroup {Port.SurfaceWord.orientableWord g}) : Commute a b := by
  have hgen : ∀ i j : Fin g × Fin 2,
      Commute (PresentedGroup.of i : PresentedGroup {Port.SurfaceWord.orientableWord g})
        (PresentedGroup.of j) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hg with rfl | rfl
    · exact fun i => i.1.elim0
    · have hr : Commute
          (PresentedGroup.of ((0 : Fin 1), (0 : Fin 2)) :
            PresentedGroup {Port.SurfaceWord.orientableWord 1})
          (PresentedGroup.of (0, 1)) := by
        rw [← commutatorElement_eq_one_iff_commute, PresentedGroup.of, PresentedGroup.of,
          ← map_commutatorElement]
        refine PresentedGroup.one_of_mem (Set.mem_singleton_iff.2 ?_)
        simp [Port.SurfaceWord.orientableWord, List.ofFn_succ]
      rintro ⟨i, k⟩ ⟨j, l⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      fin_cases k <;> fin_cases l
      exacts [Commute.refl _, hr, hr.symm, Commute.refl _]
  have htop : ∀ x : PresentedGroup {Port.SurfaceWord.orientableWord g},
      x ∈ Subgroup.closure (Set.range PresentedGroup.of) := fun x =>
    PresentedGroup.closure_range_of _ ▸ Subgroup.mem_top x
  have h1 : ∀ j, Commute a (PresentedGroup.of j) := fun j => by
    induction htop a using Subgroup.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hgen i j
    | one => exact Commute.one_left _
    | mul x y _ _ hx hy => exact hx.mul_left hy
    | inv x _ hx => exact hx.inv_left
  induction htop b using Subgroup.closure_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h1 j
  | one => exact Commute.one_right _
  | mul x y _ _ hx hy => exact hx.mul_right hy
  | inv x _ hx => exact hx.inv_right

/-- **The group of a closed orientable surface at a point is commutative or has only dependent
commuting pairs.** -/
theorem commutative_or_dependent_surface {S : Type} [TopologicalSpace S] [CompactSpace S]
    (h : Canon.IsOrientableManifold 2 S) (hint : Canon.manifoldInterior 2 S = univ) (a : S) :
    (∀ x y : FundamentalGroup S a, Commute x y) ∨
      ∀ x y : FundamentalGroup S a, Commute x y →
        ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ x ^ m * y ^ n = 1 := by
  have := h.1.t2Space
  have := h.1.locallyPathConnectedSpace
  let L : Set S := connectedComponent a
  have hopen : IsOpen L := isOpen_connectedComponent
  have : CompactSpace L := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : Nonempty L := ⟨⟨a, mem_connectedComponent⟩⟩
  have : ConnectedSpace L := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨g, -, hg⟩ := (h.of_isOpenEmbedding hopen.isOpenEmbedding_subtypeVal).exists_surfaceGroup
    (Canon.manifoldBoundary_eq_empty_iff.1 (eq_empty_of_forall_notMem fun z hz =>
      (Canon.manifoldBoundary_eq_empty_iff.2 hint).le
        ((Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding hopen.isOpenEmbedding_subtypeVal z).2
          hz)))
  obtain ⟨e⟩ := hg ⟨a, mem_connectedComponent⟩
  let j := MulEquiv.ofBijective _
    (Canon.bijective_map_val_of_connectedComponent_subset (L := L) mem_connectedComponent
      subset_rfl)
  let f : FundamentalGroup S a ≃* PresentedGroup {Port.SurfaceWord.orientableWord g} :=
    j.symm.trans e
  rcases le_or_gt g 1 with h1 | h1
  · exact Or.inl fun x y => f.injective (by
      rw [map_mul, map_mul]; exact commute_orientableWord_of_le_one h1 _ _)
  · refine Or.inr fun x y hxy => ?_
    obtain ⟨m, n, hmn, hone⟩ := SurfaceDegree.exists_zpow_mul_zpow_eq_one
      (PresentedGroup.mk {Port.SurfaceWord.orientableWord g}) h1 (PresentedGroup.mk_surjective _)
      (QuotientGroup.ker_mk' _) (hxy.map f)
    exact ⟨m, n, hmn, f.injective (by rw [map_mul, map_zpow, map_zpow, hone, map_one])⟩

/-- The boundary of a compact orientable 3-manifold at a point. -/
theorem commutative_or_dependent_boundary {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hor : Canon.IsOrientableManifold 3 M) (a : Canon.manifoldBoundary 3 M) :
    (∀ x y : FundamentalGroup (Canon.manifoldBoundary 3 M) a, Commute x y) ∨
      ∀ x y : FundamentalGroup (Canon.manifoldBoundary 3 M) a, Commute x y →
        ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ x ^ m * y ^ n = 1 := by
  have := hor.1.t2Space
  have : CompactSpace (Canon.manifoldBoundary 3 M) :=
    isCompact_iff_compactSpace.1 Canon.isClosed_manifoldBoundary.isCompact
  exact commutative_or_dependent_surface hor.manifoldBoundary_two.1
    (Canon.manifoldBoundary_eq_empty_iff.1 hor.manifoldBoundary_two.2) a

end LowDimensionalTopology
