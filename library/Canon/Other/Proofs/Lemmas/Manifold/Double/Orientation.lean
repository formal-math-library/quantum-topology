import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Interior
import Canon.Other.Proofs.Manifold.Double

/-!
# Orientations of the two copies in a double

A map of a double that carries the first copy onto the second, point onto point, reverses
orientation over the interior.

## Main results

* `Canon.IsDoubleAlong.reversing_of_comp_eq`: the statement at a point.
-/

noncomputable section

open Filter Set Function Topology
open scoped Manifold ContDiff

namespace Canon.IsDoubleAlong

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] {D : Type*} [TopologicalSpace D]
  [T2Space D] [ChartedSpace (EuclideanSpace ℝ (Fin n)) D] [IsManifold (𝓡 n) 1 D]
  {o : ManifoldOrientation (𝓡∂ n) M} {oD : ManifoldOrientation (𝓡 n) D} {i j : M → D}

/-- A map taking the first copy of each interior point to the second reverses orientation at
them. -/
theorem reversing_of_comp_eq (h : IsDoubleAlong o oD i j) {f : D → D}
    (hf : ∀ m, (𝓡∂ n).IsInteriorPoint m → f (i m) = j m) {m : M}
    (hm : (𝓡∂ n).IsInteriorPoint m) :
    IsTopologicallyOrientationPreservingAt oD (-oD) f (i m) := by
  have hii := h.isClosedEmbedding_left.injective
  have hji := h.isClosedEmbedding_right.injective
  have : T2Space M := h.isClosedEmbedding_left.isEmbedding.t2Space
  have : Nonempty M := ⟨m⟩
  obtain ⟨X, _, _, _, _, o₀, ι, hι, he, hr, ho⟩ :=
    exists_interiorModel_of_equiv (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) o
  obtain ⟨x, rfl⟩ : m ∈ range ι := hr.symm ▸ hm
  have hd : MDifferentiable (𝓡 n) (𝓡∂ n) ι := hι.mdifferentiable (by simp)
  have hint : ∀ y, (𝓡∂ n).IsInteriorPoint (ι y) := fun y => hr.subset (mem_range_self y)
  -- off the second copy the map is the exchange
  have hW : IsOpen (range j)ᶜ := h.isClosedEmbedding_right.isClosed_range.isOpen_compl
  have hWi : ∀ z ∈ (range j)ᶜ, ∃ y, (𝓡∂ n).IsInteriorPoint y ∧ i y = z := fun z hz => by
    obtain ⟨y, rfl⟩ := (h.union_eq.symm ▸ mem_univ z : z ∈ range i ∪ range j).resolve_right hz
    exact ⟨y, ((𝓡∂ n).isInteriorPoint_or_isBoundaryPoint y).resolve_right
      fun hy => hz ⟨y, (h.eq_on_boundary y hy).symm⟩, rfl⟩
  have hfc : ContinuousOn f (range j)ᶜ := by
    have hinv : ContinuousOn (invFun i) (range i) :=
      h.isClosedEmbedding_left.isEmbedding.isInducing.continuousOn_iff.2
        (continuousOn_id.congr fun z hz => invFun_eq hz)
    refine (h.isClosedEmbedding_right.continuous.comp_continuousOn hinv).mono ?_
      |>.congr fun z hz => ?_
    · exact fun z hz => let ⟨y, _, e⟩ := hWi z hz; ⟨y, e⟩
    · obtain ⟨y, hy, rfl⟩ := hWi z hz
      rw [hf y hy, comp_apply, Function.leftInverse_invFun hii y]
  have hfi : InjOn f (range j)ᶜ := fun z hz z' hz' e => by
    obtain ⟨y, hy, rfl⟩ := hWi z hz
    obtain ⟨y', hy', rfl⟩ := hWi z' hz'
    rw [hf y hy, hf y' hy'] at e
    rw [hji e]
  have hi : IsTopologicallyOrientationPreservingAt o₀ oD (i ∘ ι) x :=
    h.preserving.at_comp hii hd ho hm
  have hj : IsTopologicallyOrientationPreservingAt o₀ (-oD) (j ∘ ι) x := by
    simpa only [neg_neg] using (h.reversing.at_comp (o₀ := -o₀) hji hd
      (fun y => preservesOrientation_neg_iff.2 (ho y)) hm).neg
  refine (isTopologicallyOrientationPreservingAt_comp_iff (g := f) isOpen_univ (mem_univ x)
    (h.isClosedEmbedding_left.continuous.comp he.continuous).continuousOn
    (hii.comp he.injective).injOn hW (fun ⟨y, hy⟩ => ?_) hfc hfi hi).1
      (hj.congr (Eventually.of_forall fun y => (hf _ (hint y)).symm))
  obtain ⟨z, hz, hzm⟩ : i (ι x) ∈ i '' (𝓡∂ n).boundary M :=
    h.inter_eq ▸ ⟨mem_range_self _, y, hy⟩
  obtain rfl := hii hzm
  exact ((𝓡∂ n).disjoint_interior_boundary).le_bot ⟨hm, hz⟩

end Canon.IsDoubleAlong

end
