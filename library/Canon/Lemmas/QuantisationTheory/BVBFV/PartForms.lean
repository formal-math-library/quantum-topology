/-
Forms on a part of a closed manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.BoundaryField
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionParts

/-!
# Forms on a part of a closed manifold

Let `j` be a smooth injective map of closed manifolds of one dimension with invertible
differentials, so that it makes the first a union of components of the second.  Forms on the first
extend by zero, and both restriction and extension commute with the differential.

## Main results

* `QuantisationTheory.BVBFV.PartInclusion.exists_leftInverse`: a smooth left inverse.
* `QuantisationTheory.BVBFV.PartInclusion.exists_extension`: **forms extend by zero**.
-/

open Function Set Filter
open scoped Manifold ContDiff Topology
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.PartInclusion

variable {n : ℕ} {N₁ N : Type} [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁]
  [IsManifold (𝓡 n) ∞ N₁] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {j : N₁ → N} (hj : ContMDiff (𝓡 n) (𝓡 n) ∞ j) (hinj : Injective j)
  (hd : ∀ x, Bijective (mfderiv (𝓡 n) (𝓡 n) j x))

section Range

include hj hd in
/-- The map is a local diffeomorphism. -/
theorem isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ j := fun x =>
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hj y) (hd x)

variable [CompactSpace N₁] [T2Space N]

include hj hd in
/-- The image is a union of components. -/
theorem isClopen_range : IsClopen (range j) :=
  ⟨(isCompact_range hj.continuous).isClosed, (isLocalDiffeomorph hj hd).isOpen_range⟩

include hj hinj hd in
/-- The map has a smooth left inverse. -/
theorem exists_leftInverse [Nonempty N₁] :
    ∃ r : N → N₁, ContMDiff (𝓡 n) (𝓡 n) ∞ r ∧ LeftInverse r j := by
  refine ⟨invFun j, fun b => ?_, leftInverse_invFun hinj⟩
  by_cases hb : b ∈ range j
  · obtain ⟨a, rfl⟩ := hb
    have hl := isLocalDiffeomorph hj hd a
    refine hl.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse_eventuallyEq_right] with b hb
    exact (congrArg (invFun j) (show j (hl.localInverse b) = b from hb)).symm.trans
      (leftInverse_invFun hinj _)
  · refine (contMDiffAt_const (c := Classical.choice ‹Nonempty N₁›)).congr_of_eventuallyEq ?_
    filter_upwards [(isClopen_range hj hd).compl.isOpen.mem_nhds hb] with b' hb'
    exact invFun_neg hb'

end Range

variable {s : Set N} {s₁ : Set N₁} (hs : s₁ = j ⁻¹' s) {q : ℕ}

include hd in
/-- A form is determined on the image by its pull-back. -/
theorem eq_of_sidePullback_eq {α β : sideForms n N s q}
    (h : sidePullback j hj hs q α = sidePullback j hj hs q β) {y : N} (hy : y ∈ range j) :
    α.1 y = β.1 y := by
  obtain ⟨x, rfl⟩ := hy
  refine ContinuousAlternatingMap.ext fun w => ?_
  choose v hv using fun i => (hd x).2 (w i)
  have h' := DFunLike.congr_fun (congrFun (congrArg Subtype.val h) x) v
  change Manifold.pullback (𝓡 n) (𝓡 n) j α.1 x v = Manifold.pullback (𝓡 n) (𝓡 n) j β.1 x v at h'
  rwa [Manifold.pullback_apply, Manifold.pullback_apply, show (fun i => mfderiv (𝓡 n) (𝓡 n) j x
    (v i)) = w from funext hv] at h'

/-- Restriction to the part commutes with the differential. -/
theorem signedDerivative_sidePullback (hsc : IsClosed s) (r : ℤ) (α : sideForms n N s q) :
    signedDerivative s₁ r q (sidePullback j hj hs q α) =
      sidePullback j hj hs (q + 1) (signedDerivative s r q α) := by
  have hs₁ : IsClosed s₁ := hs ▸ hsc.preimage hj.continuous
  refine Subtype.ext (funext fun x => ?_)
  refine (signedDerivative_apply hs₁ r _ x).trans ?_
  have h := congrFun (Manifold.extDeriv_pullback α.2.1 hj) x
  refine (congrArg _ h).trans ?_
  refine ContinuousAlternatingMap.ext fun v => ?_
  show _ = (signedDerivative s r q α).1 (j x) _
  rw [signedDerivative_apply hsc]
  rfl

variable [CompactSpace N₁] [T2Space N]

include hinj hd in
/-- **Forms on the part extend by zero.** -/
theorem exists_extension (q : ℕ) : ∃ E : sideForms n N₁ s₁ q →ₗ[ℝ] sideForms n N s q,
    ∀ α, sidePullback j hj hs q (E α) = α ∧ ∀ y ∉ range j, (E α).1 y = 0 := by
  classical
  have hc := isClopen_range hj hd
  have hsurj : Surjective (sidePullback j hj hs q) := fun α => by
    rcases isEmpty_or_nonempty N₁ with h | h
    · exact ⟨0, Subtype.ext (funext fun x => h.elim x)⟩
    obtain ⟨r, hr, hrj⟩ := exists_leftInverse hj hinj hd
    refine ⟨⟨fun y => if y ∈ range j then Manifold.pullback (𝓡 n) (𝓡 n) r α.1 y else 0,
      Union.isSmoothForm_indicator hc (α.2.1.pullback hr), fun y hy => ?_⟩, ?_⟩
    · dsimp only
      split_ifs with h
      · obtain ⟨x, rfl⟩ := h
        refine ContinuousAlternatingMap.ext fun v => ?_
        rw [Manifold.pullback_apply, α.2.2 (r (j x)) (by rwa [hrj x, hs])]
        rfl
      · rfl
    · refine Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
      show (if j x ∈ range j then Manifold.pullback (𝓡 n) (𝓡 n) r α.1 (j x) else 0)
        (fun i => mfderiv (𝓡 n) (𝓡 n) j x (v i)) = α.1 x v
      rw [if_pos (mem_range_self x), Manifold.pullback_apply]
      have h1 : ∀ u, mfderiv (𝓡 n) (𝓡 n) r (j x) (mfderiv (𝓡 n) (𝓡 n) j x u) = u := fun u => by
        have h2 := mfderiv_comp x (hr.mdifferentiableAt (x := j x) (by simp))
          (hj.mdifferentiableAt (x := x) (by simp))
        rw [show r ∘ j = id from funext hrj, mfderiv_id] at h2
        exact (DFunLike.congr_fun h2 u).symm
      refine (congrArg (α.1 (r (j x))) (funext fun i => h1 (v i))).trans ?_
      exact congrArg (fun z => (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from α.1 z) v)
        (hrj x)
  obtain ⟨g, hg⟩ := (sidePullback j hj hs q).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsurj)
  refine ⟨Union.formPart ⟨range j, hc⟩ s q ∘ₗ g, fun α => ⟨?_, fun y hy =>
    Union.formPart_apply_of_notMem ⟨range j, hc⟩ s q (g α) hy⟩⟩
  refine Eq.trans (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_))
    (DFunLike.congr_fun hg α)
  exact congrArg (fun η => η fun i => mfderiv (𝓡 n) (𝓡 n) j x (v i))
    (Union.formPart_apply_of_mem ⟨range j, hc⟩ s q (g α) (mem_range_self x))

end QuantisationTheory.BVBFV.PartInclusion

end
