import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.ConnectedCut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.SheetComplement
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.WidthChange
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.AnnulusRim
import Mathlib.Analysis.Convex.Contractible

/-!
# Sheets of product cuts

A class on a product annulus is zero as soon as it is zero at one of its ends, and on a disc it is
zero. Cut along a connected sheet whose class is not zero, a piece stays in one part.

## Main results

* `Canon.Sutured.IsProductAnnulus.hasLiftOn_sheet_of_rim`
* `Canon.Sutured.hasLiftOn_of_homeomorph_closedBall`
* `Canon.Sutured.Piece.IsChildOfWidth.side_eq_cut`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured

section Lifts

variable {N : Type*} [TopologicalSpace N] {g : N → Circle}

/-- A map to the circle on an embedded space with a lift there has a lift on its image. -/
private theorem hasLiftOn_range {X : Type*} [TopologicalSpace X] {e : X → N} (he : IsEmbedding e)
    {L : X → ℝ} (hL : Continuous L) (h : ∀ x, Circle.exp (L x) = g (e x)) :
    HasLiftOn g (range e) := by
  refine ⟨extend e L 0, ?_, fun y ⟨x, hx⟩ => ?_⟩
  · rw [← image_univ, he.isInducing.continuousOn_image_iff, extend_comp he.injective]
    exact hL.continuousOn
  · rw [← hx, he.injective.extend_apply, h]

/-- On an embedded cylinder a map to the circle with a lift at one end has a lift. -/
private theorem hasLiftOn_range_of_end {A : Type*} [TopologicalSpace A] {e : A × I → N}
    (he : IsEmbedding e) (hg : ContinuousOn g (range e)) {i : I} (hi : i = 0 ∨ i = 1)
    (hl : HasLiftOn g (range fun a => e (a, i))) : HasLiftOn g (range e) := by
  obtain ⟨θ, hθ, hθg⟩ := hl
  -- turn the cylinder so that the end is the lower one
  obtain ⟨r, hr, hr0, hrr⟩ : ∃ r : I → I, Continuous r ∧ r 0 = i ∧ ∀ t, r (r t) = t := by
    rcases hi with rfl | rfl
    exacts [⟨id, continuous_id, rfl, fun _ => rfl⟩,
      ⟨unitInterval.symm, unitInterval.continuous_symm, unitInterval.symm_zero,
        unitInterval.symm_symm⟩]
  let H : C(I × A, Circle) := ⟨fun p => g (e (p.2, r p.1)),
    hg.comp_continuous (he.continuous.comp (continuous_snd.prodMk (hr.comp continuous_fst)))
      fun p => mem_range_self _⟩
  let f : C(A, ℝ) := ⟨fun a => θ (e (a, i)),
    hθ.comp_continuous (he.continuous.comp (Continuous.prodMk_left i)) fun a => mem_range_self a⟩
  have h0 : ∀ a, H (0, a) = Circle.exp (f a) := fun a => by
    show g (e (a, r 0)) = Circle.exp (θ (e (a, i)))
    rw [hr0, hθg _ (mem_range_self a)]
  let F := Circle.isCoveringMap_exp.liftHomotopy H f h0
  refine hasLiftOn_range he (L := fun p => F (r p.2, p.1))
    (F.continuous.comp ((hr.comp continuous_snd).prodMk continuous_fst)) fun p => ?_
  refine (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H f h0) (r p.2, p.1)).trans ?_
  show g (e (p.1, r (r p.2))) = g (e p)
  rw [hrr]

/-- On a disc every map to the circle has a lift. -/
theorem hasLiftOn_of_homeomorph_closedBall {S : Set N}
    (hS : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1)) (hg : ContinuousOn g S) : HasLiftOn g S := by
  obtain ⟨h⟩ := hS
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let e : closedBall (0 : ℂ) 1 → N := fun z => (h.symm z : N)
  have he : IsEmbedding e := IsEmbedding.subtypeVal.comp h.symm.isEmbedding
  obtain ⟨L, hL, hLg⟩ := exists_circleExp_lift
    (hg.comp_continuous he.continuous fun z => (h.symm z).2) ⟨0, by simp⟩
  have key := hasLiftOn_range he (continuous_const.mul hL) hLg
  rwa [show range e = S by
    rw [show e = Subtype.val ∘ h.symm from rfl, range_comp, h.symm.surjective.range_eq, image_univ,
      Subtype.range_coe]] at key

end Lifts

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P P' : Piece N} {φ : N → ℂ}

/-- On a product annulus a class that is zero at one end is zero. -/
theorem IsProductAnnulus.hasLiftOn_sheet_of_rim (h : IsProductAnnulus P φ) {g : N → Circle}
    (hg : ContinuousOn g (P.sheet φ))
    (hl : HasLiftOn g (P.rim φ ∩ P.rPlus) ∨ HasLiftOn g (P.rim φ ∩ P.rMinus)) :
    HasLiftOn g (P.sheet φ) := by
  obtain ⟨hφ, -, -, hA, hd, hp, hm, -⟩ := h
  obtain ⟨e, he, her, hrim, hsign, -⟩ := hφ.exists_annulus_ends hA hd hp hm
  rw [← her] at hg ⊢
  have hend : ∀ u, e (u, 0) ∈ P.rim φ ∩ P.rPlus ∧ e (u, 1) ∈ P.rim φ ∩ P.rMinus := fun u =>
    have h0 := hrim.ge (Or.inl (mem_range_self u))
    have h1 := hrim.ge (Or.inr (mem_range_self u))
    ⟨⟨h0, h0.1, (hsign u).1.le⟩, h1, h1.1, (hsign u).2.le⟩
  exact hl.elim
    (fun hl => hasLiftOn_range_of_end he hg (Or.inl rfl)
      (hl.mono (range_subset_iff.2 fun u => (hend u).1)))
    fun hl => hasLiftOn_range_of_end he hg (Or.inr rfl)
      (hl.mono (range_subset_iff.2 fun u => (hend u).2))

namespace Piece

/-- The cuts of every admissible width along a connected sheet whose class is not zero are
connected. -/
theorem IsAdmissibleWidth.isPreconnected_cut {ε : ℝ} (h : P.IsAdmissibleWidth φ ε)
    (hφ : P.IsSheet φ) (hS : IsPreconnected (P.sheet φ)) (hnull : ¬ IsNullSheet P φ) :
    IsPreconnected {x | 0 ≤ P.cutHeight φ ε x} := by
  rcases {x | 0 ≤ P.cutHeight φ ε x}.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · exact h0 ▸ isPreconnected_empty
  have hM : IsConnected ({y | 0 < P.height y} \ P.sheet φ) :=
    ⟨⟨x, P.cutHeight_nonneg_subset h.1 hx⟩, hφ.isPreconnected_interior_sdiff_sheet hS hnull⟩
  obtain ⟨δ, ⟨-, hδc⟩, hδ⟩ := ((hφ.eventually_isConnected_cut hM).and
    (Ioc_mem_nhdsGT h.1)).exists
  obtain ⟨e, he, -⟩ := h.exists_homeomorph hφ hδ
  rw [← e.isPreconnected_image, he]
  exact hδc.isPreconnected

/-- Along a connected sheet whose class is not zero a child is the whole cut. -/
theorem IsChildOfWidth.side_eq_cut {ε : ℝ} (h : P.IsChildOfWidth φ ε P') (hφ : P.IsSheet φ)
    (hS : IsPreconnected (P.sheet φ)) (hnull : ¬ IsNullSheet P φ) :
    P'.side = {x | 0 ≤ P.cutHeight φ ε x} := by
  obtain ⟨hadm, ⟨x₀, hx₀, hside⟩, -⟩ := h
  rw [hside]
  exact (hadm.isPreconnected_cut hφ hS hnull).connectedComponentIn hx₀

end Piece

end Canon.Sutured

end
