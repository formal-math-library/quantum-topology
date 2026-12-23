/-
The two orders of a collapsed pair.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.CollapsedEdges

/-!
# A pair read in the other order

A collapsed pair read in the other order has the negated difference and the height of its other
point.  The shears are horizontal, so flat parts for one order are flat parts for the other, with
the kernels composed with this change of coordinates, which keeps them odd and round.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.pairSwap`: the change of coordinates.
* `QuantisationTheory.BVBFV.ClusterLimit.swappedKernel`: a kernel composed with it.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.HasFlatParts.swap`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Filter Set Function Matrix
open scoped RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n N : ℕ}

/-- The coordinates of a pair in the other order. -/
def pairSwap (l : Coord (n + 2) →L[ℝ] ℝ) : PairSpace n →L[ℝ] PairSpace n :=
  (-ContinuousLinearMap.fst ℝ (Coord (n + 2)) ℝ).prod
    (ContinuousLinearMap.snd ℝ (Coord (n + 2)) ℝ + l.comp (ContinuousLinearMap.fst ℝ _ _))

theorem pairSwap_apply (l : Coord (n + 2) →L[ℝ] ℝ) (p : PairSpace n) :
    pairSwap l p = (-p.1, p.2 + l p.1) :=
  rfl

/-- A kernel read in the other order. -/
def swappedKernel (l : Coord (n + 2) →L[ℝ] ℝ) (F : PairKernel n N) : PairKernel n N := fun p =>
  (F (pairSwap l p)).compContinuousLinearMap
    ((ContinuousLinearMap.id ℝ (NormalMotions n N)).prodMap (pairSwap l))

variable {A : Coord (n + 2) →L[ℝ] Coord N} {l : Coord (n + 2) →L[ℝ] ℝ} {F : PairKernel n N}

/-- Read in the other order an odd kernel is odd. -/
theorem IsReflectionOdd.swapped (h : IsReflectionOdd A l F) :
    IsReflectionOdd A l (swappedKernel l F) := by
  intro a ha hn p
  have hl : ∀ x, l (axisReflection A a x) = l x := fun x => by
    simp [axisReflection_apply, map_sub, map_smul, ha]
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h1 := DFunLike.congr_fun (h a ha hn (pairSwap l p)) fun i =>
    ((v i).1, pairSwap l (v i).2)
  simp only [swappedKernel, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.neg_apply] at h1 ⊢
  refine Eq.trans ?_ h1
  refine congrArg₂ (fun q w => F q w) ?_ (funext fun i => ?_)
  · simp [pairSwap_apply, hl, map_neg]
  · simp [pairSwap_apply, map_neg, Function.comp_def, Prod.ext_iff, hl]

/-- Read in the other order a round kernel is round. -/
theorem IsRoundKernel.swapped (h : IsRoundKernel A l F) :
    IsRoundKernel A l (swappedKernel l F) := by
  intro hn a₀ a₁ h0 h1 hn0 hn1 hinner
  obtain ⟨c, τ, τ', hτ, hF⟩ := h hn a₀ a₁ h0 h1 hn0 hn1 hinner
  refine ⟨c, fun x => τ (x.2, x.1), fun x => (τ' (x.2, x.1)).comp
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)),
    hτ.comp measurable_swap, fun p β i j hi hj => ?_⟩
  have hh : ∀ q : PairSpace n, l (pairSwap l q).1 + (pairSwap l q).2 = q.2 ∧
      (pairSwap l q).2 = l q.1 + q.2 := fun q => by
    simp [pairSwap_apply, map_neg]; ring
  have key := hF (pairSwap l p) (fun k => pairSwap l (β k)) i j hi hj
  simp only [swappedKernel, ContinuousAlternatingMap.compContinuousLinearMap_apply] at key ⊢
  refine Eq.trans ?_ (key.trans ?_)
  · exact congrArg _ (funext fun k => by simp)
  have hr : ∀ k, roundVector A l a₀ a₁ τ (pairSwap l p) k =
      ![-1, -1, 1] k * roundVector A l a₀ a₁ (fun x => τ (x.2, x.1)) p k := fun k => by
    fin_cases k
    · simp [roundVector, pairSwap_apply, map_neg, inner_neg_right]
    · simp [roundVector, pairSwap_apply, map_neg, inner_neg_right]
    · simp [roundVector, pairSwap_apply, map_neg, add_comm]
  have hs : ∑ k, roundVector A l a₀ a₁ τ (pairSwap l p) k ^ 2 =
      ∑ k, roundVector A l a₀ a₁ (fun x => τ (x.2, x.1)) p k ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hr k, mul_pow]
    fin_cases k <;> simp
  rw [hs]
  refine congrArg _ ?_
  have hi' : ∀ q : PairSpace n, τ' (l (pairSwap l p).1 + (pairSwap l p).2, (pairSwap l p).2)
      (l (pairSwap l q).1 + (pairSwap l q).2, (pairSwap l q).2) =
      (τ' (p.2, l p.1 + p.2)).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) (l q.1 + q.2, q.2) := fun q => by
    rw [(hh p).1, (hh p).2, (hh q).1, (hh q).2]
    rfl
  rw [hi' (β i), hi' (β j), Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hr]
  simp only [pairSwap_apply, map_neg, inner_neg_right]
  ring

variable {J K : Type} {E V Q : Type*} [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {e : Coord (n + 2)} {cls : V → Q} {z : (V → Coord (n + 2)) × E}
  {H : J → (V → Coord (n + 2)) × E →L[ℝ] ℝ}
  {D : K → (V → Coord (n + 2)) × E →L[ℝ] Coord (n + 2)}
  {S : Set ((V → Coord (n + 2)) × E)}
  {Af : (V → Coord (n + 2)) × E → V → Coord (n + 2) →L[ℝ] Coord N}
  {M : (V → Coord (n + 2)) × E → V → (V → Coord (n + 2)) × E →L[ℝ] NormalMotions n N}
  {Sh : (V → Coord (n + 2)) × E → V →
    Coord (n + 2) →L[ℝ] ((V → Coord (n + 2)) × E) →L[ℝ] Coord (n + 2)}
  {a b : V} {q : ℕ}
  {η : ℝ → (V → Coord (n + 2)) × E → (((V → Coord (n + 2)) × E) × ℝ) [⋀^Fin q]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Flat parts of a pair in one order are flat parts in the other**, the shears being
horizontal. -/
theorem HasFlatParts.swap (h : HasFlatParts l e cls z H D S Af M Sh (b, a) η)
    (hSh : ∀ x ∈ S, stratumRel l e cls z x = 0 → (a, b) ∈ collapsedPairs l cls z →
      ∀ d u, l (Sh x (blockRoot cls z a) d u) = 0) :
    HasFlatParts l e cls z H D S Af M Sh (a, b) η := by
  classical
  obtain ⟨m, hm, part, hfam, hlim, hkind⟩ := h
  refine ⟨m, hm, part, hfam, hlim, fun x hx hx0 p => ?_⟩
  rcases hkind x hx hx0 p with hb | ⟨hba, F, hodd, hround, hpart⟩
  · exact Or.inl hb
  obtain ⟨hne, hsb, hsa, hc, hp⟩ := mem_collapsedPairs.1 hba
  have hab : (a, b) ∈ collapsedPairs l cls z :=
    mem_collapsedPairs.2 ⟨hne.symm, hsa, hsb, hc.symm, hp.symm⟩
  have hroot : blockRoot cls z b = blockRoot cls z a := blockRoot_congr hc hp
  simp only [hroot] at hodd hround hpart
  refine Or.inr ⟨hab, swappedKernel l F, hodd.swapped, hround.swapped, ?_⟩
  obtain ⟨hk, hpart⟩ := hpart
  refine ⟨hk, fun y hy u => (hpart y hy u).trans ?_⟩
  simp only [swappedKernel, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine congrArg₂ (fun q w => F q w) ?_ (funext fun i => ?_)
  · simp [pairSwap_apply, seamPairMap_apply, map_sub]
  · simp [pairSwap_apply, seamPairMap_apply, map_neg,
      hSh x hx hx0 hab, neg_add_rev, sub_eq_add_neg]
    abel

end QuantisationTheory.BVBFV.ClusterLimit

end
