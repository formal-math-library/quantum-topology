/-
Residual fields whose square vanishes on sums of components.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualAnticommute

/-!
# Linear fields that take a residual coordinate to several

If a linear field takes a coordinate to several, its square may vanish only for the sum over all
of them.  On formal functionals its derivation still squares to zero and, if it only moves residual
coordinates, anticommutes with the boundary operator.  It anticommutes with the BV Laplacian if
its two actions on the pairs of residual coordinates cancel.

## Main definitions

* `QuantisationTheory.BVBFV.SquaresToZero`: the square is zero on formal functionals.

## Main results

* `QuantisationTheory.BVBFV.derivation_derivation_eq_zero`
* `QuantisationTheory.BVBFV.residualLaplacian_derivation_eq_neg`
* `QuantisationTheory.BVBFV.truncatedOperator_derivation_eq_neg`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section General

variable {W : GradedSpace.{0}} {R : Type*} [CommRing R] [Algebra ℝ R] {s : ℤ}

/-- The square of the linear field is zero on formal functionals. -/
def SquaresToZero (L : GradedMap W W s) (R : Type*) [CommRing R] [Algebra ℝ R] : Prop :=
  ∀ f ∈ formalFunctionals W R, ∀ (x : W.Point) (l : List W.Point),
    ((L.apply x).map fun y => ((L.apply y).map fun z => f (z :: l)).sum).sum = 0

/-- **An odd field with vanishing square gives a derivation with vanishing square.** -/
theorem derivation_derivation_eq_zero (hs : Odd s) {L : GradedMap W W s}
    (hL : SquaresToZero L R) {f : List W.Point → R} (hf : f ∈ formalFunctionals W R) :
    derivation L (derivation L f) = 0 := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    set ε := koszulSign R s (W.degree x.1)
    have hins : insertion x (derivation L f) =
        (fun m => ((L.apply x).map fun y => f (y :: m)).sum) +
          ε • derivation L (insertion x f) :=
      funext fun m => derivation_cons L f x m
    have hy : ((L.apply x).map fun y => derivation L f (y :: l)) =
        (L.apply x).map fun y => ((L.apply y).map fun z => f (z :: l)).sum +
          -(ε * derivation L (insertion y f) l) :=
      List.map_congr_left fun y hy => by
        rw [derivation_cons, L.degree_of_mem_apply hy, koszulSign_add_right,
          show koszulSign R s s = -1 by simp [koszulSign, Int.negOnePow_odd _ (hs.mul hs)]]
        ring
    rw [derivation_cons, hy, List.sum_map_add, hL f hf x l, hins, derivation_add,
      derivation_smul, Pi.add_apply, Pi.smul_apply, ih (insertion_mem hf x),
      derivation_sum_map_insertion]
    simp only [← neg_mul, List.sum_map_mul_left, Pi.zero_apply, smul_eq_mul]
    ring

end General

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} [Fintype ι] {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The Laplacian anticommutes with a derivation** whose two actions on the pairs of residual
coordinates cancel. -/
theorem residualLaplacian_derivation_eq_neg (L : GradedMap (G.variables ι) (G.variables ι) (-1))
    {f : List (G.variables ι).Point → StateRing} (l : List (G.variables ι).Point)
    (hpair : ∀ i, ∑ r : G.Res, koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg r : ℤ))) *
        (((L.apply (residualPoint G false i r)).map fun y =>
            f (y :: residualPoint G true i r :: l)).sum +
          koszulSign StateRing (-1) ((G.variables ι).degree (residualPoint G false i r).1) *
            ((L.apply (residualPoint G true i r)).map fun y =>
              f (residualPoint G false i r :: y :: l)).sum) = 0) :
    residualLaplacian G (derivation L f) l = -derivation L (residualLaplacian G f) l := by
  have hlin : derivation L (residualLaplacian G f) l = ∑ i : ι, ∑ r : G.Res,
      koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg r : ℤ))) *
        derivation L
          (fun k => f (residualPoint G false i r :: residualPoint G true i r :: k)) l := by
    refine (derivation_finset_sum L _ _ l).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (derivation_finset_sum L _ _ l).trans (Finset.sum_congr rfl fun r _ => ?_)
    exact congrFun (derivation_smul L _
      fun k => f (residualPoint G false i r :: residualPoint G true i r :: k)) l
  rw [eq_neg_iff_add_eq_zero, hlin, residualLaplacian, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (hpair i)
  rw [derivation_cons, derivation_cons]
  set d := (G.variables ι).degree (residualPoint G false i r).1
  set d' := (G.variables ι).degree (residualPoint G true i r).1
  have hsign : koszulSign StateRing (-1) d * koszulSign StateRing (-1) d' = -1 := by
    rw [← koszulSign_add_right, degree_residualPoint_add]
    simp [koszulSign]
  have he : derivation L (insertion (residualPoint G true i r)
      (insertion (residualPoint G false i r) f)) l =
      derivation L (fun k => f (residualPoint G false i r :: residualPoint G true i r :: k)) l :=
    rfl
  rw [he]
  simp only [insertion]
  linear_combination (koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg r : ℤ))) *
    derivation L (fun k => f (residualPoint G false i r :: residualPoint G true i r :: k)) l) *
    hsign

variable (V : Interaction n M ι) (hA : IsClopen G.aPart) [T2Space N] [CompactSpace N]
  (oN : Manifold.Orientation (𝓡 n) N) (K : ℕ)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- **A derivation in the residual fields anticommutes with `Ω`.** -/
theorem truncatedOperator_derivation_eq_neg (hn : n ≠ 0)
    {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing)
    (L : GradedMap (G.variables ι) (G.variables ι) (-1)) (hL : IsResidualField L)
    (hLL : SquaresToZero L StateRing) (l : List (G.variables ι).Point) :
    truncatedOperator G V hA oN K (derivation L f) l =
      -derivation L (truncatedOperator G V hA oN K f) l := by
  rw [eq_neg_iff_add_eq_zero]
  set c := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  set D := boundaryMap (ι := ι) G hA
  set κ := operatorKernel V G oN K
  have hD : ∀ x : (G.variables ι).Point,
      (CompositeIndex.block? x.1 = none → D.apply x = []) ∧
        ∀ y ∈ D.apply x, CompositeIndex.block? y.1 ≠ none := by
    rintro ⟨_ | ⟨inA, I, q⟩, v⟩
    · exact ⟨fun _ => rfl, fun y hy => absurd hy List.not_mem_nil⟩
    · refine ⟨fun h => absurd h (Option.some_ne_none _), fun y hy => ?_⟩
      obtain rfl := List.mem_singleton.1 (show y ∈ [_] from hy)
      exact Option.some_ne_none _
  have hDD : SquaresToZero D StateRing := by
    rintro g hg ⟨_ | ⟨inA, I, q⟩, v⟩ m
    · rfl
    · refine List.sum_eq_zero fun r hr => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
      obtain rfl := List.mem_singleton.1 (show e ∈ [_] from he)
      refine List.sum_eq_zero fun r hr => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hz
      obtain rfl := List.mem_singleton.1 (show e' ∈ [_] from he')
      refine Eq.trans ?_ (apply_zero_cons hg (Sum.inr (inA, I, q + 1 + 1)) m)
      exact congrArg (fun p => g (p :: m)) (congrArg (Sigma.mk _)
        (LinearMap.congr_fun (signedDerivativeLinear_comp (isClosed_part G hA inA) _ _ q) v))
  have h₁ : derivation D (derivation L f) l + derivation L (derivation D f) l = 0 := by
    have hsum : SquaresToZero (fieldSum L D) StateRing := fun g hg x m => by
      have happ : ∀ z, (fieldSum L D).apply z = L.apply z ++ D.apply z := fun z => List.map_append
      by_cases hx : CompositeIndex.block? x.1 = none
      · rw [happ, (hD x).1 hx, List.append_nil]
        refine (congrArg List.sum (List.map_congr_left fun y hy => ?_)).trans (hLL g hg x m)
        rw [happ, (hD y).1 (hL.apply.1 x y hy), List.append_nil]
      · rw [happ, hL.apply.2 x hx, List.nil_append]
        refine (congrArg List.sum (List.map_congr_left fun y hy => ?_)).trans (hDD g hg x m)
        rw [happ, hL.apply.2 y ((hD x).2 y hy), List.nil_append]
    have h := congrFun (derivation_derivation_eq_zero odd_neg_one hsum hf) l
    have e : derivation (fieldSum L D) f = derivation L f + derivation D f :=
      funext (derivation_fieldSum L D f)
    rw [e, derivation_add, Pi.add_apply, derivation_fieldSum, derivation_fieldSum,
      congrFun (derivation_derivation_eq_zero odd_neg_one hLL hf) l,
      congrFun (derivation_derivation_eq_zero odd_neg_one hDD hf) l] at h
    simpa [add_comm] using h
  have h₂ : derivation L (collapseField κ f) l + collapseField κ (derivation L f) l = 0 := by
    rw [derivation_add_collapseField odd_neg_one L (isOddKernel_operatorKernel V G hn oN K hf) l]
    refine (splitSum_congr (Ψ := fun _ _ => 0) fun S T _ => ?_).trans (by simp [splitSum])
    rw [derivation_eq_zero_of_marked (p := fun x => CompositeIndex.block? x.1 = none) L
      (fun x _ y hy => hL.apply.1 x y hy) (fun x hx => hL.apply.2 x hx)
      (fun m hm => by rw [operatorKernel_eq_nil_of_mem V G oN K hm, listKernelValue_nil]), zero_add]
    refine listKernelValue_eq_zero _ fun e he => ?_
    rcases shape_of_mem_operatorKernel V G oN K he with h | ⟨inA, J, q, α, h⟩ <;> simp only [h]
    simp [hL.apply.2 (wordPoint inA J q α) (Option.some_ne_none _)]
  simp only [truncatedOperator, derivation_add, derivation_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  linear_combination c * h₁ + h₂

end QuantisationTheory.BVBFV
