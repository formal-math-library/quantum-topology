/-
Anticommutators of derivations of odd linear fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualFieldSquare

/-!
# Anticommutators of odd derivations

The derivations of two odd linear fields anticommute up to the derivations of their two
composites.  So the derivation of an odd field between residual coordinates, of any degree,
anticommutes with the boundary operator, and with the Laplacian up to a second derivative.

## Main definitions

* `QuantisationTheory.BVBFV.composeField`: the composite of two linear fields.
* `QuantisationTheory.BVBFV.MovesResidual`: a field between residual coordinates.
* `QuantisationTheory.BVBFV.laplacianCommutator`: its action on the pairs of residual coordinates.

## Main results

* `QuantisationTheory.BVBFV.derivation_anticommutator`
* `QuantisationTheory.BVBFV.residualLaplacian_odd_derivation`
* `QuantisationTheory.BVBFV.truncatedOperator_odd_derivation`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section General

variable {W : GradedSpace.{0}} {R : Type*} [CommRing R] {s s' : ℤ}

/-- The composite of two linear fields, the first applied first. -/
def composeField (L : GradedMap W W s) (D : GradedMap W W s') : GradedMap W W (s + s') where
  components i := (L.components i).flatMap fun e =>
    (D.components e.1).map fun e' => ⟨e'.1, e'.2 ∘ₗ e.2⟩
  degree_eq i c hc := by
    obtain ⟨e, he, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hc
    show W.degree e'.1 = _
    rw [D.degree_eq _ _ he', L.degree_eq _ _ he, add_assoc]

/-- The images under the composite. -/
theorem apply_composeField (L : GradedMap W W s) (D : GradedMap W W s') (x : W.Point) :
    (composeField L D).apply x = (L.apply x).flatMap D.apply := by
  simp only [GradedMap.apply, composeField, List.flatMap_map, List.map_flatMap, List.map_map]
  rfl

/-- A derivation passes a sum over a list. -/
theorem derivation_list_sum {α : Type*} (L : GradedMap W W s) (xs : List α)
    (f : α → List W.Point → R) (l : List W.Point) :
    derivation L (fun m => (xs.map fun a => f a m).sum) l =
      (xs.map fun a => derivation L (f a) l).sum := by
  induction xs with
  | nil => exact congrFun (derivation_zero_functional L) l
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [show (fun m => f a m + (xs.map fun b => f b m).sum) =
      f a + fun m => (xs.map fun b => f b m).sum from rfl, derivation_add, Pi.add_apply, ih]

/-- **The anticommutator of two odd derivations.** -/
theorem derivation_anticommutator (hs : Odd s) (hs' : Odd s') (L : GradedMap W W s)
    (D : GradedMap W W s') (f : List W.Point → R) :
    derivation D (derivation L f) + derivation L (derivation D f) =
      derivation (composeField D L) f + derivation (composeField L D) f := by
  funext l
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    set ε := koszulSign R s (W.degree x.1)
    set ε' := koszulSign R s' (W.degree x.1)
    have hodd : ∀ {a b : ℤ}, Odd a → Odd b → koszulSign R a b = -1 := fun ha hb => by
      simp [koszulSign, Int.negOnePow_odd _ (ha.mul hb)]
    have hL : ((L.apply x).map fun y => derivation D f (y :: l)).sum =
        ((L.apply x).map fun y => ((D.apply y).map fun z => f (z :: l)).sum).sum -
          ε' * ((L.apply x).map fun y => derivation D (insertion y f) l).sum := by
      rw [← List.sum_map_mul_left, eq_sub_iff_add_eq, ← List.sum_map_add]
      refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
      rw [derivation_cons, L.degree_of_mem_apply hy, koszulSign_add_right, hodd hs' hs]
      ring
    have hD : ((D.apply x).map fun y => derivation L f (y :: l)).sum =
        ((D.apply x).map fun y => ((L.apply y).map fun z => f (z :: l)).sum).sum -
          ε * ((D.apply x).map fun y => derivation L (insertion y f) l).sum := by
      rw [← List.sum_map_mul_left, eq_sub_iff_add_eq, ← List.sum_map_add]
      refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
      rw [derivation_cons, D.degree_of_mem_apply hy, koszulSign_add_right, hodd hs hs']
      ring
    have hiL : insertion x (derivation L f) =
        (fun m => ((L.apply x).map fun y => insertion y f m).sum) +
          ε • derivation L (insertion x f) := funext fun m => derivation_cons L f x m
    have hiD : insertion x (derivation D f) =
        (fun m => ((D.apply x).map fun y => insertion y f m).sum) +
          ε' • derivation D (insertion x f) := funext fun m => derivation_cons D f x m
    have hcomp : ∀ {a b : ℤ} (A : GradedMap W W a) (B : GradedMap W W b),
        (((composeField A B).apply x).map fun z => f (z :: l)).sum =
          ((A.apply x).map fun y => ((B.apply y).map fun z => f (z :: l)).sum).sum := by
      intro a b A B
      simp only [apply_composeField, List.flatMap_def, List.map_flatten, List.sum_flatten,
        List.map_map, Function.comp_def]
    have ih' := ih (insertion x f)
    simp only [Pi.add_apply] at ih'
    rw [Pi.add_apply, Pi.add_apply, derivation_cons D (derivation L f), hD,
      derivation_cons L (derivation D f), hL, hiL, hiD, derivation_add, derivation_add,
      derivation_smul, derivation_smul, derivation_cons, derivation_cons, hcomp, hcomp,
      koszulSign_add_left, koszulSign_add_left]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, derivation_list_sum]
    linear_combination (ε * ε') * ih'

end General

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N} {s : ℤ}

/-- The field takes residual coordinates to residual coordinates and kills composite fields. -/
def MovesResidual (L : GradedMap (G.variables ι) (G.variables ι) s) : Prop :=
  (∀ x : (G.variables ι).Point, ∀ y ∈ L.apply x, CompositeIndex.block? y.1 = none) ∧
    ∀ x : (G.variables ι).Point, CompositeIndex.block? x.1 ≠ none → L.apply x = []

variable [Fintype ι]

/-- The second derivative by which the Laplacian and the derivation of an odd field fail to
anticommute: one of a pair of residual coordinates replaced by its images. -/
def laplacianCommutator (L : GradedMap (G.variables ι) (G.variables ι) s)
    (f : List (G.variables ι).Point → StateRing) (l : List (G.variables ι).Point) : StateRing :=
  ∑ i : ι, ∑ r : G.Res, koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg r : ℤ))) *
    (((L.apply (residualPoint G false i r)).map fun y =>
        f (y :: residualPoint G true i r :: l)).sum +
      koszulSign StateRing s ((G.variables ι).degree (residualPoint G false i r).1) *
        ((L.apply (residualPoint G true i r)).map fun y =>
          f (residualPoint G false i r :: y :: l)).sum)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **An odd derivation anticommutes with the Laplacian up to this second derivative.** -/
theorem residualLaplacian_odd_derivation (hs : Odd s)
    (L : GradedMap (G.variables ι) (G.variables ι) s)
    (f : List (G.variables ι).Point → StateRing) (l : List (G.variables ι).Point) :
    residualLaplacian G (derivation L f) l + derivation L (residualLaplacian G f) l =
      laplacianCommutator L f l := by
  have hlin : derivation L (residualLaplacian G f) l = ∑ i : ι, ∑ r : G.Res,
      koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg r : ℤ))) *
        derivation L
          (fun k => f (residualPoint G false i r :: residualPoint G true i r :: k)) l := by
    refine (derivation_finset_sum L _ _ l).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (derivation_finset_sum L _ _ l).trans (Finset.sum_congr rfl fun r _ => ?_)
    exact congrFun (derivation_smul L _
      fun k => f (residualPoint G false i r :: residualPoint G true i r :: k)) l
  rw [hlin, residualLaplacian, laplacianCommutator, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [derivation_cons, derivation_cons]
  set d := (G.variables ι).degree (residualPoint G false i r).1
  set d' := (G.variables ι).degree (residualPoint G true i r).1
  have hsign : koszulSign StateRing s d * koszulSign StateRing s d' = -1 := by
    rw [← koszulSign_add_right, degree_residualPoint_add, koszulSign,
      Int.negOnePow_odd _ (hs.mul odd_neg_one)]
    simp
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
/-- **An odd derivation in the residual fields anticommutes with `Ω`.** -/
theorem truncatedOperator_odd_derivation (hn : n ≠ 0) (hs : Odd s)
    {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing)
    (L : GradedMap (G.variables ι) (G.variables ι) s) (hL : MovesResidual L)
    (l : List (G.variables ι).Point) :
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
  have hzero : ∀ {t : ℤ} (C : GradedMap (G.variables ι) (G.variables ι) t),
      (∀ x, C.apply x = []) → derivation C f l = 0 := fun C hC =>
    derivation_eq_zero_of_marked (p := fun _ => False) C (fun _ h => h.elim) (fun x _ => hC x)
      (fun m ⟨_, _, h⟩ => h.elim) l
  have h₁ : derivation D (derivation L f) l + derivation L (derivation D f) l = 0 := by
    have h := congrFun (derivation_anticommutator hs odd_neg_one L D f) l
    rw [Pi.add_apply, Pi.add_apply,
      hzero _ fun x => (apply_composeField D L x).trans
        (List.flatMap_eq_nil_iff.2 fun y hy => hL.2 y ((hD x).2 y hy)),
      hzero _ fun x => (apply_composeField L D x).trans
        (List.flatMap_eq_nil_iff.2 fun y hy => (hD y).1 (hL.1 x y hy)), add_zero] at h
    exact h
  have h₂ : derivation L (collapseField κ f) l + collapseField κ (derivation L f) l = 0 := by
    rw [derivation_add_collapseField hs L (isOddKernel_operatorKernel V G hn oN K hf) l]
    refine (splitSum_congr (Ψ := fun _ _ => 0) fun S T _ => ?_).trans (by simp [splitSum])
    rw [derivation_eq_zero_of_marked (p := fun x => CompositeIndex.block? x.1 = none) L
      (fun x _ y hy => hL.1 x y hy) (fun x hx => hL.2 x hx)
      (fun m hm => by rw [operatorKernel_eq_nil_of_mem V G oN K hm, listKernelValue_nil]), zero_add]
    refine listKernelValue_eq_zero _ fun e he => ?_
    rcases shape_of_mem_operatorKernel V G oN K he with h | ⟨inA, J, q, α, h⟩ <;> simp only [h]
    simp [hL.2 (wordPoint inA J q α) (Option.some_ne_none _)]
  simp only [truncatedOperator, derivation_add, derivation_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  linear_combination c * h₁ + h₂

end QuantisationTheory.BVBFV
