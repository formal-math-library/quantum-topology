/-
A field of boundary variables among all variables is its extension with residual ones held fixed.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeAssembly
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.Kernel

/-!
# The lift of a field is its extension

On a formal functional a collapsing field of boundary variables that does nothing on residual
coordinates is, on a list, the field acting on the dependence on the boundary entries, moved to
the front with their sign.

## Main results

* `QuantisationTheory.BVBFV.splitSum_boundary`: sums over divisions that see boundary entries only.
* `QuantisationTheory.BVBFV.collapseField_liftKernel_eq`: **the lift is the extension.**
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- Entries that cannot be in the first part are all in the second. -/
theorem filter_of_mem_splits {W : GradedSpace} {R : Type*} [CommRing R] {l : List W.Point}
    {s : List W.Point × List W.Point × R} (h : s ∈ splits R l) (p : W.Point → Bool)
    (hp : ∀ x ∈ s.1, p x = false) : s.2.1.filter p = l.filter p := by
  induction l generalizing s with
  | nil =>
    simp only [splits, List.mem_singleton] at h
    subst h
    rfl
  | cons x l ih =>
    simp only [splits, List.mem_flatMap] at h
    obtain ⟨t, ht, hs⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rw [List.filter_cons, hp x List.mem_cons_self]
      exact ih (s := t) ht fun y hy => hp y (List.mem_cons_of_mem _ hy)
    · simp [List.filter_cons, ih (s := t) ht hp]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A boundary variable among all has its degree. -/
theorem degree_of_boundaryPart {x : (G.variables ι).Point}
    {b : ((G.boundaryData G.eta).variables ι).Point} (h : boundaryPart? G G.eta x = some b) :
    ((G.boundaryData G.eta).variables ι).degree b.1 = (G.variables ι).degree x.1 := by
  obtain ⟨_ | c, v⟩ := x
  · cases h
  · cases h
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary entries keep the degree of a list without residual ones. -/
theorem listDegree_filterMap_boundaryPart {S : List (G.variables ι).Point}
    (hS : (S.all fun x => (boundaryPart? G G.eta x).isSome) = true) :
    ((G.boundaryData G.eta).variables ι).listDegree (S.filterMap (boundaryPart? G G.eta)) =
      (G.variables ι).listDegree S := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hS
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hS.1
    rw [List.filterMap_cons_some hb, listDegree_cons, listDegree_cons, ih hS.2,
      degree_of_boundaryPart hb]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degree that a residual entry passes. -/
theorem sum_degree_boundary (T : List (G.variables ι).Point) :
    ((T.filter fun y => (boundaryPart? G G.eta y).isSome).map
        fun y => (G.variables ι).degree y.1).sum =
      ((G.boundaryData G.eta).variables ι).listDegree (T.filterMap (boundaryPart? G G.eta)) := by
  induction T with
  | nil => rfl
  | cons y T ih =>
    cases hb : boundaryPart? G G.eta y with
    | none => simpa [List.filterMap_cons_none hb, hb] using ih
    | some b =>
      rw [List.filterMap_cons_some hb, listDegree_cons, ← ih, degree_of_boundaryPart hb]
      simp [hb]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Divisions with boundary entries only in the first part**: the sum is the sum over the
divisions of the boundary entries, with the sign of moving them to the front. -/
theorem splitSum_boundary
    (Φ : List ((G.boundaryData G.eta).variables ι).Point →
      List ((G.boundaryData G.eta).variables ι).Point → StateRing)
    (l : List (G.variables ι).Point) :
    splitSum (fun S T => if S.all fun x => (boundaryPart? G G.eta x).isSome then
        (boundarySortingSign G.eta T : StateRing) *
          Φ (S.filterMap (boundaryPart? G G.eta)) (T.filterMap (boundaryPart? G G.eta))
      else 0) l =
    (boundarySortingSign G.eta l : StateRing) *
      splitSum Φ (l.filterMap (boundaryPart? G G.eta)) := by
  induction l generalizing Φ with
  | nil => simp
  | cons x l ih =>
    cases hb : boundaryPart? G G.eta x with
    | none =>
      -- a residual entry stays in the second part
      have hσ : ∀ T : List (G.variables ι).Point,
          (boundarySortingSign G.eta (x :: T) : StateRing) =
            koszulSign StateRing ((G.variables ι).degree x.1)
                (((G.boundaryData G.eta).variables ι).listDegree
                  (T.filterMap (boundaryPart? G G.eta))) *
              boundarySortingSign G.eta T := by
        intro T
        have hc : crossParity [(((G.variables ι).degree x.1), (1 : ℕ))]
            (T.map fun y => ((G.variables ι).degree y.1,
            if (boundaryPart? G G.eta y).isSome then (0 : ℕ) else 1)) =
            ((G.variables ι).degree x.1) * ((G.boundaryData G.eta).variables ι).listDegree
              (T.filterMap (boundaryPart? G G.eta)) := by
          simp only [crossParity, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero, List.filter_map, List.map_map, ← sum_degree_boundary T]
          refine congrArg (fun L : List (G.variables ι).Point =>
            ((G.variables ι).degree x.1) * (L.map fun y => (G.variables ι).degree y.1).sum)
            (List.filter_congr fun y _ => ?_)
          simp only [Function.comp_apply]
          cases (boundaryPart? G G.eta y).isSome <;> simp
        simp only [boundarySortingSign, List.map_cons, sortingSign_cons, koszulSign, hb,
          Option.isSome_none, Bool.false_eq_true, if_false, hc, Units.val_mul, Int.cast_mul]
        exact mul_comm _ _
      rw [splitSum_cons, List.filterMap_cons_none hb, hσ]
      simp only [List.all_cons, hb, Option.isSome_none, Bool.false_and, Bool.false_eq_true,
        if_false]
      rw [show splitSum (fun (_ _ : List (G.variables ι).Point) => (0 : StateRing)) l = 0 by
        simp [splitSum], zero_add]
      have h := ih fun S T => koszulSign StateRing ((G.variables ι).degree x.1)
        (((G.boundaryData G.eta).variables ι).listDegree S +
          ((G.boundaryData G.eta).variables ι).listDegree T) * Φ S T
      rw [splitSum_congr (l := l.filterMap (boundaryPart? G G.eta))
        (Φ := fun S T => koszulSign StateRing ((G.variables ι).degree x.1)
          (((G.boundaryData G.eta).variables ι).listDegree S +
            ((G.boundaryData G.eta).variables ι).listDegree T) * Φ S T)
        (Ψ := fun S T => koszulSign StateRing ((G.variables ι).degree x.1)
          (((G.boundaryData G.eta).variables ι).listDegree
            (l.filterMap (boundaryPart? G G.eta))) * Φ S T)
        (fun S T e => by rw [e]), splitSum_const_mul] at h
      refine (splitSum_congr fun S T _ => ?_).trans (h.trans ?_)
      · by_cases hS : (S.all fun y => (boundaryPart? G G.eta y).isSome) = true
        · rw [if_pos hS, if_pos hS, hσ, List.filterMap_cons_none hb, koszulSign_add_right,
            listDegree_filterMap_boundaryPart hS]
          ring
        · rw [if_neg hS, if_neg hS, mul_zero]
      · ring
    | some b =>
      -- a boundary entry goes to either part
      have hσ : ∀ T : List (G.variables ι).Point,
          boundarySortingSign G.eta (x :: T) = boundarySortingSign G.eta T := by
        intro T
        have hc : crossParity [(((G.variables ι).degree x.1), (0 : ℕ))]
            (T.map fun y => ((G.variables ι).degree y.1,
            if (boundaryPart? G G.eta y).isSome then (0 : ℕ) else 1)) = 0 :=
          crossParity_eq_zero fun z hz y _ => by
            obtain rfl := List.mem_singleton.1 hz
            exact Nat.zero_le _
        simp only [boundarySortingSign, List.map_cons, sortingSign_cons, hb, Option.isSome_some,
          if_true, hc]
        simp
      rw [splitSum_cons, List.filterMap_cons_some hb, splitSum_cons, mul_add, hσ, ← ih, ← ih]
      refine congrArg₂ (· + ·) (splitSum_congr fun S T _ => ?_) (splitSum_congr fun S T _ => ?_)
      · simp only [List.all_cons, hb, Option.isSome_some, Bool.true_and,
          List.filterMap_cons_some hb]
      · by_cases hS : (S.all fun y => (boundaryPart? G G.eta y).isSome) = true
        · rw [if_pos hS, if_pos hS, hσ, List.filterMap_cons_some hb,
            listDegree_filterMap_boundaryPart hS, degree_of_boundaryPart hb]
          ring
        · rw [if_neg hS, if_neg hS, mul_zero]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The lift of a field is its extension** on formal functionals. -/
theorem collapseField_liftKernel_eq
    (κ : List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) (l : List (G.variables ι).Point) :
    collapseField (liftKernel G κ) F l =
      (boundarySortingSign G.eta l : StateRing) *
        collapseField κ (F ∘ withResidualTail G.eta l)
          (l.filterMap (boundaryPart? G G.eta)) := by
  unfold collapseField
  rw [← splitSum_boundary]
  rw [splitSum, splitSum]
  refine congrArg List.sum (List.map_congr_left fun s hs => congrArg (s.2.2 * ·) ?_)
  simp only [liftKernel]
  split_ifs with hS
  swap
  · simp
  rw [← listKernelValue_const_mul, listKernelValue, listKernelValue, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e _ => congrArg (e.1 * ·) ?_)
  simp only [Function.comp_apply]
  have hp : ∀ y : ((G.boundaryData G.eta).variables ι).Point,
      boundaryPart? G G.eta (boundaryInclusion G G.eta y) = some y :=
    boundaryPart_boundaryInclusion (η := G.eta)
  have hres : s.2.1.filter (fun x => (boundaryPart? G G.eta x).isNone) =
      l.filter (fun x => (boundaryPart? G G.eta x).isNone) :=
    filter_of_mem_splits hs (fun x => (boundaryPart? G G.eta x).isNone) fun x hx => by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hS x hx)
      simp [hy]
  rw [apply_eq_sortingSign_mul_filter hF (fun x => (boundaryPart? G G.eta x).isSome)
    (e.2.map (boundaryInclusion G G.eta) ++ s.2.1)]
  have hsign : ((sortingSign ((e.2.map (boundaryInclusion G G.eta) ++ s.2.1).map fun x =>
      ((G.variables ι).degree x.1,
        if (boundaryPart? G G.eta x).isSome then (0 : ℕ) else 1)) : ℤˣ) : ℤ) =
      boundarySortingSign G.eta s.2.1 := by
    rw [List.map_append, sortingSign_append, sortingSign_eq_one, one_mul,
      crossParity_eq_zero]
    · simp [boundarySortingSign]
    · intro x hx y _
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
      simp [hp]
    · rw [List.pairwise_map, List.pairwise_map]
      exact List.pairwise_of_forall fun x y => by simp [hp]
  rw [hsign]
  refine congrArg (_ * ·) (congrArg F ?_)
  rw [withResidualTail, List.map_append, map_boundaryInclusion_filterMap, ← hres,
    List.filter_append, List.filter_append]
  simp [List.filter_map, Function.comp_def, hp]

end QuantisationTheory.BVBFV

end
