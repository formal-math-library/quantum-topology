/-
The integral of a graph as one term of a regular functional of the fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.LogTerms
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.BulkFubini
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.ClosedEnd
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.Factors
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.Slices
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.GraphFields
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.OtherForms
import Canon.Lemmas.QuantisationTheory.BVBFV.TermProduct
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyGraph
import Canon.FieldTheoryResults.BVBFV.ResidualSpace

/-!
# The term of a graph

The factors of a graph other than the fields are smooth forms at points and the propagator at two
points, so their product has logarithmic corners and stays so when the bulk points are integrated
out one by one.  So the integral of a graph is, on fields of given words in all form degrees, one
configuration integral of a form with logarithmic corners wedged with the fields, with a point for
each field.

## Main results

* `QuantisationTheory.BVBFV.isLogForm_bulkFibre`: all bulk points integrated out.
* `QuantisationTheory.BVBFV.hasLogTerms_graph`: **one graph is a sum of such terms**, so a regular
  functional.
-/

open Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV GluedRegular

attribute [local instance] emptyChartedSpace emptyIsManifold

section Bulk

variable {n m D : ℕ} {Q : PolarisedManifold n}

/-- **All bulk points integrated out leave a form with logarithmic corners.** -/
theorem isLogForm_bulkFibre (hn : 1 ≤ n) (hN : Nonempty Q.N) : ∀ (K : ℕ)
    (γ : (Fin K → Q.M) → (Fin m → Q.N) →
      ConfigurationVector n K m [⋀^Fin (bulkDegree n D K)]→L[ℝ] ℝ),
    IsBulkLogForm γ → IsLogForm (bulkFibre K γ)
  | 0, _, hγ => isLogForm_of_isBulkLogForm hn hγ
  | K + 1, γ, hγ => isLogForm_bulkFibre hn hN K (pointFibre γ) (hγ.pointFibre hn hN)

end Bulk

/-- A function of no fields is one term, of a constant form. -/
theorem hasLogTerms_of_isEmpty {n : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
    [CompactSpace N] {ι : Type} {aPart : Set N} (oN : Manifold.Orientation (𝓡 n) N)
    (c : Fin 0 → WordKind ι) (Φ : FieldFunction n N aPart c) :
    HasLogTerms oN c Φ := by
  let z : ℂ := Φ Fin.elim0 fun a => a.elim0
  let γ : (Fin 0 → N) → PowerVector n 0 [⋀^Fin 0]→L[ℝ] ℝ :=
    fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1
  refine ⟨[(z, ⟨0, γ⟩)], fun u hu => ?_, fun q β => ?_⟩
  · obtain rfl := List.mem_singleton.1 hu
    exact isLogForm_const 1
  · obtain rfl : q = Fin.elim0 := Subsingleton.elim _ _
    obtain rfl : β = fun a => a.elim0 := funext fun a => a.elim0
    rw [List.map_singleton, List.sum_singleton, CornerTerm.value,
      configurationIntegral_empty]
    simp [formTerm, z, γ, CornerTerm.parameterExponent, CornerTerm.integrand]
    rw [wedgeValue_congr_cast _ (show 0 = 0 * (n + 1) + 0 * n by simp), wedgeValue_singleton_apply]
    simp

variable {n K k : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {W : ResidualSpace P} {r : List ((Bool × ι × W.Res) × ℝ)} {c : Fin k → WordKind ι}
  {q : Fin k → ℕ} (β : ∀ a, KindForms n P.N P.aPart ((c a).inDegree (q a)))
  {τ : Fin K → V.Monomial}
  {Γ : HalfEdge V W.gaugeData τ (fieldList W.gaugeData r c q β) →
    HalfEdge V W.gaugeData τ (fieldList W.gaugeData r c q β) ⊕
      Fin (fieldList W.gaugeData r c q β).length}

/-- **The integral of a graph is a sum of terms with one field at each point.** -/
theorem hasLogTerms_graph (hn : 1 ≤ n)
    (hΓ : IsGraph V W.gaugeData τ (fieldList W.gaugeData r c q β) Γ) :
    HasLogTerms P.boundaryOrientation c fun q' β' =>
      configurationIntegral P.orientation P.boundaryOrientation
        (graphIntegrand V W.gaugeData τ (fieldList W.gaugeData r c q' β')
          (fieldTransport β β' Γ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hasLogTerms_of_isEmpty _ c _
  by_cases hN : Nonempty P.N
  swap
  · refine ⟨[], fun t ht => absurd ht List.not_mem_nil, fun q' β' => ?_⟩
    show configurationIntegral _ _ _ = _
    rw [List.map_nil, List.sum_nil, configurationIntegral]
    split_ifs
    swap
    · rfl
    refine finsum_eq_zero_of_forall_eq_zero fun ce => absurd ⟨ce.2 ⟨0, ?_⟩⟩ hN
    rw [boundaryCount_fieldList]
    exact hk
  obtain ⟨S, hS, hR⟩ := exists_otherForms_eq β hΓ
  let d : ℕ := (S.map PointFactor.degree).sum
  have hd : ∀ x y, degreeSum (otherForms (G := W.gaugeData) β Γ x y) = d := fun x y => by
    rw [hR, degreeSum_map_mk]
  have hzero : ∀ (q' : Fin k → ℕ) (β' : ∀ a, KindForms n P.N P.aPart ((c a).inDegree (q' a))),
      (∑ a, q' a) + d ≠ K * (n + 1) + k * n →
      configurationIntegral P.orientation P.boundaryOrientation
        (frontIntegrand (otherForms (G := W.gaugeData) β Γ) (q := q') fun a => (β' a).1) = 0 := by
    intro q' β' hne
    have h0 : frontIntegrand (otherForms (G := W.gaugeData) β Γ) (q := q')
        (fun a => (β' a).1) = 0 := by
      funext x y w
      refine Complex.ofReal_eq_zero.2 (wedgeValue_of_degreeSum_ne ?_ _)
      rw [degreeSum_append, hd, List.ofFn_eq_map, degreeSum_map_mk, ← List.ofFn_eq_map,
        List.sum_ofFn]
      simpa using hne
    rw [h0]
    simp [configurationIntegral, configurationIntegrand]
  by_cases hdK : d < K * (n + 1)
  · -- the fields would need more degree than the boundary points have
    obtain ⟨ζ, hζ⟩ := exists_configurationIntegral_graphTransport (G := W.gaugeData)
      (oM := P.orientation) (oN := P.boundaryOrientation) β Γ hΓ 0
    refine ⟨[], fun t ht => absurd ht List.not_mem_nil, fun q' β' => ?_⟩
    show configurationIntegral _ _ _ = _
    rw [List.map_nil, List.sum_nil, hζ]
    refine mul_eq_zero_of_right _ ?_
    by_cases hne : (∑ a, q' a) + d = K * (n + 1) + k * n
    swap
    · exact hzero q' β' hne
    obtain ⟨a, ha⟩ : ∃ a, n < q' a := by
      by_contra! h
      have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h a
      simp at this
      omega
    have h0 : frontIntegrand (otherForms (G := W.gaugeData) β Γ) (q := q')
        (fun a => (β' a).1) = 0 := by
      funext x y w
      refine Complex.ofReal_eq_zero.2 (wedgeValue_eq_zero_of_mem (q := q' a)
        (List.mem_append_left _ (List.mem_ofFn.2 ⟨a, Sigma.ext rfl (heq_of_eq ?_)⟩)) _)
      refine (congrArg (fun f : EuclideanSpace ℝ (Fin n) [⋀^Fin (q' a)]→L[ℝ] ℝ =>
        f.compContinuousLinearMap ((ContinuousLinearMap.proj (Fin.castAdd 0 a)).comp
          (ContinuousLinearMap.snd ℝ (Fin K → EuclideanSpace ℝ (Fin (n + 1)))
            (Fin (k + 0) → EuclideanSpace ℝ (Fin n)))))
        (form_eq_zero_of_finrank_lt (E := EuclideanSpace ℝ (Fin n)) (by simpa using ha)
          (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q' a)]→L[ℝ] ℝ from
            (β' a).1 (y (Fin.castAdd 0 a))))).trans ?_
      rfl
    rw [h0]
    simp [configurationIntegral, configurationIntegrand]
  obtain ⟨D, hD⟩ : ∃ D, d = bulkDegree n D K :=
    ⟨d - K * (n + 1), by rw [bulkDegree_eq]; omega⟩
  obtain ⟨ζ, hζ⟩ := exists_configurationIntegral_graphTransport (G := W.gaugeData)
    (oM := P.orientation) (oN := P.boundaryOrientation) β Γ hΓ D
  let γ : (Fin K → P.M) → (Fin (k + 0) → P.N) →
      ConfigurationVector n K (k + 0) [⋀^Fin (bulkDegree n D K)]→L[ℝ] ℝ :=
    fun x z => wedgeForm (bulkDegree n D K) (otherForms (G := W.gaugeData) β Γ x z)
  have hγ : IsBulkLogForm γ := by
    simp only [γ, hR]
    exact isBulkLogForm_wedgeForm_value (G := W.gaugeData) rfl W.smooth_propagator S hS _
  have hlog : IsLogForm (bulkFibre K γ) := isLogForm_bulkFibre hn hN K γ hγ
  have hint : ∀ (q : Fin (k + 0) → ℕ)
      (θ : ∀ r, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ),
      (∀ r, Manifold.IsSmoothForm (𝓡 n) (θ r)) →
        IsConfigurationIntegrable P.orientation P.boundaryOrientation
          (frontIntegrand (otherForms (G := W.gaugeData) β Γ) θ) := by
    intro q' θ hθ
    let L : List (PointFactor n K (k + 0) P.M P.N) :=
      (List.ofFn fun a : Fin (k + 0) => PointFactor.boundary (Fin.castAdd 0 a) (q' a) (θ a)) ++ S
    have hL : ∀ j ∈ L, j.IsRegular := fun j hj => by
      rcases List.mem_append.1 hj with hj | hj
      · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hj
        exact hθ a
      · exact hS j hj
    convert isConfigurationIntegrable_regular (G := W.gaugeData) rfl W.smooth_propagator L hL 1
      using 1
    funext x y w
    simp only [frontIntegrand, one_mul, hR, L, List.map_append, List.map_ofFn, comp_def]
    rfl
  let z : ℂ := ζ (k * n - D) * (frameConstant n k K 0 : ℂ) * (-1) ^ ((k * n - D) * D)
  let t : CornerTerm n P.N k := formTerm (bulkFibre K γ)
  refine ⟨[(z, ⟨D, bulkFibre K γ⟩)], fun u hu => ?_, fun q' β' => ?_⟩
  · obtain rfl := List.mem_singleton.1 hu
    exact hlog
  rw [List.map_singleton, List.sum_singleton]
  show _ = z * t.value P.boundaryOrientation c q' β'
  refine (hζ q' β').trans ?_
  by_cases hsum : D + ∑ a, q' a = k * n
  swap
  · rw [value_eq_zero_of_degree_ne t c q' β' hsum, hzero q' β' fun h => hsum ?_, mul_zero, mul_zero]
    rw [hD, bulkDegree_eq] at h
    omega
  obtain ⟨-, heq⟩ := configurationIntegral_frontIntegrand_bulkFibre (m := k) (q := q')
    (R := otherForms (G := W.gaugeData) β Γ) (D := D) (θ := fun a => (β' a).1)
    (emptyOrientation n) hint
    (fun y hy => hasIntegrableSlices_of_isBulkLogForm hn hN hy hγ) (fun a => (β' a).2.1)
    (by omega)
  have hswap : tupleIntegrand (fun a => (β' a).1) (bulkFibre K γ) =
      fun (x : Fin 0 → Empty) y w => ((-1) ^ ((k * n - D) * D) : ℂ) *
        t.integrand (fun a => (c a).inDegree (q' a)) β' x y w := by
    funext x y w
    have h := wedgeValue_move_block (tupleFactors (fun a => (β' a).1) y)
      [(⟨D, bulkFibre K γ y⟩ : HomForm (PowerVector n k))] [] (fun a => (w a).2)
    simp only [List.append_nil] at h
    rw [tupleIntegrand, h, show degreeSum (tupleFactors (fun a => (β' a).1) y) = k * n - D by
      rw [tupleFactors, List.ofFn_eq_map, degreeSum_map_mk, ← List.ofFn_eq_map, List.sum_ofFn]
      show ∑ a, q' a = _
      omega]
    simp only [degreeSum, Nat.add_zero, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one]
    rfl
  rw [heq]
  erw [hswap]
  rw [configurationIntegral_mul_left, CornerTerm.value]
  rw [show ∑ a, q' a = k * n - D by omega]
  show _ = z * (1 * (((parameterFieldExponent (n := n) c D q').negOnePow : ℤˣ) : ℤ) * _)
  simp only [z]
  ring

end QuantisationTheory.BVBFV

end
