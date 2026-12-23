/-
The integrand of a graph on residual variables followed by composite fields in all form degrees.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.DeRham
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.FaceFactorisation
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Fibre
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.FieldSigns
import Canon.FieldTheoryResults.BVBFV.StateSpace

/-!
# Graphs on fields of given words

The graphs on residual variables followed by composite fields of given words correspond whatever
the form degrees and values of the fields.  The integrand of corresponding graphs is a constant of
the total degree of the fields times the sign of their parameters times the product of the fields
with forms that depend on neither.

## Main definitions

* `QuantisationTheory.BVBFV.parameterFieldExponent`: the exponent of a term of the given degree.
* `QuantisationTheory.BVBFV.otherSlots`, `QuantisationTheory.BVBFV.otherForms`: the other factors.

## Main results

* `QuantisationTheory.BVBFV.exists_configurationIntegral_graphTransport`

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} (r : List ((Bool × ι × G.Res) × ℝ)) (c : Fin k → WordKind ι)

variable (G) in
/-- The residual variables `r` followed by the fields `β` of degrees `q` and words `c`. -/
abbrev fieldList (r : List ((Bool × ι × G.Res) × ℝ)) (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N G.aPart ((c a).inDegree (q a))) : List (G.variables ι).Point :=
  variableList (deg := G.deg) r (fun a => (c a).inDegree (q a)) β

variable {r c} {q q' : Fin k → ℕ} (β : ∀ a, KindForms n N G.aPart ((c a).inDegree (q a)))
  (β' : ∀ a, KindForms n N G.aPart ((c a).inDegree (q' a)))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem length_fieldList : (fieldList G r c q β).length = r.length + k := by
  simp [fieldList, variableList]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The positions before the fields keep their variables. -/
theorem get_fieldList_of_lt {i : Fin (fieldList G r c q β).length}
    {j : Fin (fieldList G r c q' β').length} (hij : (j : ℕ) = i) (hi : (i : ℕ) < r.length) :
    (fieldList G r c q' β').get j = (fieldList G r c q β).get i := by
  simp only [List.get_eq_getElem, variableList, hij]
  rw [List.getElem_append_left (by simpa using hi), List.getElem_append_left (by simpa using hi)]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The field at a position behind the residual variables. -/
theorem get_fieldList_of_eq {i : Fin (fieldList G r c q β).length} (b : Fin k)
    (hi : (i : ℕ) = r.length + b) :
    (fieldList G r c q β).get i = ⟨Sum.inr ((c b).inDegree (q b)), β b⟩ := by
  simp only [List.get_eq_getElem, variableList, hi]
  rw [List.getElem_append_right (by simp)]
  simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The composite variables are the fields. -/
theorem block_fieldList (i : Fin (fieldList G r c q β).length) :
    (CompositeIndex.block? ((fieldList G r c q β).get i).1).isSome = decide (r.length ≤ (i : ℕ)) := by
  rcases lt_or_ge (i : ℕ) r.length with h | h
  · simp only [List.get_eq_getElem, variableList]
    rw [List.getElem_append_left (by simpa using h)]
    simp [residualVariable, CompositeIndex.block?, not_le.2 h]
  · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h
    have hk : b < k := by have := i.2; simp only [length_fieldList β] at this; omega
    rw [get_fieldList_of_eq β ⟨b, hk⟩ hb]
    simp [CompositeIndex.block?, h]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem length_fieldList_eq : (fieldList G r c q β).length = (fieldList G r c q' β').length := by
  rw [length_fieldList, length_fieldList]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The positions of the boundary vertices of two lists of one shape. -/
theorem boundaryPositions_fieldList :
    boundaryPositions G (fieldList G r c q' β') = (boundaryPositions G (fieldList G r c q β)).map
      (finCongr (length_fieldList_eq β β')) := by
  have h : List.finRange (fieldList G r c q' β').length =
      (List.finRange (fieldList G r c q β).length).map (finCongr (length_fieldList_eq β β')) := by
    apply List.ext_getElem <;> simp [length_fieldList_eq β β']
  unfold boundaryPositions
  rw [h, List.filter_map]
  refine congrArg (List.map _) (List.filter_congr fun i _ => ?_)
  simp only [comp_apply, block_fieldList, finCongr_apply, Fin.val_cast]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The words of two lists of one shape. -/
theorem block_fieldList_eq (i : Fin (fieldList G r c q β).length) :
    CompositeIndex.block? ((fieldList G r c q' β').get (finCongr (length_fieldList_eq β β') i)).1 =
      CompositeIndex.block? ((fieldList G r c q β).get i).1 := by
  rcases lt_or_ge (i : ℕ) r.length with h | h
  · rw [get_fieldList_of_lt β β' (j := finCongr (length_fieldList_eq β β') i) rfl h]
  · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h
    have hk : b < k := by have := i.2; simp only [length_fieldList β] at this; omega
    rw [get_fieldList_of_eq β ⟨b, hk⟩ hb, get_fieldList_of_eq β' ⟨b, hk⟩ hb]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem map_val_boundaryPositions_fieldList :
    (boundaryPositions G (fieldList G r c q β)).map Fin.val = List.range' r.length k := by
  have h : (boundaryPositions G (fieldList G r c q β)).map Fin.val =
      ((List.finRange (fieldList G r c q β).length).map Fin.val).filter
        fun i => decide (r.length ≤ i) := by
    rw [List.filter_map]
    exact congrArg (List.map _) (List.filter_congr fun i _ => block_fieldList β i)
  rw [h, List.map_coe_finRange_eq_range, length_fieldList, List.range_add, List.filter_append,
    List.filter_eq_nil_iff.2 fun i hi => by simpa using List.mem_range.1 hi, List.nil_append,
    List.filter_eq_self.2 fun i hi => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
      simp]
  apply List.ext_getElem <;> simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- There is one boundary vertex for each field. -/
theorem boundaryCount_fieldList : boundaryCount G (fieldList G r c q β) = k := by
  have h := congrArg List.length (map_val_boundaryPositions_fieldList (G := G) (r := r) β)
  simpa [boundaryCount] using h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The position of a boundary vertex. -/
theorem get_boundaryPositions_fieldList (b : Fin (boundaryCount G (fieldList G r c q β))) :
    ((boundaryPositions G (fieldList G r c q β)).get b : ℕ) = r.length + b := by
  have h := List.getElem_of_eq (map_val_boundaryPositions_fieldList (G := G) (r := r) β) (i := (b : ℕ))
    (by simp; exact b.2)
  simp only [List.getElem_map, List.getElem_range', one_mul] at h
  exact h

variable {K : ℕ} {τ : Fin K → V.Monomial}
  (P : HalfEdge V G τ (fieldList G r c q β) →
    HalfEdge V G τ (fieldList G r c q β) ⊕ Fin (fieldList G r c q β).length)

/-- The graph on the fields of other degrees and values that corresponds to `P`. -/
abbrev fieldTransport :
    (HalfEdge V G τ (fieldList G r c q β) →
        HalfEdge V G τ (fieldList G r c q β) ⊕ Fin (fieldList G r c q β).length) ≃
      (HalfEdge V G τ (fieldList G r c q' β') →
        HalfEdge V G τ (fieldList G r c q' β') ⊕ Fin (fieldList G r c q' β').length) :=
  graphTransport V (boundaryPositions_fieldList β β') (block_fieldList_eq β β') τ

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Graphs correspond to graphs. -/
theorem isGraph_fieldTransport :
    IsGraph V G τ (fieldList G r c q' β') (fieldTransport β β' P) ↔
      IsGraph V G τ (fieldList G r c q β) P := by
  refine isGraph_graphTransport _ _ (fun i j => ?_) P
  rcases lt_or_ge (i : ℕ) r.length with h | h
  · rw [get_fieldList_of_lt β β' (j := finCongr (length_fieldList_eq β β') i) rfl h]
  · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h
    have hk : b < k := by have := i.2; simp only [length_fieldList β] at this; omega
    rw [get_fieldList_of_eq β ⟨b, hk⟩ hb, get_fieldList_of_eq β' ⟨b, hk⟩ hb]
    simp

/-- The slots of a graph other than those of the fields: bulk coefficients, edges, residual
fields. -/
def otherSlots : List (GraphSlot V G τ (fieldList G r c q β)) :=
  ((List.finRange K).map fun v => Sum.inl (Sum.inl v)) ++
    ((insertionList V G τ (fieldList G r c q β)).filter (HalfEdge.hasFactor P)).map Sum.inr

/-- The factors at these slots, on configurations of `k` boundary points. -/
def otherForms (x : Fin K → M) (y : Fin (k + 0) → N) :
    List (HomForm (ConfigurationVector n K (k + 0))) :=
  (otherSlots β P).map fun s =>
    (slotHom P x (y ∘ Fin.cast (boundaryCount_fieldList β)) s).comp
      (configurationCast n K (boundaryCount_fieldList β).symm)

/-- The exponent of the sign of the parameters of fields in a term of degree `D`. -/
def parameterFieldExponent (c : Fin k → WordKind ι) (D : ℕ) (q : Fin k → ℕ) : ℤ :=
  ∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)) *
    ((k * n + D + ∑ b ∈ Finset.univ.filter (fun b => b < a), q b : ℕ) : ℤ)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- The exponent through the pairs of fields. -/
theorem parameterFieldExponent_eq (c : Fin k → WordKind ι) (D : ℕ) (q : Fin k → ℕ) :
    parameterFieldExponent (n := n) c D q =
      ((k * n + D : ℕ) : ℤ) * (∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ))) +
        ∑ x, ∑ y, if x < y then
          (q x : ℤ) * (compositeDegree n (c y).1 (c y).2.1.length - (q y : ℤ)) else 0 := by
  simp only [parameterFieldExponent, Nat.cast_add, Nat.cast_sum, Finset.sum_filter, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (γ := Fin k) (f := fun x y => if x < y then _ else _)]
  push_cast
  simp only [mul_ite, mul_zero, mul_comm, add_mul, Finset.sum_add_distrib]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The sign of a corresponding graph**: a sign of the total degree of the fields times that of
their parameters. -/
theorem exists_graphSign_fieldTransport (hP : IsGraph V G τ (fieldList G r c q β) P) (D : ℕ) :
    ∃ e : ℤ → ℤ, ∀ (q' : Fin k → ℕ) (β' : ∀ a, KindForms n N G.aPart ((c a).inDegree (q' a))),
      graphSign (fieldTransport β β' P) =
        (e (∑ a, (q' a : ℤ)) + parameterFieldExponent (n := n) c D q').negOnePow := by
  obtain ⟨sgn, hsgn⟩ : ∃ sgn : ℤ, sortingSign (actionOrder V G τ (fieldList G r c q β)
      (HalfEdge.rank P)) = sgn.negOnePow := ⟨_, rfl⟩
  let bulk : List (ℤ × Option (ℤ × ℕ)) :=
    (List.finRange K).map fun v => ((V.coeffDegree (τ v) : ℤ), none)
  let rest : List (ℤ × Option (ℤ × ℕ)) :=
    ((insertionList V G τ (fieldList G r c q β)).filter (HalfEdge.hasFactor P)).map
      fun h => slotData P (Sum.inr h)
  obtain ⟨R, hR⟩ : ∃ R : ℤ, dataSign 0 rest = R.negOnePow := by
    rcases Int.units_eq_one_or (dataSign 0 rest) with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  let dim : ℤ := (configurationDimension n K k : ℤ)
  let a₀ : ℤ := dim + (bulk.map Prod.fst).sum
  let T : ℤ := degreeTotal (dataItems rest)
  let d : ℤ := ∑ a, compositeDegree n (c a).1 (c a).2.1.length
  refine ⟨fun s => sgn + R + (a₀ * ((d - s) + T) + (s + (d - s)) * T) -
    ((k * n + D : ℕ) : ℤ) * (d - s), fun q' β' => ?_⟩
  have hpos : ∀ (h : HalfEdge V G τ (fieldList G r c q β)) a, P h = Sum.inr a →
      (a : ℕ) < r.length := fun h a ha => by
    by_contra hlt
    have hb := block_fieldList β a
    rw [decide_eq_true (not_lt.1 hlt), block_eq_none_of_isGraph hP h a ha] at hb
    simp at hb
  have hk' := boundaryCount_fieldList (G := G) (r := r) β'
  have hitems : ∀ p ∈ dataItems rest, ∀ b : Fin k, p.2 < r.length + (b : ℕ) := fun p hp b => by
    simp only [dataItems, rest, List.filterMap_map, List.mem_filterMap, comp_apply] at hp
    obtain ⟨h, -, hp⟩ := hp
    rcases hPh : P h with h₁ | a
    · simp [slotData, slotPosition, hPh] at hp
    · simp [slotData, slotPosition, hPh] at hp
      subst hp
      exact (hpos h a hPh).trans_le (Nat.le_add_right _ _)
  have hdata : (graphSlots V G τ (fieldList G r c q' β') (fieldTransport β β' P)).map
      (slotData (fieldTransport β β' P)) =
      bulk ++ (List.ofFn (fun b : Fin k => ((q' b : ℤ),
        some ((compositeDegree n (c b).1 (c b).2.1.length - (q' b : ℤ)), r.length + (b : ℕ)))) ++
          rest) := by
    simp only [graphSlots, List.map_append, List.map_map, List.append_assoc]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun v _ => rfl)
      (congrArg₂ (· ++ ·) ?_ ?_)
    · refine List.ext_getElem (by simp [hk']) fun i h₁ h₂ => ?_
      have hi : i < boundaryCount G (fieldList G r c q' β') := by simpa using h₁
      simp only [List.getElem_map, List.getElem_finRange, comp_apply, List.getElem_ofFn]
      have hp := get_boundaryPositions_fieldList β' ⟨i, hi⟩
      have hget := get_fieldList_of_eq β' ⟨i, hk' ▸ hi⟩ hp
      simp only [slotData, slotDegree, slotPosition, parameterDegree, Option.map_some, Fin.cast_mk,
        hget, hp]
      rfl
    · rw [insertionList_relabel (boundaryPositions_fieldList β β') (block_fieldList_eq β β'),
        List.filter_map, List.map_map]
      simp only [rest]
      refine Eq.trans ?_ (List.map_congr_left fun h _ => ?_)
        (b := ((insertionList V G τ (fieldList G r c q β)).filter (HalfEdge.hasFactor P)).map
          fun h => slotData (fieldTransport β β' P) (slotTransport V
            (boundaryPositions_fieldList β β') (block_fieldList_eq β β') τ (Sum.inr h)))
      · refine congrArg₂ List.map rfl (List.filter_congr fun h _ => ?_)
        simp only [comp_apply, HalfEdge.hasFactor, fieldTransport, graphTransport_apply,
          field_relabel]
        rcases P h with h₁ | a <;> rfl
      · refine (slotData_relabel _ _ (P := P) (Sum.inr h) (fun g _ => graphTransport_apply _ _ P g)
          fun a ha => ?_).trans ?_
        · have hPa : P h = Sum.inr a := by
            rcases hPh : P h with h₁ | a' <;> simp [slotPosition, hPh] at ha
            rw [ha]
          rw [get_fieldList_of_lt β β' rfl (hpos h a hPa)]
        · rcases hPh : P h with h₁ | a <;> simp [slotData, slotPosition, hPh]
  rw [graphSign, actionOrder_graphTransport, hsgn, hdata, hk',
    dataSign_blocks _ bulk rest (fun d hd => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hd; rfl) q'
      (fun b => compositeDegree n (c b).1 (c b).2.1.length - (q' b : ℤ))
      (fun b => r.length + (b : ℕ)) (fun a b hab => Nat.add_le_add_left hab _) hitems,
    hR, parameterFieldExponent_eq, ← Int.negOnePow_add, ← Int.negOnePow_add]
  congr 1
  simp only [Finset.sum_sub_distrib, a₀, T, d, dim]
  ring

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

/-- **The integral of a corresponding graph**: a constant of the total degree of the fields times
the sign of their parameters times the integral of the fields in front of the other factors. -/
theorem exists_configurationIntegral_graphTransport
    (hP : IsGraph V G τ (fieldList G r c q β) P) (D : ℕ) :
    ∃ ζ : ℕ → ℂ, ∀ (q' : Fin k → ℕ) (β' : ∀ a, KindForms n N G.aPart ((c a).inDegree (q' a))),
      configurationIntegral oM oN
          (graphIntegrand V G τ (fieldList G r c q' β') (fieldTransport β β' P)) =
        ζ (∑ a, q' a) * (((parameterFieldExponent (n := n) c D q').negOnePow : ℤˣ) : ℤ) *
          configurationIntegral oM oN
            (frontIntegrand (otherForms β P) (q := q') fun a => (β' a).1) := by
  obtain ⟨e, he⟩ := exists_graphSign_fieldTransport β P hP D
  let A : ℕ := ∑ v, V.coeffDegree (τ v)
  refine ⟨fun s => (((e s).negOnePow : ℤˣ) : ℤ) * (-1) ^ (A * s), fun q' β' => ?_⟩
  have hk' := boundaryCount_fieldList (G := G) (r := r) β'
  rw [← configurationIntegral_mul_left]
  refine Eq.trans ?_ (configurationIntegral_cast oM oN (m := k + 0) hk' _)
  refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
  set y₁ : Fin (k + 0) → N := y ∘ Fin.cast hk'.symm
  set L := configurationCast n K hk'
  let B : List (HomForm (ConfigurationVector n K (k + 0))) := List.ofFn fun a : Fin k =>
    ⟨q' a, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q' a)]→L[ℝ] ℝ from
      (β' a).1 (y₁ (Fin.castAdd 0 a))).compContinuousLinearMap
        ((ContinuousLinearMap.proj (Fin.castAdd 0 a)).comp (ContinuousLinearMap.snd ℝ _ _))⟩
  let A' : List (HomForm (ConfigurationVector n K (k + 0))) :=
    ((List.finRange K).map fun v => Sum.inl (Sum.inl v)).map fun s =>
      (slotHom P x (y₁ ∘ Fin.cast (boundaryCount_fieldList β)) s).comp
        (configurationCast n K (boundaryCount_fieldList β).symm)
  let C' : List (HomForm (ConfigurationVector n K (k + 0))) :=
    (((insertionList V G τ (fieldList G r c q β)).filter (HalfEdge.hasFactor P)).map
      Sum.inr).map fun s =>
        (slotHom P x (y₁ ∘ Fin.cast (boundaryCount_fieldList β)) s).comp
          (configurationCast n K (boundaryCount_fieldList β).symm)
  have hslots : (graphSlots V G τ (fieldList G r c q' β') (fieldTransport β β' P)).map
      (slotHom (fieldTransport β β' P) x y) = (A' ++ (B ++ C')).map (·.comp L) := by
    simp only [graphSlots, List.map_append, List.map_map, List.append_assoc, A', C', B]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun v _ => rfl)
      (congrArg₂ (· ++ ·) ?_ ?_)
    · refine List.ext_getElem (by simp [hk']) fun i h₁ h₂ => ?_
      have hi : i < boundaryCount G (fieldList G r c q' β') := by simpa using h₁
      simp only [List.getElem_map, List.getElem_finRange, comp_apply, List.getElem_ofFn,
        Fin.cast_mk]
      refine (slotHom_boundary _ x y _).trans ?_
      have hget := get_fieldList_of_eq β' ⟨i, hk' ▸ hi⟩
        (get_boundaryPositions_fieldList β' ⟨i, hi⟩)
      simp only [boundaryForm]
      rw [hget]
      rfl
    · rw [insertionList_relabel (boundaryPositions_fieldList β β') (block_fieldList_eq β β'),
        List.filter_map, List.map_map]
      refine Eq.trans ?_ (List.map_congr_left fun h _ => ?_)
        (b := ((insertionList V G τ (fieldList G r c q β)).filter (HalfEdge.hasFactor P)).map
          fun h => slotHom (fieldTransport β β' P) x y (slotTransport V
            (boundaryPositions_fieldList β β') (block_fieldList_eq β β') τ (Sum.inr h)))
      · refine congrArg₂ List.map rfl (List.filter_congr fun h _ => ?_)
        simp only [comp_apply, HalfEdge.hasFactor, fieldTransport, graphTransport_apply,
          field_relabel]
        rcases P h with h₁ | a <;> rfl
      · refine (slotHom_relabel _ _ (block_eq_none_of_isGraph hP) (Sum.inr h)
          (fun g _ => graphTransport_apply _ _ P g) (fun a ha => ?_) x y).trans ?_
        · have hPa : P h = Sum.inr a := by
            rcases hPh : P h with h₁ | a' <;> simp [slotPosition, hPh] at ha
            rw [ha]
          have hb := block_fieldList β a
          rw [block_eq_none_of_isGraph hP h a hPa] at hb
          exact get_fieldList_of_lt β β' rfl (by simpa using hb)
        · rfl
  have hA : degreeSum A' = A := by
    simp only [A', List.map_map, A]
    exact (degreeSum_map_mk (List.finRange K) (fun v => V.coeffDegree (τ v)) _).trans
      (by rw [← List.ofFn_eq_map, List.sum_ofFn])
  have hB : degreeSum B = ∑ a, q' a := by
    simp only [B, List.ofFn_eq_map]
    exact (degreeSum_map_mk (List.finRange k) q' _).trans
      (by rw [← List.ofFn_eq_map, List.sum_ofFn])
  rw [graphIntegrand_eq_graphSign _ ((isGraph_fieldTransport β β' P).2 hP), he, hslots,
    wedgeValue_map_comp, wedgeValue_congr_cast _ (show K * (n + 1) + (k + 0) * n =
        K * (n + 1) + boundaryCount G (fieldList G r c q' β') * n by simp [hk']),
    wedgeValue_move_block, hA, hB, Int.negOnePow_add, Units.val_mul, Int.cast_mul]
  simp only [frontIntegrand, otherForms, otherSlots, List.map_append, Nat.cast_sum,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, A', B, C', y₁]
  ring_nf
  rfl

end QuantisationTheory.BVBFV

end
