/-
Variables that may stand in the place of one another.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.StateLinear

/-!
# Replacing a variable by one of its kind

Residual coordinates of one component, side and degree give the same graphs, with the same signs.
So the graphs, integrands and coefficients of a list of variables with one entry replaced by a
variable of its kind are those of the list, with the new form at the slot of that entry.

## Main definitions

* `QuantisationTheory.BVBFV.IsSameKind`: variables that may stand in each other's place.

## Main results

* `QuantisationTheory.BVBFV.graphIntegrand_setKind`, `QuantisationTheory.BVBFV.graphWeight_setKind`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

/-- Two variables are of one kind: they have the same word, component, side and degrees. -/
structure IsSameKind (z z' : (G.variables ι).Point) : Prop where
  /-- They are composite fields with one word, or both residual. -/
  block : CompositeIndex.block? z.1 = CompositeIndex.block? z'.1
  /-- Their parameters have one degree. -/
  degree : (G.variables ι).degree z.1 = (G.variables ι).degree z'.1
  /-- Their forms have one degree. -/
  formDegree : variableFormDegree G z.1 = variableFormDegree G z'.1
  /-- Residual ones have one component and side. -/
  leaf : ∀ b i, (∃ r, z.1 = Sum.inl (b, i, r)) ↔ ∃ r, z'.1 = Sum.inl (b, i, r)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Variables with one index are of one kind. -/
theorem IsSameKind.of_index_eq {z z' : (G.variables ι).Point} (h : z.1 = z'.1) :
    IsSameKind z z' :=
  ⟨by rw [h], by rw [h], by rw [h], fun _ _ => by rw [h]⟩

variable {a : Fin l.length} {z : (G.variables ι).Point} (hi : IsSameKind z (l.get a))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hi in
/-- Replacing a variable by one of its kind keeps the graphs. -/
theorem isGraph_setKind (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    IsGraph V G τ (l.set a.1 z)
      (graphTransport V (boundaryPositions_setPositions (hi.block))
        (block_setPositions (hi.block)) τ P) ↔ IsGraph V G τ l P := by
  refine isGraph_graphTransport_of_canBeLeaf _ _ (fun h c => ?_) P
  simp only [HalfEdge.CanBeLeaf, field_relabel, exists_or, exists_and_left]
  rw [get_setPositions]
  split
  next e => simp only [e, hi.leaf]
  next => rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hi in
/-- The degrees and parameters at the slots stay. -/
theorem slotData_setKind {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (u : GraphSlot V G τ l) :
    slotData (graphTransport V (boundaryPositions_setPositions hi.block)
        (block_setPositions hi.block) τ P)
      (slotTransport V (boundaryPositions_setPositions hi.block)
        (block_setPositions hi.block) τ u) = slotData P u := by
  set hf := boundaryPositions_setPositions hi.block
  set hbl := block_setPositions hi.block
  have hdeg : ∀ c, variableFormDegree G ((l.set a.1 z).get (setPositions l a.1 z c)).1 =
        variableFormDegree G (l.get c).1 ∧
      parameterDegree (l.set a.1 z) (some (setPositions l a.1 z c)) =
        parameterDegree l (some c) := fun c => by
    simp only [parameterDegree, get_setPositions]
    split
    next e => rw [e]; exact ⟨hi.formDegree, hi.degree⟩
    next => exact ⟨rfl, rfl⟩
  rcases u with (v | b) | h
  · rfl
  · have hb := hdeg ((boundaryPositions G l).get b)
    rw [← boundaryPositions_get_relabel hf b] at hb
    exact Prod.ext (congrArg Nat.cast hb.1) (congrArg some (Prod.ext hb.2
      (congrArg Fin.val (boundaryPositions_get_relabel hf b))))
  · cases hPh : P h with
    | inl h' => simp [slotData, slotTransport, slotDegree, slotPosition, insertionDegree,
        graphTransport_apply, hPh]
    | inr c =>
      have hc := hdeg c
      simp only [setPositions, finCongr_apply] at hc
      simp [slotData, slotTransport, slotDegree, slotPosition, insertionDegree,
        graphTransport_apply, hPh, -List.get_eq_getElem, hc.1, hc.2, setPositions]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The integrand on the changed list is the one with the variable put at its slot. -/
theorem graphIntegrand_setKind {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) {s : GraphSlot V G τ l} {pre post : List (GraphSlot V G τ l)}
    (hsplit : graphSlots V G τ l P = pre ++ s :: post) (hs : slotPosition P s = some a)
    (x : Fin k → M) (y : Fin (boundaryCount G (l.set a.1 z)) → N)
    (w : Fin (k * (n + 1) + boundaryCount G (l.set a.1 z) * n) →
      ConfigurationVector n k (boundaryCount G (l.set a.1 z))) :
    graphIntegrand V G τ (l.set a.1 z)
        (graphTransport V (boundaryPositions_setPositions (hi.block))
          (block_setPositions (hi.block)) τ P) x y w =
      entryIntegrand P pre post s z x
        (y ∘ Fin.cast (boundaryCount_relabel
          (boundaryPositions_setPositions (hi.block))).symm)
        (configurationCast n k (boundaryCount_relabel
            (boundaryPositions_setPositions (hi.block))) ∘ w ∘
          Fin.cast (by rw [boundaryCount_relabel
            (boundaryPositions_setPositions (hi.block))])) := by
  set hf := boundaryPositions_setPositions (hi.block)
  set hbl := block_setPositions (hi.block)
  set P' := graphTransport V hf hbl τ P
  set y₀ := y ∘ Fin.cast (boundaryCount_relabel hf).symm with hy₀
  -- the variables at the other slots stay
  have hne : ∀ u ∈ pre ++ post, ∀ c, slotPosition P u = some c →
      (l.set a.1 z).get (setPositions l a.1 z c) = l.get c := by
    intro u hu c hc
    rw [get_setPositions, if_neg]
    intro hca
    subst hca
    have hnd := nodup_slotPositions hP
    rw [hsplit] at hnd
    have hperm : ((pre ++ s :: post).filterMap (slotPosition P)).Perm
        (c :: (pre ++ post).filterMap (slotPosition P)) := by
      refine ((List.perm_middle).filterMap _).trans ?_
      simp [hs]
    exact (List.nodup_cons.mp (hperm.nodup_iff.mp hnd)).1 (List.mem_filterMap.mpr ⟨u, hu, hc⟩)
  have hsign : graphSign P' = graphSign P := by
    rw [graphSign, graphSign, actionOrder_graphTransport hf hbl, graphSlots_graphTransport hf hbl,
      boundaryCount_relabel hf, List.map_map]
    exact congrArg (fun d => _ * dataSign _ d)
      (List.map_congr_left fun u _ => slotData_setKind hi u)
  have hget : (l.set a.1 z).get (setPositions l a.1 z a) = ([z] : List _).get 0 := by
    rw [get_setPositions, if_pos rfl]; rfl
  -- the form at the slot of the variable
  have hone : slotHom P' x y (slotTransport V hf hbl τ s) =
      (slotVariableForm x y₀ z s).comp (configurationCast n k (boundaryCount_relabel hf)) := by
    rcases s with (v | b) | h
    · simp [slotPosition] at hs
    · have hb : (boundaryPositions G l).get b = a := Option.some.inj hs
      rw [show slotTransport V hf hbl τ (Sum.inl (Sum.inr b)) =
        Sum.inl (Sum.inr (Fin.cast (boundaryCount_relabel hf).symm b)) from rfl, slotHom_boundary]
      refine (congrArg (fun c => (boundaryForm c _).comp _)
        ((boundaryPositions_get_relabel hf b).trans (congrArg _ hb))).trans ?_
      rw [boundaryForm_congr (l := [z]) (a := 0) hget]
      rfl
    · have ha : P h = Sum.inr a := by
        cases hPh : P h with
        | inl h' => simp [slotPosition, hPh] at hs
        | inr c => simpa [slotPosition, hPh] using hs
      rw [show slotTransport V hf hbl τ (Sum.inr h) = Sum.inr (relabel V hf hbl τ h) from rfl,
        slotHom_leaf (a := setPositions l a.1 z a)
          ((graphTransport_apply hf hbl P h).trans (by rw [ha]; rfl))
          ((hbl a).trans (block_eq_none_of_isGraph hP h a ha)),
        residualForm_congr (l := [z]) (a := 0) hget, point_relabel hf hbl,
        pointDeriv_relabel hf hbl]
      rfl
  have hform : (graphSlots V G τ (l.set a.1 z) P').map (slotHom P' x y) =
      (pre.map (slotHom P x y₀) ++ slotVariableForm x y₀ z s :: post.map (slotHom P x y₀)).map
        (·.comp (configurationCast n k (boundaryCount_relabel hf))) := by
    rw [graphSlots_graphTransport hf hbl, hsplit, List.map_map, List.map_append, List.map_cons,
      List.map_append, List.map_cons, List.map_map, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun u hu => ?_)
      (congrArg₂ List.cons hone (List.map_congr_left fun u hu => ?_))
    · exact slotHom_relabel hf hbl (block_eq_none_of_isGraph hP) u
        (fun h _ => graphTransport_apply hf hbl P h) (hne u (List.mem_append_left _ hu)) x y
    · exact slotHom_relabel hf hbl (block_eq_none_of_isGraph hP) u
        (fun h _ => graphTransport_apply hf hbl P h) (hne u (List.mem_append_right _ hu)) x y
  rw [graphIntegrand_eq_graphSign P' ((isGraph_setKind hi P).mpr hP), hsign, hform,
    wedgeValue_map_comp, wedgeValue_congr_cast _ (show k * (n + 1) + boundaryCount G l * n =
      k * (n + 1) + boundaryCount G (l.set a.1 z) * n by rw [boundaryCount_relabel hf])]
  rfl

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

include hi in
/-- The weight on the changed list, and the integrability it comes with. -/
theorem graphWeight_setKind {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) {s : GraphSlot V G τ l} {pre post : List (GraphSlot V G τ l)}
    (hsplit : graphSlots V G τ l P = pre ++ s :: post) (hs : slotPosition P s = some a) :
    graphWeight V G oM oN τ (l.set a.1 z)
        (graphTransport V (boundaryPositions_setPositions (hi.block))
          (block_setPositions (hi.block)) τ P) =
      hbarMonomial (graphConstant P *
          configurationIntegral oM oN (entryIntegrand P pre post s z)) (graphExponent P) ∧
    (FeynmanStateConverges V G oM oN →
      IsConfigurationIntegrable oM oN (entryIntegrand P pre post s z)) := by
  set hf := boundaryPositions_setPositions (hi.block)
  set hbl := block_setPositions (hi.block)
  have heq := funext fun x => funext fun y => funext fun w =>
    graphIntegrand_setKind hi hP hsplit hs x y w
  refine ⟨?_, fun hconv => ?_⟩
  · obtain ⟨hprod, hsum⟩ := prod_blockConstant_relabel hf hbl
    rw [graphWeight_eq, heq, configurationIntegral_cast oM oN (boundaryCount_relabel hf),
      graphConstant, graphConstant, graphExponent, graphExponent,
      edgeCount_graphTransport hf hbl, hprod, hsum]
  · have h := hconv k τ _ _ ((isGraph_setKind hi P).mpr hP)
    rwa [heq, isConfigurationIntegrable_cast oM oN (boundaryCount_relabel hf)] at h

omit τ in
open Classical in
/-- The coefficients on the changed list as sums over the graphs of the list. -/
theorem coeff_feynmanState_setKind {a : Fin l.length} {z : (G.variables ι).Point}
    (hi : IsSameKind z (l.get a)) (K : ℕ) :
    PowerSeries.coeff K (feynmanState V G oM oN (l.set a.1 z)) = (K.factorial : ℂ)⁻¹ •
      ∑ τ : Fin K → V.Monomial, ∑ P ∈ Finset.univ.filter (IsGraph V G τ l),
        graphWeight V G oM oN τ (l.set a.1 z)
          (graphTransport V (boundaryPositions_setPositions (hi.block))
            (block_setPositions (hi.block)) τ P) := by
  rw [coeff_feynmanState]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => (Finset.sum_equiv (graphTransport V
    (boundaryPositions_setPositions (hi.block))
    (block_setPositions (hi.block)) τ)
    (fun P => by simp [isGraph_setKind hi P]) fun P _ => rfl).symm

end QuantisationTheory.BVBFV
