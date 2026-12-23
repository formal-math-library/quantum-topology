/-
A residual variable replaced by one whose form has one degree more.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdgeProduct
import Canon.Lemmas.FieldTheoryResults.BVBFV.LeafDifferential
import Canon.Lemmas.FieldTheoryResults.BVBFV.ProbeDifferential

/-!
# A shifted leaf

When the residual variable at one position of a list is exchanged for one of the same component
and side whose form has one degree more, the graphs stay and in their integrands the factor at the
leaf is exchanged, at the cost of a sign that does not depend on the new variable.  If several
such variables carry forms adding up to the signed differential of the old one, their integrands
add up to the term of the differential at the leaf.

## Main definitions

* `QuantisationTheory.BVBFV.IsShiftedLeaf`: such a variable.
* `QuantisationTheory.BVBFV.shiftedIntegrand`: a graph with the form of the new variable at the leaf.
* `QuantisationTheory.BVBFV.CarriesDifferentialSum`: variables that share out the differential.

## Main results

* `QuantisationTheory.BVBFV.graphWeight_set_shifted`
* `QuantisationTheory.BVBFV.sum_graphWeight_set_shifted`

This file contains lemmas and auxiliary definitions only.
-/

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
  {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
  {a : Fin l.length} {z : (G.variables ι).Point}

/-- The variable `z` is residual, of the component and side of the one at `a`, with a form of one
degree more and a coordinate of one degree less. -/
def IsShiftedLeaf (a : Fin l.length) (z : (G.variables ι).Point) : Prop :=
  (∃ b j r r', (l.get a).1 = Sum.inl (b, j, r) ∧ z.1 = Sum.inl (b, j, r')) ∧
    variableFormDegree G z.1 = variableFormDegree G (l.get a).1 + 1 ∧
    (G.variables ι).degree z.1 = (G.variables ι).degree (l.get a).1 - 1

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Both variables are residual. -/
theorem IsShiftedLeaf.block (h : IsShiftedLeaf a z) :
    CompositeIndex.block? z.1 = CompositeIndex.block? (l.get a).1 ∧
      CompositeIndex.block? z.1 = none := by
  obtain ⟨b, j, r, r', h₁, h₂⟩ := h.1
  exact ⟨by rw [h₁, h₂]; rfl, by rw [h₂]; rfl⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The graphs of the two lists agree. -/
theorem IsShiftedLeaf.isGraph_iff (h : IsShiftedLeaf a z)
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    IsGraph V G τ (l.set a.1 z) (graphTransport V (boundaryPositions_setPositions h.block.1)
      (block_setPositions h.block.1) τ P) ↔ IsGraph V G τ l P := by
  refine isGraph_graphTransport_of_canBeLeaf _ _ (fun u c => ?_) P
  simp only [HalfEdge.CanBeLeaf, field_relabel, get_setPositions]
  split
  next hc =>
    obtain ⟨b, j, r, r', hl, hz⟩ := h.1
    rw [hc, hl, hz]
    constructor <;> rintro ⟨i, t, ⟨hf, e⟩ | ⟨hf, e⟩⟩ <;> cases e
    · exact ⟨j, r, Or.inl ⟨hf, rfl⟩⟩
    · exact ⟨j, r, Or.inr ⟨hf, rfl⟩⟩
    · exact ⟨j, r', Or.inl ⟨hf, rfl⟩⟩
    · exact ⟨j, r', Or.inr ⟨hf, rfl⟩⟩
  next => rfl

/-- The form of the shifted variable at a leaf, in one degree more than that of the old one. -/
def shiftedForm (h : IsShiftedLeaf a z) (g : HalfEdge V G τ l) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N) :
    ConfigurationVector n k (boundaryCount G l)
      [⋀^Fin (variableFormDegree G (l.get a).1 + 1)]→L[ℝ] ℝ :=
  (castDegree ((residualForm_degree (G := G) (l := [z]) (a := 0) h.block.2
      (g.point x y)).trans h.2.1)
    (residualForm (G := G) (l := [z]) 0 (g.point x y)).2).compContinuousLinearMap (g.pointDeriv y)

/-- The integrand of a graph with the factor at the slot `i` of a leaf at `a` exchanged for the
form of the shifted variable, with the sign of the exchange. -/
def shiftedIntegrand (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (i : Fin (graphSlots V G τ l P).length) (h : IsShiftedLeaf a z) (g : HalfEdge V G τ l)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) : ℂ :=
  (((graphSign P * ((configurationDimension n k (boundaryCount G l) : ℤ) +
      (G.variables ι).listDegree l +
      (((graphSlots V G τ l P).take i).map fun s => (slotDegree P s : ℤ)).sum -
      (G.variables ι).degree (l.get a).1).negOnePow : ℤˣ) : ℤ) : ℂ) *
    (wedgeValue (((graphSlots V G τ l P).map (slotHom P x y)).set i
      ⟨variableFormDegree G (l.get a).1 + 1, shiftedForm h g x y⟩) w : ℂ)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The integrand with a shifted leaf.** -/
theorem graphIntegrand_set_shifted {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) {i : Fin (graphSlots V G τ l P).length} {g : HalfEdge V G τ l}
    (hi : (graphSlots V G τ l P).get i = Sum.inr g) (ha : P g = Sum.inr a)
    (h : IsShiftedLeaf a z) (x : Fin k → M) (y : Fin (boundaryCount G (l.set a.1 z)) → N)
    (w : Fin (k * (n + 1) + boundaryCount G (l.set a.1 z) * n) →
      ConfigurationVector n k (boundaryCount G (l.set a.1 z))) :
    ((((G.variables ι).listDegree (l.take a.1)).negOnePow : ℤ) : ℂ) *
        graphIntegrand V G τ (l.set a.1 z)
          (graphTransport V (boundaryPositions_setPositions h.block.1)
            (block_setPositions h.block.1) τ P) x y w =
      shiftedIntegrand P i h g x
        (y ∘ Fin.cast (boundaryCount_relabel (boundaryPositions_setPositions h.block.1)).symm)
        (configurationCast n k (boundaryCount_relabel (boundaryPositions_setPositions h.block.1)) ∘
          w ∘ Fin.cast (by rw [boundaryCount_relabel (boundaryPositions_setPositions h.block.1)]))
    := by
  set hf := boundaryPositions_setPositions h.block.1
  set hbl := block_setPositions h.block.1
  set P' := graphTransport V hf hbl τ P with hP'def
  set y₀ := y ∘ Fin.cast (boundaryCount_relabel hf).symm
  have hP' : IsGraph V G τ (l.set a.1 z) P' := (h.isGraph_iff P).mpr hP
  have hnone := block_eq_none_of_isGraph hP g a ha
  set s : GraphSlot V G τ l := Sum.inr g
  set pre := (graphSlots V G τ l P).take i.1 with hpre
  set post := (graphSlots V G τ l P).drop (i.1 + 1) with hpost
  have hsplit : graphSlots V G τ l P = pre ++ s :: post := by
    rw [← hi, hpre, hpost, List.get_eq_getElem, ← List.drop_eq_getElem_cons i.2,
      List.take_append_drop]
  have hsa : slotPosition P s = some a := by simp [s, slotPosition, ha]
  -- away from the leaf nothing changes
  have hne : ∀ u ∈ pre ++ post, ∀ c, slotPosition P u = some c → c ≠ a := by
    rintro u hu c hc rfl
    have hnd := nodup_slotPositions hP
    rw [hsplit] at hnd
    have h₂ : ((pre ++ s :: post).filterMap (slotPosition P)).Perm
        (c :: (pre ++ post).filterMap (slotPosition P)) :=
      (List.perm_middle.filterMap _).trans (by simp [hsa])
    exact (List.nodup_cons.1 (h₂.nodup_iff.1 hnd)).1 (List.mem_filterMap.2 ⟨u, hu, hc⟩)
  have hkeep : ∀ u ∈ pre ++ post, ∀ c, slotPosition P u = some c →
      (l.set a.1 z).get (setPositions l a.1 z c) = l.get c := fun u hu c hc => by
    rw [get_setPositions, if_neg (hne u hu c hc)]
  have hget : (l.set a.1 z).get (setPositions l a.1 z a) = z := by
    rw [get_setPositions, if_pos rfl]
  have hleaf : P' (relabel V hf hbl τ g) = Sum.inr (setPositions l a.1 z a) :=
    (graphTransport_apply hf hbl P g).trans (by rw [ha]; rfl)
  -- the data at the slots
  have hdata : ((graphSlots V G τ (l.set a.1 z) P').map (slotData P')) =
      pre.map (slotData P) ++
        ((variableFormDegree G (l.get a).1 : ℤ) + 1,
          some ((G.variables ι).degree (l.get a).1 - 1, a.1)) :: post.map (slotData P) := by
    rw [graphSlots_graphTransport hf hbl, hsplit, List.map_map, List.map_append, List.map_cons]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun u hu => ?_)
      (congrArg₂ List.cons ?_ (List.map_congr_left fun u hu => ?_))
    · exact slotData_relabel hf hbl u (fun h' _ => graphTransport_apply hf hbl P h')
        fun c hc => congrArg Sigma.fst (hkeep u (List.mem_append_left _ hu) c hc)
    · rw [Function.comp_apply,
        show slotTransport V hf hbl τ s = Sum.inr (relabel V hf hbl τ g) from rfl]
      simp only [slotData, slotDegree, slotPosition, hleaf, insertionDegree, Option.map_some,
        parameterDegree, hget, h.2.1, h.2.2]
      refine Prod.ext (by push_cast; rfl) (congrArg some (Prod.ext rfl ?_))
      simp [setPositions]
    · exact slotData_relabel hf hbl u (fun h' _ => graphTransport_apply hf hbl P h')
        fun c hc => congrArg Sigma.fst (hkeep u (List.mem_append_right _ hu) c hc)
  have hdata₀ : slotData P s =
      ((variableFormDegree G (l.get a).1 : ℤ), some ((G.variables ι).degree (l.get a).1, a.1)) := by
    simp [s, slotData, slotDegree, slotPosition, ha, insertionDegree, parameterDegree]
  have hsign : graphSign P' = graphSign P *
      ((((pre.map (slotData P)).map Prod.fst).sum + (G.variables ι).listDegree l -
          (G.variables ι).degree (l.get a).1 +
          (configurationDimension n k (boundaryCount G l) : ℤ) +
            (G.variables ι).listDegree (l.take a.1)).negOnePow) := by
    rw [graphSign, graphSign, actionOrder_graphTransport hf hbl, hdata,
      boundaryCount_relabel hf, hsplit, List.map_append, List.map_cons, hdata₀,
      dataSign_raise _ _ _ _ _ a.1 ?_]
    · have htot := degreeTotal_dataItems_graphSlots hP
      have hlt := degreeTotal_filter_lt hP a.1
      rw [hsplit, List.map_append, List.map_cons, hdata₀, dataItems_append, dataItems_cons]
        at htot hlt
      simp only [Option.toList_some, List.singleton_append, degreeTotal_append,
        List.filter_append, List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true,
        if_false] at htot hlt
      rw [mul_assoc (sortingSign _), mul_comm (dataSign _ _) (Int.negOnePow _)]
      congr 3
      simp only [dataItems_append, List.filter_append, degreeTotal_append]
      simp only [degreeTotal, List.map_cons, List.sum_cons] at htot hlt ⊢
      linarith
    · intro p hp
      obtain ⟨d, hd, hdp⟩ := List.mem_filterMap.mp hp
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hdp
      exact fun e => hne u (List.mem_append_left _ hu) c hc (Fin.ext e)
  -- the factors at the slots
  have hone : slotHom P' x y (slotTransport V hf hbl τ s) =
      HomForm.comp ⟨variableFormDegree G (l.get a).1 + 1, shiftedForm h g x y₀⟩
        (configurationCast n k (boundaryCount_relabel hf)) := by
    rw [show slotTransport V hf hbl τ s = Sum.inr (relabel V hf hbl τ g) from rfl,
      slotHom_leaf hleaf ((hbl a).trans hnone), residualForm_congr (l := [z]) (a := 0) hget,
      point_relabel hf hbl, pointDeriv_relabel hf hbl]
    refine (mk_castDegree_comp (residualForm (G := G) (l := [z]) 0 (g.point x y₀))
      ((residualForm_degree (G := G) (l := [z]) (a := 0) h.block.2 _).trans h.2.1) _).symm.trans ?_
    rfl
  have hform : (graphSlots V G τ (l.set a.1 z) P').map (slotHom P' x y) =
      (pre.map (slotHom P x y₀) ++
        ⟨variableFormDegree G (l.get a).1 + 1, shiftedForm h g x y₀⟩ ::
          post.map (slotHom P x y₀)).map
        (·.comp (configurationCast n k (boundaryCount_relabel hf))) := by
    rw [graphSlots_graphTransport hf hbl, hsplit, List.map_map, List.map_append, List.map_cons,
      List.map_append, List.map_cons, List.map_map, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun u hu => ?_)
      (congrArg₂ List.cons hone (List.map_congr_left fun u hu => ?_))
    · exact slotHom_relabel hf hbl (block_eq_none_of_isGraph hP) u
        (fun h' _ => graphTransport_apply hf hbl P h') (hkeep u (List.mem_append_left _ hu)) x y
    · exact slotHom_relabel hf hbl (block_eq_none_of_isGraph hP) u
        (fun h' _ => graphTransport_apply hf hbl P h') (hkeep u (List.mem_append_right _ hu)) x y
  have hlist : ∀ T : HomForm (ConfigurationVector n k (boundaryCount G l)),
      ((graphSlots V G τ l P).map (slotHom P x y₀)).set i.1 T =
        pre.map (slotHom P x y₀) ++ T :: post.map (slotHom P x y₀) := fun T => by
    refine (congrArg (fun u => (List.map (slotHom P x y₀) u).set i.1 T) hsplit).trans ?_
    rw [List.map_append, List.map_cons, List.set_append, if_neg (by simp [pre]), List.length_map,
      show i.1 - pre.length = 0 by simp [pre], List.set_cons_zero]
  rw [graphIntegrand_eq_graphSign P' hP', hsign, hform, wedgeValue_map_comp,
    wedgeValue_congr_cast _ (show k * (n + 1) + boundaryCount G l * n =
      k * (n + 1) + boundaryCount G (l.set a.1 z) * n by rw [boundaryCount_relabel hf]),
    shiftedIntegrand, hlist, ← mul_assoc]
  refine congrArg₂ (· * ·) ?_ rfl
  rw [← Int.cast_mul]
  norm_cast
  rw [mul_left_comm, ← Int.negOnePow_add]
  congr 1
  rw [Int.negOnePow_eq_iff, List.map_map]
  refine ⟨(G.variables ι).listDegree (l.take a.1), ?_⟩
  simp only [pre, slotData, Function.comp_def]
  ring

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

/-- **The weight with a shifted leaf**, and the integrability it comes with. -/
theorem graphWeight_set_shifted {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) {i : Fin (graphSlots V G τ l P).length} {g : HalfEdge V G τ l}
    (hi : (graphSlots V G τ l P).get i = Sum.inr g) (ha : P g = Sum.inr a)
    (h : IsShiftedLeaf a z) :
    hbarMonomial ((((-1 * (G.variables ι).listDegree (l.take a.1)).negOnePow : ℤ) : ℂ)) 0 *
        graphWeight V G oM oN τ (l.set a.1 z)
          (graphTransport V (boundaryPositions_setPositions h.block.1)
            (block_setPositions h.block.1) τ P) =
      hbarMonomial (graphConstant P * configurationIntegral oM oN (shiftedIntegrand P i h g))
        (graphExponent P) ∧
    (FeynmanStateConverges V G oM oN →
      IsConfigurationIntegrable oM oN (shiftedIntegrand P i h g)) := by
  set hf := boundaryPositions_setPositions h.block.1
  set hbl := block_setPositions h.block.1
  set u := ((G.variables ι).listDegree (l.take a.1)).negOnePow
  have heq := funext fun x => funext fun y => funext fun w =>
    graphIntegrand_set_shifted hP hi ha h x y w
  refine ⟨?_, fun hconv => ?_⟩
  · have hval := BVBFV.configurationIntegral_mul_left oM oN ((u : ℤ) : ℂ)
      (graphIntegrand V G τ (l.set a.1 z) (graphTransport V hf hbl τ P))
    rw [heq, configurationIntegral_cast oM oN (boundaryCount_relabel hf)] at hval
    obtain ⟨hprod, hsum⟩ := prod_blockConstant_relabel hf hbl
    rw [graphWeight_eq, hbarMonomial_mul, hval, neg_one_mul, Int.negOnePow_neg, zero_add,
      graphConstant, graphConstant, graphExponent, graphExponent,
      edgeCount_graphTransport hf hbl, hprod, hsum]
    congr 1
    ring
  · have hint := hconv k τ _ _ ((h.isGraph_iff P).mpr hP)
    have hmul := hint.const_mul ((u : ℤ) : ℂ)
    rwa [heq, isConfigurationIntegrable_cast oM oN (boundaryCount_relabel hf)] at hmul

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The variables `zs` **share out the differential** at `a`: there are none for a composite
field, and for a residual one they are shifted leaves whose forms add up to the differential of
its form times the sign of its parameter. -/
def CarriesDifferentialSum (a : Fin l.length) (zs : List (G.variables ι).Point) : Prop :=
  (CompositeIndex.block? (l.get a).1 ≠ none → zs = []) ∧
    (CompositeIndex.block? (l.get a).1 = none →
      (∀ z ∈ zs, IsShiftedLeaf a z) ∧
      ∀ (x : M) (v : Fin (variableFormDegree G (l.get a).1 + 1) → EuclideanSpace ℝ (Fin (n + 1))),
        (zs.map fun z => wedgeValue [residualForm (G := G) (l := [z]) 0 x] v).sum =
          ((((G.variables ι).degree (l.get a).1).negOnePow : ℤ) : ℝ) *
            (show EuclideanSpace ℝ (Fin (n + 1))
                [⋀^Fin (variableFormDegree G (l.get a).1 + 1)]→L[ℝ] ℝ from
              Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm (G := G) a) x) v)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- A shifted form evaluated on vectors. -/
theorem shiftedForm_apply (h : IsShiftedLeaf a z) (g : HalfEdge V G τ l) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N)
    (v : Fin (variableFormDegree G (l.get a).1 + 1) →
      ConfigurationVector n k (boundaryCount G l)) :
    shiftedForm h g x y v =
      wedgeValue [residualForm (G := G) (l := [z]) 0 (g.point x y)] (g.pointDeriv y ∘ v) := by
  have key : ∀ (b : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) {q : ℕ} (hq : b.1 = q)
      (u : Fin q → EuclideanSpace ℝ (Fin (n + 1))), castDegree hq b.2 u = wedgeValue [b] u := by
    rintro ⟨d, b⟩ q rfl u
    exact (wedgeValue_singleton_apply b u).symm
  exact key _ _ _

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- **Shifted leaves that share out the differential** give the term of the differential. -/
theorem sum_shiftedIntegrand {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    {i : Fin (graphSlots V G τ l P).length} {g : HalfEdge V G τ l}
    (hi : (graphSlots V G τ l P).get i = Sum.inr g) (ha : P g = Sum.inr a)
    (hb : CompositeIndex.block? (l.get a).1 = none) {zs : List (G.variables ι).Point}
    (hzs : CarriesDifferentialSum a zs) (hz : ∀ j : Fin zs.length, IsShiftedLeaf a (zs.get j))
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) :
    ∑ j, shiftedIntegrand P i (hz j) g x y w = differentialTerm P i x y w := by
  have hforms : ∑ j, shiftedForm (hz j) g x y =
      ((((G.variables ι).degree (l.get a).1).negOnePow : ℤ) : ℝ) •
        (show EuclideanSpace ℝ (Fin (n + 1))
            [⋀^Fin (variableFormDegree G (l.get a).1 + 1)]→L[ℝ] ℝ from
          Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm (G := G) a)
            (g.point x y)).compContinuousLinearMap (g.pointDeriv y) := by
    ext v
    rw [ContinuousAlternatingMap.sum_apply]
    simp only [shiftedForm_apply]
    have h := (hzs.2 hb).2 (g.point x y) (g.pointDeriv y ∘ v)
    rw [← List.ofFn_get zs, List.map_ofFn, List.sum_ofFn] at h
    exact h
  have hd : slotDifferentialHom P x y ((graphSlots V G τ l P).get i) =
      ⟨variableFormDegree G (l.get a).1 + 1,
        (show EuclideanSpace ℝ (Fin (n + 1))
            [⋀^Fin (variableFormDegree G (l.get a).1 + 1)]→L[ℝ] ℝ from
          Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm (G := G) a)
            (g.point x y)).compContinuousLinearMap (g.pointDeriv y)⟩ := by
    rw [hi]
    show (⟨insertionDegree (P g) + 1, insertionDifferentialAt x y g (P g)⟩ : HomForm _) = _
    rw [ha]
    rfl
  obtain ⟨pre, post, hlist⟩ : ∃ pre post, ∀ T : HomForm (ConfigurationVector n k (boundaryCount G l)),
      ((graphSlots V G τ l P).map (slotHom P x y)).set i T = pre ++ T :: post :=
    ⟨_, _, fun T => List.set_eq_take_append_cons_drop.trans (if_pos (by simp))⟩
  simp only [shiftedIntegrand, hlist, ← Finset.mul_sum, ← Complex.ofReal_sum, ← wedgeValue_sum,
    hforms, wedgeValue_smul, differentialTerm, hd]
  push_cast
  rw [← mul_assoc]
  refine congrArg (· * _) ?_
  norm_cast
  rw [mul_assoc, ← Int.negOnePow_add]
  congr 2
  ring

/-- **The weights with shifted leaves that share out the differential** add up to the integral of
its term. -/
theorem sum_graphWeight_set_shifted (hconv : FeynmanStateConverges V G oM oN)
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P)
    {i : Fin (graphSlots V G τ l P).length} {g : HalfEdge V G τ l}
    (hi : (graphSlots V G τ l P).get i = Sum.inr g) (ha : P g = Sum.inr a)
    {zs : List (G.variables ι).Point} (hzs : CarriesDifferentialSum a zs)
    (hz : ∀ j : Fin zs.length, IsShiftedLeaf a (zs.get j)) :
    hbarMonomial ((((-1 * (G.variables ι).listDegree (l.take a.1)).negOnePow : ℤ) : ℂ)) 0 *
        ∑ j, graphWeight V G oM oN τ (l.set a.1 (zs.get j))
          (graphTransport V (boundaryPositions_setPositions (hz j).block.1)
            (block_setPositions (hz j).block.1) τ P) =
      hbarMonomial (graphConstant P * configurationIntegral oM oN (differentialTerm P i))
        (graphExponent P) := by
  have hw := fun j => graphWeight_set_shifted (oM := oM) (oN := oN) hP hi ha (hz j)
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => (hw j).1, ← hbarMonomial_sum,
    ← Finset.mul_sum,
    ← (configurationIntegral_finsetSum Finset.univ _ fun j _ => (hw j).2 hconv).2]
  congr 3
  funext x y w
  exact sum_shiftedIntegrand hi ha (block_eq_none_of_isGraph hP g a ha) hzs hz x y w

end QuantisationTheory.BVBFV
