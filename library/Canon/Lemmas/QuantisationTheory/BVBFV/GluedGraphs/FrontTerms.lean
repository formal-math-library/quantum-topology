/-
The terms of a state on fields of one letter in front of other variables, with their exact signs.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.FrontList
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Fibre
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.GraphFields

/-!
# The terms of a state on fields in front

The coefficient of a state on fields of one letter and other variables, as a sum over the graphs
on zero fields in front: an explicit sign times the integral of the fields with forms not seeing
them.

## Main definitions

* `QuantisationTheory.BVBFV.frontFactors`, `QuantisationTheory.BVBFV.frontExponent`: factors and sign.

## Main results

* `QuantisationTheory.BVBFV.coeff_feynmanState_frontList`

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N) {k : ℕ}

variable {G} (inA : Bool) (i : Fin k → ι) (a : List (G.variables ι).Point)
  (q : Fin k → ℕ) (β : ∀ r, sideForms n N (bif inA then G.aPart else G.aPartᶜ) (q r))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The fields in front do not change the length. -/
theorem length_frontList_eq :
    (frontRef inA i a).length = (frontList G inA i a q β).length := by
  rw [length_frontList, length_frontList]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary vertices stay in place. -/
theorem boundaryPositions_frontList_eq :
    boundaryPositions G (frontList G inA i a q β) = (boundaryPositions G (frontRef inA i a)).map
      (finCongr (length_frontList_eq inA i a q β)) := by
  refine List.map_injective_iff.2 Fin.val_injective ?_
  rw [List.map_map]
  exact (map_val_boundaryPositions_frontList inA i a q β).trans
    (map_val_boundaryPositions_frontList inA i a _ _).symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Behind the fields the variables stay. -/
theorem get_frontList_eq_of_le (p : Fin (frontRef inA i a).length) (hp : k ≤ (p : ℕ)) :
    (frontList G inA i a q β).get (finCongr (length_frontList_eq inA i a q β) p) =
      (frontRef inA i a).get p := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hp
  have hja : j < a.length := by
    have h := p.2
    have hlen := length_frontList (G := G) inA i a (fun _ => 0) 0
    simp only [frontRef] at h hlen
    omega
  rw [get_frontList_behind inA i a q β _ ⟨j, hja⟩ (by simpa using hj),
    get_frontList_behind inA i a _ _ p ⟨j, hja⟩ hj]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The words stay. -/
theorem block_frontList_eq (p : Fin (frontRef inA i a).length) :
    CompositeIndex.block?
        ((frontList G inA i a q β).get (finCongr (length_frontList_eq inA i a q β) p)).1 =
      CompositeIndex.block? ((frontRef inA i a).get p).1 := by
  rcases lt_or_ge (p : ℕ) k with h | h
  · rw [get_frontList_front inA i a q β _ ⟨p, h⟩ rfl, get_frontList_front inA i a _ _ p ⟨p, h⟩ rfl]
    rfl
  · rw [get_frontList_eq_of_le inA i a q β p h]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding boundary vertices in increasing order. -/
theorem finRange_relabel {l l' : List (G.variables ι).Point} {f : Fin l.length → Fin l'.length}
    (hf : boundaryPositions G l' = (boundaryPositions G l).map f) :
    List.finRange (boundaryCount G l') = (List.finRange (boundaryCount G l)).map
      (Fin.cast (boundaryCount_relabel hf).symm) := by
  apply List.ext_getElem <;> simp [boundaryCount_relabel hf]

variable {V} {inA i a} {K : ℕ} {τ : Fin K → V.Monomial}
  (P : HalfEdge V G τ (frontRef inA i a) → HalfEdge V G τ (frontRef inA i a) ⊕
    Fin (frontRef inA i a).length)

/-- The graph on other fields in front that corresponds to a graph on zero fields. -/
abbrev frontTransport (q : Fin k → ℕ)
    (β : ∀ r, sideForms n N (bif inA then G.aPart else G.aPartᶜ) (q r)) :
    (HalfEdge V G τ (frontRef inA i a) →
        HalfEdge V G τ (frontRef inA i a) ⊕ Fin (frontRef inA i a).length) ≃
      (HalfEdge V G τ (frontList G inA i a q β) →
        HalfEdge V G τ (frontList G inA i a q β) ⊕ Fin (frontList G inA i a q β).length) :=
  graphTransport V (boundaryPositions_frontList_eq inA i a q β) (block_frontList_eq inA i a q β) τ

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Graphs correspond to graphs. -/
theorem isGraph_frontTransport :
    IsGraph V G τ (frontList G inA i a q β) (frontTransport q β P) ↔
      IsGraph V G τ (frontRef inA i a) P := by
  refine isGraph_graphTransport _ _ (fun p j => ?_) P
  rcases lt_or_ge (p : ℕ) k with h | h
  · rw [get_frontList_front inA i a q β _ ⟨p, h⟩ rfl, get_frontList_front inA i a _ _ p ⟨p, h⟩ rfl]
    simp
  · rw [get_frontList_eq_of_le inA i a q β p h]

/-- The factors of a graph other than the fields in front. -/
def frontFactors (x : Fin K → M) (y : Fin (k + boundaryCount G a) → N) :
    List (HomForm (ConfigurationVector n K (k + boundaryCount G a))) :=
  (frontRest V G τ (frontRef inA i a) k P).map fun z =>
    (slotHom P x (y ∘ Fin.cast (boundaryCount_frontList inA i a (fun _ => 0) 0)) z).comp
      (configurationCast n K (boundaryCount_frontList inA i a (fun _ => 0) 0).symm)

variable (n) in
/-- The exponent of the sign that the fields in front of degrees `q` cause: `T` is the total degree
of the other parameters, `dim` the dimension of the integral. -/
def frontExponent (inA : Bool) (K : ℕ) (dim T : ℤ) (q : Fin k → ℕ) : ℤ :=
  (if inA then (1 : ℤ) else n - 1) * (k * (K * ((n : ℤ) + 1)) +
      (if inA then (n : ℤ) - 1 else 1) * (k.choose 2)) +
    ((∑ x, ∑ y ∈ Finset.univ.filter (fun y => x < y),
        (q x : ℤ) * (compositeDegree n inA 1 - (q y : ℤ))) +
      (∑ x, (q x : ℤ)) * T + dim * ∑ x, (compositeDegree n inA 1 - (q x : ℤ)))

/-- The sign of a graph on fields in front of degrees `q`. -/
def frontSign (q : Fin k → ℕ) : ℤˣ :=
  (frontExponent n inA K (configurationDimension n K (k + boundaryCount G a))
      (degreeTotal (dataItems ((frontRest V G τ (frontRef inA i a) k P).map (slotData P))))
      q).negOnePow * frontRestSign k P


omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The rest of the slots of a graph on other fields in front. -/
theorem frontRest_frontTransport :
    frontRest V G τ (frontList G inA i a q β) k (frontTransport q β P) =
      (frontRest V G τ (frontRef inA i a) k P).map (slotTransport V
        (boundaryPositions_frontList_eq inA i a q β) (block_frontList_eq inA i a q β) τ) := by
  simp only [frontRest, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (List.map_congr_left fun v _ => rfl) ?_) ?_
  · rw [finRange_relabel (boundaryPositions_frontList_eq inA i a q β), List.filter_map,
      List.map_map]
    exact congrArg₂ List.map rfl (List.filter_congr fun b _ => rfl)
  · rw [insertionList_relabel (boundaryPositions_frontList_eq inA i a q β)
      (block_frontList_eq inA i a q β), List.filter_map, List.map_map]
    refine congrArg₂ List.map rfl (List.filter_congr fun h _ => ?_)
    simp only [comp_apply, HalfEdge.hasFactor, frontTransport, graphTransport_apply,
      field_relabel]
    rcases P h with h₁ | p <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The items behind the fields in front correspond. -/
theorem frontRestItems_frontTransport :
    frontRestItems V G τ (frontList G inA i a q β) k =
      (frontRestItems V G τ (frontRef inA i a) k).map (slotTransport V
        (boundaryPositions_frontList_eq inA i a q β) (block_frontList_eq inA i a q β) τ) := by
  have hins : ∀ b, boundaryInsertions V G τ (frontList G inA i a q β)
      (Fin.cast (boundaryCount_relabel (boundaryPositions_frontList_eq inA i a q β)).symm b) =
      (boundaryInsertions V G τ (frontRef inA i a) b).map
        (relabel V (boundaryPositions_frontList_eq inA i a q β)
          (block_frontList_eq inA i a q β) τ) := fun b => by
    have hlen := congrArg (fun z => z.2.length) (blockAt_relabel
      (boundaryPositions_frontList_eq inA i a q β) (block_frontList_eq inA i a q β) b)
    simp only [boundaryInsertions, List.map_map]
    rw [show List.finRange (blockAt G (frontList G inA i a q β) (Fin.cast _ b)).2.length =
      (List.finRange (blockAt G (frontRef inA i a) b).2.length).map (Fin.cast hlen.symm) by
        apply List.ext_getElem <;> simp [hlen], List.map_map]
    rfl
  simp only [frontRestItems, List.map_append, List.map_flatMap,
    finRange_relabel (boundaryPositions_frontList_eq inA i a q β), List.filter_map,
    List.flatMap_map, hins, List.map_map, List.map_cons]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
  · refine List.flatMap_congr fun v _ => ?_
    simp only [bulkInsertions, List.map_map]
    rfl
  · exact congrArg₂ List.flatMap rfl (List.filter_congr fun b _ => rfl)
  · exact congrArg₂ List.flatMap rfl (List.filter_congr fun b _ => rfl)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The data behind the fields in front do not see these fields. -/
theorem slotData_frontTransport (hP : IsGraph V G τ (frontRef inA i a) P) :
    (frontRest V G τ (frontList G inA i a q β) k (frontTransport q β P)).map
        (slotData (frontTransport q β P)) =
      (frontRest V G τ (frontRef inA i a) k P).map (slotData P) := by
  rw [frontRest_frontTransport, List.map_map]
  refine List.map_congr_left fun z hz => ?_
  refine (slotData_relabel _ _ (P := P) z (fun g _ => graphTransport_apply _ _ P g)
    fun p hp => ?_).trans ?_
  · exact congrArg (fun z => z.1) (get_frontList_eq_of_le inA i a q β p
      ((isFront_frontList inA i a _ _).le_position hP hz hp))
  · simp [slotData]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The sign behind the fields in front does not see these fields. -/
theorem frontRestSign_frontTransport (hP : IsGraph V G τ (frontRef inA i a) P) :
    frontRestSign k (frontTransport q β P) = frontRestSign k P := by
  have hrank : ∀ h, HalfEdge.rank (frontTransport q β P)
      (relabel V (boundaryPositions_frontList_eq inA i a q β)
        (block_frontList_eq inA i a q β) τ h) =
        HalfEdge.rank P h := fun h => by
    simp only [HalfEdge.rank, frontTransport, graphTransport_apply, field_relabel,
      boundaryCount_relabel (boundaryPositions_frontList_eq inA i a q β)]
    rcases P h with h₁ | p <;> rcases h.field with j | j <;>
      simp [position_relabel (boundaryPositions_frontList_eq inA i a q β)
        (block_frontList_eq inA i a q β)]
  unfold frontRestSign
  rw [slotData_frontTransport q β P hP, frontRestItems_frontTransport,
    boundaryCount_relabel (boundaryPositions_frontList_eq inA i a q β)]
  refine congrArg (· * _) (congrArg sortingSign ?_)
  simp only [keyed, List.map_map]
  refine List.map_congr_left fun z _ => Prod.ext ?_ ?_
  · rcases z with (v | b) | h
    · rfl
    · simp only [comp_apply, slotTransport, Sum.map_inl, Sum.map_inr, slotItemDegree,
        blockAt_relabel (boundaryPositions_frontList_eq inA i a q β)
          (block_frontList_eq inA i a q β)]
    · simp only [comp_apply, slotTransport, Sum.map_inr, slotItemDegree, field_relabel]
  · rcases z with (v | b) | h
    · rfl
    · rfl
    · exact hrank h

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

/-- **The integral of a graph on fields in front**, with the exact sign. -/
theorem configurationIntegral_frontTransport (hdeg : ∀ r, G.deg r ≤ n + 1)
    (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)
    (hP : IsGraph V G τ (frontRef inA i a) P) :
    configurationIntegral oM oN
        (graphIntegrand V G τ (frontList G inA i a q β) (frontTransport q β P)) =
      (((frontSign P q : ℤˣ) : ℤ) : ℂ) *
        configurationIntegral oM oN
          (frontIntegrand (frontFactors P) (q := q) fun r => (β r).1) := by
  have hfr := isFront_frontList inA i a q β
  have hk' := boundaryCount_frontList inA i a q β
  rw [← configurationIntegral_mul_left]
  refine Eq.trans ?_ (configurationIntegral_cast oM oN (m := k + boundaryCount G a) hk' _)
  refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
  rw [graphIntegrand_eq_front hfr ((isGraph_frontTransport q β P).2 hP) hdeg x y w]
  have hslot : ∀ r : Fin k, slotDegree (frontTransport q β P) (hfr.slot (τ := τ) r) = q r ∧
      parameterDegree (frontList G inA i a q β)
        (slotPosition (frontTransport q β P) (hfr.slot (τ := τ) r)) =
          compositeDegree n inA 1 - (q r : ℤ) := fun r => by
    have hget := get_frontList_front inA i a q β
      ((boundaryPositions G (frontList G inA i a q β)).get (Fin.castLE hfr.le r)) r
      (get_boundaryPositions_frontList inA i a q β _ r.2)
    constructor
    · exact congrArg (fun z => variableFormDegree G z.1) hget
    · exact congrArg (fun z => (G.variables ι).degree z.1) hget
  simp only [hslot]
  rw [slotData_frontTransport q β P hP, frontRestSign_frontTransport q β P hP,
    show configurationDimension n K (boundaryCount G (frontList G inA i a q β)) =
      configurationDimension n K (k + boundaryCount G a) from congrArg _ hk']
  refine congrArg₂ (fun (u : ℂ) (v : ℝ) => u * (v : ℂ)) rfl ?_
  set y₁ : Fin (k + boundaryCount G a) → N := y ∘ Fin.cast hk'.symm
  set L := configurationCast n K hk'
  let B : List (HomForm (ConfigurationVector n K (k + boundaryCount G a))) := List.ofFn fun r =>
    ⟨q r, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q r)]→L[ℝ] ℝ from
      (β r).1 (y₁ (Fin.castAdd (boundaryCount G a) r))).compContinuousLinearMap
        ((ContinuousLinearMap.proj (Fin.castAdd (boundaryCount G a) r)).comp
          (ContinuousLinearMap.snd ℝ _ _))⟩
  suffices hlist : (List.ofFn fun r => slotHom (frontTransport q β P) x y (hfr.slot r)) ++
      (frontRest V G τ (frontList G inA i a q β) k (frontTransport q β P)).map
        (slotHom (frontTransport q β P) x y) = (B ++ frontFactors P x y₁).map (·.comp L) by
    rw [hlist, wedgeValue_map_comp, wedgeValue_congr_cast _ (show K * (n + 1) +
        (k + boundaryCount G a) * n =
      K * (n + 1) + boundaryCount G (frontList G inA i a q β) * n by simp [hk'])]
    rfl
  simp only [B, List.map_append]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [List.map_ofFn]
    refine List.ofFn_inj.2 (funext fun r => ?_)
    simp only [IsFront.slot, comp_apply]
    refine (slotHom_boundary _ x y _).trans ?_
    refine (congrArg (HomForm.comp · _) ((?_ : ∀ p : Fin (frontList G inA i a q β).length,
      (frontList G inA i a q β).get p = ⟨Sum.inr (inA, ⟨[i r], List.cons_ne_nil _ _⟩, q r), β r⟩ →
        ∀ z, boundaryForm p z = (⟨q r, show EuclideanSpace ℝ (Fin n) [⋀^Fin (q r)]→L[ℝ] ℝ from
          (β r).1 z⟩ : HomForm (EuclideanSpace ℝ (Fin n)))) _
      (get_frontList_front inA i a q β _ r
        (get_boundaryPositions_frontList inA i a q β _ r.2)) _)).trans rfl
    intro p hp z
    simp only [boundaryForm]
    rw [hp]
  · rw [frontRest_frontTransport, frontFactors, List.map_map, List.map_map]
    refine List.map_congr_left fun z hz => ?_
    refine (slotHom_relabel _ _ (block_eq_none_of_isGraph hP) z
      (fun g _ => graphTransport_apply _ _ P g) (fun p hp => ?_) x y).trans ?_
    · exact get_frontList_eq_of_le inA i a q β p
        ((isFront_frontList inA i a _ _).le_position hP hz hp)
    · rfl

variable (V inA i a)

open Classical in
/-- **The coefficient on fields in front**, graph by graph with the exact sign. -/
theorem coeff_feynmanState_frontList (hdeg : ∀ r, G.deg r ≤ n + 1)
    (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N) (K : ℕ)
    (q : Fin k → ℕ) (β : ∀ r, sideForms n N (bif inA then G.aPart else G.aPartᶜ) (q r)) :
    PowerSeries.coeff K (feynmanState V G oM oN (frontList G inA i a q β)) =
      (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
        ∑ P ∈ Finset.univ.filter (IsGraph V G τ (frontRef inA i a)),
          hbarMonomial
            (Complex.I ^ K *
                (∏ b, blockConstant n (blockAt G (frontRef inA i a) b).1
                  (blockAt G (frontRef inA i a) b).2.length) *
                ((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G τ (frontRef inA i a) P *
              (((frontSign P q : ℤˣ) : ℤ) : ℂ) *
              configurationIntegral oM oN
                (frontIntegrand (frontFactors P) (q := q) fun r => (β r).1))
            ((edgeCount V G τ (frontRef inA i a) P : ℤ) - K -
              ∑ b, ((blockAt G (frontRef inA i a) b).2.length : ℤ)) := by
  rw [coeff_feynmanState]
  refine congrArg _ (Finset.sum_congr rfl fun τ _ => (Finset.sum_equiv (frontTransport q β)
    (fun P => ?_) fun P hP => ?_).symm)
  · simp [isGraph_frontTransport (V := V) q β P]
  · obtain ⟨hprod, hlen⟩ := prod_blockConstant_relabel (n := n) (G := G)
      (boundaryPositions_frontList_eq inA i a q β) (block_frontList_eq inA i a q β)
    rw [graphWeight_eq, graphExponent, graphConstant, edgeCount_graphTransport, hprod, hlen,
      configurationIntegral_frontTransport q β P hdeg oM oN (Finset.mem_filter.1 hP).2]
    refine congrArg₂ hbarMonomial ?_ rfl
    ring

end QuantisationTheory.BVBFV
