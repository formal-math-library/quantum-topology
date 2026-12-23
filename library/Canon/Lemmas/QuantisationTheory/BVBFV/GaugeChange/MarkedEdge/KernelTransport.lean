/-
The collapse with a mark does not see the residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.KernelTransport
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.Kernel
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.BoundaryKernel

/-!
# The kernel with a mark does not see residual data

A collapsing subgraph with a mark only meets boundary variables: on composite boundary fields the
kernel with a mark is that of the data without residual fields, extended by doing nothing on
residual coordinates.

## Main results

* `QuantisationTheory.BVBFV.markedFaceForm_inclusionJoins`: corresponding forms agree.
* `QuantisationTheory.BVBFV.listKernelValue_markedKernel_inclusion`: the kernels agree.
* `QuantisationTheory.BVBFV.collapseField_markedKernel_eq_lift`: **the collapse is the extension
  of that without residual fields.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  (G : GaugeData n P.M P.N) (S : List ((G.boundaryData G.eta).variables ι).Point) {k' : ℕ}
  {τ : Fin (k' + 1) → V.Monomial}
  (Q : HalfEdge V (G.boundaryData G.eta) τ S → Option (HalfEdge V (G.boundaryData G.eta) τ S))

/-- The internal factors with given forms correspond. -/
theorem internalFactorsWith_inclusionJoins
    (η : HalfEdge V G τ (S.map (boundaryInclusion G G.eta)) → Σ r, P.PairForm r)
    (x : Fin (k' + 1) → P.M)
    (y : Fin (boundaryCount G (S.map (boundaryInclusion G G.eta))) → P.N) :
    internalFactorsWith η (inclusionJoins V G S τ Q) x y =
      (internalFactorsWith (η ∘ inclusionInsertion V G S τ) Q x
        (y ∘ Fin.cast (boundaryCount_inclusion G S).symm)).map (inclusionFactor G S) := by
  simp only [internalFactorsWith, vertexFactors, List.map_append, List.map_map,
    finRange_boundaryCount_inclusion, insertionList_inclusion, List.filterMap_map,
    List.map_filterMap]
  refine congrArg₂ (fun a b => a ++ b) (congrArg₂ (fun a b => a ++ b)
    (List.map_congr_left fun v _ => rfl) ((List.map_map ..).trans
      ((List.map_congr_left fun b _ => ?_).trans (List.map_map ..).symm)))
    (List.filterMap_congr fun h _ => ?_)
  · refine Prod.ext ?_ (congrArg some (boundaryPositions_get_inclusion G S b))
    exact (congrArg (fun a => HomForm.comp a
      ((ContinuousLinearMap.proj (Fin.cast (boundaryCount_inclusion G S).symm b)).comp
        (ContinuousLinearMap.snd ℝ (Fin (k' + 1) → EuclideanSpace ℝ (Fin (n + 1)))
          (Fin (boundaryCount G (S.map (boundaryInclusion G G.eta))) →
            EuclideanSpace ℝ (Fin n))))) (boundaryForm_inclusion G S b _)).trans rfl
  · simp only [Function.comp_apply, inclusionJoins_apply, field_inclusionInsertion]
    rcases Q h with _ | u
    · rfl
    · rcases h.field with i | i
      · rcases h with g | g <;> rcases u with g' | g' <;> rfl
      · rfl

/-- The integrands with given forms agree. -/
theorem faceIntegrandWith_inclusionJoins
    (η : HalfEdge V G τ (S.map (boundaryInclusion G G.eta)) → Σ r, P.PairForm r) {r : ℕ} (y : P.N)
    (v : Fin r → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (u : ConfigurationVector n k' (boundaryCount G (S.map (boundaryInclusion G G.eta)))) :
    faceIntegrandWith η (inclusionJoins V G S τ Q) y v t u =
      faceIntegrandWith (η ∘ inclusionInsertion V G S τ) Q y v t
        (configurationCast n k' (boundaryCount_inclusion G S) u) := by
  unfold faceIntegrandWith
  rw [internalFactorsWith_inclusionJoins, List.map_map,
    (collapsePoints_cast (G.boundaryData G.eta) (boundaryCount_inclusion G S) y t u).1,
    (collapsePoints_cast (G.boundaryData G.eta) (boundaryCount_inclusion G S) y t u).2]
  have key := wedgeValue_collapse_cast (G.boundaryData G.eta) (boundaryCount_inclusion G S)
    ((internalFactorsWith (η ∘ inclusionInsertion V G S τ) Q
      (collapsePoints (G.boundaryData G.eta) y t (0, u)).1
      ((collapsePoints (G.boundaryData G.eta) y t (0, u)).2 ∘
        Fin.cast (boundaryCount_inclusion G S).symm)).map Prod.fst)
    y t u v
  simp only [List.map_map] at key
  exact key

/-- The forms of the faces with given forms agree. -/
theorem variedFaceForm_inclusionJoins
    (η : HalfEdge V G τ (S.map (boundaryInclusion G G.eta)) → Σ r, P.PairForm r)
    (oN : Manifold.Orientation (𝓡 n) P.N) (inA : Bool) (r : ℕ) :
    variedFaceForm η (inclusionJoins V G S τ Q) oN inA r =
      variedFaceForm (η ∘ inclusionInsertion V G S τ) Q oN inA r := by
  classical
  funext y
  unfold variedFaceForm
  refine if_congr Iff.rfl (congrArg formOfValues (funext fun v => ?_)) rfl
  refine congrArg₂ (· * ·)
    (congrArg (fun m => relativeSign oN y (k' + m)) (boundaryCount_inclusion G S)) ?_
  simp only [faceIntegrandWith_inclusionJoins]
  exact integral_relativeDomain_cast (boundaryCount_inclusion G S) fun u =>
    Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) fun t =>
      faceIntegrandWith (η ∘ inclusionInsertion V G S τ) Q y v t u

/-- The forms with a mark correspond. -/
theorem markForms_comp_inclusion (lam : P.PairForm q)
    (h : HalfEdge V (G.boundaryData G.eta) τ S) :
    markForms lam (inclusionInsertion V G S τ h) ∘ inclusionInsertion V G S τ =
      markForms lam h := by
  classical
  funext g
  rcases eq_or_ne g h with rfl | hne
  · simp [markForms]
  · simp only [markForms, comp_apply,
      update_of_ne ((inclusionInsertion V G S τ).injective.ne hne), update_of_ne hne]
    rfl

/-- Internal heads correspond. -/
theorem isInternalHead_inclusionJoins (h : HalfEdge V (G.boundaryData G.eta) τ S) :
    isInternalHead (inclusionJoins V G S τ Q) (inclusionInsertion V G S τ h) =
      isInternalHead Q h := by
  simp [isInternalHead, inclusionJoins_apply, field_inclusionInsertion]

/-- The degrees before corresponding edges agree. -/
theorem headDegreeSum_inclusionJoins (h : HalfEdge V (G.boundaryData G.eta) τ S) :
    headDegreeSum (inclusionJoins V G S τ Q) (inclusionInsertion V G S τ h) =
      headDegreeSum Q h := by
  classical
  let φ : GraphSlot V (G.boundaryData G.eta) τ S →
      GraphSlot V G τ (S.map (boundaryInclusion G G.eta)) :=
    Sum.map (Sum.map id (Fin.cast (boundaryCount_inclusion G S).symm))
      (inclusionInsertion V G S τ)
  have hφ : subgraphFactorSlots (inclusionJoins V G S τ Q) = (subgraphFactorSlots Q).map φ := by
    simp only [subgraphFactorSlots, List.map_append, List.map_map,
      finRange_boundaryCount_inclusion, insertionList_inclusion, List.filter_map]
    refine congrArg₂ (· ++ ·) rfl ?_
    rw [show isInternalHead (inclusionJoins V G S τ Q) ∘ inclusionInsertion V G S τ =
      isInternalHead Q from funext (isInternalHead_inclusionJoins G S Q)]
    rfl
  have hinj : Injective φ := (injective_id.sumMap (Fin.cast_injective _)).sumMap
    (inclusionInsertion V G S τ).injective
  have hdata : ∀ z, (subgraphData (φ z)).1 = (subgraphData z).1 := by
    rintro ((v | b) | g)
    · rfl
    · refine congrArg Nat.cast ?_
      refine (congrArg (fun z => variableFormDegree G z.1)
        (get_boundaryPositions_inclusion G S b)).trans ?_
      obtain ⟨⟨_, _, z⟩ | c, α⟩ := S.get ((boundaryPositions (G.boundaryData G.eta) S).get b)
      · exact (z : Empty).elim
      · rfl
    · rfl
  rw [headDegreeSum, headDegreeSum, hφ, List.takeWhile_map, List.map_map]
  refine congrArg List.sum ((List.map_congr_left fun z _ => hdata z).trans ?_)
  refine congrArg (fun p => ((subgraphFactorSlots Q).takeWhile p).map fun z => (subgraphData z).1)
    (funext fun z => ?_)
  have : φ (Sum.inr h) = Sum.inr (inclusionInsertion V G S τ h) := rfl
  simp [comp_apply, ← this, hinj.eq_iff]

/-- The degrees of the parameters agree. -/
theorem parameterTotal_inclusion :
    ListSplit.parameterTotal (S.map (boundaryInclusion G G.eta)) =
      ListSplit.parameterTotal S := by
  have e : ∀ (H : GaugeData n P.M P.N) (T : List (H.variables ι).Point),
      ListSplit.parameterTotal T = (H.variables ι).listDegree T := fun H T => by
    rw [ListSplit.parameterTotal, degreeTotal, GradedSpace.listDegree, List.map_map]
    conv_rhs => rw [← List.map_get_finRange T, List.map_map]
    rfl
  simp [e, GradedSpace.listDegree, Function.comp_def, (degree_boundaryInclusion G _).1]

/-- The signs of the parameters of corresponding subgraphs agree. -/
theorem dataSign_inclusionJoins (y : P.N) :
    dataSign 0 ((subgraphFactorSlots (inclusionJoins V G S τ Q)).map subgraphData) =
      dataSign 0 ((subgraphFactorSlots Q).map subgraphData) := by
  rw [← internalParity_eq_dataSign y, ← internalParity_eq_dataSign y,
    internalParity_inclusionJoins]

/-- **The forms of corresponding faces with a mark agree.** -/
theorem markedFaceForm_inclusionJoins (lam : P.PairForm q)
    (h : HalfEdge V (G.boundaryData G.eta) τ S) (oN : Manifold.Orientation (𝓡 n) P.N)
    (inA : Bool) :
    (⟨_, markedFaceForm lam (inclusionJoins V G S τ Q) (inclusionInsertion V G S τ h) oN inA⟩ :
      Σ r, (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ) =
      ⟨_, markedFaceForm lam Q h oN inA⟩ := by
  have hdeg : boundaryFaceDegree V G (S.map (boundaryInclusion G G.eta)) τ
      (inclusionJoins V G S τ Q) = boundaryFaceDegree V (G.boundaryData G.eta) S τ Q := by
    simp only [boundaryFaceDegree, internalDegree_inclusionJoins, boundaryCount_inclusion]
  have key : ∀ (r r' : ℕ) (_ : r' = r)
      (f f' : ∀ r, (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ), f r = f' r →
      (⟨r', f r'⟩ : Σ r, (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ) = ⟨r, f' r⟩ := by
    intro r r' e f f' he
    subst e
    rw [he]
  refine key _ _ (congrArg (· - 1) hdeg)
    (fun r => signValue (sortingSign (actionOrder V G τ (S.map (boundaryInclusion G G.eta))
        (collapsedRank V G τ (S.map (boundaryInclusion G G.eta)) (inclusionJoins V G S τ Q)
          HalfEdge.position)) *
      dataSign 0 ((subgraphFactorSlots (inclusionJoins V G S τ Q)).map subgraphData) *
      (headDegreeSum (inclusionJoins V G S τ Q) (inclusionInsertion V G S τ h)).negOnePow) •
      variedFaceForm (markForms lam (inclusionInsertion V G S τ h))
        (inclusionJoins V G S τ Q) oN inA r)
    (fun r => signValue (sortingSign (actionOrder V (G.boundaryData G.eta) τ S
        (collapsedRank V (G.boundaryData G.eta) τ S Q HalfEdge.position)) *
      dataSign 0 ((subgraphFactorSlots Q).map subgraphData) * (headDegreeSum Q h).negOnePow) •
      variedFaceForm (markForms lam h) Q oN inA r) (funext fun y => ?_)
  simp only [Pi.smul_apply]
  rw [actionOrder_inclusion, collapsedRank_inclusionJoins G S Q HalfEdge.position
      HalfEdge.position fun g _ => position_inclusionInsertion G S g,
    dataSign_inclusionJoins G S Q y, headDegreeSum_inclusionJoins,
    variedFaceForm_inclusionJoins, markForms_comp_inclusion]

/-- The constants with a mark agree. -/
theorem markedScalar_inclusionJoins (inA : Bool) :
    markedScalar V G inA τ (S.map (boundaryInclusion G G.eta)) (inclusionJoins V G S τ Q) =
      markedScalar V (G.boundaryData G.eta) inA τ S Q := by
  have hprod : (∏ b, blockConstant n (blockAt G (S.map (boundaryInclusion G G.eta)) b).1
      (blockAt G (S.map (boundaryInclusion G G.eta)) b).2.length) =
      ∏ b, blockConstant n (blockAt (G.boundaryData G.eta) S b).1
        (blockAt (G.boundaryData G.eta) S b).2.length :=
    (Fintype.prod_equiv (finCongr (boundaryCount_inclusion G S).symm) _ _ fun b => by
      rw [finCongr_apply, blockAt_inclusion]).symm
  have hsum : (∑ b, ((blockAt G (S.map (boundaryInclusion G G.eta)) b).2.length : ℤ)) =
      ∑ b, ((blockAt (G.boundaryData G.eta) S b).2.length : ℤ) :=
    (Fintype.sum_equiv (finCongr (boundaryCount_inclusion G S).symm) _ _ fun b => by
      rw [finCongr_apply, blockAt_inclusion]).symm
  simp only [markedScalar, markCollapseSign, externalTotal, hprod, hsum,
    internalEdgeCount_inclusionJoins, externalWord_inclusionJoins,
    externalInsertions_inclusionJoins, List.map_map, Function.comp_def, field_inclusionInsertion,
    boundaryCount_inclusion, parameterTotal_inclusion]

/-- **The kernel with a mark does not see residual fields.** -/
theorem listKernelValue_markedKernel_inclusion (lam : P.PairForm q)
    (oN : Manifold.Orientation (𝓡 n) P.N) (K : ℕ) (F : List (G.variables ι).Point → StateRing) :
    listKernelValue (markedKernel V G lam oN K (S.map (boundaryInclusion G G.eta))) F =
      listKernelValue (markedKernel V (G.boundaryData G.eta) lam oN K S)
        fun m => F (m.map (boundaryInclusion G G.eta)) := by
  classical
  simp only [markedKernel, listKernelValue_flatMap]
  refine congrArg List.sum (List.map_congr_left fun inA _ => ?_)
  by_cases h : IsOnPart (G.boundaryData G.eta) inA S
  · rw [if_pos h, if_pos ((isOnPart_inclusion_iff G S inA).2 h)]
    simp only [listKernelValue_flatMap, Finset.sum_map_toList]
    refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
    refine Finset.sum_congr rfl fun τ _ => ?_
    refine (Finset.sum_equiv (inclusionJoins V G S τ) (fun Q => ?_) fun Q _ => ?_).symm
    · simp [isCollapsedGraph_inclusionJoins]
    refine Finset.sum_equiv (inclusionInsertion V G S τ) (fun g => ?_) fun g _ => ?_
    · simp [isInternalHead_inclusionJoins]
    simp only [markedEntry, listKernelValue_map_mul, markedScalar_inclusionJoins,
      externalWord_inclusionJoins]
    refine congrArg (fun z => PowerSeries.X ^ (k + 1) *
      (markedScalar V (G.boundaryData G.eta) inA τ S Q * z)) ?_
    rw [← listKernelValue_collapsedEntry_boundaryData G oN inA _
      ⟨_, markedFaceForm lam Q g oN inA⟩, ← markedFaceForm_inclusionJoins G S Q lam g oN inA]
  · rw [if_neg h, if_neg fun h' => h ((isOnPart_inclusion_iff G S inA).1 h')]
    rfl

variable (V) in
omit S in
/-- The kernel with a mark vanishes on lists with a residual coordinate. -/
theorem markedKernel_eq_nil_of_mem (lam : P.PairForm q) (oN : Manifold.Orientation (𝓡 n) P.N)
    (K : ℕ) {U : List (G.variables ι).Point}
    (h : ∃ x ∈ U, CompositeIndex.block? x.1 = none) : markedKernel V G lam oN K U = [] := by
  obtain ⟨x, hx, hb⟩ := h
  have hno : ∀ inA, ¬ IsOnPart G inA U := fun inA hU => by
    obtain ⟨J, hJ⟩ := hU x hx
    rw [hb] at hJ
    cases hJ
  simp [markedKernel, hno]

omit S in
/-- **The collapse with a mark is the extension of that without residual fields.** -/
theorem collapseField_markedKernel_eq_lift (lam : P.PairForm q)
    (oN : Manifold.Orientation (𝓡 n) P.N) (K : ℕ) :
    collapseField (markedKernel V G lam oN K) =
      collapseField (liftKernel G (markedKernel V (G.boundaryData G.eta) lam oN K)) := by
  funext f l
  refine splitSum_congr fun U T _ => ?_
  by_cases h : ∃ x ∈ U, CompositeIndex.block? x.1 = none
  · rw [markedKernel_eq_nil_of_mem V G lam oN K h, liftKernel_eq_nil_of_mem _ h]
  push Not at h
  obtain ⟨U', rfl⟩ := exists_map_boundaryInclusion G U h
  rw [listKernelValue_markedKernel_inclusion, listKernelValue_liftKernel]

end QuantisationTheory.BVBFV
