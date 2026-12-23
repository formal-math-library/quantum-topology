/-
A boundary face with a mark inside as an integral of outer graphs.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.SplitFace
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.BoundaryPointwise
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.BoundarySign

/-!
# A boundary face with a mark as an integral of outer graphs

At every point of collapse the face of a glued graph with `λ` on an internal edge is, for each
part of the boundary, the sign of a collapse of degree zero times the signed product of the outer
factors and the form of the face with the mark at one new boundary vertex.

## Main results

* `QuantisationTheory.BVBFV.markedFace_glue`: the face with all signs.
* `QuantisationTheory.BVBFV.configurationIntegral_markedFace_glue`: **its integral.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι} {lam : P.PairForm q}

/-- A face with a mark at a point off the part of one of the fields of the cluster vanishes. -/
theorem boundaryClusterFace_markedFactors_eq_zero (hclopen : IsClopen G.aPart) {K : ℕ}
    {τ : Fin K → V.Monomial} {l : List (G.variables ι).Point} {k' o m' mOut : ℕ}
    (σ : Fin (k' + 1) ⊕ Fin o ≃ Fin K) (π : Fin m' ⊕ Fin mOut ≃ Fin (boundaryCount G l))
    (oN : Manifold.Orientation (𝓡 n) P.N)
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    {i : Fin (graphSlots V G τ l Γ).length} {g g' : HalfEdge V G τ l}
    (hi : (graphSlots V G τ l Γ).get i = Sum.inr g) (hg : Γ g = Sum.inl g') (x' : Fin o → P.M)
    (y' : Fin (mOut + 1) → P.N) {b : Fin m'}
    (hy : y' 0 ∉ bif (blockAt G l (π (Sum.inl b))).1 then G.aPart else G.aPartᶜ)
    (w : Fin (o * (n + 1) + (mOut + 1) * n) → ConfigurationVector n o (mOut + 1)) :
    boundaryClusterFace G σ π oN (valueList G (markedFactors lam Γ i)) x' y' w = 0 := by
  classical
  set s : Set P.N := bif (blockAt G l (π (Sum.inl b))).1 then G.aPart else G.aPartᶜ
  have hs : IsClosed s := by
    simp only [s]
    cases (blockAt G l (π (Sum.inl b))).1
    · exact hclopen.compl.1
    · exact hclopen.1
  have hmem : PointFactor.boundary (π (Sum.inl b)) _ (boundaryFieldForm (π (Sum.inl b))) ∈
      markedFactors lam Γ i := by
    rw [markedFactors_eq hi hg]
    obtain ⟨r, hr, he⟩ := List.getElem_of_mem
      (show (Sum.inl (Sum.inr (π (Sum.inl b))) : GraphSlot V G τ l) ∈ graphSlots V G τ l Γ by
        simp [graphSlots])
    refine List.mem_iff_getElem.2 ⟨r, by simpa [graphPointFactors] using hr, ?_⟩
    have hne : i.1 ≠ r := fun hir => by
      subst hir
      exact Sum.inl_ne_inr ((he.symm.trans (List.get_eq_getElem ..).symm).trans hi)
    simp [graphPointFactors, hne, he, slotPointFactor]
  have hzero : ∀ u, limUnder (𝓝[>] (0 : ℝ)) (fun t => wedgeValue
      (valueList G (markedFactors lam Γ i) (boundaryClusterPoints G σ π x' y' t u).1
        (boundaryClusterPoints G σ π x' y' t u).2)
      (boundaryClusterDeriv G σ π (y' 0) t u ∘
        Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i))) = 0 := fun u => by
    refine Tendsto.limUnder_eq ((tendsto_const_nhds (x := (0 : ℝ))).congr' ?_)
    have hlim : Tendsto (fun t => (boundaryClusterPoints G σ π x' y' t u).2 (π (Sum.inl b)))
        (𝓝 (0 : ℝ)) (𝓝 (y' 0)) := by
      simp only [boundaryClusterPoints, comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
        collapsePoints, collapseBase]
      have h1 : Tendsto (fun t : ℝ => extChartAt (𝓡 n) (y' 0) (y' 0) +
          ((0 : EuclideanSpace ℝ (Fin n)) + t • u.2 b)) (𝓝 0)
          (𝓝 (extChartAt (𝓡 n) (y' 0) (y' 0))) :=
        (continuous_const.add (continuous_const.add
          (continuous_id.smul continuous_const))).tendsto' 0 _ (by simp)
      have h2 := ((continuousAt_extChartAt_symm (I := 𝓡 n) (y' 0)).tendsto).comp h1
      rwa [extChartAt_to_inv] at h2
    filter_upwards [nhdsWithin_le_nhds (hlim.eventually (hs.isOpen_compl.mem_nhds hy))] with t ht
    refine (wedgeValue_eq_zero_of_mem
      (q := variableFormDegree G (l.get ((boundaryPositions G l).get (π (Sum.inl b)))).1) ?_ _).symm
    refine List.mem_map.2 ⟨_, hmem, ?_⟩
    refine congrArg (Sigma.mk _) ?_
    show ContinuousAlternatingMap.compContinuousLinearMap (show EuclideanSpace ℝ (Fin n)
      [⋀^Fin _]→L[ℝ] ℝ from boundaryFieldForm (π (Sum.inl b))
        ((boundaryClusterPoints G σ π x' y' t u).2 (π (Sum.inl b))))
      (boundaryProjection n (π (Sum.inl b))) = 0
    rw [boundaryFieldForm_eq_zero_of_not_mem (G := G) (l := l) (π (Sum.inl b)) ht]
    ext v
    rfl
  unfold boundaryClusterFace
  simp only [hzero, MeasureTheory.integral_zero, mul_zero]

variable {S R l : List (G.variables ι).Point}
  (L : ListSplit S R l) {k' o K : ℕ} (e : Fin (k' + 1) ⊕ Fin o ≃ Fin K)
  {τ : Fin K → V.Monomial} {Q : L.InnerEdge e τ → Option (L.InnerEdge e τ)}
  (P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
    (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length)
  {h h' : L.InnerEdge e τ} (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)
  (hG : IsStokesGaugeData P G)
  (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome) (hQ : IsJoining V G _ S Q)
  (hP' : IsOuterGraph (externalFields Q) P') (hh : isInternalHead Q h = true) (hg : Q h = some h')
  {i : Fin (graphSlots V G τ l (L.glue e Q P')).length}
  (hi : (graphSlots V G τ l (L.glue e Q P')).get i = Sum.inr (L.innerInsertion e h))

include hlam hq hG hS hQ hP' hh hg hi

open Classical in
/-- **The face with a mark, with all signs.** -/
theorem markedFace_glue (hB : IsBoundaryAdapted P G) (x' : Fin o → P.M)
    (y' : Fin (boundaryCount G R + 1) → P.N)
    (hinj : Injective (configurationPoint G.incl x' y'))
    (w : Fin (o * (n + 1) + (boundaryCount G R + 1) * n) →
      ConfigurationVector n o (boundaryCount G R + 1)) :
    signValue (graphSign (L.glue e Q P')) *
        (-1) ^ slotDegreeSum (L.glue e Q P') ((graphSlots V G τ l (L.glue e Q P')).take i) *
        boundaryClusterFace G e L.vertexEquiv P.boundaryOrientation
          (valueList G (markedFactors lam (L.glue e Q P') i)) x' y' w =
      signValue (markCollapseSign Q * L.orderSign) *
        ∑ inA : Bool,
          if (∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)) ∧
              IsCollapsedGraph V G _ S inA Q then
            outerFaceIntegrand (externalFields Q) P'
              (markedFaceForm lam Q h P.boundaryOrientation inA) x' y' w
          else 0 := by
  have hglue : L.glue e Q P' (L.innerInsertion e h) = Sum.inl (L.innerInsertion e h') :=
    ListSplit.glue_internal L e hg
  set τi : Fin (k' + 1) → V.Monomial := fun i => τ ((e ∘ Sum.inl) i)
  set q₁ := boundaryFaceDegree V G S τi Q - 1 with hq₁
  set oN := P.boundaryOrientation
  set B := L.collapsedProduct e P' x' y'
  obtain ⟨inA, hy⟩ : ∃ inA : Bool, y' 0 ∈ bif inA then G.aPart else G.aPartᶜ :=
    (Classical.em (y' 0 ∈ G.aPart)).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  have hσ : ∀ inA', inA' ≠ inA → markedFaceForm lam Q h oN inA' (y' 0) = 0 :=
    fun inA' hne => by
      show signValue _ • variedFaceForm (markForms lam h) Q oN inA' q₁ (y' 0) = 0
      rw [show variedFaceForm (markForms lam h) Q oN inA' q₁ (y' 0) = 0 from if_neg fun h => ?_,
        smul_zero]
      obtain rfl : inA' = !inA := Bool.eq_not.2 hne
      cases inA
      · exact hy h
      · exact h hy
  rw [Finset.sum_eq_single inA (fun inA' _ hne => ?_) fun h => absurd (Finset.mem_univ _) h]
  swap
  · split_ifs
    · refine mul_eq_zero_of_right _ (wedgeValue_eq_zero_of_mem (q := q₁) ?_ w)
      rw [hσ inA' hne]
      exact List.mem_append_right _ (List.mem_singleton.2 (congrArg (Sigma.mk _)
        (ContinuousAlternatingMap.ext fun v => rfl)))
    · rfl
  by_cases hS' : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)
  swap
  · rw [if_neg fun h => hS' h.1, mul_zero]
    push Not at hS'
    obtain ⟨x, hx, hne⟩ := hS'
    obtain ⟨c, rfl⟩ := List.mem_iff_get.1 hx
    obtain ⟨b, hb⟩ : ∃ b : Fin (boundaryCount G S), (boundaryPositions G S).get b = c :=
      List.mem_iff_get.1 (List.mem_filter.2 ⟨List.mem_finRange c, hS c⟩)
    have hblock : (blockAt G S b).1 ≠ inA := by
      obtain ⟨⟨iA, J⟩, hJ⟩ := Option.isSome_iff_exists.1 (hS c)
      unfold blockAt
      rw [hb, hJ]
      exact fun he => hne J (he ▸ hJ)
    rw [boundaryClusterFace_markedFactors_eq_zero hG.isClopen_aPart e L.vertexEquiv oN hi hglue x'
      y' (b := b) ?_ w, mul_zero]
    show y' 0 ∉ bif (blockAt G l (L.inner.vertex b)).1 then G.aPart else G.aPartᶜ
    rw [L.inner.blockAt_vertex b]
    cases inA <;> cases hb' : (blockAt G S b).1 <;> simp_all
  rw [boundaryClusterFace_mark L e P' hG.incl_eq hG.smooth_eta hlam hq
    hG.isSmoothForm_residualFieldForm hG.deg_le oN hS' hQ hP' hh hg hi x' y' hy hinj w]
  by_cases hc : IsCollapsedGraph V G τi S inA Q
  swap
  · rw [if_neg fun h => hc h.2, mul_zero]
    obtain ⟨g, hgn, hf⟩ : ∃ g, Q g = none ∧
        ¬ ∃ i, g.field = if inA then Sum.inr i else Sum.inl i := by
      by_contra hne
      push Not at hne
      exact hc ⟨hQ, hne⟩
    obtain ⟨a, ha⟩ : ∃ a, g.field = if inA then Sum.inl a else Sum.inr a := by
      rcases hfd : g.field with a | a <;> cases inA <;> simp_all
    set j := (externalEquiv Q).symm ⟨g, hgn⟩
    have hj : externalFields Q j = if inA then Sum.inl a else Sum.inr a := by
      rw [← ha]
      show ((externalInsertions V G _ S Q).get j).field = _
      rw [← coe_externalEquiv, Equiv.apply_symm_apply]
    obtain ⟨z, hz, r, hzero⟩ := L.exists_collapsedForm_eq_zero e P' hG.incl_eq hB hS hQ hP' x'
      y' hinj hy hj
    exact mul_eq_zero_of_right _ (wedgeValue_eq_zero_of_mem
      (List.mem_append_left _ (List.mem_map.2 ⟨z, hz, hzero⟩)) w)
  rw [if_pos ⟨hS', hc⟩]
  set c : ℤˣ := sortingSign (actionOrder V G τi S (collapsedRank V G τi S Q HalfEdge.position)) *
    dataSign 0 ((subgraphFactorSlots Q).map subgraphData) * (headDegreeSum Q h).negOnePow
  set σ : EuclideanSpace ℝ (Fin n) [⋀^Fin q₁]→L[ℝ] ℝ :=
    variedFaceForm (markForms lam h) Q oN inA q₁ (y' 0)
  have hsmul := wedgeValue_smul B [] (signValue c)
    (σ.compContinuousLinearMap (boundaryProjection n (0 : Fin (boundaryCount G R + 1)))) w
  rw [show outerFaceIntegrand (externalFields Q) P' (markedFaceForm lam Q h oN inA) x' y' w =
    signValue (outerProductSign (externalFields Q) P' q₁) *
      (signValue c * wedgeValue (B ++ [⟨q₁, σ.compContinuousLinearMap
        (boundaryProjection n (0 : Fin (boundaryCount G R + 1)))⟩]) w) from
    congrArg (signValue (outerProductSign (externalFields Q) P' q₁) * ·) hsmul]
  set f := k' * (n + 1) + boundaryCount G S * n
  by_cases hdg : internalDegree V G τi S Q = q₁ + 1 + f ∧
      degreeSum B + q₁ = o * (n + 1) + (boundaryCount G R + 1) * n
  · obtain ⟨hd', hd⟩ := hdg
    have hin : L.innerTotal e Q =
        q₁ + 1 + ((k' : ℤ) * ((n : ℤ) + 1) + (boundaryCount G S : ℤ) * n) := by
      rw [← L.internalDegree_eq_innerTotal e Q hQ (G.incl (y' 0)) (y' 0)]
      exact_mod_cast hd'
    have hout : L.outerTotal e P' + q₁ =
        (o : ℤ) * ((n : ℤ) + 1) + ((boundaryCount G R : ℤ) + 1) * n := by
      rw [← L.degreeSum_collapsedProduct e P' x' y']
      exact_mod_cast hd
    have key := glueSign_mul_clusterOrder_mark L e P' hS hQ hP' hG.deg_le
      (fun _ => G.incl (y' 0)) (fun _ => y' 0) hin hout
    simp only [← mul_assoc, ← signValue_mul]
    congr 2
    rw [show L.glueSign e P' * (L.outerTotal e P').negOnePow * (headDegreeSum Q h).negOnePow *
        sortingSign (boundaryClusterOrder (n := n) e L.vertexEquiv) =
      L.glueSign e P' * sortingSign (boundaryClusterOrder (n := n) e L.vertexEquiv) *
        (L.outerTotal e P').negOnePow * (headDegreeSum Q h).negOnePow by ac_rfl, key]
    simp only [c]
    ac_rfl
  · have h0 : wedgeValue (B ++ [(⟨q₁, σ.compContinuousLinearMap
        (boundaryProjection n (0 : Fin (boundaryCount G R + 1)))⟩ :
          HomForm (ConfigurationVector n o (boundaryCount G R + 1)))]) w = 0 := by
      by_cases hle : internalDegree V G τi S Q = q₁ + 1 + f
      · refine wedgeValue_of_degreeSum_ne ?_ _
        rw [degreeSum_append]
        simpa [degreeSum] using fun hd => hdg ⟨hle, hd⟩
      · refine wedgeValue_eq_zero_of_mem (q := q₁) ?_ _
        rw [show σ = 0 from variedFaceForm_markForms_eq_zero hG.incl_eq hG.smooth_eta hlam hq hS'
          hQ hh hg hle oN (y' 0)]
        exact List.mem_append_right _ (List.mem_singleton.2 (congrArg (Sigma.mk q₁)
          (ContinuousAlternatingMap.ext fun v => rfl)))
    rw [h0, mul_zero, mul_zero, mul_zero, mul_zero]

open Classical in
/-- **The integral of the face with a mark.** -/
theorem configurationIntegral_markedFace_glue (hB : IsBoundaryAdapted P G) :
    (((graphSign (L.glue e Q P') : ℤˣ) : ℤ) : ℂ) *
        (-1) ^ slotDegreeSum (L.glue e Q P') ((graphSlots V G τ l (L.glue e Q P')).take i) *
        configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
          (boundaryClusterFace G e L.vertexEquiv P.boundaryOrientation
            (valueList G (markedFactors lam (L.glue e Q P') i)) x y w : ℂ)) =
      (((markCollapseSign Q * L.orderSign : ℤˣ) : ℤ) : ℂ) *
        ∑ inA : Bool,
          if (∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)) ∧
              IsCollapsedGraph V G _ S inA Q then
            configurationIntegral P.orientation P.boundaryOrientation fun x y v =>
              (outerFaceIntegrand (externalFields Q) P'
                (markedFaceForm lam Q h P.boundaryOrientation inA) x y v : ℂ)
          else 0 := by
  set τi : Fin (k' + 1) → V.Monomial := fun i => τ ((e ∘ Sum.inl) i)
  set σ := fun inA => markedFaceForm lam Q h P.boundaryOrientation inA with hσdef
  set c : Bool → Prop := fun inA => (∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)) ∧
    IsCollapsedGraph V G τi S inA Q
  have hsum : configurationIntegral P.orientation P.boundaryOrientation (fun x y v =>
      ((∑ inA : Bool, if c inA then outerFaceIntegrand (externalFields Q) P' (σ inA) x y v else 0 :
        ℝ) : ℂ)) =
      ∑ inA : Bool, if c inA then configurationIntegral P.orientation P.boundaryOrientation
        (fun x y v => (outerFaceIntegrand (externalFields Q) P' (σ inA) x y v : ℂ)) else 0 := by
    simp only [Fintype.sum_bool]
    by_cases h1 : c true <;> by_cases h0 : c false <;>
      simp only [h1, h0, if_true, if_false, add_zero, zero_add]
    · have hr : externalCount Q = 0 := by
        by_contra hne
        obtain ⟨g, hgn⟩ : ∃ g, Q g = none :=
          ⟨_, (externalEquiv Q ⟨0, Nat.pos_of_ne_zero hne⟩).2⟩
        obtain ⟨a, ha⟩ := h1.2.2 g hgn
        obtain ⟨b, hb⟩ := h0.2.2 g hgn
        simp [ha] at hb
      have hsm : ∀ inA, c inA → Manifold.IsSmoothForm (𝓡 n) (σ inA) := fun inA hc =>
        (markedFaceForm_mem_sideForms hG.incl_eq hG.smooth_eta hG.isClopen_aPart hlam hc.1 hQ h
          P.boundaryOrientation).1
      exact configurationIntegral_outerFaceIntegrand_add P' hG.deg_le
        (hG.feynmanStateConverges V) hr hP' (hsm _ h1) (hsm _ h0)
    · simp [Supplements.configurationIntegral_zero]
  rw [← configurationIntegral_mul_left, ← hsum, ← configurationIntegral_mul_left]
  refine (configurationIntegral_congr fun x y hx hy hi' v => ?_).2
  have heq := markedFace_glue L e P' hlam hq hG hS hQ hP' hh hg hi hB x y
    (injective_configurationPoint_of_isInteriorPoint hG.incl_eq hx hy hi') v
  have heq' := congrArg (fun t : ℝ => (t : ℂ)) heq
  simp only [Complex.ofReal_mul, signValue, Complex.ofReal_intCast, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one] at heq'
  exact heq'

end QuantisationTheory.BVBFV
