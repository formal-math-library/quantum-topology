/-
A boundary face with a mark inside, pointwise.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.FaceIntegrand
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.BoundaryForm
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.MarkSign

/-!
# A boundary face with a mark inside, pointwise

Where the point of collapse is on the part of the boundary of the cluster's variables, the face of
a glued graph with `λ` on an internal edge is, up to sign, the product of the factors of the outer
graph and the form of the face of the cluster with the mark.

## Main results

* `QuantisationTheory.BVBFV.valueList_markedFactors_hom`: the factors with the mark at their slots.
* `QuantisationTheory.BVBFV.boundaryClusterFace_mark`: **the face is the product.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι} (lam : P.PairForm q)

/-- The values of the factors of a graph with a mark. -/
theorem valueList_markedFactors_hom {k : ℕ} {τ : Fin k → V.Monomial}
    {l : List (G.variables ι).Point}
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    {i : Fin (graphSlots V G τ l Γ).length} {g g' : HalfEdge V G τ l}
    (hi : (graphSlots V G τ l Γ).get i = Sum.inr g) (hg : Γ g = Sum.inl g')
    (x : Fin k → P.M) (y : Fin (boundaryCount G l) → P.N) :
    valueList G (markedFactors lam Γ i) x y =
      ((graphSlots V G τ l Γ).map (slotHom Γ x y)).set i
        ((PointFactor.pair g.vertex g'.vertex q lam).hom G x y) := by
  rw [valueList, markedFactors_eq hi hg, List.map_set, map_value_graphPointFactors]
  rfl

variable {S R l : List (G.variables ι).Point}
  (L : ListSplit S R l) {k' o K : ℕ} (e : Fin (k' + 1) ⊕ Fin o ≃ Fin K)
  {τ : Fin K → V.Monomial} {Q : L.InnerEdge e τ → Option (L.InnerEdge e τ)}
  (P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
    (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length)
  {h h' : L.InnerEdge e τ}

/-- The signed product of a glued graph with a mark, its outer factors first. -/
theorem graphSign_mul_wedgeValue_mark (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome)
    (hQ : IsJoining V G _ S Q) (hP' : IsOuterGraph (externalFields Q) P')
    (hdeg : ∀ t, G.deg t ≤ n + 1) (hq : q + 1 = n) (hh : isInternalHead Q h = true)
    (hg : Q h = some h') {i : Fin (graphSlots V G τ l (L.glue e Q P')).length}
    (hi : (graphSlots V G τ l (L.glue e Q P')).get i = Sum.inr (L.innerInsertion e h))
    (x : Fin K → P.M) (y : Fin (boundaryCount G l) → P.N) {N' : ℕ}
    (w : Fin N' → ConfigurationVector n K (boundaryCount G l)) :
    signValue (graphSign (L.glue e Q P')) *
        (-1) ^ slotDegreeSum (L.glue e Q P') ((graphSlots V G τ l (L.glue e Q P')).take i) *
        wedgeValue (valueList G (markedFactors lam (L.glue e Q P') i) x y) w =
      signValue (L.glueSign e P' * (L.outerTotal e P').negOnePow *
          (headDegreeSum Q h).negOnePow) *
        wedgeValue ((L.glueSlots e P').map (markSlotHom L e P' lam h h' x y)) w := by
  classical
  have hglue : L.glue e Q P' (L.innerInsertion e h) = Sum.inl (L.innerInsertion e h') :=
    ListSplit.glue_internal L e hg
  obtain ⟨pre, post, hsplit, -, hhead⟩ := exists_split_subgraphFactorSlots hh
  set preG := (outerFactorSlots (externalFields Q) P').map (L.outerPlaceMap e Q) ++
    pre.map (L.innerPlaceMap e)
  have hlist : L.glueSlots e P' =
      preG ++ Sum.inr (L.innerInsertion e h) :: post.map (L.innerPlaceMap e) := by
    simp only [ListSplit.glueSlots, hsplit, List.map_append, List.map_cons, List.append_assoc,
      preG]
    rfl
  have hb : ((PointFactor.pair (L.innerInsertion e h).vertex (L.innerInsertion e h').vertex q
      lam).hom G x y).1 + 1 =
        slotDegree (L.glue e Q P') (Sum.inr (L.innerInsertion e h)) := by
    simp only [PointFactor.hom, PointFactor.degree, slotDegree, hglue, insertionDegree]
    exact hq
  have hset := graphSign_mul_wedgeValue_set (L.isGraph_glue e hS hQ hP') hdeg (L.glueKey e P')
    (hlist ▸ L.glueSlots_perm e P' hQ hP') (hlist ▸ L.pairwise_glueKey e P' hQ hP') hi x y _ hb w
  rw [valueList_markedFactors_hom lam hi hglue, hset, ← hlist]
  have hsum : ∀ z ∈ subgraphFactorSlots Q,
      (slotDegree (L.glue e Q P') (L.innerPlaceMap e z) : ℤ) = (subgraphData z).1 := fun z hz =>
    congrArg Prod.fst (L.slotData_innerPlaceMap e P' hz)
  have hout : ∀ z, (slotDegree (L.glue e Q P') (L.outerPlaceMap e Q z) : ℤ) =
      (outerData P' z).1 := fun z => congrArg Prod.fst (L.slotData_outerPlaceMap e P' z)
  have hpow : (-1 : ℝ) ^ slotDegreeSum (L.glue e Q P') preG =
      signValue ((L.outerTotal e P').negOnePow * (headDegreeSum Q h).negOnePow) := by
    rw [← signValue_negOnePow, ← Int.negOnePow_add, hhead]
    congr 2
    simp only [slotDegreeSum, preG, List.map_append, List.map_map, List.sum_append, Nat.cast_add,
      Nat.cast_list_sum, ListSplit.outerTotal]
    refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun z _ => hout z))
      (congrArg List.sum (List.map_congr_left fun z hz => hsum z ?_))
    rw [hsplit]
    exact List.mem_append_left _ hz
  rw [hpow, ← signValue_mul, mul_assoc (L.glueSign e P')]
  rfl

variable {lam} in
/-- **The face with a mark is the product** of the factors of the outer graph and the form of
the collapsed cluster with the mark at the point of collapse. -/
theorem boundaryClusterFace_mark (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)
    (hres : ∀ a : Fin R.length,
      Manifold.IsSmoothForm (𝓡∂ (n + 1)) (residualFieldForm (G := G) (l := R) a))
    (hdeg : ∀ t, G.deg t ≤ n + 1) (oN : Manifold.Orientation (𝓡 n) P.N) {inA : Bool}
    (hS : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J))
    (hQ : IsJoining V G _ S Q) (hP' : IsOuterGraph (externalFields Q) P')
    (hh : isInternalHead Q h = true) (hg : Q h = some h')
    {i : Fin (graphSlots V G τ l (L.glue e Q P')).length}
    (hi : (graphSlots V G τ l (L.glue e Q P')).get i = Sum.inr (L.innerInsertion e h))
    (x' : Fin o → P.M) (y' : Fin (boundaryCount G R + 1) → P.N)
    (hy : y' 0 ∈ bif inA then G.aPart else G.aPartᶜ)
    (hinj : Function.Injective (configurationPoint G.incl x' y'))
    (w : Fin (o * (n + 1) + (boundaryCount G R + 1) * n) →
      ConfigurationVector n o (boundaryCount G R + 1)) :
    signValue (graphSign (L.glue e Q P')) *
        (-1) ^ slotDegreeSum (L.glue e Q P') ((graphSlots V G τ l (L.glue e Q P')).take i) *
        boundaryClusterFace G e L.vertexEquiv oN
          (valueList G (markedFactors lam (L.glue e Q P') i)) x' y' w =
      signValue (L.glueSign e P' * (L.outerTotal e P').negOnePow * (headDegreeSum Q h).negOnePow *
          sortingSign (boundaryClusterOrder (n := n) e L.vertexEquiv)) *
        wedgeValue (L.collapsedProduct e P' x' y' ++
          [⟨boundaryFaceDegree V G S (fun i => τ ((e ∘ Sum.inl) i)) Q - 1,
            (show EuclideanSpace ℝ (Fin n)
                [⋀^Fin (boundaryFaceDegree V G S (fun i => τ ((e ∘ Sum.inl) i)) Q - 1)]→L[ℝ] ℝ from
              variedFaceForm (markForms lam h) Q oN inA
                (boundaryFaceDegree V G S (fun i => τ ((e ∘ Sum.inl) i)) Q - 1) (y' 0)
              ).compContinuousLinearMap (boundaryProjection n 0)⟩]) w := by
  classical
  have hS' : ∀ c, (CompositeIndex.block? (S.get c).1).isSome := fun c => by
    obtain ⟨J, hJ⟩ := hS _ (List.get_mem S c)
    rw [hJ]; rfl
  set τi : Fin (k' + 1) → V.Monomial := fun i => τ ((e ∘ Sum.inl) i)
  set y := y' 0
  set B := L.collapsedProduct e P' x' y'
  set f := k' * (n + 1) + boundaryCount G S * n with hf
  let D := o * (n + 1) + (boundaryCount G R + 1) * n
  set q₁ := boundaryFaceDegree V G S τi Q - 1 with hq₁
  set σ : EuclideanSpace ℝ (Fin n) [⋀^Fin q₁]→L[ℝ] ℝ := variedFaceForm (markForms lam h) Q oN inA
    q₁ y
  set rs := relativeSign oN y (k' + boundaryCount G S)
  set dom := relativeDomain (n := n) (k' := k') (boundaryCount G S)
  have hη : ∀ g, IsSmoothOnTwoPoints P (markForms lam h g).2 :=
    isSmoothOnTwoPoints_markForms heta hlam h
  have hm : MeasurableSet dom := isOpen_relativeDomain.measurableSet
  let F : (ConfigurationVector n k' (boundaryCount G S)) → ℝ → ℝ := fun u t =>
    wedgeValue ((L.glueSlots e P').map (markSlotHom L e P' lam h h'
        (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
          (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2))
      (boundaryClusterDeriv G e L.vertexEquiv y t u ∘
        Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i))
  have hF : ∀ r, ∀ u ∈ dom, ∃ θ : EuclideanSpace ℝ (Fin n) [⋀^Fin r]→L[ℝ] ℝ,
      (∀ v, θ v = limUnder (𝓝[>] (0 : ℝ)) fun t =>
        faceIntegrandWith (markForms lam h) Q y v t u) ∧
      (D < degreeSum B → Tendsto (F u) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ hr : degreeSum B + r = D, Tendsto (F u) (𝓝[>] 0) (𝓝 (Manifold.wedgeAt
        (wedgeForm (degreeSum B) B) (θ.compContinuousLinearMap (boundaryProjection n 0))
        (w ∘ Fin.cast hr))) := fun r u hu => by
    obtain ⟨θ, h1, h2⟩ := exists_tendsto_glueProduct_mark L e P' lam h h' hincl heta hlam hres hS
      hQ hP' hg x' y' hinj hu r
    exact ⟨θ, h1, (h2 w).1, (h2 w).2⟩
  set c₀ : ℝ := signValue (graphSign (L.glue e Q P')) *
    (-1) ^ slotDegreeSum (L.glue e Q P') ((graphSlots V G τ l (L.glue e Q P')).take i)
  set cG : ℝ := signValue (L.glueSign e P' * (L.outerTotal e P').negOnePow *
    (headDegreeSum Q h).negOnePow)
  have hc₀ : c₀ * c₀ = 1 := by
    simp only [c₀]
    rw [mul_mul_mul_comm, signValue_mul_self, ← mul_pow]
    simp
  -- the face
  have hface : c₀ * boundaryClusterFace G e L.vertexEquiv oN
      (valueList G (markedFactors lam (L.glue e Q P') i)) x' y' w =
      cG * signValue (sortingSign (boundaryClusterOrder (n := n) e L.vertexEquiv)) *
        (rs * ∫ u in dom, limUnder (𝓝[>] 0) (F u)) := by
    have hint : ∀ u ∈ dom, (limUnder (𝓝[>] (0 : ℝ)) fun t => wedgeValue
        (valueList G (markedFactors lam (L.glue e Q P') i)
          (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
          (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2)
        (boundaryClusterDeriv G e L.vertexEquiv y t u ∘
          Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i))) =
        c₀ * cG * limUnder (𝓝[>] 0) (F u) := fun u hu => by
      obtain ⟨θ, -, h0, hlim⟩ := hF (D - degreeSum B) u hu
      obtain ⟨lim, hlim⟩ : ∃ lim, Tendsto (F u) (𝓝[>] 0) (𝓝 lim) := by
        rcases lt_or_ge D (degreeSum B) with h | h
        · exact ⟨0, h0 h⟩
        · exact ⟨_, hlim (by omega)⟩
      rw [hlim.limUnder_eq]
      refine ((hlim.const_mul _).congr fun t => ?_).limUnder_eq
      rw [mul_assoc, ← graphSign_mul_wedgeValue_mark lam L e P' hS' hQ hP' hdeg hq hh hg hi,
        ← mul_assoc, ← mul_assoc, mul_assoc _ (signValue _)]
      change c₀ * c₀ * _ = _
      rw [hc₀, one_mul]
    unfold boundaryClusterFace
    rw [setIntegral_congr_fun hm hint, integral_const_mul]
    show _ * (signValue _ * rs * _) = _
    linear_combination (signValue (sortingSign (boundaryClusterOrder (n := n) e L.vertexEquiv)) *
      rs * cG * (∫ u in dom, limUnder (𝓝[>] 0) (F u))) * hc₀
  rw [hface, signValue_mul]
  simp only [cG, mul_assoc]
  congr 2
  by_cases hdg : internalDegree V G τi S Q = q₁ + 1 + f ∧ degreeSum B + q₁ = D
  · obtain ⟨-, hd⟩ := hdg
    let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)
    obtain ⟨co, hco⟩ := exists_coefficients b (baseProduct (wedgeForm (degreeSum B) B)
      (boundaryProjection n (0 : Fin (boundaryCount G R + 1))) (w ∘ Fin.cast hd))
    have hlim : ∀ u ∈ dom, limUnder (𝓝[>] 0) (F u) = ∑ i, co i *
        limUnder (𝓝[>] (0 : ℝ)) fun t =>
          faceIntegrandWith (markForms lam h) Q y (b ∘ i) t u := by
      intro u hu
      obtain ⟨θ, h1, -, h2⟩ := hF q₁ u hu
      rw [(h2 hd).limUnder_eq]
      refine (hco θ).trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [h1]
    have hint := fun i => (faceIntegrandWith_converges hincl hη hS hQ y (b ∘ i : Fin q₁ → _)).2
    rw [setIntegral_congr_fun hm hlim, integral_finsetSum _ fun i _ => (hint i).const_mul (co i),
      Finset.mul_sum]
    have happ : wedgeForm (degreeSum B + q₁)
        (B ++ [(⟨q₁, σ.compContinuousLinearMap (boundaryProjection n 0)⟩ :
          HomForm (ConfigurationVector n o (boundaryCount G R + 1)))]) =
        Manifold.wedgeAt (wedgeForm (degreeSum B) B)
          (σ.compContinuousLinearMap (boundaryProjection n 0)) := by
      rw [wedgeForm_append B _ rfl (by simp [degreeSum]), wedgeForm_singleton]
    rw [wedgeValue_congr_cast _ hd, ← wedgeForm_apply, happ,
      show Manifold.wedgeAt _ _ _ = _ from hco σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, mul_left_comm rs]
    exact congrArg (co i * ·) (variedFaceForm_apply hincl hη hS hQ oN hy (b ∘ i)).symm
  · -- wrong degree
    have hzero : ∀ u ∈ dom, limUnder (𝓝[>] 0) (F u) = 0 := fun u hu => by
      obtain ⟨θ, h1, h0, h2⟩ := hF (D - degreeSum B) u hu
      rcases lt_or_ge D (degreeSum B) with hlt | hge
      · exact (h0 hlt).limUnder_eq
      · have hne : internalDegree V G τi S Q ≠ (D - degreeSum B) + 1 + f := fun he => hdg
          ⟨by rw [hq₁, boundaryFaceDegree]; omega, by rw [hq₁, boundaryFaceDegree]; omega⟩
        have hθ : θ = 0 := by
          ext v
          rw [h1]
          refine Tendsto.limUnder_eq ((tendsto_const_nhds (x := (0 : ℝ))).congr fun t => ?_)
          exact (faceIntegrandWith_markForms_eq_zero hq hQ hh hg hne y v t u).symm
        rw [(h2 (by omega)).limUnder_eq, hθ]
        exact map_zero (baseProduct (wedgeForm (degreeSum B) B)
          (boundaryProjection n (0 : Fin (boundaryCount G R + 1))) _)
    rw [setIntegral_congr_fun hm hzero, integral_zero, mul_zero]
    symm
    by_cases hle : internalDegree V G τi S Q = q₁ + 1 + f
    · refine wedgeValue_of_degreeSum_ne ?_ _
      rw [degreeSum_append]
      show degreeSum B + (q₁ + 0) ≠ D
      exact fun hd => hdg ⟨hle, hd⟩
    · have hσ0 : σ = 0 := variedFaceForm_markForms_eq_zero hincl heta hlam hq hS hQ hh hg hle oN y
      refine wedgeValue_eq_zero_of_mem (q := q₁) ?_ _
      rw [hσ0]
      exact List.mem_append_right _ (List.mem_singleton.2 (congrArg (Sigma.mk q₁)
        (ContinuousAlternatingMap.ext fun v => rfl)))

end QuantisationTheory.BVBFV
