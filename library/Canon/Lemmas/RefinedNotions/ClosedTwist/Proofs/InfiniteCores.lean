/-
Knots of infinite order after surgery on the binding of an open book.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.InfiniteCore
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.BettiNumber
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PageAnnulus
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.NullSides
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# Knots of infinite order and surgery on a binding

A loop in a closed manifold has finite order in the first homology exactly when every map to the
circle has a logarithm along it.  Surgery framed by the pages on the binding of an open book fills
the complement of the binding with a disc along a parallel of the binding, which has finite order
there.  So knots of infinite order keep it.

## Main results

* `RefinedNotions.isOfFinAddOrder_iff_isNull`: loops of finite order.
* `RefinedNotions.HasInfiniteCore.of_bindingSurgery`: surgery on a binding.
-/

open Set Function HeegaardFloer FloerAnalysis SingularHomology Bruschlinsky
open FloerTheory.NegativeDefinite
open AlgebraicTopology ContinuousLog RefinedNotions.OpenBookClass SeibergWitten.TorsionSide
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions

/-- **Loops of finite order** are those along which every map to the circle has a logarithm. -/
theorem isOfFinAddOrder_iff_isNull {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {γ : C(Circle, M)} :
    IsOfFinAddOrder (integralH1.map γ windingOne) ↔ ∀ F : C(M, Circle), IsNull (F.comp γ) := by
  refine ⟨fun h F => ?_, fun h => by_contra fun h0 => ?_⟩
  · obtain ⟨α, hα⟩ := Manifold.exists_isWindingHom_of_compact (𝓡 3)
      (F := fun x => (F x : ℂ)) (by fun_prop) fun x => Circle.norm_coe _
    obtain ⟨g, hg⟩ := exists_lift_of_isOfFinAddOrder hα h
    exact ⟨⟨fun u => 2 * π * g u, by fun_prop⟩, fun u => Circle.ext <| (hg u).trans <| by
      simp [Circle.coe_exp]⟩
  · obtain ⟨F, α, hF, hw, hα⟩ := Manifold.exists_isWindingHom_apply_ne_zero (𝓡 3) h0
    let F' : C(M, Circle) := ⟨fun x => ⟨F x, mem_sphere_zero_iff_norm.2 (hw.2.1 x)⟩,
      hF.continuous.subtype_mk _⟩
    obtain ⟨g, hg⟩ := h F'
    have key := eq_zero_of_hasLogOn (hw.comp_continuousMap γ) ⟨fun u => g u * Complex.I,
      by fun_prop, fun u _ => (congrArg Subtype.val (hg u)).trans (Circle.coe_exp _)⟩
    exact hα (DFunLike.congr_fun key windingOne)

/-- Loops of finite order, in terms of the other generator of the homology of the circle. -/
theorem isOfFinAddOrder_windingOne {M : Type} [TopologicalSpace M] {γ : C(Circle, M)}
    (h : IsOfFinAddOrder (integralH1.map γ integralH1.circleGenerator)) :
    IsOfFinAddOrder (integralH1.map γ windingOne) := by
  obtain ⟨k, hk⟩ := integralH1.exists_zsmul_circleGenerator windingOne
  rw [hk, map_zsmul]
  exact h.zsmul

/-- **Loops in the complement of a knot of infinite order.**  A loop off the knot that has finite
order has finite order in the complement of the knot, so also after any continuous map of this. -/
theorem isOfFinAddOrder_comp_of_notMem {M N : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [SecondCountableTopology M] [PathConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    {K : Knot.Link (𝓡 3) M 1} (S : Knot.Tube K) (o : Manifold.Orientation (𝓡 3) M)
    (hS : ¬IsOfFinAddOrder (integralH1.map (coreCurve S o) integralH1.circleGenerator))
    {b : M → N} (hb : ∀ x ∉ range (K 0), ContinuousAt b x) {c : C(Circle, M)}
    (hc : ∀ u, c u ∉ range (K 0)) {d : C(Circle, N)} (hd : ∀ u, b (c u) = d u)
    (h : IsOfFinAddOrder (integralH1.map c windingOne)) :
    IsOfFinAddOrder (integralH1.map d windingOne) := by
  have := pathConnectedSpace_linkPiece S o
  have hK {x : M} (hx : x ∉ range (K 0)) : x ∈ K.complement := (K.mem_complement x).2 fun i t hi =>
    hx ⟨t, by rw [← hi, Subsingleton.elim i 0]⟩
  let c' : C(Circle, (linkPiece S o).carrier) := ⟨fun u => ⟨c u, hK (hc u)⟩, by fun_prop⟩
  let i : C((linkPiece S o).carrier, M) := (Drilling.linkPiece S o).incl
  let m : C(Circle, (linkPiece S o).carrier) :=
    ((linkPiece S o).torus (0 : Fin 1)).comp meridianCurve
  have hker : LinearMap.ker (integralH1.map i) = Submodule.span ℤ
      {integralH1.map m integralH1.circleGenerator} := by
    refine (FurtherProofs.InstantonKnot.surjective_and_ker_map
      ((TorusTubes.ofTube S o).isOpenEmbedding_tube 0)
      (Drilling.linkPiece S o).isOpenEmbedding_incl ?_ fun θ => ?_).2
    · refine (Drilling.linkPiece S o).range_incl.trans (congrArg compl (ext fun x => ?_))
      refine mem_iUnion.trans ⟨fun ⟨i, ⟨z, w⟩, (hw : w = 0), e⟩ => ⟨z, ?_⟩,
        fun ⟨z, e⟩ => ⟨0, (z, 0), rfl, e⟩⟩
      rw [← e, hw, Subsingleton.elim i 0]
    · exact congrArg (S 0) (Prod.ext rfl (by simp [meridianCurve, zeroSection]))
  have hm : IsOfFinAddOrder (integralH1.map m integralH1.circleGenerator) := by
    have := (QuotientAddGroup.eq_zero_iff _).1 (linkMeridian_eq_zero S o hS)
    rw [← integralH1.map_comp_apply] at this
    exact this
  have h1 : IsOfFinAddOrder (integralH1.map c' windingOne) := by
    obtain ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h
    have h2 : n • integralH1.map c' windingOne ∈ LinearMap.ker (integralH1.map i) := by
      rw [LinearMap.mem_ker, map_nsmul, ← integralH1.map_comp_apply]
      exact h0
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 (hker ▸ h2)
    have h3 := (DistribSMul.toAddMonoidHom _ k).isOfFinAddOrder hm
    exact IsOfFinAddOrder.of_nsmul (hk ▸ h3) hn.ne'
  let b' : C((linkPiece S o).carrier, N) := ⟨fun x => b x.1, continuous_iff_continuousAt.2 fun x =>
    (hb x.1 fun ⟨t, ht⟩ => (K.mem_complement x.1).1 x.2 0 t ht).comp
      continuous_subtype_val.continuousAt⟩
  have h2 : d = b'.comp c' := ContinuousMap.ext fun u => (hd u).symm
  rw [h2, integralH1.map_comp_apply]
  exact (integralH1.map b').toAddMonoidHom.isOfFinAddOrder h1

section Binding

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {π₀ : X.carrier → ℂ}
  (S : BindingSurgery X K π₀) (E : DualTube X S.result S.tube.1)
  (hE : ∀ y, E.toBase y ∉ S.tube.1.closedTube →
    S.cobordism.bordism.outEnd y = S.cylinder (E.toBase y, 1))
include hE

/-- The core of the solid torus of a surgery on a binding has infinite order. -/
theorem not_isOfFinAddOrder_coreCurve [SecondCountableTopology S.result.carrier] :
    ¬IsOfFinAddOrder (integralH1.map (coreCurve E.tube S.result.orientation)
      integralH1.circleGenerator) := fun h => by
  obtain ⟨θ, hθ⟩ := hasTubeAngle_of_bindingSurgery S E hE
  let τ := (TorusTubes.ofTube E.tube S.result.orientation).tube 0
  let δ : C(Circle, Circle × ℂ) := ⟨fun u => (u, 2), by fun_prop⟩
  have h1 := isOfFinAddOrder_iff_isNull.1 (isOfFinAddOrder_windingOne h) θ
  have h2 : (coreCurve E.tube S.result.orientation).Homotopic (τ.comp δ) :=
    ((ContinuousMap.Homotopic.refl τ).comp (homotopic_zeroSection δ)).symm
  rw [isNull_iff_of_homotopic ((ContinuousMap.Homotopic.refl θ).comp h2),
    isNull_iff_degree_eq_zero] at h1
  have h3 : θ.comp (τ.comp δ) = ⟨fun u => u ^ (-1 : ℤ), by fun_prop⟩ := by
    refine ContinuousMap.ext fun u => Circle.ext ?_
    have h4 := E.toBase_dualPolarMap (Complex.arg u, Real.log 2)
    refine (hθ (τ (u, 2)) _ _ (Eq.trans ?_ h4) ?_).trans ?_
    · refine congrArg E.toBase (congrArg (E.tube 0) (Prod.ext rfl ?_))
      rw [Knot.Tube.dualPolarMap, ← Complex.ofReal_exp, Real.exp_log two_pos]
      norm_num
    · rw [Complex.norm_exp, Knot.Tube.dualTurn_apply, Complex.ofReal_re, Real.exp_log two_pos]
      exact one_lt_two
    · generalize hz : (Knot.Tube.dualTurn ((Complex.arg u : ℝ), (Real.log 2 : ℂ))).2 = z
      have h5 : z.im = -Complex.arg u := hz ▸ rfl
      rw [Complex.norm_exp]
      nth_rw 1 [← Complex.re_add_im z]
      rw [Complex.exp_add, Complex.ofReal_exp, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), h5,
        ← Circle.coe_exp, Circle.exp_neg, Circle.exp_arg, ContinuousMap.coe_mk, zpow_neg_one]
  rw [h3, Circle.degree_zpow] at h1
  exact absurd h1 (by norm_num)

/-- **Surgery on a binding keeps the infinite order** of knots off the binding. -/
theorem HasInfiniteCore.of_bindingSurgery {C : Knot.Link (𝓡 3) X.carrier 1}
    {C' : Knot.Link (𝓡 3) S.result.carrier 1} (hC : HasInfiniteCore C)
    (h : ∀ t, E.toBase (C' 0 t) = C 0 t) (hK : ∀ t, C 0 t ∉ range (K 0)) :
    HasInfiniteCore C' := fun c hc hfin => by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) S.result.carrier
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) S.result.carrier
  have : PathConnectedSpace S.result.carrier :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have h1 (u : Circle) : E.toBase (c u) = C 0 (Complex.arg u) := by
    rw [← h, ← hc, Circle.exp_arg]
  have h2 (u : Circle) : c u ∉ range (E.knot 0) := fun hu =>
    hK _ (h1 u ▸ (E.toBase_mem_core_iff _).2 hu)
  let d : C(Circle, X.carrier) := ⟨fun u => E.toBase (c u), continuous_iff_continuousAt.2 fun u =>
    ((E.contMDiffAt_toBase _ (h2 u)).continuousAt).comp c.continuous.continuousAt⟩
  exact hC d (fun t => (congrArg E.toBase (hc t)).trans (h t)) (isOfFinAddOrder_comp_of_notMem
    E.tube S.result.orientation (not_isOfFinAddOrder_coreCurve S E hE)
    (fun x hx => (E.contMDiffAt_toBase x hx).continuousAt) h2 (fun _ => rfl) hfin)

end Binding

end RefinedNotions
