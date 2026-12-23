/-
Half plane charts seen from a collar of the boundary.
-/
import Canon.Lemmas.OpenClosedTFT.Boundary.ManifoldArcs
import Canon.Lemmas.OpenClosedTFT.Smoothing.Orientation
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.LinearAlgebra.Orientation.ProdLine
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Half plane charts seen from a collar of the boundary

Let a surface with boundary carry a collar of its boundary over a closed oriented one-manifold,
reversing orientation, and an orientation-preserving half plane chart, inward coordinate first.
Read in the one-manifold, the edge of the chart, run by decreasing edge coordinate, is a positive
arc.

## Main results

* `OpenClosedTFT.deriv_edge_neg`: the sign.
* `OpenClosedTFT.isPositiveArc_edge`: the arc.
-/

open Function Set Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace OpenClosedTFT

open Manifold (lineOrientation)

/-- The point of the edge of the half plane with edge coordinate `u`. -/
def edgePoint (u : ℝ) : EuclideanHalfSpace 2 := ⟨!₂[0, u], by simp⟩

/-- The coordinates of a point of the edge depend affinely on it. -/
theorem edgePoint_val (u : ℝ) :
    (edgePoint u).1 = u • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
  ext i
  fin_cases i <;> simp [edgePoint]

/-- The edge is continuous. -/
theorem continuous_edgePoint : Continuous edgePoint := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
  show Continuous fun u => (edgePoint u).1
  simp only [edgePoint_val]
  fun_prop

/-- The edge is smooth. -/
theorem contMDiff_edgePoint : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ edgePoint := by
  refine contMDiff_iff.2 ⟨continuous_edgePoint, fun x y => ?_⟩
  have h : ContDiff ℝ ∞ fun u : ℝ => (edgePoint u).1 := by
    simp only [edgePoint_val]
    fun_prop
  simp only [extChartAt, mfld_simps]
  exact h.contDiffOn

/-- The velocity of the edge. -/
theorem mfderiv_edgePoint (u : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) edgePoint u (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      EuclideanSpace.single 1 1 := by
  have h : HasFDerivAt (fun u : ℝ => (edgePoint u).1)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) u := by
    simp only [edgePoint_val]
    exact ((ContinuousLinearMap.id ℝ ℝ).smulRight _).hasFDerivAt
  have hm : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) edgePoint u
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) := by
    refine ⟨continuous_edgePoint.continuousAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, mfld_simps]
    exact h.hasFDerivWithinAt
  rw [hm.mfderiv]
  exact one_smul ℝ _

/-- Let `F` map the half plane near an edge point to the product of the half line and the line,
sending the edge to the bottom, and reverse the standard orientations there.  Then along the
edge its second coordinate decreases: its derivative is negative. -/
theorem deriv_edge_neg {u₀ : ℝ} {F : EuclideanHalfSpace 2 → EuclideanHalfSpace 1 × ℝ}
    (hF : MDifferentiableAt (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) F (edgePoint u₀))
    (hedge : ∀ᶠ u in 𝓝 u₀, (F (edgePoint u)).1.1 0 = 0)
    (ho : planeOrientation.PreservesAt (-(BordismB.halfLine.prod lineOrientation)) F
      (edgePoint u₀)) :
    deriv (fun u => (F (edgePoint u)).2) u₀ < 0 := by
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℝ :=
    mfderiv (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) F (edgePoint u₀) with hL
  set P : EuclideanSpace ℝ (Fin 1) × ℝ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ ℝ) with hP
  -- inwards the first coordinate does not decrease
  have h00 : 0 ≤ P (L (EuclideanSpace.single 0 1)) := by
    have hw := (hF.hasMFDerivAt).2
    have hx : extChartAt (𝓡∂ 2) (edgePoint u₀) (edgePoint u₀) = (edgePoint u₀).1 := by
      simp [extChartAt]
      rfl
    have hw' := P.hasFDerivAt.comp_hasFDerivWithinAt _ hw
    have hmin : IsLocalMinOn (P ∘ writtenInExtChartAt (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (edgePoint u₀) F) (range (𝓡∂ 2))
        (extChartAt (𝓡∂ 2) (edgePoint u₀) (edgePoint u₀)) := by
      refine Eventually.of_forall fun z => ?_
      have h0 : (F (edgePoint u₀)).1.1 0 = 0 := hedge.self_of_nhds
      simp only [comp_apply, hP, writtenInExtChartAt, extChartAt, mfld_simps,
        ContinuousLinearMap.comp_apply]
      exact h0.le.trans ((F ((𝓡∂ 2).symm z)).1.2)
    have hcone : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
        posTangentConeAt (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) (edgePoint u₀) (edgePoint u₀)) := by
      rw [hx]
      have := sub_mem_posTangentConeAt_of_segment_subset (s := range (𝓡∂ 2))
        (x := (edgePoint u₀).1) (y := (edgePoint u₀).1 + EuclideanSpace.single 0 1)
        ((𝓡∂ 2).convex_range.segment_subset ⟨edgePoint u₀, rfl⟩ ?_)
      · simpa using this
      · rw [range_modelWithCornersEuclideanHalfSpace]
        simp [edgePoint]
    exact hmin.hasFDerivWithinAt_nonneg hw' hcone
  -- along the edge the first coordinate is constant
  set G : ℝ → EuclideanHalfSpace 1 × ℝ := fun u => F (edgePoint u) with hG
  have hGd : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) G u₀ :=
    hF.comp u₀ ((contMDiff_edgePoint u₀).mdifferentiableAt (by simp))
  have hcol : mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) G u₀ (1 : ℝ) =
      L (EuclideanSpace.single 1 1) := by
    rw [show G = F ∘ edgePoint from rfl,
      mfderiv_comp u₀ hF ((contMDiff_edgePoint u₀).mdifferentiableAt (by simp))]
    exact congrArg L (mfderiv_edgePoint u₀)
  have hGeq : G =ᶠ[𝓝 u₀] fun u => ((⟨0, le_rfl⟩ : EuclideanHalfSpace 1), (G u).2) := by
    filter_upwards [hedge] with u hu
    refine Prod.ext (Subtype.ext ?_) rfl
    ext i
    fin_cases i
    exact hu
  have h2d : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u => (G u).2) u₀ := hGd.snd
  have hcol' : L (EuclideanSpace.single 1 1) = ((0 : EuclideanSpace ℝ (Fin 1)),
      deriv (fun u => (G u).2) u₀) := by
    rw [← hcol, hGeq.mfderiv_eq, mfderiv_prodMk mdifferentiableAt_const h2d, mfderiv_const,
      mfderiv_eq_fderiv]
    refine Prod.ext rfl ?_
    show fderiv ℝ (fun u => (G u).2) u₀ 1 = _
    exact fderiv_apply_one_eq_deriv
  -- the sign of the determinant
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hn' : finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = 2 := by
    rw [Module.finrank_prod, hE, finrank_self]
  set e := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis with he
  set f := Basis.singleton (Fin 1) ℝ with hf
  let B : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) := (e.prod f).reindex finSumFinEquiv
  have hb : planeOrientation.toFun (edgePoint u₀) =
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr hn.symm)).orientation :=
    (Basis.orientation_reindex _ _).symm
  have hb' : (BordismB.halfLine.prod lineOrientation).toFun (F (edgePoint u₀)) =
      (B.reindex (finCongr hn'.symm)).orientation :=
    _root_.Orientation.prod_orientation_of_finrank_eq_one hE (finrank_self ℝ) hn' e f B
      (_root_.Orientation.prod_reindex_finSumFinEquiv_zero e f)
      (_root_.Orientation.prod_reindex_finSumFinEquiv_one e f)
  by_contra! hge
  have hbij : Bijective L := by
    obtain ⟨A, hA, -⟩ := ho
    have : ⇑L = ⇑A := funext fun v => (hA v).symm
    rw [this]
    exact A.bijective
  have hne : deriv (fun u => (G u).2) u₀ ≠ 0 := by
    intro h
    have h0 : L (EuclideanSpace.single 1 1) = L 0 := by rw [hcol', h, map_zero]; rfl
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hbij.1 h0)
  have hpos : 0 < P (L (EuclideanSpace.single 0 1)) := by
    refine h00.lt_of_ne' fun h => ?_
    obtain ⟨w, hw⟩ := hbij.2 (EuclideanSpace.single 0 1, 0)
    have hw2 : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp
    have := congrArg P hw
    rw [hw2, map_add, map_smul, map_smul, hcol', map_add, map_smul, map_smul, h] at this
    simp [hP] at this
  have key : ∀ (v : Fin 2 → EuclideanSpace ℝ (Fin 1) × ℝ) (d : ℝ), 0 < (v 0).1 0 →
      v 1 = (0, d) → 0 < d → 0 < B.det v := by
    intro v d h0 h1 hd
    have hr : ∀ w, B.repr w 0 = w.1 0 ∧ B.repr w 1 = w.2 := fun w => by
      have e0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
      have e1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
      constructor
      · show ((e.prod f).reindex finSumFinEquiv).repr w 0 = _
        rw [Basis.repr_reindex_apply, e0]
        simp [he]
      · show ((e.prod f).reindex finSumFinEquiv).repr w 1 = _
        rw [Basis.repr_reindex_apply, e1]
        simp [hf]
    rw [Basis.det_apply, Matrix.det_fin_two]
    simpa [Basis.toMatrix_apply, (hr _).1, (hr _).2, h1] using mul_pos h0 hd
  refine ho.not_neg ?_
  rw [Manifold.Orientation.neg_neg]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos hn hn'
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis B hb hb' ?_
  refine key (fun i => L ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i))
    (deriv (fun u => (G u).2) u₀) ?_ ?_ (hge.lt_of_ne' hne)
  · rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact hpos
  · rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact hcol'

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The edge of the half plane is its boundary. -/
theorem isBoundaryPoint_edgePoint (u : ℝ) : (𝓡∂ 2).IsBoundaryPoint (edgePoint u) := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [extChartAt, edgePoint]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] in
/-- The edge of a half plane chart lies on the bottom of a collar of the boundary. -/
theorem exists_bottom_edge {N : Type*} [IsManifold (𝓡∂ 2) ∞ S]
    {c : EuclideanHalfSpace 1 × N → S}
    (hb : (𝓡∂ 2).boundary S = c '' {p | p.1.1 0 = 0}) {e : EuclideanHalfSpace 2 → S}
    (he : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e) (u : ℝ) :
    ∃ x : N, c (⟨0, le_rfl⟩, x) = e (edgePoint u) := by
  have h : e (edgePoint u) ∈ (𝓡∂ 2).boundary S := by
    rw [← mem_preimage, IsLocalDiffeomorph.preimage_boundary (by simp) he]
    exact isBoundaryPoint_edgePoint u
  rw [hb] at h
  obtain ⟨⟨p, x⟩, hp, hx⟩ := h
  refine ⟨x, ?_⟩
  rw [← hx]
  congr 2
  apply Subtype.ext
  ext i
  fin_cases i
  exact hp.symm

variable {o : Manifold.Orientation (𝓡∂ 2) S} {N : BordismB.ClosedOrientedManifold 1}
  {c : EuclideanHalfSpace 1 × N.carrier → S} {e : EuclideanHalfSpace 2 → S}

/-- **The edge of a half plane chart is a positive arc of the boundary, run by decreasing edge
coordinate.** -/
theorem isPositiveArc_edge (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c)
    (hci : Injective c) (hco : (BordismB.halfLine.prod N.orientation).Reverses o c)
    (he : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e) (hei : Injective e)
    (heo : planeOrientation.Preserves o e) {a : ℝ → N.carrier}
    (ha : ∀ u, c (⟨0, le_rfl⟩, a u) = e (edgePoint u)) :
    IsPositiveArc N fun t => a (-t) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set z : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩ with hz
  have hbot : Topology.IsClosedEmbedding fun x => c (z, x) :=
    (hc.contMDiff.continuous.comp (Continuous.prodMk_right z)).isClosedEmbedding
      fun x y h => (Prod.ext_iff.1 (hci h)).2
  have hcont : Continuous a := by
    rw [hbot.isInducing.continuous_iff]
    simpa [comp_def, ha] using he.contMDiff.continuous.comp continuous_edgePoint
  have hinj : Injective a := fun u v h => by
    have h1 : edgePoint u = edgePoint v := hei (by rw [← ha, ← ha, h])
    simpa [edgePoint] using congrArg (fun p : EuclideanHalfSpace 2 => p.1 1) h1
  -- a parameter near the point at time `0`
  obtain ⟨⟨i, w⟩, hiw⟩ := N.bijective_param.2 (a 0)
  obtain ⟨u₀, rfl⟩ := Circle.exp_surjective w
  set k : ℝ → N.carrier := fun u => N.param i (Circle.exp u) with hk
  have hku₀ : k u₀ = a 0 := hiw
  have hkl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ k u₀ :=
    IsLocalDiffeomorphAt.comp (hf := Manifold.isLocalDiffeomorph_circleExp u₀)
      (hg := (N.isParam_param i).isLocalDiffeomorph _)
  have hkp : ∀ u, lineOrientation.PreservesAt N.orientation k u := fun u =>
    Manifold.Orientation.PreservesAt.comp (M' := BordismB.circle.carrier)
      (o' := BordismB.circle.orientation) (g := N.param i) ((N.isParam_param i).preserves _)
      (Surface.preserves_circleExp u) ((N.isParam_param i).isLocalDiffeomorph.mdifferentiable hn _)
      (Manifold.mdifferentiableAt_circleExp _)
  -- the chart, read in the collar and the parameter
  set g : EuclideanHalfSpace 1 × ℝ → S := fun q => c (q.1, k q.2) with hg
  have hgl : IsLocalDiffeomorphAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ g (z, u₀) :=
    IsLocalDiffeomorphAt.comp (hf := IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph z) hkl)
      (hg := hc _)
  have hgz : g (z, u₀) = e (edgePoint 0) := by rw [hg, ← ha 0, ← hku₀]
  set F : EuclideanHalfSpace 2 → EuclideanHalfSpace 1 × ℝ := fun y => hgl.localInverse (e y)
  have hFd : MDifferentiableAt (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) F (edgePoint 0) :=
    MDifferentiableAt.comp (edgePoint 0)
      ((hgz ▸ hgl.localInverse_contMDiffAt).mdifferentiableAt hn) ((he _).mdifferentiableAt hn)
  have hF0 : F (edgePoint 0) = (z, u₀) := by
    rw [show F (edgePoint 0) = hgl.localInverse (g (z, u₀)) by rw [hgz]]
    exact hgl.localInverse_eventuallyEq_left.self_of_nhds
  have hgF : g ∘ F =ᶠ[𝓝 (edgePoint 0)] e := by
    have := (hgl.localInverse_eventuallyEq_right)
    rw [hgz] at this
    exact (he.contMDiff.continuous.continuousAt (x := edgePoint 0)).eventually this
  have hgp : (-(BordismB.halfLine.prod lineOrientation)).PreservesAt o g (z, u₀) := by
    have h1 : (BordismB.halfLine.prod lineOrientation).PreservesAt
        (BordismB.halfLine.prod N.orientation) (Prod.map id k) (z, u₀) :=
      Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
        (hkp u₀) mdifferentiableAt_id (hkl.mdifferentiableAt hn)
    have h2 : (BordismB.halfLine.prod lineOrientation).PreservesAt (-o) g (z, u₀) :=
      Manifold.Orientation.PreservesAt.comp (g := c) (f := Prod.map id k)
        (hco _) h1
        ((hc _).mdifferentiableAt hn) ((IsLocalDiffeomorphAt.prodMap
          ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph z)
          hkl).mdifferentiableAt hn)
    simpa [Manifold.Orientation.neg_neg] using h2.neg_neg
  have hFp : planeOrientation.PreservesAt (-(BordismB.halfLine.prod lineOrientation)) F
      (edgePoint 0) :=
    Manifold.Orientation.PreservesAt.of_comp_left (g := g) (hF0 ▸ hgp)
      ((heo _).congr_of_eventuallyEq hgF.symm)
      (hF0 ▸ hgl.mdifferentiableAt hn) hFd
  have hFa : ∀ᶠ u in 𝓝 (0 : ℝ), F (edgePoint u) = (z, hkl.localInverse (a u)) := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), k (hkl.localInverse (a u)) = a u :=
      hcont.continuousAt.eventually (hku₀ ▸ hkl.localInverse_eventuallyEq_right)
    have h2 : ContinuousAt (fun u => hkl.localInverse (a u)) 0 :=
      ((hku₀ ▸ hkl.localInverse_contMDiffAt).continuousAt).comp hcont.continuousAt
    have h3 : hkl.localInverse (a 0) = u₀ := by
      rw [← hku₀]
      exact hkl.localInverse_eventuallyEq_left.self_of_nhds
    have h4 : ∀ᶠ u in 𝓝 (0 : ℝ), hgl.localInverse (g (z, hkl.localInverse (a u))) =
        (z, hkl.localInverse (a u)) := by
      have h5 : Tendsto (fun u => (z, hkl.localInverse (a u))) (𝓝 (0 : ℝ)) (𝓝 (z, u₀)) := by
        simpa [ContinuousAt, h3] using (continuousAt_const (y := z)).prodMk h2
      exact h5.eventually hgl.localInverse_eventuallyEq_left
    filter_upwards [h1, h4] with u hu hu'
    rw [← hu']
    show hgl.localInverse (e (edgePoint u)) = hgl.localInverse (c (z, k (hkl.localInverse (a u))))
    rw [hu, ha]
  have hneg := deriv_edge_neg hFd (hFa.mono fun u hu => by rw [hu]; rfl) hFp
  have hd : deriv (fun u => hkl.localInverse (a u)) 0 < 0 := by
    refine lt_of_eq_of_lt (Filter.EventuallyEq.deriv_eq ?_) hneg
    filter_upwards [hFa] with u hu
    rw [hu]
  set h : ℝ → ℝ := fun t => hkl.localInverse (a (-t)) with hh
  have hdiff : DifferentiableAt ℝ (fun u => hkl.localInverse (a u)) 0 :=
    differentiableAt_of_deriv_ne_zero hd.ne
  have hderiv : HasDerivAt h (-deriv (fun u => hkl.localInverse (a u)) 0) 0 := by
    have := (neg_zero (G := ℝ)).symm ▸ hdiff.hasDerivAt
    simpa [hh, comp_def] using HasDerivAt.comp (0 : ℝ) this (hasDerivAt_neg (0 : ℝ))
  have hkh : (k ∘ h) =ᶠ[𝓝 0] fun t => a (-t) := by
    have h0 : ContinuousAt (fun t => a (-t)) 0 := (hcont.comp continuous_neg).continuousAt
    exact h0.eventually (by simp only [neg_zero]; exact hku₀ ▸ hkl.localInverse_eventuallyEq_right)
  have hk0 : h 0 = u₀ := by
    simp only [hh, neg_zero, ← hku₀]
    exact hkl.localInverse_eventuallyEq_left.self_of_nhds
  have hhd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) h 0 := hderiv.differentiableAt.mdifferentiableAt
  have hkd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) k (h 0) := hk0 ▸ hkl.mdifferentiableAt hn
  refine ⟨(hcont.comp continuous_neg).continuousOn, fun s _ t _ h => neg_injective (hinj h),
    (hkd.comp 0 hhd).congr_of_eventuallyEq hkh.symm, ?_⟩
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ hkh
  refine Manifold.Orientation.PreservesAt.comp (hkp _) ?_ hkd hhd
  exact Manifold.Orientation.preservesAt_real_of_deriv_pos rfl rfl (by
    rw [hderiv.deriv]
    linarith)

end OpenClosedTFT
