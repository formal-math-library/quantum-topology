/-
Edges of interior collapses read in the charts of a piece.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.InteriorEdges
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.CollapseLimit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.MovingForms
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.Transport

/-!
# The limit of an edge in another chart

At a collapse at an interior point a form on pairs, read through a smooth change of coordinates in
terms of a form with a smooth extension to blown-up pairs, has at each edge a limit given by that
extension.  The second differential of the change of coordinates enters only through the variation
of the base point.

## Main definitions

* `QuantisationTheory.BVBFV.Union.edgeLimitForm`: the form of an edge given by an extension.

## Main results

* `QuantisationTheory.BVBFV.Union.tendsto_edge_chartChange`: **the limit.**
* `QuantisationTheory.BVBFV.Union.nearbyExtension_radial_eq_zero_of_degree`: it kills radial vectors.
* `QuantisationTheory.BVBFV.Union.exists_interiorChartChange`: the change of charts of a piece.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n j : ℕ}

/-- The form of an edge in base point and direction given by an extension to blown-up pairs. -/
def edgeLimitForm {q : ℕ} (F : NearbyPair n → NearbyPair n [⋀^Fin q]→L[ℝ] ℝ)
    (Y w : EuclideanSpace ℝ (Fin (n + 1))) :
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ :=
  (F (0, 1, Y, 0, w)).compContinuousLinearMap (directionEmbedding n)

/-- The variation of base point and direction of an edge in changed coordinates. -/
def changedEdgeDeriv (ψ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (X : EuclideanSpace ℝ (Fin (n + 1))) (c ε : ℝ) (u : ConfigurationVector n j 1)
    (a b : Fin (j + 2)) :
    InteriorSpace n j →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
  ((fderiv ℝ ψ X).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (c⁻¹ • ((fderiv ℝ (fderiv ℝ ψ) X (interiorRelative ε u b) -
          fderiv ℝ (fderiv ℝ ψ) X (interiorRelative ε u a)).comp (ContinuousLinearMap.fst ℝ _ _) +
      ((fderiv ℝ ψ X).comp (interiorRelativeDeriv b - interiorRelativeDeriv a)).comp
        (ContinuousLinearMap.snd ℝ _ _)))

/-- An interior point has a positive first coordinate in a chart at it, and the target of that
chart is a neighbourhood of it. -/
theorem interior_chart_facts {P : PolarisedManifold n} {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    (extChartAt (𝓡∂ (n + 1)) x).target ∈ 𝓝 (extChartAt (𝓡∂ (n + 1)) x x) ∧
      0 < extChartAt (𝓡∂ (n + 1)) x x 0 := by
  refine ⟨mem_interior_iff_mem_nhds.1 ((ModelWithCorners.isInteriorPoint_iff).1 hx), ?_⟩
  have h := hx
  rwa [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace] at h

/-- At vanishing scale an extension of a form of any degree annihilates the radial vectors. -/
theorem nearbyExtension_radial_eq_zero_of_degree {P : PolarisedManifold n} {q : ℕ}
    {η : P.PairForm q} {x : P.M} {F : NearbyPair n → NearbyPair n [⋀^Fin q]→L[ℝ] ℝ}
    (hF : IsNearbyExtension P x η F)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : w ≠ 0)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) (i : Fin q)
    (s : ℝ) (hv : v i = (0, s • w)) :
    edgeLimitForm F (extChartAt (𝓡∂ (n + 1)) x x) w v = 0 := by
  set e := extChartAt (𝓡∂ (n + 1)) x with he
  set X := e x with hX
  obtain ⟨hnhds, hX0⟩ := interior_chart_facts hx
  have hh : (WithLp.toLp 2 (Fin.cons 0 fun _ : Fin n => (0 : ℝ)) :
      EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
    ext l; refine Fin.cases ?_ (fun i => ?_) l <;> simp
  let c : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → NearbyPair n := fun r w => (0, 1, X, r, w)
  have hmap : ∀ p r w, nearbyPairMap ((0, 1, p, r, w) : NearbyPair n) = (p, p + r • w) :=
    fun p r w => by simp [nearbyPairMap, hh]
  have hmem : ∀ {p w : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}, 0 ≤ r → w ≠ 0 → p ∈ e.target →
      p + r • w ∈ e.target → 0 < p 0 → 0 ≤ (p + r • w) 0 →
      ((0, 1, p, r, w) : NearbyPair n) ∈ nearbyPairDomain P x := by
    intro p w r hr hw h1 h2 h3 h4
    refine ⟨zero_le_one, hr, hw, h3.le, h4, Or.inl h3, ?_, ?_⟩
    · rw [hmap]; exact h1
    · rw [hmap]; exact h2
  have hc : ∀ w, w ≠ 0 → ∀ᶠ r in 𝓝 (0 : ℝ), 0 ≤ r → c r w ∈ nearbyPairDomain P x := fun w hw => by
    have ht : Tendsto (fun r : ℝ => X + r • w) (𝓝 0) (𝓝 X) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp [hX])
    filter_upwards [ht hnhds, ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.tendsto
      X).comp ht |>.eventually (eventually_gt_nhds hX0)] with r h1 h2 hr
    exact hmem hr hw (mem_of_mem_nhds hnhds) h1 hX0 (le_of_lt h2)
  show F (c 0 w) (directionEmbedding n ∘ v) = 0
  let ξ : ℝ → NearbyPair n := fun r => s • (0, 0, 0, -r, w)
  let V : ℝ → Fin q → NearbyPair n := fun r => Function.update (directionEmbedding n ∘ v) i (ξ r)
  have hV0 : V 0 = directionEmbedding n ∘ v := by
    refine Function.update_eq_self_iff.2 ?_
    simp [ξ, directionEmbedding, hv]
  have hlim : Tendsto (fun r => F (c r w) (V r)) (𝓝[>] 0) (𝓝 (F (c 0 w) (V 0))) := by
    have h0 : c 0 w ∈ nearbyPairDomain P x :=
      (hc w hw).self_of_nhds le_rfl
    have h1 : Tendsto (fun r => c r w) (𝓝[>] 0) (𝓝[nearbyPairDomain P x] c 0 w) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((by fun_prop : Continuous fun r => c r w).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds (hc w hw), self_mem_nhdsWithin] with r h hr
        exact h (le_of_lt hr)
    have h2 : Tendsto V (𝓝[>] 0) (𝓝 (V 0)) :=
      (((continuous_const.update i (by fun_prop : Continuous ξ))).tendsto 0).mono_left
        nhdsWithin_le_nhds
    exact (continuous_eval.tendsto _).comp
      (((hF.1.continuousOn (c 0 w) h0).tendsto.comp h1).prodMk_nhds h2)
  have hz : ∀ᶠ r in 𝓝[>] (0 : ℝ), F (c r w) (V r) = 0 := by
    filter_upwards [nhdsWithin_le_nhds (hc w hw), self_mem_nhdsWithin] with r h (hr : 0 < r)
    have hD : fderiv ℝ nearbyPairMap (c r w) (ξ r) = 0 := by
      have hd := ((contDiff_nearbyPairMap (n := n)).differentiable (by simp) (c r w))
      have h1 : HasDerivAt (fun s : ℝ =>
          nearbyPairMap (c r w + s • ((0, 0, 0, -r, w) : NearbyPair n)))
          (fderiv ℝ nearbyPairMap (c r w) (0, 0, 0, -r, w)) 0 :=
        hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
          ((((hasDerivAt_id (0 : ℝ)).smul_const ((0, 0, 0, -r, w) : NearbyPair n)).const_add
            (c r w)).congr_deriv (by simp)) (by simp)
      have h2 : HasDerivAt (fun s : ℝ =>
          nearbyPairMap (c r w + s • ((0, 0, 0, -r, w) : NearbyPair n))) 0 0 := by
        have : (fun s : ℝ => nearbyPairMap
            (c r w + s • ((0, 0, 0, -r, w) : NearbyPair n))) =
            fun s => (X, X + (r * (1 - s ^ 2)) • w) := funext fun s => by
          simp only [c, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, hmap]
          rw [smul_eq_mul]
          congr 1
          module
        rw [this]
        exact HasDerivAt.congr_deriv (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) X)
          ((((hasDerivAt_pow 2 (0 : ℝ)).const_sub 1).const_mul r).smul_const w |>.const_add X))
          (by simp)
      rw [show ξ r = s • ((0, 0, 0, -r, w) : NearbyPair n) from rfl, map_smul, h1.unique h2,
        smul_zero]
    rw [hF.2 (c r w) (h hr.le) one_pos hr, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact ContinuousAlternatingMap.map_coord_zero _ i (by simp [V, hD])
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' (hz.mono fun r hr => hr.symm)) hlim
  rw [hV0] at this
  exact this.symm

/-- **The limit of an edge in changed coordinates.** -/
theorem tendsto_edge_chartChange {P A : PolarisedManifold n} {x : P.M} {x' : A.M}
    {q : ℕ} {η : P.PairForm q} {η' : A.PairForm q}
    {F : NearbyPair n → NearbyPair n [⋀^Fin q]→L[ℝ] ℝ}
    (hF : IsNearbyExtension A x' η' F) (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    (hx' : (𝓡∂ (n + 1)).IsInteriorPoint x')
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hψ : ContDiff ℝ ∞ ψ)
    (hψx : ψ (extChartAt (𝓡∂ (n + 1)) x x) = extChartAt (𝓡∂ (n + 1)) x' x')
    (hinj : Injective (fderiv ℝ ψ (extChartAt (𝓡∂ (n + 1)) x x)))
    (hread : ∀ᶠ z in 𝓝 (extChartAt (𝓡∂ (n + 1)) x x, extChartAt (𝓡∂ (n + 1)) x x), z.1 ≠ z.2 →
      Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) η z =
        (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x', x') η'
          (Prod.map ψ ψ z)).compContinuousLinearMap (fderiv ℝ (Prod.map ψ ψ) z))
    {c : ℝ} (hc : 0 < c) (ε : ℝ) (u : ConfigurationVector n j 1) {a b : Fin (j + 2)}
    (hab : interiorRelative ε u a ≠ interiorRelative ε u b) :
    Tendsto (fun t =>
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ
        from η (interiorPoints x ε t (0, u) a, interiorPoints x ε t (0, u) b)
        ).compContinuousLinearMap
        ((show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z a)
            (0, u)).prod
        (show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z b)
            (0, u))))
      (𝓝[>] 0)
      (𝓝 ((edgeLimitForm F (extChartAt (𝓡∂ (n + 1)) x' x')
          (c⁻¹ • fderiv ℝ ψ (extChartAt (𝓡∂ (n + 1)) x x)
            (interiorRelative ε u b - interiorRelative ε u a))).compContinuousLinearMap
        (changedEdgeDeriv ψ (extChartAt (𝓡∂ (n + 1)) x x) c ε u a b))) := by
  set e := extChartAt (𝓡∂ (n + 1)) x with he
  set e' := extChartAt (𝓡∂ (n + 1)) x' with he'
  set X := e x with hX
  set Y := e' x' with hY
  obtain ⟨hnhds, hX0⟩ := interior_chart_facts hx
  obtain ⟨hnhds', hY0⟩ := interior_chart_facts hx'
  set B := fderiv ℝ ψ X with hB
  set r := interiorRelative ε u with hr
  set W := c⁻¹ • B (r b - r a) with hW
  have hW0 : W ≠ 0 := by
    refine smul_ne_zero (inv_ne_zero hc.ne') fun h => hab (sub_eq_zero.1 (hinj ?_)).symm
    rw [h, map_zero]
  have hψd : ∀ z, HasFDerivAt ψ (fderiv ℝ ψ z) z := fun z =>
    (hψ.differentiable (by simp) z).hasFDerivAt
  have hψ2 : Differentiable ℝ (fderiv ℝ ψ) :=
    (hψ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hψc : Continuous ψ := hψ.continuous
  let g : Fin (j + 2) → ℝ → InteriorSpace n j → EuclideanSpace ℝ (Fin (n + 1)) := fun v t z =>
    X + z.1 + t • interiorRelative ε z.2 v
  let L : Fin (j + 2) → ℝ → InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun v t =>
    ContinuousLinearMap.fst ℝ _ _ +
      t • (interiorRelativeDeriv v).comp (ContinuousLinearMap.snd ℝ _ _)
  let D : Fin (j + 2) → ℝ → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    fun v t => fderiv ℝ ψ (X + t • r v)
  let C : ℝ → InteriorSpace n j → NearbyPair n := fun t z =>
    (0, 1, ψ (g a t z), c * t, (c * t)⁻¹ • (ψ (g b t z) - ψ (g a t z)))
  let A' : ℝ → InteriorSpace n j →L[ℝ] NearbyPair n := fun t =>
    (0 : InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
      ((0 : InteriorSpace n j →L[ℝ] ℝ).prod
      (((D a t).comp (L a t)).prod
        ((0 : InteriorSpace n j →L[ℝ] ℝ).prod
          ((c * t)⁻¹ • ((D b t).comp (L b t) - (D a t).comp (L a t))))))
  let A₀ : InteriorSpace n j →L[ℝ] NearbyPair n :=
    (directionEmbedding n).comp (changedEdgeDeriv ψ X c ε u a b)
  have hg : ∀ v t (z : InteriorSpace n j), HasFDerivAt (g v t) (L v t) z := fun v t z =>
    ((hasFDerivAt_fst).const_add X).add
      (((hasFDerivAt_interiorRelative ε z.2 v).comp z hasFDerivAt_snd).const_smul t)
  have hg0 : ∀ v t, g v t (0, u) = X + t • r v := fun v t => by simp [g, r]
  have hψg : ∀ v t, HasFDerivAt (fun z => ψ (g v t z)) ((D v t).comp (L v t)) (0, u) := by
    intro v t
    have h := (hψd (g v t (0, u))).comp (0, u) (hg v t (0, u))
    rw [hg0] at h
    exact h
  have hC : ∀ t, HasFDerivAt (C t) (A' t) (0, u) := fun t => by
    refine (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk ((hψg a t).prodMk
      ((hasFDerivAt_const _ _).prodMk ?_)))
    exact ((hψg b t).sub (hψg a t)).const_smul ((c * t)⁻¹)
  have hpath : ∀ v, Tendsto (fun t : ℝ => X + t • r v) (𝓝[>] 0) (𝓝 X) := fun v =>
    ((by fun_prop : Continuous fun t : ℝ => X + t • r v).tendsto' 0 X (by simp)).mono_left
      nhdsWithin_le_nhds
  have hline : ∀ v, HasDerivAt (fun t : ℝ => X + t • r v) (r v) 0 := fun v => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (r v)).const_add X
  -- difference quotients
  have hquot : Tendsto (fun t => (c * t)⁻¹ • (ψ (X + t • r b) - ψ (X + t • r a))) (𝓝[>] 0)
      (𝓝 W) := by
    have h : HasDerivAt (fun t : ℝ => ψ (X + t • r b) - ψ (X + t • r a)) (B (r b - r a)) 0 := by
      rw [map_sub]
      exact ((hψd X).comp_hasDerivAt_of_eq 0 (hline b) (by simp)).sub
        ((hψd X).comp_hasDerivAt_of_eq 0 (hline a) (by simp))
    refine (((hasDerivAt_iff_tendsto_slope_zero.1 h).mono_left
      (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')).const_smul c⁻¹).congr fun t => ?_
    simp [smul_smul, mul_comm]
  have hD : ∀ v, Tendsto (fun t => D v t) (𝓝[>] 0) (𝓝 B) := fun v =>
    (hψ2.continuous.tendsto X).comp (hpath v)
  have hDquot : Tendsto (fun t => t⁻¹ • (D b t - D a t)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ ψ) X (r b) - fderiv ℝ (fderiv ℝ ψ) X (r a))) := by
    have h : HasDerivAt (fun t : ℝ => D b t - D a t)
        (fderiv ℝ (fderiv ℝ ψ) X (r b) - fderiv ℝ (fderiv ℝ ψ) X (r a)) 0 :=
      ((hψ2 X).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline b) (by simp)).sub
        ((hψ2 X).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline a) (by simp))
    refine ((hasDerivAt_iff_tendsto_slope_zero.1 h).mono_left
      (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')).congr fun t => ?_
    simp [D]
  have hA' : Tendsto A' (𝓝[>] 0) (𝓝 A₀) := by
    refine tendsto_clm_of_apply fun z => ?_
    have hDz : ∀ (v : Fin (j + 2)) (y : EuclideanSpace ℝ (Fin (n + 1))),
        Tendsto (fun t => D v t y) (𝓝[>] 0) (𝓝 (B y)) := fun v y =>
      ((ContinuousLinearMap.apply ℝ _ y).continuous.tendsto B).comp (hD v)
    have h₁ : Tendsto (fun t => D a t (L a t z)) (𝓝[>] 0) (𝓝 (B z.1)) := by
      have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have := (hDz a z.1).add (h0.smul (hDz a (interiorRelativeDeriv a z.2)))
      simpa [L] using this
    have h₂ : Tendsto (fun t => (c * t)⁻¹ • (D b t (L b t z) - D a t (L a t z))) (𝓝[>] 0)
        (𝓝 (c⁻¹ • (fderiv ℝ (fderiv ℝ ψ) X (r b) z.1 - fderiv ℝ (fderiv ℝ ψ) X (r a) z.1 +
          B (interiorRelativeDeriv b z.2 - interiorRelativeDeriv a z.2)))) := by
      rw [map_sub]
      refine (((((ContinuousLinearMap.apply ℝ _ z.1).continuous.tendsto _).comp hDquot).add
        ((hDz b (interiorRelativeDeriv b z.2)).sub
          (hDz a (interiorRelativeDeriv a z.2)))).const_smul c⁻¹).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [L, Function.comp_apply, ContinuousLinearMap.apply_apply, smul_apply,
        sub_apply, add_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', map_add, map_smul]
      match_scalars <;> field_simp
    have := (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin n)))).prodMk_nhds
      ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds (h₁.prodMk_nhds
        ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds h₂)))
    simpa [A', A₀, directionEmbedding, changedEdgeDeriv] using this
  have hC0 : Tendsto (fun t => C t (0, u)) (𝓝[>] 0) (𝓝 (0, 1, Y, 0, W)) := by
    refine tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (Tendsto.prodMk_nhds ?_
      (Tendsto.prodMk_nhds ?_ ?_)))
    · simp only [hg0, ← hψx]
      exact (hψc.tendsto X).comp (hpath a)
    · exact ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    · simp only [hg0]
      exact hquot
  have hh : (WithLp.toLp 2 (Fin.cons 0 fun _ : Fin n => (0 : ℝ)) :
      EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
    ext l; refine Fin.cases ?_ (fun i => ?_) l <;> simp
  have hmap : ∀ t, 0 < t → ∀ z, nearbyPairMap (C t z) = (ψ (g a t z), ψ (g b t z)) :=
    fun t ht z => by
      simp only [C, nearbyPairMap, PiLp.zero_apply, hh, zero_add, one_smul, smul_smul]
      rw [mul_inv_cancel₀ (mul_pos hc ht).ne', one_smul, add_sub_cancel]
  have hpos : ∀ v, ∀ᶠ t in 𝓝[>] (0 : ℝ), g v t (0, u) ∈ interior e.target ∧
      ψ (g v t (0, u)) ∈ e'.target ∧ 0 < ψ (g v t (0, u)) 0 := fun v => by
    have hgt : Tendsto (fun t => g v t (0, u)) (𝓝[>] 0) (𝓝 X) := by simpa [hg0] using hpath v
    have hψt : Tendsto (fun t => ψ (g v t (0, u))) (𝓝[>] 0) (𝓝 Y) :=
      hψx ▸ (hψc.tendsto X).comp hgt
    exact (hgt.eventually (interior_mem_nhds.2 hnhds)).and ((hψt.eventually hnhds').and
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.tendsto Y).comp
        hψt).eventually (eventually_gt_nhds hY0)))
  have hpair : Tendsto (fun t => (g a t (0, u), g b t (0, u))) (𝓝[>] 0) (𝓝 (X, X)) := by
    simpa [hg0] using (hpath a).prodMk_nhds (hpath b)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), C t (0, u) ∈ nearbyPairDomain A x' ∧
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ
        from η (interiorPoints x ε t (0, u) a, interiorPoints x ε t (0, u) b)
        ).compContinuousLinearMap
        ((show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z a)
            (0, u)).prod
        (show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z b)
            (0, u))) =
        (F (C t (0, u))).compContinuousLinearMap (A' t) := by
    filter_upwards [hpos a, hpos b, hpair.eventually hread, self_mem_nhdsWithin,
      hquot.eventually_ne hW0] with t ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩ hrd (ht : 0 < t) hne
    have hd : C t (0, u) ∈ nearbyPairDomain A x' := by
      have h2 := congrArg Prod.snd (hmap t ht (0, u))
      refine ⟨zero_le_one, (mul_pos hc ht).le, ?_, ha3.le, ?_, Or.inl ha3, ?_, ?_⟩
      · simpa [C, hg0] using hne
      · show 0 ≤ (ψ (g a t (0, u)) + (c * t) • ((c * t)⁻¹ •
          (ψ (g b t (0, u)) - ψ (g a t (0, u))))) 0
        rw [smul_smul, mul_inv_cancel₀ (mul_pos hc ht).ne', one_smul, add_sub_cancel]
        exact hb3.le
      · rw [hmap t ht]; exact ha2
      · rw [hmap t ht]; exact hb2
    refine ⟨hd, ?_⟩
    have hsrc : ∀ v, (g v t (0, u) ∈ interior e.target) →
        ∀ᶠ z in 𝓝 ((0, u) : InteriorSpace n j), g v t z ∈ e.target := fun v hv =>
      (hg v t (0, u)).continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hv)
    refine (comp_prod_mfderiv_eq (I := 𝓡∂ (n + 1)) η
      (f := fun z => interiorPoints x ε t z a) (f' := fun z => interiorPoints x ε t z b)
      (g := g a t) (g' := g b t) (z := ((0, u) : InteriorSpace n j)) (x₀ := x)
      (hg a t _).differentiableAt (hsrc a ha1) EventuallyEq.rfl
      (hg b t _).differentiableAt (hsrc b hb1) EventuallyEq.rfl).trans ?_
    have hzne : g a t (0, u) ≠ g b t (0, u) := fun h => hab
      (smul_right_injective _ ht.ne' (add_left_cancel ((hg0 a t).symm.trans (h.trans (hg0 b t)))))
    rw [hrd hzne]
    have h3 := nearbyPull_eq_of_pos hF (hC t).differentiableAt hd one_pos (mul_pos hc ht)
    have hfun : nearbyPairMap ∘ C t = Prod.map ψ ψ ∘ fun z => (g a t z, g b t z) :=
      funext fun z => hmap t ht z
    have hdd : DifferentiableAt ℝ (fun z => (g a t z, g b t z)) ((0, u) : InteriorSpace n j) :=
      (hg a t _).differentiableAt.prodMk (hg b t _).differentiableAt
    have hψψ : ContDiff ℝ ∞ (Prod.map ψ ψ) :=
      (hψ.comp contDiff_fst).prodMk (hψ.comp contDiff_snd)
    rw [nearbyPull, (hC t).fderiv, hfun, fderiv_comp _ (hψψ.differentiable (by simp) _) hdd,
      DifferentiableAt.fderiv_prodMk (hg a t _).differentiableAt (hg b t _).differentiableAt,
      hmap t ht] at h3
    rw [h3]
    rfl
  refine Tendsto.congr' (hev.mono fun t h => h.2.symm) ?_
  have h0 : ((0, 1, Y, 0, W) : NearbyPair n) ∈ nearbyPairDomain A x' := by
    have hm : nearbyPairMap ((0, 1, Y, 0, W) : NearbyPair n) = (Y, Y) := by
      simp [nearbyPairMap, hh]
    refine ⟨zero_le_one, le_rfl, hW0, hY0.le, ?_, Or.inl hY0, ?_, ?_⟩
    · show 0 ≤ (Y + (0 : ℝ) • W) 0
      rw [zero_smul, add_zero]
      exact hY0.le
    · rw [hm]; exact mem_extChartAt_target x'
    · rw [hm]; exact mem_extChartAt_target x'
  have hlim : Tendsto (fun t => (F (C t (0, u))).compContinuousLinearMap (A' t)) (𝓝[>] 0)
      (𝓝 ((F (0, 1, Y, 0, W)).compContinuousLinearMap A₀)) :=
    tendsto_compContinuousLinearMap ((hF.1.continuousOn _ h0).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hC0, hev.mono fun t h => h.1⟩)) hA'
  exact hlim

/-- **The change of charts of a piece** at an interior point, as needed for edges. -/
theorem exists_interiorChartChange {Q P : PolarisedManifold n} {f : Q.M → P.M}
    (hf : IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) (hfi : Injective f) {η : P.PairForm n}
    {η' : Q.PairForm n}
    (hη : ∀ z : Q.M × Q.M, z.1 ≠ z.2 → Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map f f) η z = η' z)
    {a : Q.M} (ha : (𝓡∂ (n + 1)).IsInteriorPoint a) :
    ∃ ψ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      ContDiff ℝ ∞ ψ ∧ ψ (extChartAt (𝓡∂ (n + 1)) (f a) (f a)) = extChartAt (𝓡∂ (n + 1)) a a ∧
      Injective (fderiv ℝ ψ (extChartAt (𝓡∂ (n + 1)) (f a) (f a))) ∧
      ∀ᶠ z in 𝓝 (extChartAt (𝓡∂ (n + 1)) (f a) (f a), extChartAt (𝓡∂ (n + 1)) (f a) (f a)),
        z.1 ≠ z.2 →
        Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (f a, f a) η z =
          (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (a, a) η'
            (Prod.map ψ ψ z)).compContinuousLinearMap (fderiv ℝ (Prod.map ψ ψ) z) := by
  set I := 𝓡∂ (n + 1)
  set e := extChartAt I (f a)
  set e' := extChartAt I a
  obtain ⟨G, B, hG, hB, hXB, hGB, hval⟩ := exists_chartChange hf (f a) (a := e (f a))
    (mem_extChartAt_target (f a)) (y := a) (extChartAt_to_inv (f a)).symm
  have hfa : I.IsInteriorPoint (f a) := by
    rwa [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_apply_iff hf,
      ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  obtain ⟨hnhds, hpos⟩ := interior_chart_facts hfa
  have hXr : e (f a) ∈ B ∩ range I :=
    ⟨hXB, extChartAt_target_subset_range _ (mem_extChartAt_target (f a))⟩
  obtain ⟨-, hGX, hfG⟩ := hval _ hXr
  rw [extChartAt_to_inv] at hfG
  refine ⟨G, hG, ?_, (hGB _ hXB hpos.le).2.2, ?_⟩
  · rw [← e'.right_inv hGX, hfi hfG]
  · filter_upwards [prod_mem_nhds (inter_mem (hB.mem_nhds hXB) hnhds)
      (inter_mem (hB.mem_nhds hXB) hnhds)] with z hz hne
    have hz₁ : z.1 ∈ B ∩ range I := ⟨hz.1.1, extChartAt_target_subset_range _ hz.1.2⟩
    have hz₂ : z.2 ∈ B ∩ range I := ⟨hz.2.1, extChartAt_target_subset_range _ hz.2.2⟩
    rw [formInChartB_prod_eq_pullback hf η hG hB hval hz₁ hz₂]
    refine congrArg (fun T => ContinuousAlternatingMap.compContinuousLinearMap T _) ?_
    refine congrArg (fun T => ContinuousAlternatingMap.compContinuousLinearMap T _) (hη _ ?_)
    rw [extChartAt_prod]
    intro h
    refine hne ?_
    have h' : f (e'.symm (G z.1)) = f (e'.symm (G z.2)) := congrArg f h
    rw [(hval _ hz₁).2.2, (hval _ hz₂).2.2] at h'
    rw [← e.right_inv (hval _ hz₁).1, h', e.right_inv (hval _ hz₂).1]

end QuantisationTheory.BVBFV.Union
