/-
Propagation of vacua commutes with covariant constancy.
-/
import Canon.TopologicalTheories.ConformalBlocks.FlatSections
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Forms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Speed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ConnectionOperator
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Extension
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Properties
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.PathPoints
import Canon.Lemmas.FurtherNotions.Ghost.Horizontal

/-!
# Propagation along paths

A motion of a path of pointed curves is one of a path of extensions, with the same expansions at
the old points and power series at the new ones.  These kill the highest vectors of weight zero,
as Sugawara's operators of index at least `-1` do, and have no residues against the series of the
projective connection, so a covariantly constant family for more points propagates to one for
fewer.

## Main results

* `FarTopology.ConformalBlocks.fieldOperator_slHighestVector_eq_zero`: new points do not count.
* `FarTopology.ConformalBlocks.exists_isMotion_of_isExtension`: motions extend.
* `FarTopology.ConformalBlocks.IsHorizontal.of_isPropagation`: propagation.
-/

open Set Filter Function Topology BordismB CFT LieAlgebra QuantumGroup
open scoped Manifold ContDiff TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace LieAlgebra.Currents

variable {k g M : Type*} [Field k] [CharZero k] [LieRing g] [LieAlgebra k g] [AddCommGroup M]
  [Module k M] {κ : LinearMap.BilinForm k g} {ℓ : k} (J : Currents κ ℓ M)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (hκ : κ.Nondegenerate) (b : Module.Basis ι k g)

/-- Sugawara's operators of index at least `-1` kill a vector killed by the non-negative modes. -/
theorem sugawara_apply_eq_zero_of_nonneg_modes (hs : κ.IsSymm) (h : k) {v : M}
    (hv : ∀ m, (0 : ℤ) ≤ m → ∀ x, J.mode m x v = 0) {n : ℤ} (hn : -1 ≤ n) :
    J.sugawara hκ b hs h n v = 0 := by
  rw [sugawara, LinearMap.smul_apply, J.sugawaraSum_apply_eq_sum hκ b hs n le_rfl hv le_rfl le_rfl,
    Finset.sum_eq_zero fun p _ => J.orderedPair_apply_eq_zero hκ b hs le_rfl hv (by omega),
    smul_zero]

end LieAlgebra.Currents

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface} {m m' : ℕ}

/-- A field without pole kills the highest vector of weight zero. -/
theorem fieldOperator_slHighestVector_eq_zero {w : Weight N K} (hw : w.1 = 0)
    {ℓ : LaurentSeries ℂ} (hℓ : ∀ k < 0, ℓ.coeff k = 0) :
    fieldOperator hN w ℓ (slHighestVector hN w) = 0 := by
  have : NeZero N := ⟨by omega⟩
  rw [fieldOperator, LinearMap.neg_apply, LaurentSeries.seriesOperator_apply_eq_zero _ (N := -2)
    (fun n hn => ?_) (fun n hn => ?_), neg_zero]
  · refine Currents.sugawara_apply_eq_zero_of_nonneg_modes _ _ _ _ _ (fun p hp x => ?_) (by omega)
    exact slRep_apply_eq_zero_of_weight_zero hN w hw _
      (fun i hi => HahnSeries.coeff_single_of_ne (by omega)) x
  · have h := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (b := (-1 : ℤ)) (a := n + 1) (x := ℓ)
    rw [add_neg_cancel_right, one_mul] at h
    rw [h, hℓ (n + 1) (by omega)]

/-- On a tensor with highest vectors at the new points, a form which propagates takes the value of
the form for fewer points. -/
theorem IsPropagation.apply_tprod_extend {l : S.points → Weight N K} {j : Fin m ↪ Fin m'}
    {Φ : Module.Dual ℂ (StateSpace hN l m)} {Φ' : Module.Dual ℂ (StateSpace hN l m')}
    (h : IsPropagation hN j l Φ Φ') {u : ∀ i : PointIndex S m, slModule hN (pointWeight hN l i)}
    {u' : ∀ i : PointIndex S m', slModule hN (pointWeight hN l i)}
    (hl : ∀ p, u' (Sum.inl p) = u (Sum.inl p)) (hj : ∀ k, u' (Sum.inr (j k)) = u (Sum.inr k))
    (hnew : ∀ k ∉ range j, u' (Sum.inr k) = slHighestVector hN (zeroWeight hN))
    (ℓ : PointIndex S m → LaurentSeries ℂ) (ℓ' : PointIndex S m' → LaurentSeries ℂ)
    (hℓ : ∀ i, ℓ' (i.map id j) = ℓ i)
    (hℓ0 : ∀ k ∉ range j, ∀ n < 0, (ℓ' (Sum.inr k)).coeff n = 0) :
    Φ' (motionOperator hN l ℓ' (PiTensorProduct.tprod ℂ u')) =
      Φ (motionOperator hN l ℓ (PiTensorProduct.tprod ℂ u)) := by
  classical
  let := Classical.decEq (PointIndex S m)
  let := Classical.decEq (PointIndex S m')
  simp only [motionOperator, Fintype.sum_sum_type, LinearMap.add_apply, LinearMap.sum_apply,
    map_add, map_sum, PiTensorProduct.map_tprod]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => h _ _ (fun p' => ?_) (fun k => ?_)
    fun k hk => ?_) ?_
  · rcases eq_or_ne p' p with rfl | hp
    · simp only [Function.update_self]
      rw [hl p', ← hℓ (Sum.inl p')]
      rfl
    · rw [Function.update_of_ne (by simp [hp]), Function.update_of_ne (by simp [hp])]
      exact hl p'
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
    exact hj k
  · rw [Function.update_of_ne (by simp)]
    exact hnew k hk
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map j)), Finset.sum_map]
    · refine Finset.sum_congr rfl fun k₀ _ => h _ _ (fun p => ?_) (fun k => ?_) fun k hk => ?_
      · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
        exact hl p
      · rcases eq_or_ne k k₀ with rfl | hk
        · simp only [Function.update_self]
          rw [hj k, ← hℓ (Sum.inr k)]
          rfl
        · rw [Function.update_of_ne (by simp [hk]), Function.update_of_ne (by simp [hk])]
          exact hj k
      · rw [Function.update_of_ne (by simp only [ne_eq, Sum.inr.injEq]; exact fun e => hk ⟨k₀, e.symm⟩)]
        exact hnew k hk
    · intro k _ hk
      have hk' : k ∉ range j := fun ⟨i, hi⟩ =>
        hk (Finset.mem_map.2 ⟨i, Finset.mem_univ i, hi⟩)
      refine (congrArg Φ' ((PiTensorProduct.tprod ℂ).map_coord_zero (Sum.inr k) ?_)).trans
        (map_zero Φ')
      simp only [Function.update_self]
      rw [hnew k hk']
      exact fieldOperator_slHighestVector_eq_zero rfl (hℓ0 k hk')

namespace PointedCurve

/-- Along a smooth path and a path of extensions the coordinates at an old point agree near it,
uniformly in the time. -/
theorem eventually_coord_eq_of_isExtension {j : Fin m ↪ Fin m'} {c : ℝ → PointedCurve S m}
    {c' : ℝ → PointedCurve S m'} (hc : IsSmoothPath c) (hc' : IsSmoothPath c')
    (hext : ∀ t, IsExtension j (c t) (c' t)) (t : ℝ) (i : PointIndex S m) :
    ∀ᶠ q in 𝓝 (t, (c t).point i), (c' q.1).coord (i.map id j) q.2 = (c q.1).coord i q.2 := by
  set x := (c t).point i
  obtain ⟨U, hU, hd, -⟩ := hc.2 t i
  obtain ⟨U', hU', hd', -⟩ := hc'.2 t (i.map id j)
  rw [((hext t).2 i).1] at hU'
  obtain ⟨A, hA, B, hB, hsub⟩ := mem_nhds_prod_iff.1 (inter_mem hU hU')
  have : LocallyConnectedSpace S.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.surface.carrier
  obtain ⟨B', hB'B, hB'o, hxB'⟩ := mem_nhds_iff.1 hB
  set V := connectedComponentIn B' x
  have hVo : IsOpen V := hB'o.connectedComponentIn
  have hxV : x ∈ V := mem_connectedComponentIn hxB'
  filter_upwards [prod_mem_nhds (inter_mem hA
    ((hc.continuous_point i).continuousAt.preimage_mem_nhds (hVo.mem_nhds hxV)))
    (hVo.mem_nhds hxV)] with q hq
  obtain ⟨⟨hτA, hpV⟩, hy⟩ := hq
  set τ := q.1
  let C := (c τ).complexStructure
  let := C.chartedSpace
  have : RiemannSurface S.surface.carrier := C.isRiemannSurface
  have hBsrc : ∀ y ∈ V, y ∈ (c τ).coordDomain i ∧ y ∈ (c' τ).coordDomain (i.map id j) := fun y hy =>
    have h := hsub (⟨hτA, hB'B (connectedComponentIn_subset B' x hy)⟩ : (τ, y) ∈ A ×ˢ B)
    ⟨hd _ h.1, hd' _ h.2⟩
  set e : OpenPartialHomeomorph S.surface.carrier ℂ := (c τ).insertion.coord i
  set e' : OpenPartialHomeomorph S.surface.carrier ℂ := (c' τ).insertion.coord (i.map id j)
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.surface.carrier := ((c τ).insertion.2 i).1
  have he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.surface.carrier :=
    ((hext τ).mem_maximalAtlas_iff e').2 ((c' τ).insertion.2 (i.map id j)).1
  have hVs : V ⊆ e.source := fun y hy => (hBsrc y hy).1
  have himo : IsOpen (e '' V) := e.isOpen_image_of_subset_source hVo hVs
  have hsrc : e '' V ⊆ (e.symm ≫ₕ e').source := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨e.map_source (hVs hy), ?_⟩
    show e.symm (e y) ∈ e'.source
    rw [e.left_inv (hVs hy)]
    exact (hBsrc y hy).2
  have han : AnalyticOnNhd ℂ (e.symm ≫ₕ e') (e '' V) :=
    ((differentiableOn_maximalAtlas_change he he').mono hsrc).analyticOnNhd himo
  have hpre : IsPreconnected (e '' V) :=
    isPreconnected_connectedComponentIn.image _ (e.continuousOn.mono hVs)
  have h0 : ((e.symm ≫ₕ e') : ℂ → ℂ) =ᶠ[𝓝 (e ((c τ).point i))] id := by
    have hp : (c τ).point i ∈ e.source := hVs hpV
    have ht := (e.continuousAt_symm (e.map_source hp)).tendsto
    rw [e.left_inv hp] at ht
    filter_upwards [ht.eventually ((hext τ).2 i).2, e.open_target.mem_nhds (e.map_source hp)]
      with w hw hwt
    exact hw.trans (e.right_inv hwt)
  have heq := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id hpre
    (mem_image_of_mem e hpV) h0 (mem_image_of_mem e hy)
  change e' (e.symm (e q.2)) = e q.2 at heq
  rw [e.left_inv (hVs hy)] at heq
  exact heq

end PointedCurve

/-- A function holomorphic for a curve is holomorphic for an extension. -/
theorem IsExtension.isHolomorphicOn {j : Fin m ↪ Fin m'} {c : PointedCurve S m}
    {c' : PointedCurve S m'} (h : IsExtension j c c') {f : S.surface.carrier → ℂ}
    {U : Set S.surface.carrier} (hf : c.complexStructure.IsHolomorphicOn f U) :
    c'.complexStructure.IsHolomorphicOn f U := by
  intro y hy
  let C := c.complexStructure
  let e : OpenPartialHomeomorph S.surface.carrier ℂ := chartAt ℂ (M := C.Curve) y
  have hye : y ∈ e.source := mem_chart_source ℂ (M := C.Curve) y
  have he : (letI := C.chartedSpace; e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.surface.carrier) :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (M := C.Curve) y
  have hd : DifferentiableAt ℂ (f ∘ e.symm) (e y) := by
    let := C.chartedSpace
    have : RiemannSurface S.surface.carrier := C.isRiemannSurface
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) (e y)
      (g := f) (f := e.symm) ?_ (((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hye))).mdifferentiableAt (by simp)))
    rw [e.left_inv hye]
    exact hf y hy
  let := c'.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c'.complexStructure.isRiemannSurface
  have he' : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.surface.carrier :=
    (h.mem_maximalAtlas_iff e).1 he
  have hed : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e : S.surface.carrier → ℂ) y :=
    ((contMDiffOn_of_mem_maximalAtlas he').contMDiffAt
      (e.open_source.mem_nhds hye)).mdifferentiableAt (by simp)
  have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((f ∘ e.symm) ∘ (e : S.surface.carrier → ℂ)) y :=
    (mdifferentiableAt_iff_differentiableAt.2 hd).comp y hed
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hye] with z hz
  exact congrArg f (e.left_inv hz).symm

/-- **A motion extends** to a path of extensions, with power series at the new points. -/
theorem exists_isMotion_of_isExtension {j : Fin m ↪ Fin m'} {c : ℝ → PointedCurve S m}
    {c' : ℝ → PointedCurve S m'} (hc : PointedCurve.IsSmoothPath c)
    (hc' : PointedCurve.IsSmoothPath c') (hext : ∀ t, IsExtension j (c t) (c' t)) {t : ℝ}
    {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y} {ℓ : PointIndex S m → LaurentSeries ℂ}
    (hV : PointedCurve.IsMotion c t V ℓ) :
    ∃ ℓ' : PointIndex S m' → LaurentSeries ℂ, PointedCurve.IsMotion c' t V ℓ' ∧
      (∀ i, ℓ' (i.map id j) = ℓ i) ∧
        ∀ k ∉ range j, ∀ n < 0, (ℓ' (Sum.inr k)).coeff n = 0 := by
  classical
  have hold : ∀ i, (ℓ i).IsExpansionAtZero fun s => PointedCurve.flowSpeed
      (fun τ => (c' τ).coord (i.map id j)) t V ((c' t).coordInv (i.map id j) s) := by
    intro i
    refine (hV.2 i).of_eventuallyEq ?_
    set x := (c t).point i
    have hev := PointedCurve.eventually_coord_eq_of_isExtension hc hc' hext t i
    have hy : ∀ᶠ y in 𝓝 x, (PointedCurve.flowSpeed (fun τ => (c τ).coord i) t V y =
        PointedCurve.flowSpeed (fun τ => (c' τ).coord (i.map id j)) t V y) ∧
        (c' t).coord (i.map id j) y = (c t).coord i y ∧ y ∈ (c' t).coordDomain (i.map id j) := by
      have hdom : (c' t).coordDomain (i.map id j) ∈ 𝓝 x := by
        show _ ∈ 𝓝 ((c t).point i)
        rw [← ((hext t).2 i).1]
        exact ((c' t).insertion.coord (i.map id j)).open_source.mem_nhds
          ((c' t).insertion.2 (i.map id j)).2.1
      obtain ⟨A, hA, B, hB, hsub⟩ := mem_nhds_prod_iff.1 hev
      filter_upwards [eventually_eventually_nhds.2 hB, hdom] with y hy hyd
      refine ⟨?_, hsub (⟨mem_of_mem_nhds hA, hy.self_of_nhds⟩ : (t, y) ∈ A ×ˢ B), hyd⟩
      simp only [PointedCurve.flowSpeed]
      have h1 : (fun τ => (c τ).coord i y) =ᶠ[𝓝 t] fun τ => (c' τ).coord (i.map id j) y :=
        eventually_of_mem hA fun τ hτ =>
          (hsub (⟨hτ, hy.self_of_nhds⟩ : (τ, y) ∈ A ×ˢ B)).symm
      have h2 : ((c t).coord i) =ᶠ[𝓝 y] (c' t).coord (i.map id j) := by
        filter_upwards [hy] with z hz
        exact (hsub (⟨mem_of_mem_nhds hA, hz⟩ : (t, z) ∈ A ×ˢ B)).symm
      rw [h1.deriv_eq, h2.mfderiv_eq]
      rfl
    let e : OpenPartialHomeomorph S.surface.carrier ℂ := (c t).insertion.coord i
    let e' : OpenPartialHomeomorph S.surface.carrier ℂ := (c' t).insertion.coord (i.map id j)
    obtain ⟨-, hxe, hx0⟩ := (c t).insertion.2 i
    have h0 : (0 : ℂ) ∈ e.target := hx0 ▸ e.map_source hxe
    have ht := (e.continuousAt_symm h0).tendsto
    rw [show e.symm (0 : ℂ) = x from
      ((congrArg e.symm hx0).symm.trans (e.left_inv hxe) : _)] at ht
    filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds h0),
      (ht.eventually hy).filter_mono nhdsWithin_le_nhds] with s hs hs'
    obtain ⟨h1, h2, h3⟩ := hs'
    have hinv : (c' t).coordInv (i.map id j) s = e.symm s := by
      have h4 : e' (e.symm s) = s := h2.trans (e.right_inv hs)
      exact (congrArg e'.symm h4).symm.trans (e'.left_inv h3)
    rw [hinv]
    exact h1
  have hnew : ∀ k ∉ range j, ∃ d : LaurentSeries ℂ, (∀ n < 0, d.coeff n = 0) ∧
      d.IsExpansionAtZero fun s => PointedCurve.flowSpeed
        (fun τ => (c' τ).coord (Sum.inr k)) t V ((c' t).coordInv (Sum.inr k) s) := by
    intro k hk
    let e : OpenPartialHomeomorph (c' t).complexStructure.Curve ℂ :=
      (c' t).insertion.coord (Sum.inr k)
    obtain ⟨he, hxe, hx0⟩ := (c' t).insertion.2 (Sum.inr k)
    set x := (c' t).point (Sum.inr k)
    have hx : x ∉ range (c t).point := by
      rintro ⟨i, hi⟩
      have h := (c' t).insertion.point_injective (((hext t).2 i).1.trans hi)
      rcases i with p | k'
      · exact Sum.inl_ne_inr h
      · exact hk ⟨k', Sum.inr.inj h⟩
    obtain ⟨z, ⟨Uz, hUz, hzs, hzh, hzb⟩, W, hW, hWs⟩ := hV.1 x hx
    have hz' : PointedCurve.IsCoordinateFamilyAt c' z t x :=
      ⟨Uz, hUz, hzs, fun τ => (hext τ).isHolomorphicOn (hzh τ), hzb⟩
    obtain ⟨U, hU, hdom, hsm⟩ := hc'.2 t (Sum.inr k)
    have hev := PointedCurve.eventually_mdifferentiableAt_flowSpeed hz' hW
      ((hext t).isHolomorphicOn hWs) hU hsm
      fun τ y hy => ((contMDiffOn_of_mem_maximalAtlas
        ((c' τ).insertion.2 (Sum.inr k)).1).contMDiffAt
          (((c' τ).insertion.coord (Sum.inr k)).open_source.mem_nhds (hdom _ hy))).mdifferentiableAt
            (by simp)
    have h0 : (0 : ℂ) ∈ e.target := hx0 ▸ e.map_source hxe
    have hsymm0 : e.symm (0 : ℂ) = x := (congrArg e.symm hx0).symm.trans (e.left_inv hxe)
    have ht := (e.continuousAt_symm h0).tendsto
    rw [hsymm0] at ht
    have hd : ∀ᶠ s in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun s => PointedCurve.flowSpeed
        (fun τ => (c' τ).coord (Sum.inr k)) t V (e.symm s)) s := by
      filter_upwards [e.open_target.mem_nhds h0, ht.eventually hev] with s hs hs'
      exact mdifferentiableAt_iff_differentiableAt.1 (hs'.comp s
        (((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
          (e.open_target.mem_nhds hs)).mdifferentiableAt (by simp)))
    obtain ⟨d, hd1, hd2⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt
      (Complex.analyticAt_iff_eventually_differentiableAt.2 hd)
    exact ⟨d, hd2, hd1⟩
  choose! d hd0 hd using hnew
  set ℓ' : PointIndex S m' → LaurentSeries ℂ := Sum.elim (fun p => ℓ (Sum.inl p))
    (Function.extend j (fun k => ℓ (Sum.inr k)) d)
  have hℓ : ∀ i, ℓ' (i.map id j) = ℓ i := by
    rintro (p | k)
    · rfl
    · exact j.injective.extend_apply (fun k => ℓ (Sum.inr k)) d k
  have hℓnew : ∀ k ∉ range j, ℓ' (Sum.inr k) = d k := fun k hk =>
    Function.extend_apply' (fun k => ℓ (Sum.inr k)) d k hk
  refine ⟨ℓ', ⟨fun x hx => ?_, fun i => ?_⟩, hℓ, fun k hk => hℓnew k hk ▸ hd0 k hk⟩
  · obtain ⟨z, ⟨Uz, hUz, hzs, hzh, hzb⟩, W, hW, hWs⟩ := hV.1 x fun ⟨i, hi⟩ =>
      hx ⟨i.map id j, ((hext t).2 i).1.trans hi⟩
    exact ⟨z, ⟨Uz, hUz, hzs, fun τ => (hext τ).isHolomorphicOn (hzh τ), hzb⟩, W, hW,
      (hext t).isHolomorphicOn hWs⟩
  · rcases i with p | k
    · exact hold (Sum.inl p)
    · by_cases hk : k ∈ range j
      · obtain ⟨k', rfl⟩ := hk
        have h := hold (Sum.inr k')
        rw [← hℓ (Sum.inr k')] at h
        exact h
      · rw [hℓnew k hk]
        exact hd k hk

/-- **Propagation along paths.**  If a family for more points is covariantly constant along a
path of extensions and each of its forms propagates to that of a family for fewer points, the
latter is covariantly constant along the path of the curves with fewer points. -/
theorem IsHorizontal.of_isPropagation {j : Fin m ↪ Fin m'} {c : ℝ → PointedCurve S m}
    {c' : ℝ → PointedCurve S m'} (hc : PointedCurve.IsSmoothPath c)
    (hc' : PointedCurve.IsSmoothPath c') (hext : ∀ t, IsExtension j (c t) (c' t))
    (hex : ∀ t, ∀ k ∉ range j, ∃ s,
      letI := (c' t).complexStructure.chartedSpace
      IsProjectiveConnectionSeries S.surface S.lagrangian ((c' t).point (Sum.inr k))
        ((c' t).insertion.coord (Sum.inr k)) s)
    {l : S.points → Weight N K} {Φ : ℝ → Module.Dual ℂ (StateSpace hN l m)}
    {Φ' : ℝ → Module.Dual ℂ (StateSpace hN l m')}
    (hprop : ∀ t, IsPropagation hN j l (Φ t) (Φ' t)) (h : IsHorizontal hN c' l Φ') :
    IsHorizontal hN c l Φ := by
  classical
  refine (isHorizontal_iff hc S.isIntegralLagrangian).2 fun t V ℓ σ hV hσ u => ?_
  obtain ⟨ℓ', hV', hℓ, hℓ0⟩ := exists_isMotion_of_isExtension hc hc' hext hV
  choose! s hs using hex t
  set σ' : PointIndex S m' → LaurentSeries ℂ := Sum.elim (fun p => σ (Sum.inl p))
    (Function.extend j (fun k => σ (Sum.inr k)) s)
  have hσold : ∀ i, σ' (i.map id j) = σ i := by
    rintro (p | k)
    · rfl
    · exact j.injective.extend_apply (fun k => σ (Sum.inr k)) s k
  have hσnew : ∀ k ∉ range j, σ' (Sum.inr k) = s k := fun k hk =>
    Function.extend_apply' (fun k => σ (Sum.inr k)) s k hk
  have hσ' : IsNormalisedConnectionAt (c' t) σ' := by
    rintro (p | k)
    · exact (hext t).isProjectiveConnectionSeries_iff (Sum.inl p) |>.1 (hσ (Sum.inl p))
    · by_cases hk : k ∈ range j
      · obtain ⟨k', rfl⟩ := hk
        have h := (hext t).isProjectiveConnectionSeries_iff (Sum.inr k') |>.1 (hσ (Sum.inr k'))
        rw [← hσold (Sum.inr k')] at h
        exact h
      · rw [hσnew k hk]
        exact hs k hk
  have hres : ∑ i, (σ' i * ℓ' i).coeff (-1) = ∑ i, (σ i * ℓ i).coeff (-1) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_) ?_
    · have h1 := hσold (Sum.inl p)
      have h2 := hℓ (Sum.inl p)
      simp only [Sum.map_inl, id_eq] at h1 h2
      rw [h1, h2]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map j)), Finset.sum_map]
    · exact Finset.sum_congr rfl fun k _ => by
        have h1 := hσold (Sum.inr k)
        have h2 := hℓ (Sum.inr k)
        simp only [Sum.map_inr] at h1 h2
        rw [h1, h2]
    · intro k _ hk
      have hk' : k ∉ range j := fun ⟨i, hi⟩ =>
        hk (Finset.mem_map.2 ⟨i, Finset.mem_univ i, hi⟩)
      have hneg : ∀ n < 0, (σ' (Sum.inr k)).coeff n = 0 := by
        rw [hσnew k hk']
        obtain ⟨-, η, co, -, hneg, -⟩ := hs k hk'
        exact hneg
      exact LaurentSeries.coeff_mul_eq_zero_of_lt hneg (hℓ0 k hk') (by omega)
  induction u using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    let u' : ∀ i : PointIndex S m', slModule hN (pointWeight hN l i)
      | .inl p => u (.inl p)
      | .inr k => if hk : ∃ i, j i = k then u (.inr hk.choose) else
          slHighestVector hN (zeroWeight hN)
    have hj : ∀ k, u' (.inr (j k)) = u (.inr k) := fun k => by
      have hk : ∃ i, j i = j k := ⟨k, rfl⟩
      refine (dif_pos hk).trans ?_
      rw [j.injective hk.choose_spec]
    have hnew : ∀ k ∉ range j, u' (.inr k) = slHighestVector hN (zeroWeight hN) :=
      fun k hk => dif_neg hk
    have heq : ∀ τ, Φ' τ (PiTensorProduct.tprod ℂ u') = Φ τ (PiTensorProduct.tprod ℂ u) :=
      fun τ => hprop τ u u' (fun _ => rfl) hj hnew
    have hop : Φ' t (connectionOperator hN l ℓ' σ' (PiTensorProduct.tprod ℂ u')) =
        Φ t (connectionOperator hN l ℓ σ (PiTensorProduct.tprod ℂ u)) := by
      simp only [connectionOperator, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_add, map_smul, heq t, hres]
      rw [(hprop t).apply_tprod_extend (fun _ => rfl) hj hnew ℓ ℓ' hℓ hℓ0]
    have hd := ((isHorizontal_iff hc' S.isIntegralLagrangian).1 h t V ℓ' σ' hV' hσ'
      (PiTensorProduct.tprod ℂ u')).const_mul r
    rw [hop] at hd
    simpa only [map_smul, smul_eq_mul, heq] using hd
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb

end FarTopology.ConformalBlocks

end
