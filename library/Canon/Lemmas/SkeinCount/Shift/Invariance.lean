/-
All slight shifts of a transverse curve along `Jν` have the same numbers of points on the chain.
-/
import Canon.Geometry.SkeinCount.Brane.Linking
import Canon.Lemmas.Manifold.HomotopyInterpolation
import Canon.Lemmas.Manifold.IntersectionBoundaries
import Canon.Lemmas.SkeinCount.Shift.Family
import Canon.Lemmas.SkeinCount.Shift.UnitNormal

/-!
# Shifts have one intersection number with the chain

Two slight shifts of a transverse curve along `Jν` are joined by shifts whose boundaries are off the
four-chain, and which are off the Lagrangian.  So if both of them are transverse to the chain, they
have the same numbers of points on its parts.

## Main results

* `SkeinsOnBranes.BraneFamily.IsTransverse.exists_family`: shifts are joined by shifts.
* `SkeinsOnBranes.BraneFamily.IsTransverse.exists_forall_chainCount_eq`: they have the same numbers.
-/

open scoped Manifold Topology ContDiff
open Set Filter Function

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
  [SigmaCompactSpace X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  {B : BraneFamily σ IM M} {s : P} {u : NodalMap E X} {K K' : Set u.carrier}
  {Φ Ψ : ℝ × u.carrier → X}

omit [T2Space X] [SigmaCompactSpace X] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The derivative of a homotopy of a curve at the time zero. -/
theorem NodalMap.mfderiv_homotopy_apply (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ Φ)
    (h0 : ∀ p, Φ (0, p) = u.toFun p) (p : u.carrier) (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (show ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] E from
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) Φ (0, p)) (t, v) =
      (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => Φ (t, p)) 0) t +
        (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p) v := by
  have h1 := mfderiv_prod_eq_add_apply (v := ((t, v) : ℝ × EuclideanSpace ℝ (Fin 2)))
    (hΦ.mdifferentiable (by simp) (0, p))
  dsimp only at h1
  rw [show (fun q => Φ (0, q)) = u.toFun from funext h0] at h1
  exact h1

namespace BraneFamily.IsTransverse

omit [T2Space X] [SigmaCompactSpace X] in
/-- The boundary of a transverse curve is nowhere tangent to the vector field, which has no zeros
there, and meets the chain only in the boundary of the chain. -/
theorem mem_range_boundaryParam (h : B.IsTransverse s u) {p : u.carrier}
    (hp : p ∈ (𝓡∂ 2).boundary u.carrier) {m : M} (hm : B.map s m = u.toFun p) :
    B.vectorField s m ≠ 0 ∧ ∀ w, u.toFun p = B.chainMap s w → w ∈ range B.boundaryParam := by
  obtain ⟨h1, h2⟩ := (h.2.1 p hp).2 m hm
  have h3 : B.vectorField s m ≠ 0 := fun h0 => h1.ne_zero 1
    ((congrArg (mfderiv IM 𝓘(ℝ, E) (B.map s) m) h0).trans (map_zero _))
  exact ⟨h3, fun w hw => by_contra fun hwb =>
    h2 w ⟨hwb, subset_closure ⟨hwb, hw.symm.trans hm.symm, h3⟩⟩⟩

/-- **Two shifts of a transverse curve are joined by shifts** which are off the Lagrangian, and
whose boundaries are off the chain. -/
theorem exists_family (h : B.IsTransverse s u) (hΦ : u.IsShift B s K Φ)
    (hΨ : u.IsShift B s K' Ψ) :
    ∃ Θ : ℝ × ℝ × u.carrier → X, (∀ q, Θ (0, q) = Φ q) ∧ (∀ q, Θ (1, q) = Ψ q) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ l ∈ Icc (0 : ℝ) 1, ∀ p,
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡∂ 2))) 𝓘(ℝ, E) ∞ Θ (l, t, p) ∧
        Θ (l, t, p) ∉ range (B.map s) ∧
        (p ∈ (𝓡∂ 2).boundary u.carrier → Θ (l, t, p) ∉ range (B.chainMap s)) := by
  obtain ⟨Θ, hΘ, hΘΦ, hΘΨ, hΘ0, hD⟩ := Manifold.exists_interpolation hΦ.1 hΨ.1
    fun p => (hΨ.2.1 p).trans (hΦ.2.1 p).symm
  have hΘu (l : ℝ) (p : u.carrier) : Θ (l, 0, p) = u.toFun p := (hΘ0 l p).trans (hΦ.2.1 p)
  refine ⟨Θ, hΘΦ, hΘΨ, ?_⟩
  have key : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set u.carrier),
      (Θ (x.1, t, x.2) ∈ range (B.map s) → t = 0) ∧
      (x.2 ∈ (𝓡∂ 2).boundary u.carrier → Θ (x.1, t, x.2) ∈ range (B.chainMap s) → t = 0) := by
    refine (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually fun x hx => ?_
    obtain ⟨l₀, p₀⟩ := x
    have hs : Continuous fun z : ℝ × ℝ × u.carrier => (z.2.1, z.1, z.2.2) := by fun_prop
    have hΘc := (hΘ.self_of_nhds l₀ hx.1 p₀).continuousAt
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p₀ with hp₀ | hp₀
    · have h1 : ∀ᶠ x in 𝓝 (l₀, (0 : ℝ), p₀), Θ x ∈ (range (B.map s))ᶜ :=
        hΘc.preimage_mem_nhds ((isProperMap_slice B.isClosedEmbedding_map.isProperMap
          s).isClosedMap.isClosed_range.isOpen_compl.mem_nhds
            (by rw [hΘu]; exact (h.2.2 p₀ hp₀).1))
      have h2 : ∀ᶠ x : ℝ × ℝ × u.carrier in 𝓝 (l₀, (0 : ℝ), p₀),
          x.2.2 ∈ (𝓡∂ 2).interior u.carrier :=
        (continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
          (((𝓡∂ 2).isOpen_interior one_ne_zero).mem_nhds hp₀)
      filter_upwards [hs.continuousAt.eventually (h1.and h2)] with z hz
      exact ⟨fun h => absurd h hz.1, fun hb =>
        absurd hb ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint z.2.2 |>.1 hz.2)⟩
    · obtain ⟨m, τ, ν, hm, hτ, hν, hV⟩ := hΦ.2.2.2 p₀ hp₀
      obtain ⟨m', τ', ν', hm', hτ', hν', hV'⟩ := hΨ.2.2.2 p₀ hp₀
      obtain rfl : m = m' := B.injective_map s (hm.trans hm'.symm)
      obtain rfl : τ = τ' := (B.isLagrangian s).1.injective_mfderiv m (hτ.trans hτ'.symm)
      obtain rfl : ν' = ν := hν.eq hν'
      let DΘ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
        mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡∂ 2))) 𝓘(ℝ, E) Θ (l₀, 0, p₀)
      let V : E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => Φ (t, p₀)) 0 (1 : ℝ)
      let V' : E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => Ψ (t, p₀)) 0 (1 : ℝ)
      have hD1 : DΘ (0, 1, 0) = (1 - l₀) • V + l₀ • V' := by
        refine (hD l₀ p₀ (1, 0)).trans ?_
        rw [NodalMap.mfderiv_homotopy_apply hΦ.1 hΦ.2.1,
          NodalMap.mfderiv_homotopy_apply hΨ.1 hΨ.2.1, map_zero, add_zero, add_zero]
        rfl
      have hD0 : DΘ (0, 0, EuclideanSpace.single 0 1) = u.partialDeriv p₀ 0 := by
        refine (hD l₀ p₀ (0, EuclideanSpace.single 0 1)).trans ?_
        rw [NodalMap.mfderiv_homotopy_apply hΦ.1 hΦ.2.1,
          NodalMap.mfderiv_homotopy_apply hΨ.1 hΨ.2.1, map_zero, map_zero, zero_add, ← add_smul,
          sub_add_cancel, one_smul]
        rfl
      have hVΘ (w : TangentSpace IM m) :
          (σ s).toFun (B.map s m) ![mfderiv IM 𝓘(ℝ, E) (B.map s) m w, DΘ (0, 1, 0)] =
            (B.metric s).inner m w ν' := by
        let α : E [⋀^Fin 2]→L[ℝ] ℝ := (σ s).toFun (B.map s m)
        let v : E := mfderiv IM 𝓘(ℝ, E) (B.map s) m w
        have h1 : α ![v, V] = (B.metric s).inner m w ν' := hV w
        have h2 : α ![v, V'] = (B.metric s).inner m w ν' := hV' w
        show α ![v, DΘ (0, 1, 0)] = _
        rw [← Manifold.twoFormFlat_apply] at h1 h2 ⊢
        rw [hD1, map_add, map_smul, map_smul, h1, h2, ← add_smul, sub_add_cancel, one_smul]
      have hΘL (l : ℝ) (p) (hp : p ∈ (𝓡∂ 2).boundary u.carrier) :
          Θ (l, 0, p) ∈ range (B.map s) := by
        rw [hΘu]
        exact h.1 hp
      have hm₀ : B.map s m = Θ (l₀, 0, p₀) := hm.trans (hΘu l₀ p₀).symm
      have hΘ₁ : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡∂ 2))) 𝓘(ℝ, E) 1 Θ (l₀, 0, p₀) :=
        (hΘ.self_of_nhds l₀ hx.1 p₀).of_le (by simp)
      obtain ⟨hξ, hC⟩ := h.mem_range_boundaryParam hp₀ hm
      have h1 := BraneFamily.eventually_eq_zero_of_mem_range hΘ₁ hΘL hp₀ hm₀ hν.1 hν.2.2.1 hVΘ (by
        have h1 := (h.2.1 p₀ hp₀).1
        rw [← hm] at h1
        exact (h1.trans_eq (congrArg₂ (fun v w : E => (σ s).toFun (B.map s m) ![v, w]) hτ.symm
          hD0.symm)).ne')
      have h2 := (isProperMap_id.prodMap (isProperMap_slice B.isProperMap_chainMap
        s)).isClosedMap.eventually_nhds_fiber (p := fun y : (ℝ × ℝ × u.carrier) × B.Chain =>
          y.1.2.2 ∈ (𝓡∂ 2).boundary u.carrier → Θ y.1 = B.chainMap s y.2 → y.1.2.1 = 0)
        ((l₀, 0, p₀), Θ (l₀, 0, p₀)) (by
          rintro ⟨x, w⟩ hy
          obtain ⟨rfl, hw⟩ := Prod.ext_iff.1 hy
          have hw' : B.chainMap s w = Θ (l₀, 0, p₀) := hw
          exact BraneFamily.eventually_boundary_eq_zero hΘ₁ hΘL hm₀ hξ hν.2.1 hν.2.2.1 hVΘ
            (hC w ((hΘu l₀ p₀).symm.trans hw'.symm)) hw'.symm)
      have h3 := (continuousAt_id.prodMk hΘc).eventually h2
      filter_upwards [(hs.tendsto' ((0 : ℝ), l₀, p₀) (l₀, 0, p₀) rfl).eventually (h1.and h3)]
        with z hz
      exact ⟨hz.1, fun hb ⟨w, hw⟩ => hz.2 (_, w) (Prod.ext rfl hw) hb hw.symm⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hΘ,
    eventually_nhdsWithin_of_eventually_nhds key, self_mem_nhdsWithin] with t h1 h2 ht l hl p
  exact ⟨h1 l hl p, fun h => ne_of_gt ht ((h2 (l, p) ⟨hl, mem_univ p⟩).1 h),
    fun hp h => ne_of_gt ht ((h2 (l, p) ⟨hl, mem_univ p⟩).2 hp h)⟩

end BraneFamily.IsTransverse

omit [T2Space X] [SigmaCompactSpace X] in
/-- The numbers of interior points on the parts of the chain, if the boundary is off the chain. -/
theorem NodalMap.chainCount_eq_finsum (c : B.Chain → ConnectedComponents M) {f : u.carrier → X}
    (hf : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, f p ∉ range (B.chainMap s)) :
    u.chainCount B s c f = ∑ᶠ q : u.carrier × B.Chain,
      Manifold.intersectionSign u.orientation B.chainOrientation B.ambientOrientation f
        (B.chainMap s) q.1 q.2 • Finsupp.single (c q.2) (B.chainWeight q.2) := by
  refine finsum_congr fun q => ?_
  rw [Finsupp.smul_single, smul_eq_mul, mul_comm]
  split_ifs with hq
  · rfl
  · rw [Manifold.intersectionSign_of_ne fun h0 => hf q.1
      (((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint q.1).resolve_left hq) ⟨q.2, h0.symm⟩, zero_mul,
      Finsupp.single_zero]

namespace BraneFamily.IsTransverse

/-- **All slight shifts of a transverse curve have the same numbers of points on the chain.** -/
theorem exists_forall_chainCount_eq (h : B.IsTransverse s u) (hΦ : u.IsShift B s K Φ)
    (hΨ : u.IsShift B s K' Ψ) {c : B.Chain → ConnectedComponents M} (hc : IsLocallyConstant c) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ∀ t' ∈ Ioo 0 δ,
      Manifold.Transverse (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) (fun p => Φ (t, p)) (B.chainMap s) →
      Manifold.Transverse (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) (fun p => Ψ (t', p)) (B.chainMap s) →
      u.chainCount B s c (fun p => Φ (t, p)) = u.chainCount B s c fun p => Ψ (t', p) := by
  obtain ⟨Θ, hΘΦ, hΘΨ, hΘ⟩ := h.exists_family hΦ hΨ
  obtain ⟨δ, hδ, hδΘ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hΘ
  refine ⟨δ, hδ, fun t ht t' ht' hΦt hΨt => ?_⟩
  have hC : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ (B.chainMap s) :=
    B.contMDiff_chainMap.comp (contMDiff_const.prodMk contMDiff_id)
  have hbd : range B.boundaryParam = (𝓡∂ 4).boundary B.Chain := B.isBoundary.2.2.1
  let r := Real.smoothTransition
  have hr (x : ℝ) : r x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hr' (x : ℝ) : (1 - r x) • t + r x • t' ∈ Ioo 0 δ :=
    convex_Ioo 0 δ ht ht' (sub_nonneg.2 (hr x).2) (hr x).1 (sub_add_cancel _ _)
  let H (q : ℝ × u.carrier) : X := Θ (r q.1, (1 - r q.1) • t + r q.1 • t', q.2)
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ H := fun q => by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × u.carrier => r q.1 :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    exact (hδΘ (hr' q.1) _ (hr q.1) q.2).1.comp q (h1.prodMk ((((contMDiff_const.sub h1).smul
      contMDiff_const).add (h1.smul contMDiff_const)).prodMk contMDiff_snd) q)
  have hH0 : (fun p => H (0, p)) = fun p => Φ (t, p) := by
    funext p
    simp [H, r, Real.smoothTransition.zero, hΘΦ]
  have hH1 : (fun p => H (1, p)) = fun p => Ψ (t', p) := by
    funext p
    simp [H, r, Real.smoothTransition.one, hΘΨ]
  have hHb (x : ℝ) (p) (hp : p ∈ (𝓡∂ 2).boundary u.carrier) : H (x, p) ∉ range (B.chainMap s) :=
    (hδΘ (hr' x) _ (hr x) p).2.2 hp
  have key := Manifold.finsum_intersectionSign_smul_eq_of_boundaries
    (κ := fun w => Finsupp.single (c w) (B.chainWeight w)) u.orientation B.chainOrientation
    B.ambientOrientation (by rw [(B.isLagrangian s).2.1, B.finrank_eq_three]) hH hC
    (isProperMap_slice B.isProperMap_chainMap s) ?_ (fun x _ p hp w h0 => hHb x p hp ⟨w, h0.symm⟩)
    (fun x _ p w hw h0 => ?_) (hH0 ▸ hΦt) (hH1 ▸ hΨt)
  · rw [← hH0, ← hH1, NodalMap.chainCount_eq_finsum c (hHb 0),
      NodalMap.chainCount_eq_finsum c (hHb 1)]
    exact key
  · exact hc.comp₂ B.chainWeight.isLocallyConstant fun a b => Finsupp.single a b
  · obtain ⟨m, rfl⟩ := hbd ▸ hw
    exact (hδΘ (hr' x) _ (hr x) p).2.1 ⟨_, (B.chainMap_boundaryParam s m).symm.trans h0.symm⟩

end BraneFamily.IsTransverse

end SkeinsOnBranes
