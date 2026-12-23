/-
Lemmas only: the linking numbers of the curves near a framing change.
-/
import Canon.Lemmas.Manifold.SignedZeros.VerticalMean
import Canon.Lemmas.SkeinCount.Stability.ReparamSplit
import Canon.Lemmas.SkeinCount.Tangency.DiscHits
import Canon.Lemmas.SkeinCount.Tangency.DiscLimit
import Canon.Lemmas.SkeinCount.Tangency.OpenHalfDisc
import Canon.Lemmas.SkeinCount.Walls.FramingChange.NearMaps

/-!
# The linking numbers at a framing change

Near the tangency the hits of a nearby curve with the chain are the zeros, above the real line, of
the first two imaginary coordinates in half-disc coordinates of the critical curve.  These vanish on
the real line, so their number follows from the direction of the boundary there: there is one more
hit of sign `e` for `0 < g` than for `g < 0`.  Away from the tangency the hits are constant
(`SkeinsOnBranes.FramingChangeData.exists_eventually_chainNumber`).

This file contains lemmas only.
-/

open Set Filter Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

/-- A property which holds jointly near each point of a compact set holds on the whole set. -/
theorem eventually_forall_of_isCompact {Λ Y : Type*} [TopologicalSpace Y] {l : Filter Λ}
    {K : Set Y} (hK : IsCompact K) {P : Λ → Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ q : Λ × Y in l ×ˢ 𝓝[K] y, P q.1 q.2) : ∀ᶠ a in l, ∀ y ∈ K, P a y := by
  choose! pa hpa using fun y hy => eventually_prod_iff.1 (h y hy)
  choose! hl py hpy hP using hpa
  obtain ⟨T, hT, hKT⟩ := hK.elim_nhdsWithin_subcover (fun y => {z | py y z}) hpy
  filter_upwards [(T.eventually_all (p := fun y a => y ∈ K → pa y a)).2 fun y _ =>
    eventually_imp_distrib_left.2 (hl y)] with a ha y hy
  obtain ⟨y', hy', h'⟩ := mem_iUnion₂.1 (hKT hy)
  exact hP y' (hT y' hy') (ha y' hy' (hT y' hy')) h'

/-- The points below a point of the half-disc. -/
theorem mem_halfDisc_below {R : ℝ} {z : ℂ} (hz : z ∈ halfDisc R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (⟨z.re, s * z.im⟩ : ℂ) ∈ halfDisc R := by
  refine ⟨(?_ : _ ≤ ‖z‖).trans hz.1, mul_nonneg hs.1 hz.2⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  have h1 : s * z.im ≤ z.im := mul_le_of_le_one_left hz.2 hs.2
  have h2 : 0 ≤ s * z.im := mul_nonneg hs.1 hz.2
  nlinarith

/-- Continuous functions keep uniform convergence to a limit with compact values. -/
theorem _root_.TendstoUniformlyOn.comp_of_isCompact {Λ Y A A' : Type*} [UniformSpace A]
    [UniformSpace A'] {l : Filter Λ} {f : Λ → Y → A} {f₀ : Y → A} {s : Set Y}
    (h : TendstoUniformlyOn f f₀ l s) (hs : IsCompact (f₀ '' s)) {g : A → A'} (hg : Continuous g) :
    TendstoUniformlyOn (fun a y => g (f a y)) (fun y => g (f₀ y)) l s := fun r hr => by
  filter_upwards [h _ (hs.uniformContinuousAt_of_continuousAt g (fun _ _ => hg.continuousAt) hr)]
    with a ha y hy using ha y hy (mem_image_of_mem f₀ hy)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The derivative of linear coordinates of a map. -/
theorem mfderiv_clm_comp {u : NodalMap E X} {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] (L : G →L[ℝ] G') {k : u.carrier → G} {q : u.carrier}
    (hk : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, G) k q) (w : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, G') (fun q => L (k q)) q w : G') =
      L (mfderiv (𝓡∂ 2) 𝓘(ℝ, G) k q w : G) := by
  have h := mfderiv_comp q (L.mdifferentiableAt (x := k q)) hk
  rw [ContinuousLinearMap.mfderiv_eq] at h
  exact DFunLike.congr_fun h w

namespace FramingChangeData

variable (d : FramingChangeData S γ t₀ c) {p : (S.curve c).carrier} {R : ℝ}
  {χ : ℂ → (S.curve c).carrier} {τ : ℂ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
  {h : (S.curve c).carrier → X}

/-- The coordinates of a near map are smooth. -/
theorem IsNearMap.contMDiffAt {d : FramingChangeData S γ t₀ c} (hh : d.IsNearMap t h)
    (ht : t ∈ d.times) {q : (S.curve c).carrier} (hq : h q ∈ d.dom t) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) 1 (d.coord t ∘ h) q :=
  have hch := d.isAdaptedChart t ht
  ((hch.2.2.1.contMDiffAt (hch.1.mem_nhds hq)).comp q (hh.1 q)).of_le (by simp)

/-- The coordinates of a near map are real on the boundary. -/
theorem IsNearMap.im_eq_zero {d : FramingChangeData S γ t₀ c} (hh : d.IsNearMap t h)
    (ht : t ∈ d.times) {q : (S.curve c).carrier} (hq : q ∈ (𝓡∂ 2).boundary (S.curve c).carrier)
    (hU : h q ∈ d.dom t) (i : Fin 3) : (d.coord t (h q) i).im = 0 := by
  obtain ⟨m, -, -, -, -, hm, -⟩ := hh.2 q hq hU (EuclideanSpace.single 0 1) (by simp)
  exact ((d.isAdaptedChart t ht).2.2.2.2.1 _ hU).1 ⟨m, hm⟩ i

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The diameter goes to the boundary. -/
theorem _root_.SkeinsOnBranes.NodalMap.IsHalfDiscParam.ofReal_mem_boundary {u : NodalMap E X}
    {p : u.carrier} {χ : ℂ → u.carrier} (hχ : u.IsHalfDiscParam p R χ τ) {x : ℝ} (hx : |x| ≤ R) :
    χ x ∈ (𝓡∂ 2).boundary u.carrier := by
  refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint (χ x)).resolve_left fun h => ?_
  have h1 := (hχ.mem_interior_iff x ⟨by simpa using hx, by simp⟩).1 h
  simp at h1

/-- Near maps are the height times the mean of the normal direction below, in the first two
imaginary coordinates. -/
theorem IsNearMap.normalPart_eq {d : FramingChangeData S γ t₀ c} (hh : d.IsNearMap t h)
    (ht : t ∈ d.times) (hχ : (S.curve c).IsHalfDiscParam p R χ τ)
    (hU : ∀ z ∈ halfDisc R, h (χ z) ∈ d.dom t) :
    ContinuousOn (fun z => normalPart (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t ∘ h) (χ z) (τ z)))
        (halfDisc R) ∧
      ∀ z : ℂ, ‖z‖ < R → 0 < z.im → normalPart (d.coord t (h (χ z))) =
        z.im • SignedZeros.verticalMean (fun z => normalPart
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t ∘ h) (χ z) (τ z))) z := by
  have hk := fun z hz => hh.contMDiffAt ht (hU z hz)
  have hc := normalPart.continuous.comp_continuousOn (hχ.continuousOn_mfderiv hk)
  refine ⟨hc, fun z hz hz' => ?_⟩
  have hbelow := fun s (hs : s ∈ Icc (0 : ℝ) 1) => mem_halfDisc_below (R := R) ⟨hz.le, hz'.le⟩ hs
  refine SignedZeros.eq_smul_verticalMean (f := fun z => normalPart (d.coord t (h (χ z)))) hc
    (normalPart.continuous.comp_continuousOn fun z hz =>
      (hk z hz).continuousAt.comp_continuousWithinAt (hχ.continuousOn z hz)) hbelow ?_ fun s hs => ?_
  · have hx : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hz.le
    have h0 := hh.im_eq_zero ht (hχ.ofReal_mem_boundary hx) (hU _ ⟨by simpa using hx, by simp⟩)
    rw [normalPart_apply, h0 0, h0 1]
    rfl
  · have hz'' : ‖(⟨z.re, s * z.im⟩ : ℂ)‖ < R :=
      (mem_halfDisc_below (R := ‖z‖) ⟨le_rfl, hz'.le⟩ ⟨hs.1.le, hs.2.le⟩).1.trans_lt hz
    exact normalPart.hasFDerivAt.comp_hasDerivAt (s * z.im) (hχ.hasDerivAt_vertical hz''
      (mul_pos hs.1 hz') ((hk _ (hbelow s ⟨hs.1.le, hs.2.le⟩)).mdifferentiableAt (by simp)))

variable (d : FramingChangeData S γ t₀ c) in
/-- **The hits near the tangency.**  There is an open set around the tangency in which the nearby
maps hit the chain a constant number of times, less `e` when `g < 0`. -/
theorem exists_eventually_chainHits [T2Space X] (hdim : finrank ℝ E = 6) (hγ : Continuous γ) :
    ∃ (O : Set X) (K : ℤ), IsOpen O ∧ (S.curve c).toFun d.point ∈ O ∧
      (∀ q ∈ (𝓡∂ 2).interior (S.curve c).carrier, ∀ w,
        (S.curve c).toFun q = B.chainMap (S.time (γ t₀)) w → (S.curve c).toFun q ∉ frontier O) ∧
      ∀ᶠ x : ℝ × ((S.curve c).carrier → X) in
          𝓝[d.times \ {t₀}] t₀ ×ˢ c1Filter (𝓡∂ 2) 𝓘(ℝ, E) (S.curve c).toFun univ,
        d.IsNearMap x.1 x.2 →
        (∀ q ∈ (𝓡∂ 2).interior (S.curve c).carrier, ∀ w,
          x.2 q = B.chainMap (S.time (γ x.1)) w →
            intersectionSign (S.curve c).orientation B.chainOrientation B.ambientOrientation x.2
              (B.chainMap (S.time (γ x.1))) q w ≠ 0) →
        (S.curve c).chainHits B x.2 (S.time (γ x.1)) univ Oᶜ =
          K - if d.param x.1 < 0 then d.idx else 0 := by
  set u := S.curve c
  set k₀ : u.carrier → Fin 3 → ℂ := d.coord t₀ ∘ u.toFun
  have hcm : c ∈ S.moduli (γ t₀) := d.curveAt_zero ▸ (d.curveAt_mem d.mem_times).2
  obtain ⟨β, hβ, hsgn, N, hN, hseg⟩ := d.exists_segment_ne_zero hγ
  have hch := d.isAdaptedChart t₀ d.mem_times
  have hu := d.isNearMap_zero
  -- half-disc coordinates
  let rL : (Fin 3 → ℂ) →L[ℝ] ℝ := d.sgn • Complex.reCLM.comp (ContinuousLinearMap.proj 2)
  let iL : (Fin 3 → ℂ) →L[ℝ] ℝ := (β.det * d.sgn) • Complex.imCLM.comp (ContinuousLinearMap.proj 2)
  have hk₀ := hu.contMDiffAt d.mem_times d.point_mem
  have hkd := hk₀.mdifferentiableAt one_ne_zero
  obtain ⟨R, χ, τ, hχ, hχN, hg', hf⟩ := u.exists_isHalfDiscParam_pos d.point_mem_boundary
    (N := u.toFun ⁻¹' (interior N ∩ d.dom t₀)) (f := fun q => rL (k₀ q)) (g := fun q => iL (k₀ q))
    (u.contMDiff_toFun.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_interior.inter hch.1).mem_nhds ⟨mem_interior_iff_mem_nhds.2 hN, d.point_mem⟩))
    (rL.contMDiff.contMDiffAt.comp _ hk₀) (by
      rw [show k₀ d.point = 0 from d.exists_pos_smul_point.1, map_zero]) (by
      obtain ⟨-, l, hl, hdir⟩ := d.exists_pos_smul_point
      have h1 := mfderiv_comp d.point ((hch.2.2.1.contMDiffAt
        (hch.1.mem_nhds d.point_mem)).mdifferentiableAt (by simp))
        (u.contMDiff_toFun.mdifferentiableAt (by simp))
      refine hl.trans_eq (Eq.trans ?_ (mfderiv_clm_comp rL hkd (EuclideanSpace.single 1 1)).symm)
      refine Eq.trans ?_ (congrArg rL ((DFunLike.congr_fun h1 _).trans hdir)).symm
      simp [rL, mul_left_comm, d.sgn_mul_self])
    (iL.contMDiff.contMDiffAt.comp _ hk₀) (fun w hw => by
      refine (hsgn w hw).trans_eq (Eq.trans ?_ (mfderiv_clm_comp iL hkd w).symm)
      exact (mul_assoc _ _ _).symm)
  have hU₀ : ∀ z ∈ halfDisc R, u.toFun (χ z) ∈ d.dom t₀ := fun z hz => (hχN hz).2
  obtain ⟨O, hO, hxO, hOW, hfr, hOχ, hVo, hVc, ρ, hρ, hρR, hρV⟩ := u.exists_open_halfDisc hdim
    d.isTransverseOff (S.isHolomorphicAlongBoundary _ _ hcm) (S.isTamed _) (S.isCompatible _)
    d.isEmbedded.2.1 hχ (W := univ) univ_mem
  set V := {z : ℂ | ‖z‖ < R ∧ 0 < z.im ∧ u.toFun (χ z) ∈ O}
  -- the nearby maps
  let l : Filter (ℝ × (u.carrier → X)) :=
    (𝓝[d.times \ {t₀}] t₀ ×ˢ c1Filter (𝓡∂ 2) 𝓘(ℝ, E) u.toFun univ) ⊓ 𝓟 {x | d.IsNearMap x.1 x.2}
  have hfst : Tendsto Prod.fst l (𝓝[d.times] t₀) :=
    (tendsto_fst.mono_left inf_le_left).mono_right (nhdsWithin_mono _ sdiff_subset)
  have hnear : ∀ᶠ x in l, x.1 ∈ d.times ∧ x.1 ≠ t₀ ∧ d.IsNearMap x.1 x.2 := by
    have h1 : ∀ᶠ x in l, x.1 ∈ d.times \ {t₀} :=
      (tendsto_fst.mono_left inf_le_left).eventually self_mem_nhdsWithin
    filter_upwards [h1, mem_inf_of_right (mem_principal_self _)] with x hx hx'
    exact ⟨hx.1, hx.2, hx'⟩
  have hu1 : ∀ q, TendstoC1At (𝓡∂ 2) 𝓘(ℝ, E) l Prod.snd u.toFun q := fun q =>
    (tendstoC1At_c1Filter (u.contMDiff_toFun.of_le (by simp)) (by simp)).comp_tendsto
      (tendsto_inf.2 ⟨tendsto_snd.mono_left inf_le_left, tendsto_principal.2
        (hnear.mono fun x hx q _ => hx.2.2.1.mdifferentiableAt (by simp))⟩)
  have hk1 : ∀ z ∈ halfDisc R, TendstoC1At (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) l
      (fun x => d.coord x.1 ∘ x.2) k₀ (χ z) := fun z hz =>
    ((ChartFamily.tendstoC1At_chart d.isOpen_region d.mem_dom_iff d.continuousOn_coord
      d.isAdaptedChart d.mem_times (hU₀ z hz)).comp_tendsto hfst).comp (hu1 _)
      ((hch.2.2.1.contMDiffAt (hch.1.mem_nhds (hU₀ z hz))).mdifferentiableAt (by simp))
      (u.contMDiff_toFun.mdifferentiableAt (by simp))
  obtain ⟨hkU, hdkU⟩ := hχ.tendstoUniformlyOn hk1 fun z hz => hu.contMDiffAt d.mem_times (hU₀ z hz)
  have hdom : ∀ᶠ x in l, ∀ z ∈ halfDisc R, x.2 (χ z) ∈ interior N ∧ x.2 (χ z) ∈ d.dom x.1 := by
    refine eventually_forall_of_isCompact (isCompact_halfDisc R) fun z hz => ?_
    obtain ⟨A, hA, hev⟩ := ChartFamily.eventually_mem d.isOpen_region d.mem_dom_iff d.mem_times
      (hU₀ z hz)
    filter_upwards [((hu1 _).tendsto.comp (tendsto_id.prodMap (hχ.continuousOn z hz))).eventually
      (inter_mem hA (isOpen_interior.mem_nhds (hχN hz).1)),
      (hfst.comp tendsto_fst).eventually hev] with q hq hq'
    exact ⟨hq.2, hq'.2 _ hq.1⟩
  -- the direction of the boundary
  let dir : ℝ × (Fin 3 → ℂ) → ℂ := fun q =>
    ⟨2 * (d.sgn * (q.2 2).re), 3 * (d.sgn * (q.2 2).re) ^ 2 + q.1⟩
  have hdir : Continuous dir := by
    have h1 : Continuous fun q : ℝ × (Fin 3 → ℂ) =>
        (2 * (d.sgn * (q.2 2).re), 3 * (d.sgn * (q.2 2).re) ^ 2 + q.1) := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp h1
  have hreal : ∀ {x : ℝ}, x ∈ Icc (-ρ) ρ → |x| ≤ R ∧ (x : ℂ) ∈ halfDisc R := fun {x} hx => by
    have h1 := (abs_le.2 hx).trans hρR.le
    exact ⟨h1, by simpa using h1, by simp⟩
  have hcont : ∀ t ∈ d.times, ∀ h, d.IsNearMap t h → (∀ z ∈ halfDisc R, h (χ z) ∈ d.dom t) →
      ContinuousOn (fun x : ℝ => d.coord t (h (χ x))) (Icc (-ρ) ρ) := fun t ht h hh hhU =>
    ContinuousOn.comp (g := fun z => d.coord t (h (χ z))) (t := halfDisc R)
      (fun z hz => (hh.contMDiffAt ht (hhU z hz)).continuousAt.comp_continuousWithinAt
        (hχ.continuousOn z hz)) Complex.continuous_ofReal.continuousOn fun x hx => (hreal hx).2
  have hseg₀ := hseg.self_of_nhdsWithin d.mem_times u.toFun hu
  have hV₀ := hu.normalPart_eq d.mem_times hχ hU₀
  have hf' : ∀ x : ℝ, x ≠ 0 → |x| ≤ R → 0 < x * (d.sgn * (k₀ (χ x) 2).re) := hf
  have hseg₁ : ∀ x : ℝ, x ≠ 0 → |x| ≤ R → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • β (normalPart (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) k₀ (χ x) (τ x))) +
        s • dir (d.param t₀, k₀ (χ x)) ≠ 0 := fun x hx0 hxR s hs => by
    have hxD : (x : ℂ) ∈ halfDisc R := ⟨by simpa using hxR, by simp⟩
    exact hseg₀ _ (hχ.ofReal_mem_boundary hxR) (interior_subset (hχN hxD).1) (hU₀ x hxD) _ rfl
      (fun h => absurd (hf' x hx0 hxR) (by
        rw [show d.sgn * (k₀ (χ x) 2).re = 0 from h, mul_zero]
        exact lt_irrefl 0)) _ (hχ.inward x hxR) s hs
  have hfront : ∀ z ∈ halfDisc R, u.toFun (χ z) ∈ frontier O → ‖z‖ < R ∧
      SignedZeros.verticalMean (fun z =>
        normalPart (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) k₀ (χ z) (τ z))) z ≠ 0 := fun z hz hzO => by
    obtain ⟨z', hzR, hzi, hzz⟩ := hOχ (χ z) (frontier_subset_closure hzO)
    obtain rfl := hχ.injOn ⟨hzR.le, hzi⟩ hz hzz
    refine ⟨hzR, fun h0 => ?_⟩
    rcases hzi.eq_or_lt with hzi | hzi
    · have hzx : ((z'.re : ℝ) : ℂ) = z' := Complex.ext (by simp) (by simpa using hzi)
      rw [← hzx, SignedZeros.verticalMean_ofReal] at h0
      have h := hseg₁ z'.re (fun h => hzO.2 ?_) ((Complex.abs_re_le_norm z').trans hz.1) 0 (by simp)
      · rw [h0, map_zero] at h
        simp at h
      · rw [hO.interior_eq, ← hzx, h, Complex.ofReal_zero, hχ.map_zero]
        exact hxO
    · have hn : normalPart (d.coord t₀ (u.toFun (χ z'))) = 0 := by
        rw [hV₀.2 z' hzR hzi, h0, smul_zero]
      rw [normalPart_apply] at hn
      have hint := (hχ.mem_interior_iff z' hz).2 hzi
      have hnL := (d.isTransverseOff.2.2 _ ⟨hint, fun h =>
        (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 2) _).1 hint
          (h ▸ d.point_mem_boundary)⟩).1
      obtain ⟨w, hw, -⟩ := hch.2.2.2.2.2.2.2.1 _ (hU₀ z' hz) hnL (congrArg Complex.re hn)
        (congrArg Complex.im hn)
      exact hfr _ hint w hw.symm hzO
  have h1 : ∀ z ∈ closure V, z ∉ V → 0 < z.im → SignedZeros.verticalMean (fun z =>
      normalPart (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) k₀ (χ z) (τ z))) z ≠ 0 := fun z hz hzV hzi =>
    (hfront z ⟨(hVc z hz).1.le, hzi.le⟩
      ⟨(hVc z hz).2, fun hi => hzV ⟨(hVc z hz).1, hzi, interior_subset hi⟩⟩).2
  have h1' : ∀ x : ℝ, (x : ℂ) ∈ closure V → x ≠ 0 →
      normalPart (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) k₀ (χ x) (τ x)) ≠ 0 := fun x hx hx0 h0 => by
    have h := hseg₁ x hx0 (by simpa using (hVc x hx).1.le) 0 (by simp)
    rw [h0, map_zero] at h
    simp at h
  have h2 : ∀ x : ℝ, x = ρ ∨ x = -ρ → 0 < x * (dir (d.param t₀, k₀ (χ x))).re ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • β (normalPart (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) k₀ (χ x) (τ x))) +
          s • dir (d.param t₀, k₀ (χ x)) ≠ 0 := fun x hx => by
    have hx0 : x ≠ 0 := by rcases hx with rfl | rfl <;> simp [hρ.ne']
    have hxR : |x| ≤ R := by rcases hx with rfl | rfl <;> simp [abs_of_pos hρ, hρR.le]
    refine ⟨?_, hseg₁ x hx0 hxR⟩
    have h3 := hf' x hx0 hxR
    show 0 < x * (2 * (d.sgn * (k₀ (χ x) 2).re))
    linarith
  have hDF : ∀ᶠ x in l, ContinuousOn (fun z => normalPart
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (d.coord x.1 ∘ x.2) (χ z) (τ z))) (halfDisc R) ∧
      ∀ z ∈ V, normalPart (d.coord x.1 (x.2 (χ z))) = z.im • SignedZeros.verticalMean (fun z =>
        normalPart (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (d.coord x.1 ∘ x.2) (χ z) (τ z))) z := by
    filter_upwards [hnear, hdom] with x hx hx'
    have h3 := hx.2.2.normalPart_eq hx.1 hχ fun z hz => (hx' z hz).2
    exact ⟨h3.1, fun z hz => h3.2 z hz.1 hz.2.1⟩
  have hm : ∀ᶠ x in l, ContinuousOn (fun y : ℝ => dir (d.param x.1, d.coord x.1 (x.2 (χ y))))
      (Icc (-ρ) ρ) := by
    filter_upwards [hnear, hdom] with x hx hx'
    exact hdir.comp_continuousOn (continuousOn_const.prodMk
      (hcont _ hx.1 _ hx.2.2 fun z hz => (hx' z hz).2))
  have hmlim : TendstoUniformlyOn (fun x (y : ℝ) => dir (d.param x.1, d.coord x.1 (x.2 (χ y))))
      (fun y => dir (d.param t₀, k₀ (χ y))) l (Icc (-ρ) ρ) := by
    have h3 := (((d.continuousOn_param t₀ d.mem_times).tendsto.comp hfst).tendstoUniformlyOn_const
      (Icc (-ρ) ρ)).prodMk ((hkU.comp fun x : ℝ => (x : ℂ)).mono fun x hx => (hreal hx).2)
    exact fun r hr => (h3.comp_of_isCompact (isCompact_Icc.image_of_continuousOn
      (continuousOn_const.prodMk (hcont _ d.mem_times _ hu hU₀))) hdir r hr).diag_of_prod
  obtain ⟨K, hK⟩ := SignedZeros.exists_eventually_hasZeroNumber
    (isCompact_halfDisc R) (fun z hz s hs => mem_halfDisc_below hz hs) hVo
    (fun z hz => ⟨hz.1.le, hz.2.1.le⟩) (fun z hz => hz.2.1) hρ hρV hβ hV₀.1
    (hdir.comp_continuousOn (continuousOn_const.prodMk (hcont _ d.mem_times _ hu hU₀)))
    h1 h1' h2 hDF (normalPart.uniformContinuous.comp_tendstoUniformlyOn hdkU) hm hmlim
  -- the zeros are sent into `O` together
  have hVO : ∀ᶠ x in l, ∀ z ∈ halfDisc R, 0 < z.im → normalPart (d.coord x.1 (x.2 (χ z))) = 0 →
      (u.toFun (χ z) ∈ O ↔ x.2 (χ z) ∈ O) := by
    refine eventually_forall_of_isCompact (isCompact_halfDisc R) fun z hz => ?_
    have hlim := (hu1 _).tendsto.comp ((tendsto_id (x := l)).prodMap (hχ.continuousOn z hz))
    have hlim₀ := ((u.contMDiff_toFun.continuous.tendsto _).comp
      (hχ.continuousOn z hz)).comp (tendsto_snd (f := l))
    by_cases hzO : u.toFun (χ z) ∈ O
    · filter_upwards [hlim (hO.mem_nhds hzO), hlim₀ (hO.mem_nhds hzO)] with q h h' _ _
        using iff_of_true h' h
    by_cases hzc : u.toFun (χ z) ∈ closure O
    · obtain ⟨hzR, hv⟩ := hfront z hz ⟨hzc, fun h => hzO (interior_subset h)⟩
      have hvc := SignedZeros.continuousOn_verticalMean (isCompact_halfDisc R)
        (fun z hz s hs => mem_halfDisc_below hz hs) hV₀.1 z hz
      have hvl := SignedZeros.tendstoUniformlyOn_verticalMean
        (fun z hz s hs => mem_halfDisc_below hz hs) hV₀.1 (hDF.mono fun x h => h.1)
        (normalPart.uniformContinuous.comp_tendstoUniformlyOn hdkU)
      have h3 := half_pos (norm_pos_iff.2 hv)
      filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hvl _ h3).prod_inl (𝓝[halfDisc R] z),
        (hnear.and hdom).prod_inl (𝓝[halfDisc R] z),
        (hvc.norm.eventually_const_lt (half_lt_self (norm_pos_iff.2 hv))).prod_inr l,
        (eventually_mem_nhdsWithin (a := z) (s := halfDisc R)).prod_inr l,
        (eventually_nhdsWithin_of_eventually_nhds
          (continuous_norm.continuousAt.eventually_lt_const hzR)).prod_inr l]
        with q hq ⟨hx, hxU⟩ hqz hqD hqR hqi h0
      rw [(hx.2.2.normalPart_eq hx.1 hχ fun z hz => (hxU z hz).2).2 q.2 hqR hqi] at h0
      have h4 := hq q.2 hqD
      rw [(smul_eq_zero.1 h0).resolve_left hqi.ne', dist_zero_right] at h4
      exact absurd h4 hqz.not_gt
    · have hc := isClosed_closure.isOpen_compl.mem_nhds hzc
      filter_upwards [hlim hc, hlim₀ hc] with q h h' _ _
        using iff_of_false (fun hq => h' (subset_closure hq)) fun hq => h (subset_closure hq)
  have hOx : ∀ᶠ x in l, ∀ q ∈ (𝓡∂ 2).interior u.carrier, x.2 q ∈ O →
      ∃ z : ℂ, ‖z‖ < R ∧ 0 < z.im ∧ χ z = q := by
    have h3 := eventually_mapsTo_c1Filter (I := 𝓡∂ 2) (J := 𝓘(ℝ, E)) (R := univ)
      (hχ.isOpen_image R le_rfl).isClosed_compl.isCompact (subset_univ _)
      isClosed_closure.isOpen_compl (u := u.toFun) fun q hq hqO =>
        let ⟨z, hz, hzi, h⟩ := hOχ q hqO
        hq ⟨z, ⟨hz, hzi⟩, h⟩
    filter_upwards [(tendsto_snd.mono_left inf_le_left).eventually h3] with x hx q hq hqO
    by_contra hne
    refine hx (fun ⟨z, ⟨hz, hzi⟩, h⟩ => hne ⟨z, hz, ?_, h⟩) (subset_closure hqO)
    exact (hχ.mem_interior_iff z ⟨hz.le, hzi⟩).1 (h ▸ hq)
  have hpos : ∀ᶠ x in l, ∀ z ∈ halfDisc R,
      0 < iL (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (d.coord x.1 ∘ x.2) (χ z) (τ z)) := by
    have hkz := fun z hz => hu.contMDiffAt d.mem_times (hU₀ z hz)
    obtain ⟨m, hm0, hm⟩ := (isCompact_halfDisc R).exists_forall_le' (a := (0 : ℝ))
      (iL.continuous.comp_continuousOn (hχ.continuousOn_mfderiv hkz)) fun z hz =>
        (hg' z hz).trans_eq (mfderiv_clm_comp iL ((hkz z hz).mdifferentiableAt one_ne_zero) (τ z))
    filter_upwards [Metric.tendstoUniformlyOn_iff.1
      (iL.uniformContinuous.comp_tendstoUniformlyOn hdkU) m hm0] with x hx z hz
    have h3 := (abs_lt.1 ((Real.dist_eq _ _).symm.trans_lt (hx z hz))).2
    exact (sub_lt_self_iff _).1 (h3.trans_le (hm z hz))
  refine ⟨O, -(d.idx * K) + d.idx, hO, hxO, hfr, ?_⟩
  refine (eventually_inf_principal (f := 𝓝[d.times \ {t₀}] t₀ ×ˢ
    c1Filter (𝓡∂ 2) 𝓘(ℝ, E) u.toFun univ) (s := {x | d.IsNearMap x.1 x.2})).1 ?_
  filter_upwards [hK, hnear, hdom, hVO, hOx, hpos, hfst.eventually hseg] with x hxK hx hxU hxV hxO
    hxp hxs hreg
  have hch' := d.isAdaptedChart x.1 hx.1
  have hg0 := d.param_ne x.1 hx.1 hx.2.1
  have hsegx : ∀ y ∈ Icc (-ρ) ρ, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • β (normalPart (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (d.coord x.1 ∘ x.2) (χ y) (τ y))) +
        s • dir (d.param x.1, d.coord x.1 (x.2 (χ y))) ≠ 0 := fun y hy =>
    hxs x.2 hx.2.2 (χ y) (hχ.ofReal_mem_boundary (hreal hy).1)
      (interior_subset (hxU y (hreal hy).2).1) (hxU y (hreal hy).2).2 _ rfl (fun _ => hg0) (τ y)
      (hχ.inward y (hreal hy).1)
  obtain ⟨hneg, hps⟩ := hxK hsegx
  have hcount : ∀ n : ℤ, SignedZeros.HasZeroNumber (fun _ => OpenPartialHomeomorph.refl ℂ) V
      (fun z => normalPart (d.coord x.1 (x.2 (χ z)))) (SignType.sign β.det * n) →
      u.chainHits B x.2 (S.time (γ x.1)) univ Oᶜ = -(d.idx * n) := fun n hn => by
    have hkx := fun z hz => hx.2.2.contMDiffAt hx.1 (hxU z hz).2
    have hb : SignType.sign β.det * SignType.sign β.det = 1 := by
      rw [← sign_mul, sign_pos (mul_self_pos.2 hβ)]
    have h3 := NodalMap.chainHits_compl_eq hch' hχ hx.2.2.1 hreg (V := V) (O := O)
      (ε := SignType.sign β.det * SignType.sign d.sgn) (fun z hz => ⟨hz.1, hz.2.1⟩)
      (fun z hz hzi => (hxU z ⟨hz.le, hzi.le⟩).2) hxO
      (fun z hz hzi h0 => ⟨fun hzV => (hxV z ⟨hz.le, hzi.le⟩ hzi h0).1 hzV.2.2,
        fun hzO => ⟨hz, hzi, (hxV z ⟨hz.le, hzi.le⟩ hzi h0).2 hzO⟩⟩)
      (mul_ne_zero (sign_ne_zero.2 hβ) (sign_ne_zero.2 d.sgn_ne_zero)) (fun z hz _ => ?_) hn
    · have hd : ((SignType.sign d.sgn : SignType) : ℤ) = d.idx := by
        have hc := d.cast_idx
        rcases d.sgn_eq with h | h <;> rw [h] at hc ⊢
        · rw [show d.idx = 1 by exact_mod_cast hc, sign_one]
          rfl
        · rw [show d.idx = -1 by exact_mod_cast hc, sign_neg (by norm_num)]
          rfl
      have hb' := congrArg (fun s : SignType => (s : ℤ)) hb
      simp only [SignType.coe_mul, SignType.coe_one] at hb'
      rw [h3, SignType.coe_mul, hd]
      linear_combination -(d.idx * n) * hb'
    · have h4 := hχ.pos_of_mfderiv_pos (g := fun q => iL (d.coord x.1 (x.2 q)))
        (fun z hz => iL.contMDiff.contMDiffAt.comp _ (hkx z hz)) (fun y hy => ?_)
        (fun z hz => (hxp z hz).trans_eq
          (mfderiv_clm_comp iL ((hkx z hz).mdifferentiableAt one_ne_zero) (τ z)).symm) hz.1 hz.2.1
      · have h5 : SignType.sign (β.det * d.sgn * (d.coord x.1 (x.2 (χ z)) 2).im) = 1 := sign_pos h4
        rw [sign_mul, sign_mul] at h5
        exact (by decide : ∀ a b c : SignType, a * b * c = 1 → c = a * b) _ _ _ h5
      · have hyD : (y : ℂ) ∈ halfDisc R := ⟨by simpa using hy, by simp⟩
        show β.det * d.sgn * (d.coord x.1 (x.2 (χ y)) 2).im = 0
        rw [hx.2.2.im_eq_zero hx.1 (hχ.ofReal_mem_boundary hy) (hxU _ hyD).2, mul_zero]
  rcases hg0.lt_or_gt with hg | hg
  · rw [if_pos hg, hcount K (hneg fun y hy him hre => ?_)]
    · ring
    · have h3 : d.sgn * (d.coord x.1 (x.2 (χ y)) 2).re = 0 := by simpa [dir] using hre
      have h4 : 0 ≤ 3 * (d.sgn * (d.coord x.1 (x.2 (χ y)) 2).re) ^ 2 + d.param x.1 := him
      rw [h3] at h4
      linarith
  · rw [if_neg hg.not_gt, hcount (K - 1) (hps fun y hy => ?_)]
    · ring
    · show 0 < 3 * (d.sgn * (d.coord x.1 (x.2 (χ y)) 2).re) ^ 2 + d.param x.1
      positivity

variable (d : FramingChangeData S γ t₀ c) in
/-- **The linking numbers at a framing change.**  At nearby times the linking number of the
nearby curve is one constant, less `e` when `g < 0`. -/
theorem exists_eventually_chainNumber [T2Space X] (hdim : finrank ℝ E = 6) (hγ : Continuous γ) :
    ∃ K : ℤ, ∀ᶠ t in 𝓝[d.times \ {t₀}] t₀,
      (S.curve (d.curveAt t)).IsTransverse B (S.time (γ t)) →
        (S.curve (d.curveAt t)).chainNumber B (S.time (γ t)) =
          K - if d.param t < 0 then d.idx else 0 := by
  obtain ⟨O, K, hO, hxO, hfr, hev⟩ := d.exists_eventually_chainHits hdim hγ
  refine ⟨(S.curve c).chainHits B (S.curve c).toFun (S.time (γ t₀)) univ O + K, ?_⟩
  filter_upwards [S.eventually_chainNumber_eq_add hdim hγ
    (d.curveAt_zero ▸ (d.curveAt_mem d.mem_times).2) d.isEmbedded.1 d.isTransverseOff hO
    (by rintro _ rfl; exact hxO) hfr (P := fun t h => d.IsNearMap t h →
      (∀ q ∈ (𝓡∂ 2).interior (S.curve c).carrier, ∀ w, h q = B.chainMap (S.time (γ t)) w →
        intersectionSign (S.curve c).orientation B.chainOrientation B.ambientOrientation h
          (B.chainMap (S.time (γ t))) q w ≠ 0) →
      (S.curve c).chainHits B h (S.time (γ t)) univ Oᶜ = K - if d.param t < 0 then d.idx else 0) hev
    (d.tendsto_curveAt.mono_left (nhdsWithin_mono _ sdiff_subset))
    fun t ht => (d.curveAt_mem ht.1).2, self_mem_nhdsWithin] with t h ht htr
  obtain ⟨ψ, hψ, hp, hP, hreg, hnum⟩ := h htr
  rw [hnum, hP (d.isNearMap_comp ht.1 rfl hψ hp) hreg, add_sub_assoc]

end FramingChangeData

end SkeinsOnBranes

end
