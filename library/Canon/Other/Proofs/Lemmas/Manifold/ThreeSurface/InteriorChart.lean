import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RetractionCoordinates
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Charts at interior points and retractions with functions

At an interior point a chart of a 3-manifold with boundary is a chart in space. Two functions
with independent differentials are two coordinates of such a chart, and a retraction together with
the coordinates off its image is an open embedding into the product near each point.

## Main results

* `exists_pairChart`: two independent functions as the last two coordinates.
* `isOpenEmbedding_retractionPair`: a retraction and coordinates off its image.
* `exists_isOpenEmbedding_of_isCompact`: local open embeddings injective on a compact set.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The coordinates of an interior point are off the wall. -/
theorem chart_zero_pos_of_interior {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)} {y : M}
    (hy : y ∈ e.source) (hint : y ∈ (𝓡∂ 3).interior M) : 0 < (e y).val 0 :=
  (e y).2.lt_of_ne fun h => disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary hint
    ((mem_boundary_iff_chart_zero e hy).2 h.symm)

omit [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The read back of the coordinates of a point is the point. -/
theorem symm_model_symm_chart {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)} {y : M}
    (hy : y ∈ e.source) : e.symm ((𝓡∂ 3).symm (e y).val) = y := by
  rw [show (𝓡∂ 3).symm (e y).val = e y from (𝓡∂ 3).left_inv _, e.left_inv hy]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The coordinates of an open set of interior points form an open set of space. -/
theorem isOpen_chartImage {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)} {A : Set M}
    (hA : IsOpen A) (hAe : A ⊆ e.source) (hAi : A ⊆ (𝓡∂ 3).interior M) :
    IsOpen ((fun y => (e y).val) '' A) := by
  have heq : (fun y => (e y).val) '' A =
      {q : EuclideanSpace ℝ (Fin 3) | 0 < q 0} ∩ (𝓡∂ 3).symm ⁻¹' (e '' A) := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨chart_zero_pos_of_interior (hAe hy) (hAi hy), y, hy, ((𝓡∂ 3).left_inv _).symm⟩
    · rintro ⟨hq, y, hy, hyq⟩
      refine ⟨y, hy, ?_⟩
      show (e y).val = q
      rw [hyq]
      exact (𝓡∂ 3).right_inv (by
        rw [range_modelWithCornersEuclideanHalfSpace]; exact le_of_lt (show (0 : ℝ) < q 0 from hq))
  rw [heq]
  exact (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    ((e.isOpen_image_of_subset_source hA hAe).preimage (𝓡∂ 3).continuous_symm)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A function read in a chart at an interior point: each derivative along the coordinates is a
derivative of the function, and conversely. -/
theorem exists_fderiv_chart {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {f : M → ℝ}
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} {y : M} (hy : y ∈ e.source)
    (hint : y ∈ (𝓡∂ 3).interior M) (hh : DifferentiableAt ℝ h (e y).val)
    (heq : f =ᶠ[𝓝 y] fun z => h (e z).val) :
    (∀ v : EuclideanSpace ℝ (Fin 3), (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f y v : ℝ) =
      fderiv ℝ h (e y).val (mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun z => (e z).val) y v)) ∧
    ∀ w : EuclideanSpace ℝ (Fin 3), ∃ v : EuclideanSpace ℝ (Fin 3),
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun z => (e z).val) y v :
        EuclideanSpace ℝ (Fin 3)) = w := by
  have hed : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun z => (e z).val) y :=
    (((𝓡∂ 3).contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)).contMDiffAt
      (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  refine ⟨fun v => ?_, fun w => ?_⟩
  · rw [heq.mfderiv_eq]
    exact DFunLike.congr_fun ((mfderiv_comp (g := h) (f := fun z => (e z).val) y
      hh.mdifferentiableAt hed).trans (congrArg (fun L => ContinuousLinearMap.comp L _)
        mfderiv_eq_fderiv)) v
  set q := (e y).val
  set back : EuclideanSpace ℝ (Fin 3) → M := fun b => e.symm ((𝓡∂ 3).symm b)
  set W : Set (EuclideanSpace ℝ (Fin 3)) := {b | 0 < b 0} ∩ (𝓡∂ 3).symm ⁻¹' e.target
  have hW : IsOpen W := (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (e.open_target.preimage (𝓡∂ 3).continuous_symm)
  have hqW : q ∈ W := ⟨chart_zero_pos_of_interior hy hint, by
    show (𝓡∂ 3).symm (e y).val ∈ e.target
    rw [show (𝓡∂ 3).symm (e y).val = e y from (𝓡∂ 3).left_inv _]
    exact e.map_source hy⟩
  have hback : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) back q := by
    refine (((contMDiffOn_symm_of_mem_maximalAtlas he).comp
      ((𝓡∂ 3).contMDiffOn_symm.mono fun b (hb : b ∈ W) => ?_) fun b hb => hb.2).contMDiffAt
        (hW.mem_nhds hqW)).mdifferentiableAt (by simp)
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact le_of_lt (show (0 : ℝ) < b 0 from hb.1)
  have hid : (fun z => (e z).val) ∘ back =ᶠ[𝓝 q] id := by
    filter_upwards [hW.mem_nhds hqW] with b hb
    exact chart_symm_model_symm (le_of_lt (show (0 : ℝ) < b 0 from hb.1)) hb.2
  have hbq : back q = y := symm_model_symm_chart hy
  have h1 := mfderiv_comp (g := fun z => (e z).val) (f := back) q (hbq.symm ▸ hed) hback
  rw [hid.mfderiv_eq, mfderiv_id, hbq] at h1
  exact ⟨mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) back q w,
    (DFunLike.congr_fun h1 w).symm⟩

/-- Two functions with independent differentials at an interior point are the last two coordinates
of a chart of the smooth structure. -/
theorem exists_pairChart {O : Set M} (hO : IsOpen O) (hOi : O ⊆ (𝓡∂ 3).interior M)
    {G H : M → ℝ} (hG : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G O)
    (hH : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H O) {x : M} (hx : x ∈ O)
    (hH0 : ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H x v ≠ (0 : ℝ))
    (hind : ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H x v = (0 : ℝ) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v ≠ (0 : ℝ)) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, x ∈ e.source ∧ e.source ⊆ O ∧
      ∀ y ∈ e.source, (e y).val 1 = G y ∧ (e y).val 2 = H y := by
  obtain ⟨v, hvH, hvG⟩ := hind
  obtain ⟨e, he, hxe, heO, hcoord⟩ := exists_levelChart hO hG hx
    ⟨v, fun hb => absurd hb fun hb => disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary
      (hOi hx) hb, hvG⟩
  set p := (e x).val
  set h : EuclideanSpace ℝ (Fin 3) → ℝ := fun b => H (e.symm ((𝓡∂ 3).symm b))
  set W : Set (EuclideanSpace ℝ (Fin 3)) := {b | 0 < b 0} ∩ (𝓡∂ 3).symm ⁻¹' e.target
  have hW : IsOpen W := (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (e.open_target.preimage (𝓡∂ 3).continuous_symm)
  have hpW : p ∈ W := ⟨chart_zero_pos_of_interior hxe (hOi hx), by
    show (𝓡∂ 3).symm (e x).val ∈ e.target
    rw [show (𝓡∂ 3).symm (e x).val = e x from (𝓡∂ 3).left_inv _]
    exact e.map_source hxe⟩
  have hh : ContDiffOn ℝ ∞ h W :=
    ((hH.mono heO).comp ((contMDiffOn_symm_of_mem_maximalAtlas he).comp
      ((𝓡∂ 3).contMDiffOn_symm.mono fun b (hb : b ∈ W) => by
        rw [range_modelWithCornersEuclideanHalfSpace]
        exact le_of_lt (show (0 : ℝ) < b 0 from hb.1)) fun b hb => hb.2)
      fun b hb => e.map_target hb.2).contDiffOn
  have hhd : DifferentiableAt ℝ h p :=
    (hh.contDiffAt (hW.mem_nhds hpW)).differentiableAt (by simp)
  set L := fderiv ℝ h p
  obtain ⟨hdH, -⟩ := exists_fderiv_chart he (f := H) hxe (hOi hx) hhd (by
    filter_upwards [e.open_source.mem_nhds hxe] with z hz
    simp [h, symm_model_symm_chart hz])
  obtain ⟨hdG, -⟩ := exists_fderiv_chart he (f := G)
    (h := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) hxe (hOi hx)
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt (by
      filter_upwards [e.open_source.mem_nhds hxe] with z hz
      simp [hcoord z hz])
  -- a coordinate direction other than that of `G` along which `H` changes
  obtain ⟨i, k, hi, hijk, hk⟩ : ∃ i k : Fin 3, i ≠ 2 ∧ (∀ l, l = i ∨ l = 2 ∨ l = k) ∧
      L (EuclideanSpace.single k 1) ≠ 0 := by
    by_cases h1 : L (EuclideanSpace.single 1 1) ≠ 0
    · exact ⟨0, 1, by decide, by decide, h1⟩
    by_cases h0 : L (EuclideanSpace.single 0 1) ≠ 0
    · exact ⟨1, 0, by decide, by decide, h0⟩
    push Not at h0 h1
    exfalso
    have hL : ∀ w : EuclideanSpace ℝ (Fin 3), L w = w 2 * L (EuclideanSpace.single 2 1) :=
      fun w => by
        have hsum : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 +
            w 2 • EuclideanSpace.single 2 (1 : ℝ) := by
          ext l; fin_cases l <;> simp
        conv_lhs => rw [hsum]
        simp [h0, h1]
    have e1 := (hdH v).symm.trans hvH
    obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun z => (e z).val) x v = w := ⟨_, rfl⟩
    have e2 : w 2 ≠ 0 := fun h2 => hvG ((hdG v).trans (by
      rw [ContinuousLinearMap.fderiv, hw]; exact h2))
    rw [hw] at e1
    have e3 : L (EuclideanSpace.single 2 1) = 0 :=
      (mul_eq_zero.1 ((hL _).symm.trans e1)).resolve_left e2
    obtain ⟨u, hu⟩ := hH0
    exact hu ((hdH u).trans ((hL _).trans (by rw [e3, mul_zero])))
  obtain ⟨A, hA⟩ := exists_equiv_coordinateMap i 2 k hijk L hk
  set K := 1 - p i
  set W' := W ∩ {b : EuclideanSpace ℝ (Fin 3) | 0 < b i + K}
  have hW' : IsOpen W' :=
    hW.inter (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ i).add continuous_const))
  have hpW' : p ∈ W' := ⟨hpW, by simp [K]⟩
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => !₂[q i + K, q 2, h q]
  have hF : ContDiffOn ℝ ∞ F (W' ∩ upperHalf) := contDiffOn_euclidean.2 fun l => by
    fin_cases l
    · simpa [F] using ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.add contDiffOn_const)
    · simpa [F] using (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn
    · simpa [F] using hh.mono (inter_subset_left.trans inter_subset_left)
  have hFd : HasFDerivWithinAt F (coordinateMap i 2 L) (W' ∩ upperHalf) p :=
    (hasFDerivWithinAt_euclidean (𝕜 := ℝ)).2 fun l => by
      fin_cases l
      · have := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivWithinAt
          (s := W' ∩ upperHalf) (x := p)).add_const K
        refine (this.congr (fun z _ => ?_) ?_).congr_fderiv
          (ContinuousLinearMap.ext fun u => ?_) <;>
          simp [F, coordinateMap]
      · have := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivWithinAt
          (s := W' ∩ upperHalf) (x := p)
        refine (this.congr (fun z _ => ?_) ?_).congr_fderiv
          (ContinuousLinearMap.ext fun u => ?_) <;> simp [F, coordinateMap]
      · refine (hhd.hasFDerivAt.hasFDerivWithinAt.congr (fun z _ => ?_) ?_).congr_fderiv
          (ContinuousLinearMap.ext fun u => ?_) <;> simp [F, coordinateMap, L]
  obtain ⟨e', hpe', he'm, he'⟩ := exists_openPartialHomeomorph_halfSpace hW' hF hpW' A (hA ▸ hFd)
    fun q hq => by
      have h1 : (0 : ℝ) < q 0 := hq.1.1.1
      have h2 : (0 : ℝ) < q i + K := hq.1.2
      simp [F, h1.ne', h2.le, h2.ne']
  refine ⟨e.trans e', trans_mem_maximalAtlas he he'm, ⟨hxe, hpe'⟩,
    fun y hy => heO hy.1, fun y hy => ?_⟩
  rw [show ((e.trans e') y).val = F (e y).val from (he' _ hy.2).2]
  simp [F, hcoord y hy.1, h, symm_model_symm_chart hy.1]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A retraction and coordinates off its image, which together are a chart at interior points,
form an open embedding of the domain of the chart into the product. -/
theorem isOpenEmbedding_retractionPair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Set M} {r : M → M} {σ : M → F} {e c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (j : F →L[ℝ] EuclideanSpace ℝ (Fin 3)) (φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] F)
    (hφP : ∀ q, φ (P q) = 0) (hφj : ∀ w, φ (j w) = w)
    (heT : ∀ z ∈ e.source, z ∈ T → P (e z).val = (e z).val)
    (hint : c.source ⊆ (𝓡∂ 3).interior M) (hre : MapsTo r c.source e.source)
    (hrT : ∀ y ∈ c.source, r y ∈ T) (hr : ContinuousOn r c.source)
    (hσ : ContinuousOn σ c.source)
    (hc : ∀ y ∈ c.source, (c y).val = P (e (r y)).val + j (σ y)) :
    Topology.IsOpenEmbedding fun y : c.source => ((⟨r y, hrT _ y.2⟩ : T), σ y) := by
  refine .of_continuous_injective_isOpenMap ?_ ?_ fun A hA => ?_
  · exact ((hr.comp_continuous continuous_subtype_val fun y => y.2).subtype_mk _).prodMk
      (hσ.comp_continuous continuous_subtype_val fun y => y.2)
  · intro y y' h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine Subtype.ext (c.injOn y.2 y'.2 (Subtype.ext ?_))
    rw [hc _ y.2, hc _ y'.2, show r y = r y' from congrArg Subtype.val h1,
      show σ y = σ y' from h2]
  set g : T × F → EuclideanSpace ℝ (Fin 3) := fun p => P (e p.1.val).val + j p.2
  set B : Set (T × F) := Prod.fst ⁻¹' (Subtype.val ⁻¹' e.source)
  have hB : IsOpen B := (e.open_source.preimage continuous_subtype_val).preimage continuous_fst
  have hg : ContinuousOn g B := by
    refine ContinuousOn.add (P.continuous.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn ?_)) (j.continuous.comp continuous_snd).continuousOn
    exact e.continuousOn.comp (continuous_subtype_val.comp continuous_fst).continuousOn
      fun p hp => hp
  have hA' : IsOpen (Subtype.val '' A) := c.open_source.isOpenEmbedding_subtypeVal.isOpenMap _ hA
  have hAc : Subtype.val '' A ⊆ c.source := Subtype.coe_image_subset _ _
  convert hg.isOpen_inter_preimage hB (isOpen_chartImage hA' hAc (hAc.trans hint)) using 1
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hre y.2, y.val, mem_image_of_mem _ hy, hc _ y.2⟩
  · rintro ⟨hp, _, ⟨y, hy, rfl⟩, hyp⟩
    have hyp' : P (e (r y)).val + j (σ y) = P (e p.1.val).val + j p.2 :=
      (hc _ y.2).symm.trans hyp
    have h2 : σ y = p.2 := by simpa [hφP, hφj] using congrArg φ hyp'
    rw [h2, add_left_inj, heT _ (hre y.2) (hrT _ y.2), heT _ hp p.1.2] at hyp'
    exact ⟨y, hy, Prod.ext (Subtype.ext (e.injOn (hre y.2) hp (Subtype.ext hyp'))) h2⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A map that is an open embedding near each point of a compact set and injective on it is an
open embedding of a neighbourhood. -/
theorem exists_isOpenEmbedding_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} {K : Set X} (hK : IsCompact K)
    (hinj : InjOn f K)
    (hloc : ∀ x ∈ K, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ Topology.IsOpenEmbedding fun y : V => f y) :
    ∃ O : Set X, IsOpen O ∧ K ⊆ O ∧ Topology.IsOpenEmbedding fun y : O => f y := by
  choose V hV hxV hVf using hloc
  set U : Set X := ⋃ x, ⋃ hx, V x hx
  have hUo : IsOpen U := isOpen_iUnion fun x => isOpen_iUnion fun hx => hV x hx
  have hat : ∀ x (hx : x ∈ K), ∀ y ∈ V x hx, ContinuousAt f y := fun x hx y hy =>
    (continuousOn_iff_continuous_domRestrict.2 (hVf x hx).continuous).continuousAt
      ((hV x hx).mem_nhds hy)
  obtain ⟨W, hW, hKW, hWinj⟩ := hinj.exists_isOpen_superset hK
    (fun x hx => hat x hx x (hxV x hx)) fun x hx => ⟨V x hx, (hV x hx).mem_nhds (hxV x hx),
      fun a ha b hb hab => congrArg Subtype.val ((hVf x hx).injective
        (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)⟩
  have hO : IsOpen (W ∩ U) := hW.inter hUo
  refine ⟨W ∩ U, hO, fun x hx => ⟨hKW hx, mem_iUnion₂.2 ⟨x, hx, hxV x hx⟩⟩,
    .of_continuous_injective_isOpenMap ?_ ?_ fun A hA => ?_⟩
  · refine continuous_iff_continuousAt.2 fun y => ?_
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 y.2.2
    exact (hat x hx y hy).comp continuousAt_subtype_val
  · exact fun a b hab => Subtype.ext (hWinj a.2.1 b.2.1 hab)
  have hA' : IsOpen (Subtype.val '' A) := hO.isOpenEmbedding_subtypeVal.isOpenMap _ hA
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 y.2.2
  refine mem_of_superset (((hVf x hx).isOpenMap _ (hA'.preimage continuous_subtype_val)).mem_nhds
    ⟨⟨y, hyx⟩, mem_image_of_mem _ hy, rfl⟩) ?_
  rintro _ ⟨a, ⟨b, hb, hab⟩, rfl⟩
  exact ⟨b, hb, congrArg f hab⟩

end

end Canon
