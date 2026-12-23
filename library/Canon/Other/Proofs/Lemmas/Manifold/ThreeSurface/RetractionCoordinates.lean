import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.HalfSpaceInverse
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelChart
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Retraction
import Mathlib.Topology.Separation.Hausdorff

/-!
# Coordinates from a retraction and a function

Let a chart flatten a closed set to the image of a linear projection, let `r` be a smooth
retraction onto the set and let `τ` be a function whose differential vanishes only along the set.
The projected coordinates of `r`, together with `τ`, are then coordinates, and near a compact set
the pair `(r, τ)` is an open embedding into the product with the values of `τ`.

## Main results

* `IsRetractionOn.exists_chart_complement`, `IsRetractionOn.exists_chart`: the chart made of a
  retraction and functions off the retract.
* `exists_isOpenEmbedding_of_charts`: the embedding of a neighbourhood into the product.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A retraction and a vector function with values off the retract whose differential is injective
there, read in a chart flattening the retract, make a chart of the smooth structure. -/
theorem IsRetractionOn.exists_chart_complement {T : Set M} {R : M → M → Prop} {r : M → M}
    {N : Set M}
    (h : IsRetractionOn T R r N) {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M)
    (P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (hPP : ∀ q, P (P q) = P q)
    (hPH : ∀ q ∈ upperHalf, P q ∈ upperHalf)
    (heT : ∀ z ∈ e.source, z ∈ T ↔ P (e z).val = (e z).val)
    {U : Set M} {τ : M → EuclideanSpace ℝ (Fin 3)} (hU : IsOpen U)
    (hτ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ τ U)
    {s : M} (hse : s ∈ e.source) (hsT : s ∈ T) (hsN : s ∈ N) (hsU : s ∈ U)
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : HasFDerivWithinAt (τ ∘ e.symm ∘ (𝓡∂ 3).symm) L
      ((𝓡∂ 3).symm ⁻¹' (e.target ∩ e.symm ⁻¹' U) ∩ upperHalf) (e s).val)
    (hsplit : ∀ a v, P a + L v = 0 → L v = 0) (hker : ∀ v, L v = 0 → P v = v)
    (hsign : ∀ y ∈ e.source ∩ U ∩ N, r y ∈ e.source →
      0 ≤ (P (e (r y)).val + τ y) 0 ∧
        ((P (e (r y)).val + τ y) 0 = 0 ↔ (e y).val 0 = 0)) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, s ∈ c.source ∧
      c.source ⊆ e.source ∩ U ∩ N ∧ MapsTo r c.source e.source ∧
      ∀ y ∈ c.source, (c y).val = P (e (r y)).val + τ y := by
  set D := e.source ∩ U ∩ (N ∩ r ⁻¹' e.source)
  have hD : IsOpen D := (e.open_source.inter hU).inter
    (h.smooth.continuousOn.isOpen_inter_preimage h.isOpen e.open_source)
  set W : Set (EuclideanSpace ℝ (Fin 3)) := (𝓡∂ 3).symm ⁻¹' (e.target ∩ e.symm ⁻¹' D)
  have hW : IsOpen W := (e.isOpen_inter_preimage_symm hD).preimage (𝓡∂ 3).continuous_symm
  have hback : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞
      (e.symm ∘ (𝓡∂ 3).symm) (W ∩ upperHalf) :=
    (contMDiffOn_chart_symm_model he).mono fun q hq => ⟨hq.1.1, hq.2⟩
  set G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => (e (r (e.symm ((𝓡∂ 3).symm q)))).val
  have hG : ContDiffOn ℝ ∞ G (W ∩ upperHalf) :=
    (((𝓡∂ 3).contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)).comp
      (h.smooth.comp hback fun q hq => hq.1.2.2.1) fun q hq => hq.1.2.2.2).contDiffOn
  have hτG : ContDiffOn ℝ ∞ (τ ∘ e.symm ∘ (𝓡∂ 3).symm) (W ∩ upperHalf) :=
    (hτ.comp hback fun q hq => hq.1.2.1.2).contDiffOn
  have hval : ∀ q ∈ W ∩ upperHalf, (e (e.symm ((𝓡∂ 3).symm q))).val = q := fun q hq =>
    chart_symm_model_symm hq.2 hq.1.1
  set p := (e s).val
  have hrs : r s = s := h.eq_self s ⟨hsN, hsT⟩
  have hp : P p = p := (heT s hse).1 hsT
  have hpW : p ∈ W := by
    show (𝓡∂ 3).symm p ∈ e.target ∩ e.symm ⁻¹' D
    rw [show (𝓡∂ 3).symm p = e s from (𝓡∂ 3).left_inv (e s)]
    refine ⟨e.map_source hse, ?_⟩
    rw [mem_preimage, e.left_inv hse]
    exact ⟨⟨hse, hsU⟩, hsN, show r s ∈ e.source by rwa [hrs]⟩
  -- on the retract the retraction is the identity
  set W' := W ∩ P ⁻¹' W
  have hW' : IsOpen W' := hW.inter (hW.preimage P.continuous)
  have hpW' : p ∈ W' := ⟨hpW, show P p ∈ W by rwa [hp]⟩
  have hproj : MapsTo P (W' ∩ upperHalf) (W ∩ upperHalf) := fun q hq => ⟨hq.1.2, hPH q hq.2⟩
  have hfix : ∀ q ∈ W' ∩ upperHalf, G (P q) = P q := fun q hq => by
    obtain ⟨hq1, hq2⟩ := hproj hq
    have hv := hval _ ⟨hq1, hq2⟩
    show (e (r _)).val = _
    rw [h.eq_self _ ⟨hq1.2.2.1, (heT _ hq1.2.1.1).2 (by rw [hv, hPP])⟩, hv]
  obtain ⟨DG, hDG⟩ : ∃ DG, HasFDerivWithinAt G DG (W ∩ upperHalf) p :=
    ⟨_, (hG.differentiableOn (by simp) p ⟨hpW, (e s).2⟩).hasFDerivWithinAt⟩
  have hDP : DG.comp P = P := by
    have h1 : HasFDerivWithinAt (G ∘ P) (DG.comp P) (W' ∩ upperHalf) p :=
      HasFDerivWithinAt.comp p (by rwa [hp]) P.hasFDerivWithinAt hproj
    exact (uniqueDiffOn_inter_upperHalf hW' p ⟨hpW', (e s).2⟩).eq h1
      (P.hasFDerivWithinAt.congr hfix (hfix p ⟨hpW', (e s).2⟩))
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    P (G q) + (τ ∘ e.symm ∘ (𝓡∂ 3).symm) q
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := P.comp DG + L
  have hA : Function.Injective A.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v (hv : A v = 0) => ?_
    have h0 : L v = 0 := hsplit _ _ hv
    have h1 : DG v = v := by simpa [hker v h0] using DFunLike.congr_fun hDP v
    simpa [A, h0, h1, hker v h0] using hv
  obtain ⟨e', hpe', he'm, he'⟩ := exists_openPartialHomeomorph_halfSpace (F := F) hW
    ((P.contDiff.comp_contDiffOn hG).add hτG)
    (p := e s) hpW ((LinearEquiv.ofInjectiveEndo _ hA).toContinuousLinearEquiv)
    (show HasFDerivWithinAt F A (W ∩ upperHalf) p from
      (P.hasFDerivAt.comp_hasFDerivWithinAt p hDG).add (hL.mono
        (inter_subset_inter_left _ fun q hq => ⟨hq.1, hq.2.1.2⟩)))
    fun q hq => by
      obtain ⟨hys, hyN, hry⟩ := hq.1.2
      have := hsign _ ⟨hys, hyN⟩ hry
      rw [hval q hq] at this
      exact this
  have key : ∀ y ∈ e.source, e y ∈ e'.source → y ∈ D := fun y hy hy' => by
    have hD' := (he' _ hy').1.2
    rwa [mem_preimage, show (𝓡∂ 3).symm (e y).val = e y from (𝓡∂ 3).left_inv _,
      e.left_inv hy] at hD'
  refine ⟨e.trans e', trans_mem_maximalAtlas he he'm, ⟨hse, hpe'⟩,
    fun y hy => ⟨(key y hy.1 hy.2).1, (key y hy.1 hy.2).2.1⟩,
    fun y hy => (key y hy.1 hy.2).2.2, fun y hy => ?_⟩
  have hc : (e' (e y)).val = F (e y).val := (he' _ hy.2).2
  refine hc.trans ?_
  simp only [F, G, Function.comp_apply]
  rw [show (𝓡∂ 3).symm (e y).val = e y from (𝓡∂ 3).left_inv _, e.left_inv hy.1]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A retraction and a function whose differential is non-zero off the retract, read in a chart
flattening the retract, make a chart of the smooth structure. -/
theorem IsRetractionOn.exists_chart {T : Set M} {R : M → M → Prop} {r : M → M} {N : Set M}
    (h : IsRetractionOn T R r N) {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M)
    (P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (hPP : ∀ q, P (P q) = P q)
    (hPH : ∀ q ∈ upperHalf, P q ∈ upperHalf)
    (heT : ∀ z ∈ e.source, z ∈ T ↔ P (e z).val = (e z).val)
    (u : EuclideanSpace ℝ (Fin 3)) (φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (hφP : ∀ q, φ (P q) = 0) (hφu : φ u = 1)
    {U : Set M} {τ : M → ℝ} (hU : IsOpen U) (hτ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ U)
    {s : M} (hse : s ∈ e.source) (hsT : s ∈ T) (hsN : s ∈ N) (hsU : s ∈ U)
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hL : HasFDerivWithinAt (τ ∘ e.symm ∘ (𝓡∂ 3).symm) L
      ((𝓡∂ 3).symm ⁻¹' (e.target ∩ e.symm ⁻¹' U) ∩ upperHalf) (e s).val)
    (hker : ∀ v, L v = 0 → P v = v)
    (hsign : ∀ y ∈ e.source ∩ U ∩ N, r y ∈ e.source →
      0 ≤ (P (e (r y)).val + τ y • u) 0 ∧
        ((P (e (r y)).val + τ y • u) 0 = 0 ↔ (e y).val 0 = 0)) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, s ∈ c.source ∧
      c.source ⊆ e.source ∩ U ∩ N ∧ MapsTo r c.source e.source ∧
      ∀ y ∈ c.source, (c y).val = P (e (r y)).val + τ y • u := by
  refine h.exists_chart_complement he P hPP hPH heT (τ := fun y => τ y • u) hU
    (hτ.smul contMDiffOn_const) hse hsT hsN hsU (L := L.smulRight u)
    (by simpa [Function.comp_def] using hL.smul_const u) (fun a v => ?_) (fun v hv => hker v ?_)
    hsign
  · intro hv
    have h0 : L v = 0 := by simpa [hφP, hφu] using congrArg φ hv
    simp [h0]
  · simpa [hφu] using congrArg φ hv

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A map into the product of a compact retract with the values of a function, which is a chart
around each point of the retract, is an open embedding of a neighbourhood. -/
theorem exists_isOpenEmbedding_of_charts {T U : Set M} [T2Space M] (hT : IsCompact T)
    (hU : IsOpen U) (hTU : T ⊆ U) {r : M → M} {τ : M → ℝ} {J : Set ℝ}
    (hr : ContinuousOn r U) (hτ : ContinuousOn τ U) (hrT : ∀ y ∈ U, r y ∈ T)
    (hτJ : ∀ y ∈ U, τ y ∈ J) (hid : ∀ x ∈ T, r x = x)
    (P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3)) (φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (hφP : ∀ q, φ (P q) = 0) (hφu : φ u = 1)
    (hup : ∀ q ∈ upperHalf, ∀ t ∈ J, P q + t • u ∈ upperHalf)
    (hc : ∀ x ∈ T, ∃ e c : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ c.source ∧
      c.source ⊆ U ∧ MapsTo r c.source e.source ∧
      (∀ z ∈ e.source, z ∈ T → P (e z).val = (e z).val) ∧
      ∀ y ∈ c.source, (c y).val = P (e (r y)).val + τ y • u) :
    ∃ O : Set M, ∃ hO : O ⊆ U, IsOpen O ∧ T ⊆ O ∧ Topology.IsOpenEmbedding
      fun y : O => ((⟨r y, hrT y (hO y.2)⟩ : T), (⟨τ y, hτJ y (hO y.2)⟩ : J)) := by
  choose e c hxc hcU hrc heT hcoord using fun x : T => hc x x.2
  -- equal values in one chart are equal values of the chart
  have hinj : ∀ (x : T), ∀ y ∈ (c x).source, ∀ a ∈ T ∩ (e x).source, ∀ t,
      (c x y).val = P (e x a).val + t • u → r y = a ∧ τ y = t := fun x y hy a ha t hyat => by
    rw [hcoord x y hy] at hyat
    have ht : τ y = t := by simpa [hφP, hφu] using congrArg φ hyat
    refine ⟨(e x).injOn (hrc x hy) ha.2 (Subtype.ext ?_), ht⟩
    rw [ht, add_left_inj, heT x _ (hrc x hy) (hrT y (hcU x hy)), heT x a ha.2 ha.1] at hyat
    exact hyat
  obtain ⟨V, hV, hVinj⟩ := InjOn.exists_mem_nhdsSet (f := fun y => (r y, τ y))
    (fun x hx y hy hxy => by simpa [hid x hx, hid y hy] using congrArg Prod.fst hxy) hT
    (fun x hx => (hr.continuousAt (hU.mem_nhds (hTU hx))).prodMk
      (hτ.continuousAt (hU.mem_nhds (hTU hx))))
    fun x hx => ⟨(c ⟨x, hx⟩).source, (c ⟨x, hx⟩).open_source.mem_nhds (hxc _),
      fun y hy y' hy' hyy => (c ⟨x, hx⟩).injOn hy hy' (Subtype.ext (by
        rw [hcoord _ y hy, hcoord _ y' hy', show r y = r y' from congrArg Prod.fst hyy,
          show τ y = τ y' from congrArg Prod.snd hyy]))⟩
  obtain ⟨V', hV', hTV', hV'V⟩ := mem_nhdsSet_iff_exists.1 hV
  set O := V' ∩ ⋃ x : T, (c x).source
  have hO : IsOpen O := hV'.inter (isOpen_iUnion fun x => (c x).open_source)
  have hOU : O ⊆ U := fun y hy => by
    obtain ⟨x, hx⟩ := mem_iUnion.1 hy.2
    exact hcU x hx
  refine ⟨O, hOU, hO, fun x hx => ⟨hTV' hx, mem_iUnion.2 ⟨⟨x, hx⟩, hxc _⟩⟩, ?_⟩
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (Continuous.subtype_mk (hr.comp_continuous continuous_subtype_val fun y => hOU y.2)
      _).prodMk (Continuous.subtype_mk
        (hτ.comp_continuous continuous_subtype_val fun y => hOU y.2) _)
  · exact fun y y' hyy => Subtype.ext (hVinj (hV'V y.2.1) (hV'V y'.2.1)
      (Prod.ext (congrArg (fun p => (p.1 : M)) hyy) (congrArg (fun p => (p.2 : ℝ)) hyy)))
  refine fun A hA => isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨y, hyA, rfl⟩
  obtain ⟨x, hyx⟩ := mem_iUnion.1 y.2.2
  set A' : Set M := Subtype.val '' A ∩ (c x).source
  have hA' : IsOpen A' :=
    (hO.isOpenEmbedding_subtypeVal.isOpenMap _ hA).inter (c x).open_source
  have hcA : IsOpen ((𝓡∂ 3).symm ⁻¹' ((c x).target ∩ (c x).symm ⁻¹' A')) :=
    ((c x).isOpen_inter_preimage_symm hA').preimage (𝓡∂ 3).continuous_symm
  let g : T × J → EuclideanSpace ℝ (Fin 3) := fun p => P (e x p.1).val + (p.2 : ℝ) • u
  set B : Set (T × J) := Prod.fst ⁻¹' (Subtype.val ⁻¹' (e x).source)
  have hB : IsOpen B :=
    ((e x).open_source.preimage continuous_subtype_val).preimage continuous_fst
  have hg : ContinuousOn g B := by
    refine ContinuousOn.add (P.continuous.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn ?_))
      ((continuous_subtype_val.comp continuous_snd).smul continuous_const).continuousOn
    exact (e x).continuousOn.comp (continuous_subtype_val.comp continuous_fst).continuousOn
      fun p hp => hp
  refine Filter.mem_of_superset ((hg.isOpen_inter_preimage hB hcA).mem_nhds
    ⟨hrc x hyx, ?_⟩) ?_
  · rw [mem_preimage, show g (_, _) = (c x y).val from (hcoord x y hyx).symm, mem_preimage,
      show (𝓡∂ 3).symm (c x y).val = c x y from (𝓡∂ 3).left_inv _]
    refine ⟨(c x).map_source hyx, ?_⟩
    rw [mem_preimage, (c x).left_inv hyx]
    exact ⟨⟨y, hyA, rfl⟩, hyx⟩
  rintro p ⟨hp, hq, ⟨y', hy'A, hy'⟩, hy'x⟩
  refine ⟨y', hy'A, ?_⟩
  obtain ⟨h1, h2⟩ := hinj x _ hy'x p.1 ⟨p.1.2, hp⟩ p.2
    (chart_symm_model_symm (hup _ (e x p.1).2 _ p.2.2) hq)
  rw [← hy'] at h1 h2
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- An open embedding into the product of a compact set with a cone of values, whose image
contains the vertex level, is inverted on a band of levels. -/
theorem exists_band_of_isOpenEmbedding {T O : Set M} [CompactSpace T] {J K : Set ℝ} (h0J : 0 ∈ J)
    (hJ : ∀ ε > 0, ∀ t, ε * t ∈ J ↔ t ∈ J) (hK : K = J ∩ Ioo (-1) 1) {Ψ : O → T × J}
    (hΨ : Topology.IsOpenEmbedding Ψ) (h0 : ∀ x, (x, ⟨0, h0J⟩) ∈ range Ψ) :
    ∃ ε > 0, ∃ d : T × K → O, Topology.IsOpenEmbedding d ∧
      ∀ p, (Ψ (d p)).1 = p.1 ∧ ((Ψ (d p)).2 : ℝ) = ε * p.2 := by
  subst hK
  obtain ⟨B₁, B₂, -, hB₂, hB₁, hB₂0, hB⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (⟨0, h0J⟩ : J))) hΨ.isOpen_range
    (by rintro ⟨x, t⟩ ⟨-, rfl : t = _⟩; exact h0 x)
  obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 hB₂ _ (hB₂0 rfl)
  let j : (J ∩ Ioo (-1) 1 : Set ℝ) → J := fun t => ⟨ε * t, (hJ ε hε t).2 t.2.1⟩
  have hj : Topology.IsOpenEmbedding j := by
    refine ⟨?_, ?_⟩
    · refine (Topology.IsEmbedding.subtypeVal.of_comp_iff).1 ?_
      exact (Homeomorph.mulLeft₀ ε hε.ne').isEmbedding.comp Topology.IsEmbedding.subtypeVal
    · suffices h : range j = Metric.ball (⟨0, h0J⟩ : J) ε by
        rw [h]; exact Metric.isOpen_ball
      ext t
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero]
      refine ⟨?_, fun ht => ⟨⟨t / ε, (hJ ε hε _).1 (by rw [mul_div_cancel₀ _ hε.ne']; exact t.2),
        abs_lt.1 (by rwa [abs_div, abs_of_pos hε, div_lt_one hε])⟩,
        Subtype.ext (mul_div_cancel₀ _ hε.ne')⟩⟩
      rintro ⟨x, rfl⟩
      simpa [j, abs_mul, abs_of_pos hε] using mul_lt_of_lt_one_right hε (abs_lt.2 x.2.2)
  have hjr : ∀ p : T × (J ∩ Ioo (-1) 1 : Set ℝ), (p.1, j p.2) ∈ range Ψ := fun p =>
    hB ⟨hB₁ (mem_univ _), hεB (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero]
      simpa [j, abs_mul, abs_of_pos hε] using mul_lt_of_lt_one_right hε (abs_lt.2 p.2.2.2))⟩
  choose d hd using hjr
  refine ⟨ε, hε, d, (hΨ.of_comp_iff d).1 ?_, fun p => ⟨by rw [hd], by rw [hd]⟩⟩
  convert Topology.IsOpenEmbedding.id.prodMap hj using 1
  exact funext hd

end

end Canon
