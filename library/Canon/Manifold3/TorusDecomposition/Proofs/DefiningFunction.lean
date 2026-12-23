/-
A compact two-sided smoothly embedded surface is the regular zero set of a smooth function.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LocalDefining
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Retraction
import Canon.Other.Proofs.Lemmas.Manifold.Bicollar
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Defining functions of two-sided surfaces

A compact surface in the interior of a smooth 3-manifold which is flat in charts and has a
topological collar is the zero set, near itself, of one smooth function with no critical point on
it: the local slice coordinates are signed by the side of the collar on which they are positive and
combined by bump functions, and functions of equal sign have differentials of equal sign.

## Main results

* `NormalSurfaces.TorusFamily.exists_sliceFunction`: a smooth embedding of a surface is flat in
  charts.
* `NormalSurfaces.TorusFamily.exists_definingFunction`: the global function.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.TorusFamily

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- At an interior point a function that is a linear coordinate in a chart is regular. -/
theorem exists_mfderiv_ne_zero_of_linear {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {x : M} (hx : x ∈ c.source)
    (hx0 : 0 < (c x).val 0) {f : M → ℝ} {O : Set M} (hO : IsOpen O) (hxO : x ∈ O)
    (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f O) {L : E3 →L[ℝ] ℝ} (hL : L ≠ 0)
    (hfL : ∀ y ∈ O ∩ c.source, f y = L (c y).val) :
    ∃ v : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ) := by
  set ρ : E3 → M := c.symm ∘ (𝓡∂ 3).symm
  set p : E3 := (c x).val
  have hxs : (𝓡∂ 3).symm p = c x := (𝓡∂ 3).left_inv (c x)
  have hρp : ρ p = x := by show c.symm ((𝓡∂ 3).symm p) = x; rw [hxs, c.left_inv hx]
  have hN : (𝓡∂ 3).symm ⁻¹' c.target ∩ Canon.upperHalf ∈ 𝓝 p :=
    mem_of_superset
      (((c.open_target.preimage (𝓡∂ 3).continuous_symm).inter
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))).mem_nhds
        ⟨show (𝓡∂ 3).symm p ∈ c.target by rw [hxs]; exact c.map_source hx, hx0⟩)
      fun q hq => ⟨hq.1, le_of_lt (α := ℝ) hq.2⟩
  have hρ := ((Canon.contMDiffOn_chart_symm_model hc).contMDiffAt hN).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f (ρ p) := by
    rw [hρp]
    exact (hf.contMDiffAt (hO.mem_nhds hxO)).mdifferentiableAt (by simp)
  have hev : f ∘ ρ =ᶠ[𝓝 p] L := by
    filter_upwards [hN,
      hρ.continuousAt.preimage_mem_nhds (hO.mem_nhds (show ρ p ∈ O by rw [hρp]; exact hxO))]
      with q hq hqO
    show f (ρ q) = L q
    rw [hfL _ ⟨hqO, c.map_target hq.1⟩]
    exact congrArg L (Canon.chart_symm_model_symm hq.2 hq.1)
  by_contra h
  push Not at h
  refine hL (ContinuousLinearMap.ext fun w => ?_)
  have h1 : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) L p L := L.hasFDerivAt.hasMFDerivAt
  have h2 := hasMFDerivAt_unique ((hfd.hasMFDerivAt.comp p hρ.hasMFDerivAt).congr_of_eventuallyEq
    hev.symm) h1
  have h3 : L w = mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (ρ p) (mfderiv 𝓘(ℝ, E3) (𝓡∂ 3) ρ p w) :=
    (DFunLike.congr_fun h2 w).symm
  rw [hρp] at h3
  exact h3.trans (h _)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- **Smoothly embedded surfaces are flat in charts**: at each point of the image the surface is
the zero set of a smooth function without critical point there. -/
theorem exists_sliceFunction {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY} [J.Boundaryless] [TopologicalSpace Y]
    [ChartedSpace HY Y] [FiniteDimensional ℝ EY] (hdim : Module.finrank ℝ EY = 2) {g : Y → M}
    (hg : Manifold.IsSmoothEmbedding J (𝓡∂ 3) ∞ g) {y : Y}
    (hint : (𝓡∂ 3).IsInteriorPoint (g y)) :
    ∃ (O : Set M) (f : M → ℝ), IsOpen O ∧ g y ∈ O ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f O ∧
      (∀ z ∈ O, z ∈ range g ↔ f z = 0) ∧
      ∃ v : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (g y) v ≠ (0 : ℝ) := by
  set h := hg.isImmersion.isImmersionOfComplement_complement y
  set G := hg.isImmersion.complement
  have : FiniteDimensional ℝ (EY × G) := h.equiv.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ G :=
    FiniteDimensional.of_injective (LinearMap.inr ℝ EY G) LinearMap.inr_injective
  have hG : Module.finrank ℝ G = Module.finrank ℝ ℝ := by
    have h1 := h.equiv.toLinearEquiv.finrank_eq
    have h1' : Module.finrank ℝ (EY × G) = Module.finrank ℝ E3 := h1
    rw [Module.finrank_prod, hdim, finrank_euclideanSpace_fin] at h1'
    rw [Module.finrank_self]
    exact (by omega : Module.finrank ℝ G = 1)
  let φ : G ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq hG
  let q : E3 →L[ℝ] EY :=
    (ContinuousLinearMap.fst ℝ EY G).comp (h.equiv.symm : E3 →L[ℝ] EY × G)
  let L : E3 →L[ℝ] ℝ := (φ : G →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.snd ℝ EY G).comp (h.equiv.symm : E3 →L[ℝ] EY × G))
  have hL : L ≠ 0 := fun h0 => by
    simpa [L] using DFunLike.congr_fun h0 (h.equiv (0, φ.symm 1))
  set c := h.codChart
  set d := h.domChart
  obtain ⟨W, hW, hW'⟩ := hg.isEmbedding.isOpen_iff.1 d.open_source
  have hval : ContinuousOn (fun z => q (c z).val) c.source :=
    q.continuous.comp_continuousOn (continuous_subtype_val.comp_continuousOn c.continuousOn)
  set O := W ∩ (c.source ∩ (fun z => q (c z).val) ⁻¹' (d.extend J).target)
  have hO : IsOpen O :=
    hW.inter (hval.isOpen_inter_preimage c.open_source d.isOpen_extend_target)
  have hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun z => L (c z).val) O :=
    (L.contMDiff.comp_contMDiffOn ((𝓡∂ 3).contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas))).mono fun z hz => hz.2.1
  have hwr : ∀ a ∈ d.source, (c (g a)).val = h.equiv (d.extend J a, 0) := fun a ha => by
    have hw := h.writtenInCharts (show d.extend J a ∈ (d.extend J).target from
      (d.extend J).map_source (by rwa [d.extend_source]))
    rw [Function.comp_apply, Function.comp_apply,
      (d.extend J).left_inv (by rwa [d.extend_source])] at hw
    exact hw
  have hy : g y ∈ O := by
    refine ⟨(hW'.symm ▸ h.mem_domChart_source : y ∈ g ⁻¹' W),
      h.mem_codChart_source, ?_⟩
    simp only [mem_preimage]
    rw [hwr y h.mem_domChart_source]
    simpa [q] using (d.extend J).map_source (by rw [d.extend_source]; exact h.mem_domChart_source)
  refine ⟨O, _, hO, hy, hf, fun z hz => ⟨?_, fun h0 => ?_⟩, ?_⟩
  · rintro ⟨a, rfl⟩
    rw [hwr a (hW' ▸ hz.1 : a ∈ d.source)]
    simp [L]
  · obtain ⟨hzW, hzc, hzq⟩ := hz
    set a := (d.extend J).symm (q (c z).val)
    have ha : a ∈ d.source := d.extend_source (I := J) ▸ (d.extend J).map_target hzq
    refine ⟨a, c.injOn (h.source_subset_preimage_source ha) hzc (Subtype.ext ?_)⟩
    rw [hwr a ha, (d.extend J).right_inv hzq]
    refine h.equiv.symm.injective ((h.equiv.symm_apply_apply _).trans (Prod.ext rfl ?_))
    exact (φ.injective (h0.trans (map_zero φ).symm)).symm
  · refine exists_mfderiv_ne_zero_of_linear h.codChart_mem_maximalAtlas h.mem_codChart_source
      (lt_of_le_of_ne (c (g y)).2 fun h0 => ?_) hO hy hf hL fun z _ => rfl
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 hint
      ((Canon.mem_boundary_iff_chart_zero c h.mem_codChart_source).2 h0.symm)

/-- Near a point of a two-sided surface a slice function may be chosen positive exactly on the
given side, with no critical point on the surface. -/
theorem exists_signedSlice {S Ω P Q : Set M} (hΩ : IsOpen Ω) (hP : IsOpen P) (hQ : IsOpen Q)
    (hPQ : Disjoint P Q) (hside : P ∪ Q = Ω \ S) {x : M} (hxΩ : x ∈ Ω)
    (hxi : (𝓡∂ 3).IsInteriorPoint x) (hxP : x ∈ closure P) (hxQ : x ∈ closure Q)
    (hsl : ∃ (O : Set M) (f : M → ℝ), IsOpen O ∧ x ∈ O ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f O ∧
      (∀ z ∈ O, z ∈ S ↔ f z = 0) ∧ ∃ v : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ)) :
    ∃ (O : Set M) (f : M → ℝ), IsOpen O ∧ x ∈ O ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f O ∧
      (∀ z ∈ O, (z ∈ S ↔ f z = 0) ∧ (z ∈ P ↔ 0 < f z)) ∧
      ∀ z ∈ S ∩ O, ∃ v : E3, (0 : ℝ) < mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f z v := by
  obtain ⟨O₁, f, hO₁, hxO₁, hf, hfS, v, hv⟩ := hsl
  obtain ⟨e, he, hxe, hsub, hef⟩ := Canon.exists_levelChart (hO₁.inter hΩ)
    (hf.mono inter_subset_left) ⟨hxO₁, hxΩ⟩
    ⟨v, fun hb => absurd hb (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 hxi), hv⟩
  set ρ : E3 → M := e.symm ∘ (𝓡∂ 3).symm
  set T : Set E3 := (𝓡∂ 3).symm ⁻¹' e.target ∩ {b | 0 < b 0}
  have hT : IsOpen T := (e.open_target.preimage (𝓡∂ 3).continuous_symm).inter
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
  have hx0 : 0 < (e x).val 0 := lt_of_le_of_ne (e x).2 fun h0 =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 hxi
      ((Canon.mem_boundary_iff_chart_zero e hxe).2 h0.symm)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hT.mem_nhds (x := (e x).val)
    ⟨show (𝓡∂ 3).symm (e x).val ∈ e.target by
      rw [show (𝓡∂ 3).symm (e x).val = e x from (𝓡∂ 3).left_inv _]; exact e.map_source hxe, hx0⟩)
  set B := ball (e x).val r
  set O := e.source ∩ (fun z => (e z).val) ⁻¹' B
  have hO : IsOpen O := (continuous_subtype_val.comp_continuousOn
    e.continuousOn).isOpen_inter_preimage e.open_source isOpen_ball
  have hOU : O ⊆ O₁ ∩ Ω := fun z hz => hsub hz.1
  have hρ : ContinuousOn ρ B :=
    (Canon.contMDiffOn_chart_symm_model he).continuousOn.mono fun b hb =>
      ⟨(hball hb).1, le_of_lt (α := ℝ) (hball hb).2⟩
  have hρv : ∀ b ∈ B, ρ b ∈ O ∧ (e (ρ b)).val = b := fun b hb => by
    have h1 : (e (ρ b)).val = b :=
      Canon.chart_symm_model_symm (le_of_lt (α := ℝ) (hball hb).2) (hball hb).1
    exact ⟨⟨e.map_target (hball hb).1, show (e (ρ b)).val ∈ B by rw [h1]; exact hb⟩, h1⟩
  have hinv : ∀ z ∈ O, ρ (e z).val = z := fun z hz => by
    show e.symm ((𝓡∂ 3).symm (e z).val) = z
    rw [show (𝓡∂ 3).symm (e z).val = e z from (𝓡∂ 3).left_inv _, e.left_inv hz.1]
  -- the two halves of the box lie on the two sides
  have hhalf : ∀ A : Set ℝ, Convex ℝ A → (0 : ℝ) ∉ A →
      {z ∈ O | f z ∈ A} ⊆ P ∨ {z ∈ O | f z ∈ A} ⊆ Q := fun A hA h0 => by
    have himg : {z ∈ O | f z ∈ A} = ρ '' (B ∩ {b | b 2 ∈ A}) := by
      refine Subset.antisymm (fun z hz => ⟨(e z).val, ⟨hz.1.2, ?_⟩, hinv z hz.1⟩) ?_
      · show (e z).val 2 ∈ A
        rw [hef z hz.1.1]
        exact hz.2
      · rintro _ ⟨b, ⟨hbB, hb⟩, rfl⟩
        refine ⟨(hρv b hbB).1, ?_⟩
        rw [← hef _ (hρv b hbB).1.1, (hρv b hbB).2]
        exact hb
    have hc : Convex ℝ {b : E3 | b 2 ∈ A} := fun p hp q hq a b ha hb hab => by
      simpa using hA hp hq ha hb hab
    have hconn : IsPreconnected (ρ '' (B ∩ {b | b 2 ∈ A})) :=
      ((convex_ball _ _).inter hc).isPreconnected.image _ (hρ.mono inter_subset_left)
    rw [← himg] at hconn
    refine hconn.subset_or_subset hP hQ hPQ ?_
    exact fun z hz => hside.ge ⟨(hOU hz.1).2, fun hzS => h0 ((hfS z (hOU hz.1).1).1 hzS ▸ hz.2)⟩
  have hcase : ({z ∈ O | f z ∈ Ioi 0} ⊆ P ∧ {z ∈ O | f z ∈ Iio 0} ⊆ Q) ∨
      ({z ∈ O | f z ∈ Ioi 0} ⊆ Q ∧ {z ∈ O | f z ∈ Iio 0} ⊆ P) := by
    have key : ∀ {R R' : Set M}, Disjoint R R' → x ∈ closure R' → R' ⊆ Ω \ S →
        {z ∈ O | f z ∈ Ioi 0} ⊆ R → {z ∈ O | f z ∈ Iio 0} ⊆ R → False :=
      fun {R R'} hd hcl hR' h1 h2 => by
        obtain ⟨z, hzO, hz⟩ := mem_closure_iff.1 hcl O hO ⟨hxe, mem_ball_self hr⟩
        rcases lt_trichotomy (f z) 0 with hlt | heq | hgt
        · exact disjoint_left.1 hd (h2 ⟨hzO, hlt⟩) hz
        · exact (hR' hz).2 ((hfS z (hOU hzO).1).2 heq)
        · exact disjoint_left.1 hd (h1 ⟨hzO, hgt⟩) hz
    rcases hhalf (Ioi 0) (convex_Ioi 0) self_notMem_Ioi with h1 | h1 <;>
      rcases hhalf (Iio 0) (convex_Iio 0) self_notMem_Iio with h2 | h2
    · exact (key hPQ hxQ (fun z hz => hside.le (.inr hz)) h1 h2).elim
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩
    · exact (key hPQ.symm hxP (fun z hz => hside.le (.inl hz)) h1 h2).elim
  have hfd : ∀ z ∈ S ∩ O, ∃ w : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f z w ≠ (0 : ℝ) := fun z hz => by
    refine exists_mfderiv_ne_zero_of_linear he hz.2.1 (hball hz.2.2).2 hO₁ (hOU hz.2).1 hf
      (L := EuclideanSpace.proj (𝕜 := ℝ) 2)
      (fun h0 => by simpa using DFunLike.congr_fun h0 (EuclideanSpace.single 2 1))
      fun y hy => (hef y hy.2).symm
  have hO' : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f O := hf.mono fun z hz => (hOU hz).1
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨O, f, hO, ⟨hxe, mem_ball_self hr⟩, hO', fun z hz => ⟨hfS z (hOU hz).1,
      fun hzP => ?_, fun h => h1 ⟨hz, h⟩⟩, fun z hz => ?_⟩
    · rcases lt_trichotomy (f z) 0 with hlt | heq | hgt
      · exact (disjoint_left.1 hPQ hzP (h2 ⟨hz, hlt⟩)).elim
      · exact ((hside.le (.inl hzP)).2 ((hfS z (hOU hz).1).2 heq)).elim
      · exact hgt
    · obtain ⟨w, hw⟩ := hfd z hz
      rcases lt_or_gt_of_ne (α := ℝ) hw with h | h
      · exact ⟨-w, by erw [map_neg]; exact (neg_pos (α := ℝ)).2 h⟩
      · exact ⟨w, h⟩
  · refine ⟨O, -f, hO, ⟨hxe, mem_ball_self hr⟩, hO'.neg, fun z hz => ⟨(hfS z (hOU hz).1).trans
      neg_eq_zero.symm, fun hzP => ?_, fun h => h2 ⟨hz, neg_pos.1 h⟩⟩, fun z hz => ?_⟩
    · rcases lt_trichotomy (f z) 0 with hlt | heq | hgt
      · exact neg_pos.2 hlt
      · exact ((hside.le (.inl hzP)).2 ((hfS z (hOU hz).1).2 heq)).elim
      · exact (disjoint_left.1 hPQ hzP (h1 ⟨hz, hgt⟩)).elim
    · obtain ⟨w, hw⟩ := hfd z hz
      have hm := (hO'.contMDiffAt (hO.mem_nhds hz.2)).mdifferentiableAt (by simp)
      rw [(hm.hasMFDerivAt.neg).mfderiv]
      rcases lt_or_gt_of_ne (α := ℝ) hw with h | h
      · exact ⟨w, (neg_pos (α := ℝ)).2 h⟩
      · exact ⟨-w, (neg_pos (α := ℝ)).2 (by erw [map_neg]; exact (neg_lt_zero (α := ℝ)).2 h)⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A cut-off times a signed slice has a differential that is not negative on a vector on which
another slice with the same sign has a positive one, and is positive there where the cut-off is. -/
theorem exists_termDeriv {S P O O' : Set M} {f g χ : M → ℝ} (hO : IsOpen O) (hO' : IsOpen O')
    {y : M} (hyO : y ∈ O) (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f O)
    (hg : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g O') (hy : y ∈ S) (hyi : y ∉ (𝓡∂ 3).boundary M)
    (hfs : ∀ w ∈ O, (w ∈ S ↔ f w = 0) ∧ (w ∈ P ↔ 0 < f w))
    (hgs : ∀ w ∈ O', (w ∈ S ↔ g w = 0) ∧ (w ∈ P ↔ 0 < g w))
    (hχ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ) (hχ0 : ∀ w, 0 ≤ χ w) (hsupp : tsupport χ ⊆ O')
    {v : E3} (hv : (0 : ℝ) < mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f y v) :
    ∃ D : E3 →L[ℝ] ℝ, HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun w => χ w * g w) y D ∧ 0 ≤ D v ∧
      (0 < χ y → (0 : ℝ) < mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g y v → 0 < D v) := by
  by_cases hyg : y ∈ O'
  · have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hfm := (hf.contMDiffAt (hO.mem_nhds hyO)).mdifferentiableAt hn
    have hgm := (hg.contMDiffAt (hO'.mem_nhds hyg)).mdifferentiableAt hn
    obtain ⟨L, hL, hLe⟩ : ∃ L : E3 →L[ℝ] ℝ, HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) g y L ∧
        ∀ w, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g y w = L w := ⟨_, hgm.hasMFDerivAt, fun _ => rfl⟩
    obtain ⟨K, hK, -⟩ : ∃ K : E3 →L[ℝ] ℝ, HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) χ y K ∧ K = K :=
      ⟨_, (hχ.contMDiffAt.mdifferentiableAt hn).hasMFDerivAt, rfl⟩
    have hLv : 0 ≤ L v := by
      refine le_of_le_of_eq (Canon.mfderiv_nonneg_of_sign hfm hgm ((hfs y hyO).1.1 hy)
        ((hgs y hyg).1.1 hy) ?_ (fun hb => absurd hb hyi) hv) (hLe v)
      filter_upwards [hO.mem_nhds hyO, hO'.mem_nhds hyg] with w hw hw' hp
      exact (hgs w hw').2.1 ((hfs w hw).2.2 hp)
    refine ⟨χ y • L + g y • K, hK.mul hL, ?_⟩
    show 0 ≤ χ y * L v + g y * K v ∧ (0 < χ y →
      (0 : ℝ) < mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g y v → 0 < χ y * L v + g y * K v)
    rw [(hgs y hyg).1.1 hy, zero_mul, add_zero]
    exact ⟨mul_nonneg (hχ0 y) hLv, fun h h' => mul_pos h (lt_of_lt_of_eq h' (hLe v))⟩
  · refine ⟨0, (hasMFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq ?_, le_rfl,
      fun h _ => absurd (hsupp (subset_tsupport _ h.ne')) hyg⟩
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hyg (hsupp h)] with w hw
    simp [image_eq_zero_of_notMem_tsupport hw]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The differential of a finite sum, on a vector. -/
theorem mfderiv_sum_apply {ι : Type*} (s : Finset ι) (g : ι → M → ℝ) (D : ι → E3 →L[ℝ] ℝ) (y : M)
    (h : ∀ z, HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (g z) y (D z)) (v : E3) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun w => ∑ z ∈ s, g z w) y v = ∑ z ∈ s, D z v := by
  classical
  have hsum : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun w => ∑ z ∈ s, g z w) y (∑ z ∈ s, D z) := by
    induction s using Finset.induction_on with
    | empty => simpa using! hasMFDerivAt_const (0 : ℝ) y
    | insert i s hi ih =>
      rw [show (fun w => ∑ z ∈ insert i s, g z w) = g i + fun w => ∑ z ∈ s, g z w from
        funext fun w => Finset.sum_insert hi]
      exact ((h i).add ih).congr_mfderiv (Finset.sum_insert (f := D) hi).symm
  rw [hsum.mfderiv]
  exact sum_apply s D v

variable [T2Space M]

/-- **Defining functions**: a compact two-sided surface in the interior which is flat in charts
is, in an open set around it, the zero set of a smooth function without critical point on it. -/
theorem exists_definingFunction {S : Set M} (hS : IsCompact S)
    (hint : S ⊆ (𝓡∂ 3).interior M) (h2 : Canon.IsTwoSided S)
    (hsl : ∀ x ∈ S, ∃ (O : Set M) (f : M → ℝ), IsOpen O ∧ x ∈ O ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f O ∧ (∀ z ∈ O, z ∈ S ↔ f z = 0) ∧
      ∃ v : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ)) :
    ∃ (U : Set M) (F : M → ℝ), IsOpen U ∧ ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F ∧
      S = {x ∈ U | F x = 0} ∧ ∀ x ∈ S, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x ≠ 0 := by
  obtain ⟨Ω, P, Q, hΩ, hSΩ, hP, hQ, hPQ, hside, hSP, hSQ⟩ := h2.exists_sides
  have hloc := fun x : S => exists_signedSlice hΩ hP hQ hPQ hside (hSΩ x.2) (hint x.2)
    (hSP x.2) (hSQ x.2) (hsl x x.2)
  choose O f hO hxO hf hfO hfd using hloc
  have hb : ∀ x : S, ∃ χ : SmoothBumpFunction (𝓡∂ 3) (x : M), tsupport χ ⊆ O x := fun x => by
    obtain ⟨χ, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 3) (x : M)).mem_iff.1
      ((hO x).mem_nhds (hxO x))
    exact ⟨χ, hχ.2⟩
  choose χ hχ using hb
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover (fun x : S => {y | 0 < χ x y})
    (fun x => isOpen_lt continuous_const (χ x).continuous) fun y hy => mem_iUnion.2
      ⟨⟨y, hy⟩, show (0 : ℝ) < χ ⟨y, hy⟩ y by rw [SmoothBumpFunction.eq_one]; exact one_pos⟩
  set U : Set M := ⋃ x ∈ s, {y | 0 < χ x y}
  set F : M → ℝ := fun y => ∑ x ∈ s, χ x y * f x y
  have hin : ∀ x y, 0 < χ x y → y ∈ O x := fun x y h => hχ x (subset_tsupport _ h.ne')
  have hterm : ∀ x : S, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ fun y => χ x y * f x y := fun x => by
    refine contMDiff_of_tsupport fun y hy => ?_
    have hy' : y ∈ O x := hχ x (tsupport_mul_subset_left hy)
    exact (χ x).contMDiff.contMDiffAt.mul ((hf x).contMDiffAt ((hO x).mem_nhds hy'))
  have hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F := contMDiff_finsetSum fun x _ => hterm x
  have hzero : ∀ x y, y ∈ S → χ x y * f x y = 0 := fun x y hy => by
    rcases ((χ x).nonneg (x := y)).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · rw [((hfO x y (hin x y h)).1).1 hy, mul_zero]
  have hSU : S = {x ∈ U | F x = 0} := by
    refine Subset.antisymm (fun y hy => ⟨hs hy, Finset.sum_eq_zero fun x _ => hzero x y hy⟩)
      fun y ⟨hyU, hy0⟩ => by_contra fun hyS => ?_
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 hyU
    by_cases hyP : y ∈ P
    · refine (Finset.sum_pos' (fun z _ => ?_) ⟨x, hx, mul_pos hxy
        ((hfO x y (hin x y hxy)).2.1 hyP)⟩).ne' hy0
      rcases ((χ z).nonneg (x := y)).eq_or_lt with h | h
      · rw [← h, zero_mul]
      · exact (mul_pos h ((hfO z y (hin z y h)).2.1 hyP)).le
    · have hneg : ∀ z, 0 < χ z y → f z y < 0 := fun z h =>
        lt_of_le_of_ne (not_lt.1 fun h' => hyP ((hfO z y (hin z y h)).2.2 h'))
          fun h' => hyS ((hfO z y (hin z y h)).1.2 h')
      refine (Finset.sum_neg' (fun z _ => ?_) ⟨x, hx, mul_neg_of_pos_of_neg hxy
        (hneg x hxy)⟩).ne hy0
      rcases ((χ z).nonneg (x := y)).eq_or_lt with h | h
      · rw [← h, zero_mul]
      · exact (mul_neg_of_pos_of_neg h (hneg z h)).le
  refine ⟨U, F, isOpen_biUnion fun x _ => isOpen_lt continuous_const (χ x).continuous, hF, hSU,
    fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hs hy)
  obtain ⟨v, hv⟩ := hfd x y ⟨hy, hin x y hxy⟩
  have hyi : y ∉ (𝓡∂ 3).boundary M :=
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint hy)
  have hD : ∀ z : S, ∃ D : E3 →L[ℝ] ℝ,
      HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun w => χ z w * f z w) y D ∧ 0 ≤ D v ∧
        (z = x → 0 < D v) := fun z => by
    obtain ⟨D, hD, hD0, hDpos⟩ := exists_termDeriv (hO x) (hO z) (hin x y hxy) (hf x) (hf z)
      hy hyi (fun w hw => hfO x w hw) (fun w hw => hfO z w hw) (χ := χ z) (χ z).contMDiff
      (fun w => (χ z).nonneg) (hχ z) hv
    exact ⟨D, hD, hD0, fun e => hDpos (e ▸ hxy) (e ▸ hv)⟩
  choose D hD hD0 hDx using hD
  intro h0
  refine (Finset.sum_pos' (fun z _ => hD0 z) ⟨x, hx, hDx x rfl⟩).ne' ?_
  rw [← mfderiv_sum_apply s (fun z w => χ z w * f z w) D y hD v]
  exact DFunLike.congr_fun h0 v

end NormalSurfaces.TorusFamily
