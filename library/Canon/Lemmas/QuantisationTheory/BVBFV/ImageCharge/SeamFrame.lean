/-
Coordinates and the reflection near the seam of a manifold cut along a hypersurface.
-/
import Canon.Lemmas.Manifold.HalfSpaceBoundaryPaths
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SubmanifoldRetraction
import Canon.Lemmas.FieldTheoryResults.BVBFV.ImagePullback
import Canon.Manifold.CutAlong
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Coordinates near a seam

Near a hypersurface along which a compact manifold is cut there are a horizontal part `es` and a
signed height `t` which together are an immersion, and an involution which keeps `es` and changes
the sign of `t`.  The height grows from the first copy of the hypersurface into the cut manifold
and falls from the second.  These are the coordinates in which image charges at a seam are written.

## Main results

* `QuantisationTheory.BVBFV.eventually_nonneg_of_mfderiv_pos`: the sign of a function next to a
  boundary on which it vanishes.
* `QuantisationTheory.BVBFV.exists_seamFrame`: the coordinates and the reflection.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {k : ℕ}

section Boundary

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (k + 1)) W]
  [IsManifold (𝓡∂ (k + 1)) ∞ W] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The differential of a map that vanishes on the boundary near a point is the normal component
times its value on the inward unit vector. -/
theorem mvfderiv_eq_smul_of_eq_zero_on_boundary {f : W → F} {z : W}
    (hz : (𝓡∂ (k + 1)).IsBoundaryPoint z) (hf : MDifferentiableAt (𝓡∂ (k + 1)) 𝓘(ℝ, F) f z)
    (h0 : ∀ᶠ y in 𝓝 z, (𝓡∂ (k + 1)).IsBoundaryPoint y → f y = 0)
    (v : EuclideanSpace ℝ (Fin (k + 1))) :
    mvfderiv (𝓡∂ (k + 1)) f z v =
      v 0 • mvfderiv (𝓡∂ (k + 1)) f z (EuclideanSpace.single 0 1) := by
  have hfz : f z = 0 := h0.self_of_nhds hz
  have h : mvfderiv (𝓡∂ (k + 1)) f z (v - v 0 • EuclideanSpace.single 0 1) = 0 :=
    Manifold.HalfSpace.mfderiv_eq_zero_of_const_on_boundary hz hf
      (h0.mono fun y hy hyb => (hy hyb).trans hfz.symm) (by
        show v 0 - v 0 * (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) 0 = 0
        simp)
  have h' := (map_sub (mvfderiv (𝓡∂ (k + 1)) f z) v (v 0 • EuclideanSpace.single 0 1)).symm.trans h
  exact (sub_eq_zero.1 h').trans (map_smul (mvfderiv (𝓡∂ (k + 1)) f z) _ _)

/-- A function that vanishes on the boundary near a point and has positive inward derivative there
is nonnegative near the point and positive at the interior points. -/
theorem eventually_nonneg_of_mfderiv_pos {f : W → ℝ} (hf : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ) ∞ f)
    {z : W} (hz : (𝓡∂ (k + 1)).IsBoundaryPoint z)
    (h0 : ∀ᶠ y in 𝓝 z, (𝓡∂ (k + 1)).IsBoundaryPoint y → f y = 0)
    (hpos : 0 < mvfderiv (𝓡∂ (k + 1)) f z (EuclideanSpace.single 0 1)) :
    ∀ᶠ y in 𝓝 z, 0 ≤ f y ∧ ((𝓡∂ (k + 1)).IsInteriorPoint y → 0 < f y) := by
  set I := 𝓡∂ (k + 1)
  set φ := extChartAt I z
  set a₀ := φ z with ha₀
  set e₀ : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single 0 1 with he₀
  have hrange : range I = {y : EuclideanSpace ℝ (Fin (k + 1)) | 0 ≤ y 0} :=
    range_modelWithCornersEuclideanHalfSpace (k + 1)
  obtain ⟨G, hG, r, hr, hval⟩ :=
    FieldTheoryResults.BVBFV.exists_smoothExtension hf z (mem_extChartAt_source z)
  have hz0 : a₀ 0 = 0 :=
    (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source z)).1 hz
  have hd0 : 0 < fderiv ℝ G a₀ e₀ := by
    rw [(hval a₀ ⟨Metric.mem_ball_self hr, hrange ▸ hz0.ge⟩).2.2, φ.left_inv
        (mem_extChartAt_source z),
      tangentCoordChange_self (mem_extChartAt_source z)]
    exact hpos
  have h0' : ∀ᶠ a in 𝓝[range I] a₀, I.IsBoundaryPoint (φ.symm a) → f (φ.symm a) = 0 :=
    eventually_map.1 ((map_extChartAt_symm_nhdsWithin_range (I := I) z).symm ▸ h0)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem h0' (mem_nhdsWithin_of_mem_nhds
    (inter_mem (Metric.ball_mem_nhds a₀ hr) (((hG.continuous_fderiv (by simp)).clm_apply
      continuous_const).continuousAt.eventually_const_lt hd0))))
  have hproj : Continuous fun a : EuclideanSpace ℝ (Fin (k + 1)) => a 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).continuous
  have hcont : ContinuousAt (fun y => (φ y, φ y - φ y 0 • e₀)) z :=
    ((continuous_id.prodMk (continuous_id.sub (hproj.smul continuous_const))).continuousAt).comp
      (continuousAt_extChartAt z)
  have hev : ∀ᶠ y in 𝓝 z, (φ y, φ y - φ y 0 • e₀) ∈ Metric.ball a₀ ρ ×ˢ Metric.ball a₀ ρ := by
    refine hcont.preimage_mem_nhds ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ?_)
    simp [← ha₀, hz0, hρ]
  filter_upwards [hev, extChartAt_source_mem_nhds (I := I) z] with y ⟨hya, hyh⟩ hys
  set a := φ y
  set h := a - a 0 • e₀ with hh
  have hh0 : h 0 = 0 := by simp [hh, he₀]
  have ha0 : 0 ≤ a 0 := Manifold.zero_le_extChartAt_apply_zero (m := k + 1) z y
  have hmem : ∀ s ∈ Icc 0 (a 0), h + s • e₀ ∈ Metric.ball a₀ ρ ∩ range I := fun s hs => by
    refine ⟨?_, hrange ▸ (show 0 ≤ (h + s • e₀) 0 by simp [hh0, he₀, hs.1])⟩
    rcases ha0.eq_or_lt with h1 | h1
    · rw [show s = 0 by linarith [hs.1, hs.2], zero_smul, add_zero]
      exact hyh
    · have h2 := (convex_ball a₀ ρ).add_smul_sub_mem hyh hya
        (t := s / a 0) ⟨div_nonneg hs.1 ha0, (div_le_one h1).2 hs.2⟩
      rwa [show a - h = a 0 • e₀ by simp [hh], smul_smul, div_mul_cancel₀ _ h1.ne'] at h2
  have hGh : G h = 0 := by
    have hh' : h ∈ Metric.ball a₀ ρ ∩ range I := by
      have h2 := hmem 0 ⟨le_rfl, ha0⟩
      rwa [zero_smul, add_zero] at h2
    obtain ⟨hb, hbr, -⟩ := hball hh'
    obtain ⟨hht, hGh, -⟩ := hval h ⟨hbr, hh'.2⟩
    exact hGh.trans (hb (Manifold.HalfSpace.extChartAt_symm_mem_boundary hht hh0))
  have hGa : G a = f y := by
    obtain ⟨-, har, -⟩ := hball ⟨hya, hrange ▸ ha0⟩
    rw [(hval a ⟨har, hrange ▸ ha0⟩).2.1, φ.left_inv hys]
  have hderiv : ∀ s, HasDerivAt (fun s : ℝ => G (h + s • e₀)) (fderiv ℝ G (h + s • e₀) e₀) s :=
    fun s => (hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id s).smul_const e₀).const_add h)
  have hmono : StrictMonoOn (fun s : ℝ => G (h + s • e₀)) (Icc 0 (a 0)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s _ => (hderiv s).continuousAt.continuousWithinAt) fun s hs => by
        rw [(hderiv s).deriv]
        exact (hball (hmem s (interior_subset hs))).2.2
  have hend : h + a 0 • e₀ = a := sub_add_cancel _ _
  rcases ha0.eq_or_lt with h1 | h1
  · have hyb : I.IsBoundaryPoint y :=
      (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hys).2 h1.symm
    have hfy : f y = 0 := by
      rw [← hGa, ← hend, ← h1, zero_smul, add_zero, hGh]
    exact ⟨hfy.ge, fun hi => absurd hyb ((I.isInteriorPoint_iff_not_isBoundaryPoint y).1 hi)⟩
  · have h2 : 0 < f y := by
      have h3 := hmono (left_mem_Icc.2 ha0) (right_mem_Icc.2 ha0) h1
      simpa only [zero_smul, add_zero, hend, hGh, hGa] using h3
    exact ⟨h2.le, fun _ => h2⟩

end Boundary

/-- The differential of a map into a product of vector spaces. -/
theorem hasMFDerivAt_prodMk_space {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : W → F} {g : W → G} {z : W}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f z) (hg : MDifferentiableAt I 𝓘(ℝ, G) g z) :
    HasMFDerivAt I 𝓘(ℝ, F × G) (fun x => (f x, g x)) z
      ((mvfderiv I f z).prod (mvfderiv I g z)) :=
  ⟨hf.hasMFDerivAt.1.prodMk hg.hasMFDerivAt.1, hf.hasMFDerivAt.2.prodMk hg.hasMFDerivAt.2⟩

/-- At a zero of the first factor the differential of an inner product is that of the first factor
paired with the second. -/
theorem mvfderiv_inner_of_eq_zero {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : W → F} {z : W} (hf : MDifferentiableAt I 𝓘(ℝ, F) f z)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g z) (h0 : f z = 0) (v : TangentSpace I z) :
    mvfderiv I (fun x => ⟪f x, g x⟫) z v = ⟪mvfderiv I f z v, g z⟫ := by
  have hB : HasFDerivAt (fun p : F × F => ⟪p.1, p.2⟫)
      (fderivInnerCLM ℝ (f z, g z)) (f z, g z) :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := F)).hasFDerivAt _
  have hp := hasMFDerivAt_prodMk_space hf hg
  have h := (hB.hasMFDerivAt.comp (g := fun p : F × F => ⟪p.1, p.2⟫) z hp).mfderiv
  refine (DFunLike.congr_fun h v).trans ?_
  show ⟪f z, mvfderiv I g z v⟫ + ⟪mvfderiv I f z v, g z⟫ = _
  rw [h0, inner_zero_left, zero_add]

section Seam

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y]
  [IsManifold (𝓡 k) ∞ Y] [CompactSpace Y] [T2Space Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M] [CompactSpace M] [T2Space M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (k + 1)) M']
  [IsManifold (𝓡∂ (k + 1)) ∞ M'] {e : Y → M} {π : M' → M} {jp jm : Y → M'}

omit [IsManifold (𝓡 k) ∞ Y] [CompactSpace Y] [T2Space Y] [IsManifold (𝓡∂ (k + 1)) ∞ M']
  [CompactSpace M] [T2Space M] in
/-- A copy of the seam lies on the boundary, and the boundary points near it are over the seam. -/
theorem eventually_mem_range_of_copy
    (h : Manifold.IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm) {z : M'}
    (hz : z ∈ range jp ∪ range jm) :
    (𝓡∂ (k + 1)).IsBoundaryPoint z ∧
      ∀ᶠ y in 𝓝 z, (𝓡∂ (k + 1)).IsBoundaryPoint y → π y ∈ range e := by
  obtain ⟨-, ⟨-, -, -, hint⟩, -, -, -, ⟨hπ, -, -, -⟩, ⟨-, -, hpre, -⟩, hbd⟩ := h
  refine ⟨(Set.ext_iff.1 hbd z).2 (Or.inr hz), ?_⟩
  have hnot : π z ∉ (𝓡∂ (k + 1)).boundary M := fun hb =>
    ((𝓡∂ (k + 1)).isInteriorPoint_iff_not_isBoundaryPoint (π z)).1
      (hint ((Set.ext_iff.1 hpre z).2 hz)) hb
  filter_upwards [((ModelWithCorners.isClosed_boundary (I := 𝓡∂ (k + 1)) (M := M) (n := ∞)
    (by simp)).isOpen_compl.preimage hπ.continuous).mem_nhds hnot] with y hy hyb
  exact (Set.ext_iff.1 hpre y).2 (((Set.ext_iff.1 hbd y).1 hyb).resolve_left hy)

omit [IsManifold (𝓡 k) ∞ Y] [CompactSpace Y] [T2Space Y] [CompactSpace M] [T2Space M] in
/-- A function that vanishes on the seam and grows from the first copy falls from the second. -/
theorem mfderiv_copy_neg
    (h : Manifold.IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm) {t : M → ℝ}
    (ht : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ) ∞ t) (ht0 : ∀ x ∈ range e, t x = 0) {s : Y}
    (hplus : 0 < mvfderiv (𝓡∂ (k + 1)) (t ∘ π) (jp s) (EuclideanSpace.single 0 1)) :
    mvfderiv (𝓡∂ (k + 1)) (t ∘ π) (jm s) (EuclideanSpace.single 0 1) < 0 := by
  set I := 𝓡∂ (k + 1)
  have hcut := h
  obtain ⟨-, ⟨-, hemb, -, hint⟩, -, -, -, ⟨hπ, hπp, hπs, hπd⟩, ⟨hπjp, hπjm, hpre, -⟩, -⟩ := h
  have hjp' : ∀ s, π (jp s) = e s := congrFun hπjp
  have hjm' : ∀ s, π (jm s) = e s := congrFun hπjm
  have htc : ∀ (z : M') (v : EuclideanSpace ℝ (Fin (k + 1))),
      mvfderiv I (t ∘ π) z v = mvfderiv I t (π z) (mfderiv I I π z v) := fun z v =>
    DFunLike.congr_fun
      (mfderiv_comp z (ht.mdifferentiableAt (by simp)) (hπ.mdifferentiableAt (by simp))) v
  have hzero : ∀ z ∈ range jp ∪ range jm,
      ∀ᶠ y in 𝓝 z, I.IsBoundaryPoint y → (t ∘ π) y = 0 := fun z hz =>
    (eventually_mem_range_of_copy hcut hz).2.mono fun y hy hyb => ht0 _ (hy hyb)
  by_contra hc
  rcases (not_lt.1 hc).eq_or_lt with h1 | h1
  · have hall : mvfderiv I t (e s) = 0 := by
      refine ContinuousLinearMap.ext fun u => ?_
      obtain ⟨v, hv⟩ := (hπd (jm s)).2 (show TangentSpace I (π (jm s)) from u)
      have h2 := htc (jm s) v
      rw [mvfderiv_eq_smul_of_eq_zero_on_boundary (eventually_mem_range_of_copy hcut
        (Or.inr ⟨s, rfl⟩)).1 ((ht.comp hπ).mdifferentiableAt (by simp))
        (hzero _ (Or.inr ⟨s, rfl⟩)) v, ← h1, smul_zero, hv, hjm' s] at h2
      exact h2.symm
    rw [htc, hjp' s, hall] at hplus
    exact lt_irrefl _ hplus
  · have hev : ∀ z ∈ range jp ∪ range jm,
        0 < mvfderiv I (t ∘ π) z (EuclideanSpace.single 0 1) →
        ∀ᶠ y in 𝓝 z, 0 ≤ t (π y) := fun z hz hz' =>
      (eventually_nonneg_of_mfderiv_pos (ht.comp hπ) (eventually_mem_range_of_copy hcut hz).1
        (hzero z hz) hz').mono fun y hy => hy.1
    obtain ⟨O, hOo, hOs, hO⟩ := eventually_nhdsSet_iff_exists.1
      (show ∀ᶠ y in 𝓝ˢ {jp s, jm s}, 0 ≤ t (π y) by
        rw [nhdsSet_insert, nhdsSet_singleton, eventually_sup]
        exact ⟨hev _ (Or.inl ⟨s, rfl⟩) hplus, hev _ (Or.inr ⟨s, rfl⟩) h1⟩)
    have hnhds : (π '' Oᶜ)ᶜ ∈ 𝓝 (e s) := by
      refine (hπp.isClosedMap _ hOo.isClosed_compl).isOpen_compl.mem_nhds ?_
      rintro ⟨y, hy, hye⟩
      refine hy (hOs ?_)
      rcases (Set.ext_iff.1 hpre y).1 ⟨s, hye.symm⟩ with ⟨s', rfl⟩ | ⟨s', rfl⟩
      · exact Or.inl (congrArg jp (hemb.injective ((hjp' s').symm.trans hye)))
      · exact Or.inr (congrArg jm (hemb.injective ((hjm' s').symm.trans hye)))
    have hmin : IsLocalMin t (e s) := by
      filter_upwards [hnhds] with x hx
      obtain ⟨y, rfl⟩ := hπs x
      rw [ht0 _ (mem_range_self s)]
      exact hO y (by_contra fun hy => hx ⟨y, hy, rfl⟩)
    have h2 : mfderiv I 𝓘(ℝ) t (e s) = 0 := Manifold.HalfSpace.mfderiv_eq_zero_of_isLocalExtr
      (hint (mem_range_self s)) (ht.mdifferentiableAt (by simp)) hmin.isExtr
    rw [htc, hjp' s, mvfderiv, h2] at hplus
    exact lt_irrefl _ hplus

omit [IsManifold (𝓡 k) ∞ Y] [T2Space Y] [IsManifold (𝓡∂ (k + 1)) ∞ M'] in
/-- A function equal to one near the seam, with support in an open set around it and off the
boundary, and the products with it. -/
theorem exists_seamCutOff (h : Manifold.IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm)
    {U₀ : Set M} (hU₀ : IsOpen U₀) (heU₀ : range e ⊆ U₀) :
    ∃ (χ : M → ℝ) (V : Set M), IsOpen V ∧ range e ⊆ V ∧ V ⊆ U₀ ∧
      (∀ x ∈ V, (𝓡∂ (k + 1)).IsInteriorPoint x ∧ ∀ᶠ y in 𝓝 x, χ y = 1) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F},
        ContMDiffOn (𝓡∂ (k + 1)) 𝓘(ℝ, F) ∞ f U₀ →
          ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, F) ∞ fun x => χ x • f x := by
  set I := 𝓡∂ (k + 1)
  obtain ⟨-, ⟨hes, -, -, hint⟩, -, -, -, -, -, -⟩ := h
  set U₁ := U₀ ∩ (I.boundary M)ᶜ
  have hU₁o : IsOpen U₁ := hU₀.inter (ModelWithCorners.isClosed_boundary (I := I) (M := M)
    (n := ∞) (by simp)).isOpen_compl
  have heU₁ : range e ⊆ U₁ := fun x hx => ⟨heU₀ hx, fun hb =>
    (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 (hint hx) hb⟩
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := (⊤ : ℕ∞))
    hU₁o.isClosed_compl (isCompact_range hes.continuous).isClosed
    (disjoint_compl_left_iff_subset.2 heU₁)
  refine ⟨χ, interior {x | χ x = 1} ∩ U₁, isOpen_interior.inter hU₁o,
    fun x hx => ⟨mem_interior_iff_mem_nhds.2 (hχ1.filter_mono (nhds_le_nhdsSet hx)), heU₁ hx⟩,
    fun x hx => hx.2.1,
    fun x hx => ⟨(I.isInteriorPoint_iff_not_isBoundaryPoint x).2 hx.2.2,
      mem_interior_iff_mem_nhds.1 hx.1⟩, fun {F} _ _ {f} hf x => ?_⟩
  by_cases hx : x ∈ U₁
  · exact χ.contMDiff.contMDiffAt.smul (hf.contMDiffAt (hU₀.mem_nhds hx.1))
  · refine (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet hx)] with y hy
    rw [hy, zero_smul]

/-- **The height.**  For a retraction onto the seam there is a function that vanishes on the seam,
grows from the first copy, and is there independent of the retraction. -/
theorem exists_seamHeight (h : Manifold.IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm)
    {U₀ : Set M} (hU₀ : IsOpen U₀) (heU₀ : range e ⊆ U₀) {p : M → Y}
    (hp : ContMDiffOn (𝓡∂ (k + 1)) (𝓡 k) ∞ p U₀) (hpe : ∀ s, p (e s) = s) :
    ∃ t : M → ℝ, ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ) ∞ t ∧ (∀ x ∈ range e, t x = 0) ∧
      (∀ s, 0 < mvfderiv (𝓡∂ (k + 1)) (t ∘ π) (jp s) (EuclideanSpace.single 0 1)) ∧
      ∀ s u, mfderiv (𝓡∂ (k + 1)) (𝓡 k) p (e s) u = 0 →
        mvfderiv (𝓡∂ (k + 1)) t (e s) u = 0 → u = 0 := by
  set I := 𝓡∂ (k + 1)
  set e₀ : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single 0 1 with he₀
  have hcut := h
  obtain ⟨-, ⟨hes, -, hed, -⟩, ⟨hjp, -, -⟩, -, -, ⟨hπ, -, -, hπd⟩, ⟨hπjp, -, -, -⟩, -⟩ := h
  have hjp' : ∀ s, π (jp s) = e s := congrFun hπjp
  obtain ⟨N, ι, hι, -, hdι⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨χ, V₀, hV₀o, heV₀, hV₀U, hχ, hmul⟩ := exists_seamCutOff hcut hU₀ heU₀
  set D : M → EuclideanSpace ℝ (Fin N) := fun x => χ x • (ι x - ι (e (p x))) with hD
  have hDs : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ D :=
    hmul (hι.contMDiffOn.sub ((hι.comp hes).comp_contMDiffOn hp))
  have hdD : ∀ s u, mfderiv I (𝓡 k) p (e s) u = 0 →
      mvfderiv I D (e s) u = mvfderiv I ι (e s) u := by
    intro s u hu
    have hev : D =ᶠ[𝓝 (e s)] ι - (ι ∘ e) ∘ p := by
      filter_upwards [(hχ _ (heV₀ (mem_range_self s))).2] with y hy
      simp [hD, hy]
    have hd1 : MDifferentiableAt I (𝓡 k) p (e s) :=
      (hp.contMDiffAt (hU₀.mem_nhds (heU₀ (mem_range_self s)))).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (ι ∘ e) (p (e s)) :=
      (hι.comp hes).mdifferentiableAt (by simp)
    simp only [mvfderiv]
    rw [hev.mfderiv_eq]
    refine (DFunLike.congr_fun (mvfderiv_sub (hι.mdifferentiableAt (by simp))
      (hd2.comp (e s) hd1)) u).trans ?_
    refine (congrArg (mvfderiv I ι (e s) u - ·) ?_).trans (sub_zero _)
    refine (DFunLike.congr_fun (mfderiv_comp (e s) hd2 hd1) u).trans ?_
    show mfderiv (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (ι ∘ e) (p (e s))
      (mfderiv I (𝓡 k) p (e s) u) = _
    rw [hu, map_zero]
    rfl
  set g : M' → EuclideanSpace ℝ (Fin N) := D ∘ π with hg
  have hgs : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ g := hDs.comp hπ
  have hD0 : ∀ x ∈ range e, D x = 0 := by
    rintro _ ⟨s, rfl⟩
    simp [hD, hpe]
  have hgv : ∀ s, ∀ v : EuclideanSpace ℝ (Fin (k + 1)),
      mvfderiv I g (jp s) v = v 0 • mvfderiv I g (jp s) e₀ := fun s v =>
    mvfderiv_eq_smul_of_eq_zero_on_boundary
      (eventually_mem_range_of_copy hcut (Or.inl ⟨s, rfl⟩)).1 (hgs.mdifferentiableAt (by simp))
      ((eventually_mem_range_of_copy hcut (Or.inl ⟨s, rfl⟩)).2.mono
        fun y hy hyb => hD0 _ (hy hyb)) v
  have hlift : ∀ s (u : TangentSpace I (e s)), ∃ v : EuclideanSpace ℝ (Fin (k + 1)),
      mvfderiv I D (e s) u = v 0 • mvfderiv I g (jp s) e₀ ∧
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
        mvfderiv I (f ∘ π) (jp s) v = mvfderiv I f (e s) u := fun s u => by
    obtain ⟨v, hv⟩ := (hπd (jp s)).2 (show TangentSpace I (π (jp s)) from u)
    refine ⟨v, ?_, fun f hf => ?_⟩
    · refine Eq.trans ?_ (hgv s v)
      refine Eq.symm ((DFunLike.congr_fun (mfderiv_comp (jp s) (hDs.mdifferentiableAt (by simp))
        (hπ.mdifferentiableAt (by simp))) v).trans ?_)
      show mvfderiv I D (π (jp s)) (mfderiv I I π (jp s) v) = _
      rw [hv, hjp' s]
    · refine (DFunLike.congr_fun (mfderiv_comp (jp s) (hf.mdifferentiableAt (by simp))
        (hπ.mdifferentiableAt (by simp))) v).trans ?_
      show mvfderiv I f (π (jp s)) (mfderiv I I π (jp s) v) = _
      rw [hv, hjp' s]
  have hg0 : ∀ s, mvfderiv I g (jp s) e₀ ≠ 0 := fun s hs => by
    set dp : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      mfderiv I (𝓡 k) p (e s) with hdp
    have hinj : Injective dp.toLinearMap := (injective_iff_map_eq_zero _).2 fun u hu => by
      obtain ⟨v, h1, -⟩ := hlift s u
      rw [hs, smul_zero, hdD s u hu] at h1
      exact hdι (e s) (h1.trans (map_zero (mfderiv I (𝓡 N) ι (e s))).symm)
    have h2 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h2
    omega
  obtain ⟨mu, hmu⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (𝓡 k)
    (n := (⊤ : ℕ∞))
    (t := fun s : Y => {w : EuclideanSpace ℝ (Fin N) | 0 < ⟪mvfderiv I g (jp s) e₀, w⟫})
    (fun s => convex_halfSpace_gt (innerₗ _ (mvfderiv I g (jp s) e₀)).isLinear 0) fun s₀ => by
      refine ⟨mvfderiv I g (jp s₀) e₀, ?_⟩
      set φ := extChartAt I (jp s₀)
      set c := mvfderiv I g (jp s₀) e₀ with hc
      set Dc := fun y => fderivWithin ℝ (g ∘ φ.symm) φ.target (φ y) e₀ with hDc
      have hDcv : ∀ y ∈ φ.source,
          Dc y = mvfderiv I g y (tangentCoordChange I (jp s₀) y y e₀) := fun y hy => by
        have hyt := φ.map_source hy
        simp only [hDc]
        rw [AngularForm.fderivWithin_target _ _ hyt, (AngularForm.hasFDerivWithinAt_comp_symm
          (I := I) (jp s₀) hyt (hgs.mdifferentiableAt (by simp))).fderivWithin
            (I.uniqueDiffOn _ (extChartAt_target_subset_range _ hyt))]
        show (mvfderiv I g (φ.symm (φ y))) (tangentCoordChange I (jp s₀) (φ.symm (φ y))
          (φ.symm (φ y)) e₀) = _
        rw [φ.left_inv hy]
      have hpos : 0 < ⟪Dc (jp s₀), c⟫ := by
        rw [hDcv _ (mem_extChartAt_source _), tangentCoordChange_self (mem_extChartAt_source _)]
        exact real_inner_self_pos.2 (hg0 s₀)
      have hct : ContinuousAt (fun y => ⟪Dc y, c⟫) (jp s₀) :=
        ((FieldTheoryResults.BVBFV.contMDiffOn_fderivWithin_comp_symm hgs (jp s₀)
            e₀).continuousOn.continuousAt
          (extChartAt_source_mem_nhds (I := I) (jp s₀))).inner continuousAt_const
      filter_upwards [hjp.continuous.continuousAt.eventually (hct.eventually_const_lt hpos),
        hjp.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (jp s₀))]
        with s hs hs'
      show 0 < ⟪mvfderiv I g (jp s) e₀, c⟫
      rw [hDcv _ hs', hgv, real_inner_smul_left] at hs
      exact pos_of_mul_pos_right hs (_root_.BVBFV.tangentCoordChange_single_zero_pos hs'
        (eventually_mem_range_of_copy hcut (Or.inl ⟨s, rfl⟩)).1).le
  set Mu : M → EuclideanSpace ℝ (Fin N) := fun x => χ x • mu (p x) with hMu
  have hMus : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ Mu :=
    hmul (mu.contMDiff.comp_contMDiffOn hp)
  set t : M → ℝ := fun x => ⟪D x, Mu x⟫ with ht
  have hts : ContMDiff I 𝓘(ℝ) ∞ t := fun x =>
    ((contDiff_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N))).contDiffAt).comp_contMDiffAt
      ((hDs x).prodMk_space (hMus x))
  have hMue : ∀ s, Mu (e s) = mu s := fun s => by
    simp [hMu, hpe, ((hχ _ (heV₀ (mem_range_self s))).2).self_of_nhds]
  have hdt : ∀ s u, mvfderiv I t (e s) u = ⟪mvfderiv I D (e s) u, mu s⟫ := fun s u => by
    rw [← hMue s]
    exact mvfderiv_inner_of_eq_zero (hDs.mdifferentiableAt (by simp))
      (hMus.mdifferentiableAt (by simp)) (hD0 _ (mem_range_self s)) u
  have hτ : ∀ s (v : TangentSpace I (jp s)),
      mvfderiv I (t ∘ π) (jp s) v = ⟪mvfderiv I g (jp s) v, mu s⟫ := fun s v => by
    have h1 := mvfderiv_inner_of_eq_zero (I := I) (f := g) (g := Mu ∘ π)
      (hgs.mdifferentiableAt (by simp)) ((hMus.comp hπ).mdifferentiableAt (by simp))
      (hD0 _ ⟨s, (hjp' s).symm⟩) v
    rwa [show (Mu ∘ π) (jp s) = mu s by rw [Function.comp_apply, hjp', hMue]] at h1
  refine ⟨t, hts, fun x hx => by simp [ht, hD0 x hx], fun s => hτ s e₀ ▸ hmu s,
    fun s u hu htu => ?_⟩
  obtain ⟨v, h1, -⟩ := hlift s u
  have hv : v 0 = 0 := by
    rw [hdt, h1, real_inner_smul_left] at htu
    exact (mul_eq_zero.1 htu).resolve_right (hmu s).ne'
  rw [hv, zero_smul, hdD s u hu] at h1
  exact hdι (e s) (h1.trans (map_zero (mfderiv I (𝓡 N) ι (e s))).symm)

omit [IsManifold (𝓡 k) ∞ Y] [CompactSpace Y] [IsManifold (𝓡∂ (k + 1)) ∞ M] [CompactSpace M]
  [T2Space M] in
/-- **The reflection of local coordinates.**  Coordinates with values in `Y × ℝ` that are local
diffeomorphisms along a compact set, injective on it and of height zero there, give an open set
around it with an involution changing the sign of the height. -/
theorem exists_reflection {Ψ : M → Y × ℝ} {V₀ : Set M} (hV₀o : IsOpen V₀)
    (hΨs : ∀ x ∈ V₀, ContMDiffAt (𝓡∂ (k + 1)) ((𝓡 k).prod 𝓘(ℝ)) ∞ Ψ x) {K : Set M}
    (hK : IsCompact K) (hKV : K ⊆ V₀) (hK0 : ∀ x ∈ K, (Ψ x).2 = 0) (hKi : InjOn Ψ K)
    (hloc : ∀ x ∈ K, IsLocalDiffeomorphAt (𝓡∂ (k + 1)) ((𝓡 k).prod 𝓘(ℝ)) ∞ Ψ x) :
    ∃ (r : M → M) (U : Set M), IsOpen U ∧ K ⊆ U ∧ U ⊆ V₀ ∧
      ContMDiffOn (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) ∞ r U ∧
      (∀ x ∈ U, r x ∈ U ∧ r (r x) = x ∧ Ψ (r x) = ((Ψ x).1, -(Ψ x).2)) ∧
      InjOn Ψ U ∧ ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ (k + 1)) ((𝓡 k).prod 𝓘(ℝ)) ∞ Ψ x := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨id, ∅, isOpen_empty, fun x _ => (hM.false x).elim, empty_subset _, contMDiffOn_id,
      by simp, injOn_empty _, by simp⟩
  obtain ⟨T, hT, hinjT⟩ := hKi.exists_mem_nhdsSet hK
    (fun x hx => (hΨs x (hKV hx)).continuousAt) fun x hx => by
      obtain ⟨Φ, hx', hΦ⟩ := hloc x hx
      exact ⟨Φ.source, Φ.open_source.mem_nhds hx', Φ.injOn.congr hΦ.symm⟩
  set O : Set M := {x | IsLocalDiffeomorphAt (𝓡∂ (k + 1)) ((𝓡 k).prod 𝓘(ℝ)) ∞ Ψ x}
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨Φ, hx', hΦ⟩ := hx
    exact mem_of_superset (Φ.open_source.mem_nhds hx') fun y hy => ⟨Φ, hy, hΦ⟩
  set V := V₀ ∩ (O ∩ interior T) with hV
  have hVo : IsOpen V := hV₀o.inter (hOo.inter isOpen_interior)
  have hKVs : K ⊆ V := fun x hx =>
    ⟨hKV hx, hloc x hx, subset_interior_iff_mem_nhdsSet.2 hT hx⟩
  have hinj : InjOn Ψ V := hinjT.mono fun x hx => interior_subset hx.2.2
  have himg : IsOpen (Ψ '' V) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hx', hΦ⟩ := hx.2.1
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hVo.inter Φ.open_source) inter_subset_right).mem_nhds ⟨x, ⟨hx, hx'⟩, (hΦ hx').symm⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.1, hΦ hy.2⟩
  set Φinv := invFunOn Ψ V
  have hinv : ∀ q ∈ Ψ '' V, Φinv q ∈ V ∧ Ψ (Φinv q) = q := fun q hq =>
    ⟨invFunOn_mem hq, invFunOn_eq hq⟩
  have hinvs : ∀ q ∈ Ψ '' V, ContMDiffAt ((𝓡 k).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) ∞ Φinv q := by
    rintro _ ⟨x, hx, rfl⟩
    have hl : IsLocalDiffeomorphAt (𝓡∂ (k + 1)) ((𝓡 k).prod 𝓘(ℝ)) ∞ Ψ x := hx.2.1
    refine hl.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source,
      himg.mem_nhds (mem_image_of_mem Ψ hx),
      hl.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
        (show V ∈ 𝓝 (hl.localInverse (Ψ x)) by
          rw [hl.localInverse_left_inv hl.localInverse_mem_target]
          exact hVo.mem_nhds hx)] with q hq hqi hqV
    exact hinj (hinv q hqi).1 hqV ((hinv q hqi).2.trans (hl.localInverse_right_inv hq).symm)
  set σ : Y × ℝ → Y × ℝ := fun q => (q.1, -q.2) with hσ
  have hσs : ContMDiff ((𝓡 k).prod 𝓘(ℝ)) ((𝓡 k).prod 𝓘(ℝ)) ∞ σ :=
    contMDiff_fst.prodMk contMDiff_snd.neg
  set U := V ∩ (σ ∘ Ψ) ⁻¹' (Ψ '' V) with hU
  have hUo : IsOpen U := ContinuousOn.isOpen_inter_preimage
    (hσs.continuous.comp_continuousOn fun x hx => (hΨs x hx.1).continuousAt.continuousWithinAt)
    hVo himg
  have hrU : ∀ x ∈ U, Φinv (σ (Ψ x)) ∈ U ∧ Φinv (σ (Ψ (Φinv (σ (Ψ x))))) = x := fun x hx => by
    obtain ⟨h1, h2⟩ : Φinv (σ (Ψ x)) ∈ V ∧ Ψ (Φinv (σ (Ψ x))) = σ (Ψ x) := hinv _ hx.2
    have h3 : σ (Ψ (Φinv (σ (Ψ x)))) = Ψ x := by rw [h2]; simp [hσ]
    refine ⟨⟨h1, x, hx.1, h3.symm⟩, ?_⟩
    rw [h3]
    exact hinj (hinv _ (mem_image_of_mem Ψ hx.1)).1 hx.1 (hinv _ (mem_image_of_mem Ψ hx.1)).2
  refine ⟨fun x => Φinv (σ (Ψ x)), U, hUo, fun x hx => ⟨hKVs hx, x, hKVs hx, ?_⟩,
    fun x hx => hx.1.1,
    fun x hx => ((hinvs _ hx.2).comp x ((hσs _).comp x (hΨs x hx.1.1))).contMDiffWithinAt,
    fun x hx => ⟨(hrU x hx).1, (hrU x hx).2, (hinv _ hx.2).2⟩, hinj.mono inter_subset_left,
    fun x hx => hx.1.2.1⟩
  exact Prod.ext rfl (by simp [hσ, hK0 x hx])

/-- **Coordinates and reflection near a seam.** -/
theorem exists_seamFrame (h : Manifold.IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm) :
    ∃ (m : ℕ) (es : M → EuclideanSpace ℝ (Fin m)) (t : M → ℝ) (r : M → M) (U : Set M),
      (IsOpen U ∧ range e ⊆ U ∧ ∀ x ∈ U, (𝓡∂ (k + 1)).IsInteriorPoint x) ∧
      ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ es ∧
      ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ) ∞ t ∧
      (ContMDiffOn (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) ∞ r U ∧
        ∀ x ∈ U, r x ∈ U ∧ r (r x) = x ∧ es (r x) = es x ∧ t (r x) = -t x) ∧
      (InjOn (fun x => (es x, t x)) U ∧ ∀ x ∈ U, Injective
          (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ) (fun x => (es x, t x)) x) ∧
        ∃ u, mvfderiv (𝓡∂ (k + 1)) es x u = 0 ∧ mvfderiv (𝓡∂ (k + 1)) t x u = 1) ∧
      (∀ x ∈ U, t x = 0 ↔ x ∈ range e) ∧
      (Nonempty Y → ∃ p : M → Y, ContMDiffOn (𝓡∂ (k + 1)) (𝓡 k) ∞ p U ∧ (∀ s, p (e s) = s) ∧
        ∀ x ∈ U, es x = es (e (p x))) ∧
      (∀ s, 0 < mvfderiv (𝓡∂ (k + 1)) (t ∘ π) (jp s) (EuclideanSpace.single 0 1)) ∧
      ∀ s, mvfderiv (𝓡∂ (k + 1)) (t ∘ π) (jm s) (EuclideanSpace.single 0 1) < 0 := by
  set I := 𝓡∂ (k + 1)
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨0, fun _ => 0, fun _ => 0, id, ∅, ⟨isOpen_empty, by simp [range_eq_empty], by simp⟩,
      contMDiff_const, contMDiff_const, ⟨contMDiffOn_id, by simp⟩, ⟨injOn_empty _, by simp⟩,
      by simp, fun hne => (not_isEmpty_iff.2 hne hY).elim, isEmptyElim, isEmptyElim⟩
  have hcut := h
  obtain ⟨-, ⟨hes, hemb, hed, hint⟩, -, -, -, -, -, -⟩ := h
  obtain ⟨m, ιY, hιY, hιYe, hdιY⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 k) (M := Y)
  obtain ⟨U₀, p, hU₀, heU₀, hp, hpe⟩ :=
    Manifold.exists_retraction_of_injective_immersion hes hemb.injective hed
  obtain ⟨t, hts, ht0, hplus, hker⟩ := exists_seamHeight hcut hU₀ heU₀ hp hpe
  obtain ⟨χ, V₀, hV₀o, heV₀, hV₀U, hχ, hmul⟩ := exists_seamCutOff hcut hU₀ heU₀
  set Ψ : M → Y × ℝ := fun x => (p x, t x) with hΨ
  have hpd : ∀ x ∈ V₀, MDifferentiableAt I (𝓡 k) p x := fun x hx =>
    (hp.contMDiffAt (hU₀.mem_nhds (hV₀U hx))).mdifferentiableAt (by simp)
  have hΨs : ∀ x ∈ V₀, ContMDiffAt I ((𝓡 k).prod 𝓘(ℝ)) ∞ Ψ x := fun x hx =>
    (hp.contMDiffAt (hU₀.mem_nhds (hV₀U hx))).prodMk (hts x)
  have hloc : ∀ x ∈ range e, IsLocalDiffeomorphAt I ((𝓡 k).prod 𝓘(ℝ)) ∞ Ψ x := by
    rintro _ ⟨s, rfl⟩
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (hint (mem_range_self s))
      (eventually_of_mem (hV₀o.mem_nhds (heV₀ (mem_range_self s))) hΨs) ?_
    set A : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin k) × ℝ :=
      mfderiv I ((𝓡 k).prod 𝓘(ℝ)) Ψ (e s) with hA
    suffices hinj : Injective A from ⟨hinj,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) (by simp)).1 hinj⟩
    refine (injective_iff_map_eq_zero A).2 fun u hu => ?_
    rw [hA, mfderiv_prodMk (hpd _ (heV₀ (mem_range_self s))) (hts.mdifferentiableAt (by simp))]
      at hu
    exact hker s u (Prod.mk_eq_zero.1 hu).1 (Prod.mk_eq_zero.1 hu).2
  obtain ⟨r, U, hUo, heU, hUV, hrs, hr, hinj, hUd⟩ := exists_reflection hV₀o hΨs
    (isCompact_range hes.continuous) heV₀ ht0 (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      have h1 := congrArg Prod.fst hab
      simp only [hΨ, hpe] at h1
      rw [h1]) hloc
  have hχU : ∀ x ∈ U, χ x = 1 := fun x hx => (hχ x (hUV hx)).2.self_of_nhds
  refine ⟨m, fun x => χ x • ιY (p x), t, r, U,
    ⟨hUo, heU, fun x hx => (hχ x (hUV hx)).1⟩, hmul (hιY.comp_contMDiffOn hp), hts,
    ⟨hrs, fun x hx => ⟨(hr x hx).1, (hr x hx).2.1, ?_, congrArg Prod.snd (hr x hx).2.2⟩⟩,
    ⟨fun x hx y hy hxy => hinj hx hy ?_, fun x hx => ⟨?_, ?_⟩⟩,
    fun x hx => ⟨fun h1 => ?_, ht0 x⟩,
    fun _ => ⟨p, hp.mono fun x hx => hV₀U (hUV hx), hpe, fun x hx => by
      simp only [hχU x hx, hχU _ (heU (mem_range_self _)), hpe]⟩,
    hplus, fun s => mfderiv_copy_neg hcut hts ht0 (hplus s)⟩
  · have := congrArg Prod.fst (hr x hx).2.2
    simp only [hΨ] at this
    simp only [hχU x hx, hχU _ (hr x hx).1, this]
  · simp only [hχU x hx, hχU y hy, one_smul, Prod.mk.injEq] at hxy
    exact Prod.ext (hιYe.injective hxy.1) hxy.2
  · have hev : (fun x => (χ x • ιY (p x), t x)) =ᶠ[𝓝 x] fun x => ((ιY ∘ p) x, t x) := by
      filter_upwards [(hχ x (hUV hx)).2] with y hy
      simp [hy]
    rw [hev.mfderiv_eq]
    have hp' := hpd x (hUV hx)
    set B : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) × ℝ :=
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ) (fun x => ((ιY ∘ p) x, t x)) x with hB
    refine (injective_iff_map_eq_zero B).2 fun v hv => ?_
    rw [hB, (hasMFDerivAt_prodMk_space ((hιY.mdifferentiableAt (by simp)).comp x hp')
      (hts.mdifferentiableAt (by simp))).mfderiv] at hv
    obtain ⟨hv1, hv2⟩ := Prod.mk_eq_zero.1 hv
    have hv1' : mfderiv I (𝓡 k) p x v = 0 :=
      hdιY (p x) (((DFunLike.congr_fun (mfderiv_comp x (hιY.mdifferentiableAt (by simp)) hp')
          v).symm.trans hv1).trans
        (map_zero (mfderiv (𝓡 k) (𝓡 m) ιY (p x))).symm)
    refine (AddEquivClass.map_eq_zero_iff
      (f := (hUd x hx).mfderivToContinuousLinearEquiv (by simp))).1 ?_
    show mfderiv I ((𝓡 k).prod 𝓘(ℝ)) Ψ x v = 0
    rw [hΨ, mfderiv_prodMk hp' (hts.mdifferentiableAt (by simp))]
    exact Prod.ext hv1' hv2
  · have hp' := hpd x (hUV hx)
    obtain ⟨u, hu⟩ := ((hUd x hx).mfderivToContinuousLinearEquiv (by simp)).surjective
      (show TangentSpace ((𝓡 k).prod 𝓘(ℝ)) (Ψ x) from ((0 : EuclideanSpace ℝ (Fin k)), (1 : ℝ)))
    have hu' : mfderiv I ((𝓡 k).prod 𝓘(ℝ)) Ψ x u = _ := hu
    rw [hΨ, mfderiv_prodMk hp' (hts.mdifferentiableAt (by simp))] at hu'
    refine ⟨u, ?_, congrArg Prod.snd hu'⟩
    have hev : (fun x => χ x • ιY (p x)) =ᶠ[𝓝 x] ιY ∘ p := by
      filter_upwards [(hχ x (hUV hx)).2] with y hy
      simp [hy]
    have hu1 : mfderiv I (𝓡 k) p x u = 0 := congrArg Prod.fst hu'
    simp only [mvfderiv]
    rw [hev.mfderiv_eq]
    refine (DFunLike.congr_fun (mfderiv_comp x (hιY.mdifferentiableAt (by simp)) hp') u).trans ?_
    show mfderiv (𝓡 k) (𝓡 m) ιY (p x) (mfderiv I (𝓡 k) p x u) = _
    rw [hu1, map_zero]
    rfl
  · refine ⟨p x, hinj (heU (mem_range_self _)) hx ?_⟩
    simp [hΨ, hpe, h1, ht0]

end Seam

end QuantisationTheory.BVBFV
