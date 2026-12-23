/-
One framed point into the zero section over the boundary of the surface.
-/
import Canon.Lemmas.Skein.Relative.Shear.Model
import Canon.Lemmas.Skein.Relative.Rails.Charts
import Canon.Lemmas.Skein.Relative.BandSystem
import Canon.Lemmas.Skein.Fibred.ZeroSection
import Canon.Lemmas.Surface.SmoothRelMulticurveGraph
import Canon.Lemmas.Virtual.ThickenedBoundary

/-!
# Moving one framed point into the zero section

Let `p : W → F`, `s : F → W` be a bundle of intervals with zero section over a surface `F` with
boundary, and let `ξ` be a system of framed points on the boundary of `W`.  If the centre of the
arc `ξ i` lies on the zero section over the boundary of `F`, a diffeomorphism of `W` isotopic to
the identity moves a sub-arc of `ξ i` around its centre into the zero section over the boundary
of `F`; it fixes the centre and the other arcs.  The diffeomorphism moves the zero section, but
for every smooth relative multicurve `C` of `F` whose end points are the centres of the framed
points, an isotopy of `W` fixing the boundary brings the image of `s '' C` back to `s '' C`.

The diffeomorphism and the isotopy are those of the model `Skein.ShearModel.exists_shear_model`,
read in a corner box chart of `W` at the centre of the arc.

## Main results

* `Skein.IsCornerBoxChart.deriv_comp_ne_zero`: a curve with non-zero velocity has non-zero
  velocity in a corner box chart.
* `Skein.exists_diffeomorph_standard_arc`: the statement above.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inverse of a linear equivalence carries orientations back. -/
private theorem map_symm_eq_of_map_eq {ι : Type*} (e : E ≃ₗ[ℝ] E)
    {o o' : _root_.Orientation ℝ E ι} (h : _root_.Orientation.map ι e o = o') :
    _root_.Orientation.map ι e.symm o' = o := by
  subst h
  rw [← _root_.Orientation.map_symm]
  exact Equiv.symm_apply_apply _ _

/-- Near an invertible member, the members of a continuous family of linear maps differ from it
by equivalences which keep the orientations. -/
private theorem eventually_map_eq [FiniteDimensional ℝ E] {C : ℝ → E →L[ℝ] E} {t₁ : ℝ}
    (hC : ContinuousAt C t₁) (e : E ≃ₗ[ℝ] E) (he : ∀ v, e v = C t₁ v) :
    ∀ᶠ t in 𝓝 t₁, ∀ A : E ≃ₗ[ℝ] E, (∀ v, e (A v) = C t v) →
      ∀ o : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E)),
        _root_.Orientation.map _ A o = o := by
  have hcont : Continuous fun L : E →L[ℝ] E => LinearMap.det (L : E →ₗ[ℝ] E) :=
    ContinuousLinearMap.continuous_det
  have hd : ContinuousAt (fun t => LinearMap.det (e : E →ₗ[ℝ] E) *
      LinearMap.det (C t : E →ₗ[ℝ] E)) t₁ :=
    continuousAt_const.mul (hcont.continuousAt.comp hC)
  have h1 : (C t₁ : E →ₗ[ℝ] E) = (e : E →ₗ[ℝ] E) := LinearMap.ext fun v => (he v).symm
  have hne : LinearMap.det (e : E →ₗ[ℝ] E) ≠ 0 := (LinearEquiv.isUnit_det' e).ne_zero
  have hpos : 0 < LinearMap.det (e : E →ₗ[ℝ] E) * LinearMap.det (C t₁ : E →ₗ[ℝ] E) := by
    rw [h1]
    exact mul_self_pos.2 hne
  filter_upwards [hd.eventually (lt_mem_nhds hpos)] with t ht A hA o
  have h2 : (C t : E →ₗ[ℝ] E) = (e : E →ₗ[ℝ] E) ∘ₗ (A : E →ₗ[ℝ] E) :=
    LinearMap.ext fun v => (hA v).symm
  have ht' : 0 < LinearMap.det (e : E →ₗ[ℝ] E) * LinearMap.det (C t : E →ₗ[ℝ] E) := ht
  rw [h2, LinearMap.det_comp, ← mul_assoc] at ht'
  exact (_root_.Orientation.map_eq_iff_det_pos o A (Fintype.card_fin _)).2
    ((mul_pos_iff_of_pos_left (mul_self_pos.2 hne)).1 ht')

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- For a jointly `C¹` family of maps whose differentials at a fixed point `x₀` are bijective,
preserving orientation at `x₀` is locally constant in the parameter. -/
private theorem Orientation.PreservesAt.eventually_iff [FiniteDimensional ℝ E]
    {o : Orientation I M} {f : ℝ → M → M} {t₁ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (Function.uncurry f) (t₁, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I (f t) x₀)) :
    ∀ᶠ t in 𝓝 t₁, (o.PreservesAt o (f t) x₀ ↔ o.PreservesAt o (f t₁) x₀) := by
  have hD : ContinuousAt (inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) t₁) t₁ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₁ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₁ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₁ x₀ ∈ (chartAt H (f t₁ x₀)).source := mem_chart_source H (f t₁ x₀)
  have hD₀ : inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) t₁ t₁ = mfderiv I I (f t₁) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) (x₀ := t₁) (x := t₁) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I (f t₁ x₀) (f t₁ x₀) (f t₁ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I (f t₁) x₀) h1)
  let D : ℝ → E →L[ℝ] E := fun t => mfderiv I I (f t) x₀
  have hE : ∀ t, ∃ e : E ≃ₗ[ℝ] E, ∀ v, e v = D t v := fun t =>
    ⟨LinearEquiv.ofBijective (D t : E →ₗ[ℝ] E) (hbij t), fun _ => rfl⟩
  obtain ⟨e₁, he₁⟩ := hE t₁
  have h3 := eventually_map_eq (C := inTangentCoordinates I I (fun _ : ℝ => x₀)
    (fun t => f t x₀) (fun t => mfderiv I I (f t) x₀) t₁) hD e₁
    (fun v => (he₁ v).trans (congrArg (fun L : E →L[ℝ] E => L v) hD₀).symm)
  have h5 : ∀ᶠ t in 𝓝 t₁, f t x₀ ∈ (chartAt H (f t₁ x₀)).source :=
    hc.eventually ((chartAt H (f t₁ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o.locally_const (f t₁ x₀))
  filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
  obtain ⟨B, hB, hBo⟩ := ht7
  obtain ⟨e, he⟩ := hE t
  have hC : ∀ v : E, inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) t₁ t v = B (D t v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) (x₀ := t₁) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I (f t) x₀) t₁ t v =
        tangentCoordChange I (f t x₀) (f t₁ x₀) (f t x₀)
          (mfderiv I I (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E => L v) key
    exact (h9.trans (congrArg (fun u => tangentCoordChange I (f t x₀) (f t₁ x₀) (f t x₀)
      (mfderiv I I (f t) x₀ u)) h8)).trans (hB (D t v)).symm
  have hAo := ht3 (e.trans (B.trans e₁.symm)) fun v =>
    ((e₁.apply_symm_apply (B (e v))).trans (congrArg (fun u => B u) (he v))).trans (hC v).symm
  constructor
  · intro h
    exact CarriesOrientation.of_conj (E := E) (E' := E) (e.trans (B.trans e₁.symm)).symm B.symm
      (map_symm_eq_of_map_eq _ (hAo (o.toFun x₀))) (map_symm_eq_of_map_eq (E := E) B hBo) h
      fun v => ((he ((e.trans (B.trans e₁.symm)).symm v)).symm.trans
        (e.apply_symm_apply (B.symm (e₁ v)))).trans (congrArg (fun u => B.symm u) (he₁ v))
  · intro h
    exact CarriesOrientation.of_conj (E := E) (E' := E) (e.trans (B.trans e₁.symm)) B
      (hAo (o.toFun x₀)) hBo h
      fun v => ((he₁ ((e.trans (B.trans e₁.symm)) v)).symm.trans
        (e₁.apply_symm_apply (B (e v)))).trans (congrArg (fun u => B u) (he v))

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem Orientation.PreservesAt.of_family [FiniteDimensional ℝ E]
    {o : Orientation I M} {f : ℝ → M → M} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o (f t₀) x₀) (t : ℝ) : o.PreservesAt o (f t) x₀ := by
  have h : IsLocallyConstant fun t => o.PreservesAt o (f t) x₀ :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t₁ =>
      (Orientation.PreservesAt.eventually_iff (hf t₁) hbij).mono fun t ht => propext ht
  exact (h.apply_eq_of_preconnectedSpace t₀ t).mp h₀

end Manifold

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- A curve in a manifold with corners which at the time `t₀` is smooth with non-zero velocity
and lies in the domain of a corner box chart has non-zero velocity in the chart at `t₀`. -/
theorem IsCornerBoxChart.deriv_comp_ne_zero {Ψ : ℝ × ℝ × ℝ → W} {Φ : W → ℝ × ℝ × ℝ}
    {a b : ℝ × ℝ × ℝ} {N : Set W} (h : IsCornerBoxChart I Ψ Φ a b N) {α : ℝ → W} {t₀ : ℝ}
    (hα : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ α t₀) (hd : mfderiv 𝓘(ℝ, ℝ) I α t₀ ≠ 0) (hN : α t₀ ∈ N) :
    deriv (fun t => Φ (α t)) t₀ ≠ 0 := by
  intro h0
  apply hd
  have hΦ : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Φ (α t₀) :=
    h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hN)
  have hg : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun t => Φ (α t)) t₀ := hΦ.comp t₀ hα
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun t => Φ (α t)) t₀ :=
    hg.mdifferentiableAt (by simp)
  obtain ⟨U, hUsub, hUo, htU⟩ := mem_nhds_iff.1
    (hα.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hN))
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) U t₀ := hUo.uniqueMDiffWithinAt htU
  have hcomp := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I'' := I) t₀
    (g := Ψ) (f := fun t => Φ (α t)) (u := openBox a b ∩ cornerRegion) (s := U)
    ((h.contMDiffOn_symm _ (h.mapsTo hN)).mdifferentiableWithinAt (by simp))
    hgd.mdifferentiableWithinAt (fun t ht => h.mapsTo (hUsub ht)) huniq
  have hg0 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun t => Φ (α t)) U t₀ = 0 := by
    rw [mfderivWithin_of_isOpen hUo htU, mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h0]
    exact ContinuousLinearMap.toSpanSingleton_zero ℝ
  rw [hg0] at hcomp
  have hcongr : mfderivWithin 𝓘(ℝ, ℝ) I α U t₀ =
      mfderivWithin 𝓘(ℝ, ℝ) I (Ψ ∘ fun t => Φ (α t)) U t₀ :=
    mfderivWithin_congr (fun t ht => (h.left_inv _ (hUsub ht)).symm) (h.left_inv _ hN).symm
  rw [← mfderivWithin_of_isOpen hUo htU, hcongr]
  exact hcomp.trans (ContinuousLinearMap.comp_zero _)

variable [FiniteDimensional ℝ E] [T2Space W] [IsManifold I ∞ W]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **One framed point into the zero section.**  Let `p : W → F`, `s : F → W` be a bundle of
intervals with zero section over a surface `F` with boundary, `ξ` a system of framed points on
the boundary of `W`, and suppose that the centre of the arc `ξ i` lies on the zero section over
the boundary of `F`.  There are a number `0 < δ ≤ 1` and an orientation-preserving
diffeomorphism `Θ` of `W` which fixes the other arcs pointwise and the centre of `ξ i`, and
carries the sub-arc `ξ i '' [-δ, δ]` into the zero section over the boundary of `F`.  Moreover,
for every smooth relative multicurve `C` of `F` whose end points are the points over which the
centres of the framed points lie, there is an isotopy `Ξ` of `W`, fixing the boundary of `W`
pointwise, with `Ξ 1 (Θ (s y)) = s y` for all `y` in `C`. -/
theorem exists_diffeomorph_standard_arc (o : Manifold.Orientation I W) {p : W → F} {s : F → W}
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) {k : ℕ} {ξ : Fin k → ℝ → W}
    (hξ : IsFramedPoints I univ ξ) (i : Fin k) (hc : ξ i 0 ∈ s '' (𝓡∂ 2).boundary F) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ Θ : W ≃ₘ⟮I, I⟯ W, o.Preserves o Θ ∧
      (∀ j, j ≠ i → ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ j t) = ξ j t) ∧ Θ (ξ i 0) = ξ i 0 ∧
      (∀ t ∈ Icc (-δ) δ, Θ (ξ i t) ∈ s '' (𝓡∂ 2).boundary F) ∧
      ∀ C : Set F, Surface.IsSmoothRelMulticurve {x : F | ∃ j, s x = ξ j 0} C →
        ∃ Ξ : ℝ → W ≃ₘ⟮I, I⟯ W,
          ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × W => Ξ z.1 z.2) ∧
          (∀ x, Ξ 0 x = x) ∧ (∀ u, ∀ x ∈ I.boundary W, Ξ u x = x) ∧
          ∀ y ∈ C, Ξ 1 (Θ (s y)) = s y := by
  obtain ⟨z, hz, hsz⟩ := hc
  obtain ⟨hξs, hξd, hξinj, hξb⟩ := hξ
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0n : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  -- a corner box chart at the centre which misses the other arcs
  have hZc : IsClosed (⋃ j ∈ {j : Fin k | j ≠ i}, ξ j '' Icc (-1 : ℝ) 1) :=
    (toFinite _).isClosed_biUnion fun j _ =>
      (isCompact_Icc.image_of_continuousOn (hξs j).continuousOn).isClosed
  have hzZ : s z ∉ ⋃ j ∈ {j : Fin k | j ≠ i}, ξ j '' Icc (-1 : ℝ) 1 := by
    intro h
    obtain ⟨j, hj, t, ht, hjt⟩ := mem_iUnion₂.1 h
    exact hj (hξinj j i t ht 0 h0 (hjt.trans hsz)).1
  obtain ⟨Ψ, Φ, a, b, N, hch, hzN, hNU, -, -, -, -, hzero, hsec⟩ :=
    exists_isCornerBoxChart_zeroSection_extChartAt hps hz (hZc.isOpen_compl.mem_nhds hzZ)
  have hx0 : extChartAt (𝓡∂ 2) z z 0 = 0 :=
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ _)).1 hz
  have hΦz : Φ (s z) = (0, 1 / 2, extChartAt (𝓡∂ 2) z z 1) := by rw [(hsec z hzN).2, hx0]
  have hq₀ : ((0 : ℝ), (1 / 2 : ℝ), extChartAt (𝓡∂ 2) z z 1) ∈ openBox a b := by
    rw [← hΦz]
    exact (hch.mapsTo hzN).1
  -- the arc read in the chart
  have hγ0 : Φ (ξ i 0) = (0, 1 / 2, extChartAt (𝓡∂ 2) z z 1) := by rw [← hsz, hΦz]
  have hcont : ContinuousAt (ξ i) 0 := (hξs i).continuousOn.continuousAt h0n
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-1 : ℝ) 1 ∧ ξ i t ∈ N :=
    inter_mem (Ioo_mem_nhds (by norm_num) (by norm_num))
      (hcont.preimage_mem_nhds (hch.isOpen.mem_nhds (by rw [← hsz]; exact hzN)))
  have hγs : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (fun t => Φ (ξ i t)) t := by
    filter_upwards [hev] with t ht
    exact contMDiffAt_iff_contDiffAt.1
      ((hch.contMDiffOn.contMDiffAt (hch.isOpen.mem_nhds ht.2)).comp t
        ((hξs i).contMDiffAt (Icc_mem_nhds ht.1.1 ht.1.2)))
  have hγc : ContinuousAt (fun t => Φ (ξ i t)) 0 := hγs.self_of_nhds.continuousAt
  have hγb : ∀ᶠ t in 𝓝 (0 : ℝ), (Φ (ξ i t)).1 = 0 := by
    have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (Φ (ξ i t)).2.1 := by
      refine (continuous_fst.comp continuous_snd).continuousAt.comp hγc |>.eventually
        (isOpen_Ioi.mem_nhds ?_)
      simp only [Function.comp_apply, hγ0, mem_Ioi]
      norm_num
    filter_upwards [hev, hpos] with t ht htpos
    have hb : ξ i t ∈ I.boundary W := by
      rw [← regionBoundary_univ_eq_boundary]
      exact hξb i t ⟨ht.1.1.le, ht.1.2.le⟩
    rw [← hch.left_inv _ ht.2, hch.boundary _ (hch.mapsTo ht.2)] at hb
    exact hb.resolve_right htpos.ne'
  have hγd : deriv (fun t => Φ (ξ i t)) 0 ≠ 0 := by
    refine hch.deriv_comp_ne_zero ((hξs i).contMDiffAt h0n) ?_ (by rw [← hsz]; exact hzN)
    rw [← mfderivWithin_of_mem_nhds h0n]
    exact hξd i 0 h0
  -- the model
  obtain ⟨K, T, δ₁, r, ρ, hKc, hKb, hK0, hT, hδ₁, hr, hρ, hK₁b, harc, hT0, hcorr⟩ :=
    ShearModel.exists_shear_model hq₀ hγs hγ0 hγb hγd
  obtain ⟨Θ, hΘs, hΘN, hΘout, hΘ0, -⟩ := hch.exists_diffeomorph_family hKc hKb hT
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hδN : ∀ t ∈ Icc (-(min (min δ₁ (δ₂ / 2)) 1)) (min (min δ₁ (δ₂ / 2)) 1),
      |t| ≤ δ₁ ∧ ξ i t ∈ N := by
    intro t ht
    have h1 : |t| ≤ min (min δ₁ (δ₂ / 2)) 1 := abs_le.2 ht
    have h2 := min_le_left (min δ₁ (δ₂ / 2)) 1
    have h3 := min_le_left δ₁ (δ₂ / 2)
    have h4 := min_le_right δ₁ (δ₂ / 2)
    refine ⟨by linarith, (hball ?_).2⟩
    rw [Real.dist_eq, sub_zero]
    linarith
  refine ⟨min (min δ₁ (δ₂ / 2)) 1, by positivity, min_le_right _ _, Θ 1, fun x => ?_,
    fun j hj t ht => hΘout 1 _ fun hN => hNU hN (mem_biUnion hj ⟨t, ht, rfl⟩), ?_,
    fun t ht => ?_, fun C hC => ?_⟩
  · -- orientation
    have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    refine Manifold.Orientation.PreservesAt.of_family (f := fun u => Θ u) (t₀ := 0)
      (fun u => (hΘs.of_le (by simp)).contMDiffAt)
      (fun u => (((Θ u).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv hn0).bijective) ?_ 1
    have hid : (Θ 0 : W → W) = id := funext hΘ0
    rw [hid]
    exact Manifold.Orientation.preservesAt_id o x
  · -- the centre
    rw [← hsz, hΘN 1 _ hzN, hΦz, hT0, ← hΦz, hch.left_inv _ hzN]
  · -- the arc
    obtain ⟨ht1, htN⟩ := hδN t ht
    rw [hΘN 1 _ htN]
    exact hzero _ (hT.mapsTo hKb 1 (hch.mapsTo htN)) (harc t ht1).1 (harc t ht1).2
  · -- the correction for a multicurve
    have hzC : z ∈ C := hC.subset ⟨i, hsz⟩
    obtain ⟨kk, hkk, hgraph⟩ := hC.exists_contDiff_graph_nhds (b := z) ⟨i, hsz⟩
    have hk0 : kk 0 = extChartAt (𝓡∂ 2) z z 1 := by
      have h := hgraph.self_of_nhds hzC
      rw [hx0] at h
      exact h.symm
    obtain ⟨O, hOsub, hOo, hzO⟩ := eventually_nhds_iff.1 hgraph
    -- the points of the multicurve in the part of the zero section where the model acts
    have hK₁corner : Icc 0 r ×ˢ ({1 / 2} : Set ℝ) ×ˢ
        Icc (extChartAt (𝓡∂ 2) z z 1 - ρ) (extChartAt (𝓡∂ 2) z z 1 + ρ) ⊆
        openBox a b ∩ cornerRegion := by
      intro q hq
      refine ⟨hK₁b hq, hq.1.1, ?_⟩
      rw [mem_singleton_iff.1 hq.2.1]
      norm_num
    have hΨK₁ : IsCompact (Ψ '' (Icc 0 r ×ˢ ({1 / 2} : Set ℝ) ×ˢ
        Icc (extChartAt (𝓡∂ 2) z z 1 - ρ) (extChartAt (𝓡∂ 2) z z 1 + ρ))) :=
      (isCompact_Icc.prod (isCompact_singleton.prod isCompact_Icc)).image_of_continuousOn
        (hch.contMDiffOn_symm.continuousOn.mono hK₁corner)
    have hA : IsCompact (C ∩ s ⁻¹' (Ψ '' (Icc 0 r ×ˢ ({1 / 2} : Set ℝ) ×ˢ
        Icc (extChartAt (𝓡∂ 2) z z 1 - ρ) (extChartAt (𝓡∂ 2) z z 1 + ρ)))) :=
      hC.isCompact.inter_right (hΨK₁.isClosed.preimage hps.contMDiff_section.continuous)
    have hAN : ∀ y ∈ C ∩ s ⁻¹' (Ψ '' (Icc 0 r ×ˢ ({1 / 2} : Set ℝ) ×ˢ
        Icc (extChartAt (𝓡∂ 2) z z 1 - ρ) (extChartAt (𝓡∂ 2) z z 1 + ρ))), s y ∈ N := by
      rintro y ⟨-, q, hq, hqy⟩
      rw [← hqy]
      exact hch.mapsTo_symm (hK₁corner hq)
    have hpos : ∀ y ∈ (C ∩ s ⁻¹' (Ψ '' (Icc 0 r ×ˢ ({1 / 2} : Set ℝ) ×ˢ
        Icc (extChartAt (𝓡∂ 2) z z 1 - ρ) (extChartAt (𝓡∂ 2) z z 1 + ρ)))) \ O,
        0 < (Φ (s y)).1 := by
      intro y hy
      have hyN := hAN y hy.1
      refine lt_of_le_of_ne (hch.mapsTo hyN).2.1 fun h0' => hy.2 ?_
      have hbd : s y ∈ I.boundary W := by
        have h := (hch.boundary _ (hch.mapsTo hyN)).2 (Or.inl h0'.symm)
        rwa [hch.left_inv _ hyN] at h
      have hyb : y ∈ (𝓡∂ 2).boundary F := by
        by_contra hcon
        have hint : y ∈ (𝓡∂ 2).interior F := by
          rw [← ModelWithCorners.compl_boundary]
          exact hcon
        exact (ModelWithCorners.disjoint_interior_boundary (I := I) (M := W)).le_bot
          ⟨hps.isInteriorPoint_section hint, hbd⟩
      have hyP : y ∈ {x : F | ∃ j, s x = ξ j 0} := by
        rw [← hC.inter_boundary_eq]
        exact ⟨hy.1.1, hyb⟩
      obtain ⟨j, hj⟩ := hyP
      have hji : j = i := by
        by_contra hne
        exact hNU hyN (mem_biUnion hne ⟨0, h0, hj.symm⟩)
      have hyz : y = z := by
        have h1 : s y = s z := by rw [hj, hji, hsz]
        have h2 := congrArg p h1
        rwa [hps.proj_section, hps.proj_section] at h2
      rw [hyz]
      exact hzO
    obtain ⟨ε, hε, hεr, hεA⟩ : ∃ ε > 0, ε ≤ r ∧
        ∀ y ∈ (C ∩ s ⁻¹' (Ψ '' (Icc 0 r ×ˢ ({1 / 2} : Set ℝ) ×ˢ
          Icc (extChartAt (𝓡∂ 2) z z 1 - ρ) (extChartAt (𝓡∂ 2) z z 1 + ρ)))) \ O,
          ε ≤ (Φ (s y)).1 := by
      by_cases hne : ((C ∩ s ⁻¹' (Ψ '' (Icc 0 r ×ˢ ({1 / 2} : Set ℝ) ×ˢ
          Icc (extChartAt (𝓡∂ 2) z z 1 - ρ) (extChartAt (𝓡∂ 2) z z 1 + ρ)))) \ O).Nonempty
      · have hcontf : ContinuousOn (fun y => (Φ (s y)).1)
            ((C ∩ s ⁻¹' (Ψ '' (Icc 0 r ×ˢ ({1 / 2} : Set ℝ) ×ˢ
              Icc (extChartAt (𝓡∂ 2) z z 1 - ρ) (extChartAt (𝓡∂ 2) z z 1 + ρ)))) \ O) :=
          continuous_fst.comp_continuousOn (hch.contMDiffOn.continuousOn.comp
            hps.contMDiff_section.continuous.continuousOn fun y hy => hAN y hy.1)
        obtain ⟨y₀, hy₀, hmin⟩ := (hA.diff hOo).exists_isMinOn hne hcontf
        exact ⟨min r (Φ (s y₀)).1, lt_min hr (hpos y₀ hy₀), min_le_left _ _,
          fun y hy => (min_le_right _ _).trans (hmin hy)⟩
      · exact ⟨r, hr, le_rfl, fun y hy => (hne ⟨y, hy⟩).elim⟩
    obtain ⟨Tc, hTc, hfix, hfin⟩ := hcorr kk hkk hk0 ε hε
    obtain ⟨Ξ, hΞs, hΞN, hΞout, hΞ0, -⟩ := hch.exists_diffeomorph_family hKc hKb hTc
    refine ⟨Ξ, hΞs, hΞ0, fun u x hx => ?_, fun y hy => ?_⟩
    · -- the boundary is fixed
      by_cases hxN : x ∈ N
      · rw [hΞN u x hxN]
        have hb := hx
        rw [← hch.left_inv x hxN, hch.boundary _ (hch.mapsTo hxN)] at hb
        rcases hb with hb | hb
        · rw [hfix u _ hb, hch.left_inv x hxN]
        · rw [hTc.eq_self_of_notMem u _ fun hK => (hK0 _ hK).ne' hb, hch.left_inv x hxN]
      · exact hΞout u x hxN
    · -- the points of the multicurve come back
      by_cases hyN : s y ∈ N
      · obtain ⟨-, hΦy⟩ := hsec y hyN
        have hq : Φ (s y) ∈ openBox a b ∩ cornerRegion := hch.mapsTo hyN
        have hTq := hT.mapsTo hKb 1 hq
        rw [hΘN 1 _ hyN, hΞN 1 _ (hch.mapsTo_symm hTq), hch.right_inv _ hTq, hΦy,
          hfin _ _ ?_, ← hΦy, hch.left_inv _ hyN]
        intro hx₀ hx₁
        have hyA : y ∈ C ∩ s ⁻¹' (Ψ '' (Icc 0 r ×ˢ ({1 / 2} : Set ℝ) ×ˢ
            Icc (extChartAt (𝓡∂ 2) z z 1 - ρ) (extChartAt (𝓡∂ 2) z z 1 + ρ))) := by
          refine ⟨hy, Φ (s y), ?_, hch.left_inv _ hyN⟩
          have h1 : 0 ≤ (Φ (s y)).1 := hq.2.1
          rw [hΦy] at h1 ⊢
          rw [abs_le] at hx₁
          exact ⟨⟨h1, by linarith⟩, rfl, ⟨by linarith, by linarith⟩⟩
        have hyO : y ∈ O := by
          by_contra hcon
          have h1 := hεA y ⟨hyA, hcon⟩
          rw [hΦy] at h1
          exact absurd hx₀ (not_lt.2 h1)
        exact hOsub y hyO hy
      · rw [hΘout 1 _ hyN, hΞout 1 _ hyN]

end Skein
