/-
Fields given in the flow coordinates about the surface of a diagram.
-/
import Canon.Lemmas.Manifold.InteriorFlatChart
import Canon.Lemmas.Sutured.CountedSpinc.FlowCoordinates
import Canon.Lemmas.Sutured.CountedSpinc.Frame
import Canon.Lemmas.Sutured.Spinc.PunctureMove

/-!
# Fields in flow coordinates

A pair of a real and a complex number at a moment and a point of the surface is a vector at the
moved point: the real part goes along the field, the complex part multiplies a field without
zeros of the surface.  A field given so on a part of the coordinates, and equal to the field of
the diagram elsewhere, is continuous, and its zeros and their signs can be read in the
coordinates.

## Main definitions

* `Sutured.CountedSpinc.readout D Θ ξ x a`: the vector of the pair `a`.
* `Sutured.CountedSpinc.patch D Θ ξ O g`: the field given by `g` on `O`.

## Main results

* `Sutured.CountedSpinc.continuousOn_patch`.
* `Sutured.CountedSpinc.exists_hasFDerivAt_flatRead_patch`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold Topology Asymptotics

noncomputable section

namespace Sutured.CountedSpinc

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A continuous family of maps applied to a differentiable map is differentiable at its zeros. -/
theorem hasFDerivAt_clm_apply_zero {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : X → Y →L[ℝ] Z} {G : X → Y} {L : X →L[ℝ] Y} {x₀ : X} (hF : ContinuousAt F x₀)
    (hG : HasFDerivAt G L x₀) (h0 : G x₀ = 0) :
    HasFDerivAt (fun x => F x (G x)) ((F x₀).comp L) x₀ := by
  have h1 : (fun x => G x) =O[𝓝 x₀] fun x => x - x₀ := by
    simpa [h0] using hG.isBigO_sub
  have h2 : (fun x => (F x - F x₀) (G x)) =o[𝓝 x₀] fun x => x - x₀ := by
    have hsmall : (fun x => ‖F x - F x₀‖) =o[𝓝 x₀] fun _ => (1 : ℝ) :=
      (isLittleO_one_iff ℝ).2 (tendsto_iff_norm_sub_tendsto_zero.1 hF.tendsto)
    have h3 : (fun x => ‖F x - F x₀‖ * ‖G x‖) =o[𝓝 x₀] fun x => (1 : ℝ) * ‖x - x₀‖ :=
      hsmall.mul_isBigO h1.norm_norm
    refine (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)).trans_isLittleO
      (isLittleO_norm_right.1 (h3.congr_right fun x => one_mul _))
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (F x - F x₀).le_opNorm _
  have h4 := (F x₀).hasFDerivAt.comp x₀ hG
  refine hasFDerivAt_iff_isLittleO.2 ((h2.add (hasFDerivAt_iff_isLittleO.1 h4)).congr_left fun x => ?_)
  simp [h0]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The multiples of a continuous field by a continuous function make a continuous family. -/
theorem continuousOn_mul_field {X : Type*} [TopologicalSpace X] {W : Set S} {ξ : S → ℂ}
    (hξ : ContinuousOn (fun p => (⟨p, ξ p⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) W) {A : Set X}
    {π : X → S} (hπ : ContinuousOn π A) (hπW : MapsTo π A W) {z : X → ℂ} (hz : ContinuousOn z A) :
    ContinuousOn (fun x => (⟨π x, z x * ξ (π x)⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) A := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  intro x₀ hx₀
  refine (FiberBundle.continuousWithinAt_totalSpace _ _).2 ⟨hπ x₀ hx₀, ?_⟩
  have h1 := (FiberBundle.continuousWithinAt_totalSpace _ _).1
    ((hξ.comp hπ hπW) x₀ hx₀)
  refine ((hz x₀ hx₀).mul h1.2).congr_of_eventuallyEq ?_ ?_
  all_goals simp only [comp_apply, TangentBundle.trivializationAt_apply]
  · filter_upwards [(hπ x₀ hx₀).preimage_mem_nhdsWithin
      ((chartAt ℂ (π x₀)).open_source.mem_nhds (mem_chart_source ℂ _))] with x hx
    have hpq : π x ∈ (extChartAt 𝓘(ℝ, ℂ) (π x)).source ∩ (extChartAt 𝓘(ℝ, ℂ) (π x₀)).source := by
      simpa using (hx : π x ∈ _)
    refine (FloerAnalysis.tangentCoordChange_eq_mul hpq (z x * ξ (π x))).trans ?_
    rw [mul_assoc]
    exact congrArg _ (FloerAnalysis.tangentCoordChange_eq_mul hpq (ξ (π x))).symm
  · have hpq : π x₀ ∈ (extChartAt 𝓘(ℝ, ℂ) (π x₀)).source ∩
        (extChartAt 𝓘(ℝ, ℂ) (π x₀)).source := by simp
    refine (FloerAnalysis.tangentCoordChange_eq_mul hpq (z x₀ * ξ (π x₀))).trans ?_
    rw [mul_assoc]
    exact congrArg _ (FloerAnalysis.tangentCoordChange_eq_mul hpq (ξ (π x₀))).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ) (Θ : ℝ → M → M) (ξ : D.Surface → ℂ)

/-- The vector of the pair `a` at the moved point: along the field, and along the multiples of
`ξ` in the surface. -/
def readout (x : ℝ × D.Surface) (a : ℝ × ℂ) : TangentSpace (𝓡∂ 3) (flowMap D Θ x) :=
  mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) (flowMap D Θ) x (a.1, a.2 * ξ x.2)

open Classical in
/-- The field given by `g` in the coordinates on `O` and equal to the field of the diagram
elsewhere. -/
def patch (O : Set (ℝ × D.Surface)) (g : ℝ × D.Surface → ℝ × ℂ) :
    ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q =>
  if hq : q ∈ flowMap D Θ '' O then
    (show E3 from readout D Θ ξ hq.choose (g hq.choose)) else D.field q

variable {D Θ ξ} {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {s : ℝ} {W : Set D.Surface}
  {O : Set (ℝ × D.Surface)} {g : ℝ × D.Surface → ℝ × ℂ}

/-- On `O` the field is given by `g`. -/
theorem patch_flowMap (h : IsDiagramFlow D v Θ s) {x : ℝ × D.Surface} (hx : x ∈ O) :
    (show E3 from patch D Θ ξ O g (flowMap D Θ x)) = readout D Θ ξ x (g x) := by
  have hq : flowMap D Θ x ∈ flowMap D Θ '' O := ⟨x, hx, rfl⟩
  have hc : hq.choose = x := h.injective_flowMap hq.choose_spec.2
  unfold patch
  refine (dif_pos hq).trans ?_
  exact congrArg (fun y => (show E3 from readout D Θ ξ y (g y))) hc

/-- Elsewhere the field is that of the diagram. -/
theorem patch_of_notMem {q : M} (hq : q ∉ flowMap D Θ '' O) : patch D Θ ξ O g q = D.field q :=
  dif_neg hq

/-- The pair `(1, 0)` is the field. -/
theorem readout_north (h : IsDiagramFlow D v Θ s) (x : ℝ × D.Surface) :
    readout D Θ ξ x (1, 0) = v (flowMap D Θ x) := by
  simp only [readout, zero_mul]
  exact h.mfderiv_flowMap_fst x

/-- A pair other than zero is a vector other than zero. -/
theorem readout_ne_zero (h : IsDiagramFlow D v Θ s) {x : ℝ × D.Surface} (hξ : ξ x.2 ≠ 0)
    {a : ℝ × ℂ} (ha : a ≠ 0) : readout D Θ ξ x a ≠ 0 := fun h0 => ha <| by
  have h1 := h.injective_mfderiv_flowMap x (h0.trans (ContinuousLinearMap.map_zero _).symm)
  obtain ⟨h2, h3⟩ := Prod.mk.inj (show ((a.1, a.2 * ξ x.2) : ℝ × ℂ) = (0, 0) from h1)
  exact Prod.ext h2 ((mul_eq_zero.1 h3).resolve_right hξ)

/-- The vectors of a continuous family of pairs vary continuously. -/
theorem continuousOn_readout (h : IsDiagramFlow D v Θ s)
    (hξ : ContinuousOn (fun p => (⟨p, ξ p⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)) W)
    {X : Type*} [TopologicalSpace X] {A : Set X} {π : X → ℝ × D.Surface} (hπ : ContinuousOn π A)
    (hπW : ∀ x ∈ A, (π x).2 ∈ W) {a : X → ℝ × ℂ} (ha : ContinuousOn a A) :
    ContinuousOn (fun x => (⟨flowMap D Θ (π x), readout D Θ ξ (π x) (a x)⟩ :
      TangentBundle (𝓡∂ 3) M)) A := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
  have h1 : ContinuousOn (fun x => (⟨(π x).1, (a x).1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) A :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp_continuousOn
      (hπ.fst.prodMk ha.fst)
  have h2 := continuousOn_mul_field hξ hπ.snd hπW ha.snd
  exact (h.contMDiff_flowMap.continuous_tangentMap (by simp)).comp_continuousOn
    ((contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓘(ℝ, ℂ))
      (M' := D.Surface) (n := (0 : ℕ∞ω))).continuous.comp_continuousOn (h1.prodMk h2))

/-- The given field is continuous on a set, in a parameter, if it is continuous in the coordinates
there and is the field of the diagram outside a compact part of them. -/
theorem continuousOn_patch (h : IsDiagramFlow D v Θ s)
    (hξ : ContinuousOn (fun p => (⟨p, ξ p⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)) W)
    (hO : IsOpen O) (hOW : ∀ x ∈ O, x.2 ∈ W) (hOs : ∀ x ∈ O, |D.height (flowMap D Θ x)| ≤ s)
    {C : Set (ℝ × D.Surface)} (hC : IsCompact C) (hCO : C ⊆ O) {I : Set ℝ} {A : Set M}
    {G : ℝ → ℝ × D.Surface → ℝ × ℂ}
    (hG : ContinuousOn (fun p : ℝ × (ℝ × D.Surface) => G p.1 p.2)
      (I ×ˢ (O ∩ flowMap D Θ ⁻¹' A)))
    (hG1 : ∀ t ∈ I, ∀ x ∈ O, flowMap D Θ x ∈ A → x ∉ C → G t x = (1, 0)) :
    ContinuousOn (fun p : ℝ × M =>
      (⟨p.2, patch D Θ ξ O (G p.1) p.2⟩ : TangentBundle (𝓡∂ 3) M)) (I ×ˢ A) := by
  classical
  have hemb := h.isOpenEmbedding_flowMap
  intro p hp
  by_cases hpO : p.2 ∈ flowMap D Θ '' O
  · obtain ⟨x₀, hx₀, hx₀p⟩ := hpO
    have : Nonempty (ℝ × D.Surface) := ⟨x₀⟩
    set e := hemb.toOpenPartialHomeomorph with he
    have hmem : (I ×ˢ A) ∩ univ ×ˢ (flowMap D Θ '' O) ∈ 𝓝[I ×ˢ A] p :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        ((isOpen_univ.prod (hemb.isOpenMap O hO)).mem_nhds ⟨trivial, x₀, hx₀, hx₀p⟩))
    refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hmem
    have hinv : ∀ q ∈ (I ×ˢ A) ∩ univ ×ˢ (flowMap D Θ '' O),
        flowMap D Θ (e.symm q.2) = q.2 ∧ e.symm q.2 ∈ O ∧ q.1 ∈ I ∧ q.2 ∈ A := fun q hq => by
      obtain ⟨x, hx, hxq⟩ := hq.2.2
      have h1 : e.symm q.2 = x := by
        rw [← hxq]
        exact e.left_inv (by simp [he])
      exact ⟨by rw [h1, hxq], h1 ▸ hx, hq.1.1, hq.1.2⟩
    have hsc : ContinuousOn (fun q : ℝ × M => e.symm q.2)
        ((I ×ˢ A) ∩ univ ×ˢ (flowMap D Θ '' O)) :=
      e.continuousOn_symm.comp continuous_snd.continuousOn fun q hq => by
        obtain ⟨x, -, hxq⟩ := hq.2.2
        simp only [he, IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact ⟨x, hxq⟩
    have hval : ContinuousOn (fun q : ℝ × M => G q.1 (e.symm q.2))
        ((I ×ˢ A) ∩ univ ×ˢ (flowMap D Θ '' O)) :=
      hG.comp (continuous_fst.continuousOn.prodMk hsc) fun q hq =>
        ⟨(hinv q hq).2.2.1, (hinv q hq).2.1, by
          simp only [mem_preimage, (hinv q hq).1]; exact (hinv q hq).2.2.2⟩
    refine ((continuousOn_readout h hξ hsc (fun q hq => hOW _ (hinv q hq).2.1) hval).congr
      fun q hq => ?_) p ⟨hp, trivial, x₀, hx₀, hx₀p⟩
    have hpt : (⟨flowMap D Θ (e.symm q.2), patch D Θ ξ O (G q.1) (flowMap D Θ (e.symm q.2))⟩ :
        TangentBundle (𝓡∂ 3) M) = ⟨q.2, patch D Θ ξ O (G q.1) q.2⟩ := by
      rw [(hinv q hq).1]
    rw [← hpt]
    exact congrArg (Bundle.TotalSpace.mk (flowMap D Θ (e.symm q.2)))
      (patch_flowMap h (hinv q hq).2.1)
  · have hC' : p.2 ∈ (flowMap D Θ '' C)ᶜ := fun hc => hpO (image_mono hCO hc)
    have hCo : IsOpen (flowMap D Θ '' C)ᶜ :=
      (hC.image h.continuous_flowMap).isClosed.isOpen_compl
    have hmem : (I ×ˢ A) ∩ univ ×ˢ (flowMap D Θ '' C)ᶜ ∈ 𝓝[I ×ˢ A] p :=
      inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds ((isOpen_univ.prod hCo).mem_nhds ⟨trivial, hC'⟩))
    refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hmem
    refine ((D.isGradientLike.1.continuous.comp continuous_snd).continuousOn.congr fun q hq => ?_)
      p ⟨hp, trivial, hC'⟩
    refine congrArg (Bundle.TotalSpace.mk q.2) ?_
    by_cases hq' : q.2 ∈ flowMap D Θ '' O
    · obtain ⟨x, hx, hxq⟩ := hq'
      have hxC : x ∉ C := fun hc => hq.2.2 ⟨x, hc, hxq⟩
      rw [← hxq]
      exact (patch_flowMap h hx).trans
        ((congrArg (readout D Θ ξ x) (hG1 q.1 hq.1.1 x hx (hxq ▸ hq.1.2) hxC)).trans
          ((readout_north h x).trans (h.eq_field _ (hOs x hx))))
    · exact patch_of_notMem hq'

/-- The given field has no zero where neither `g` nor the field of the diagram has one. -/
theorem patch_ne_zero (h : IsDiagramFlow D v Θ s) (hξ0 : ∀ p ∈ W, ξ p ≠ 0)
    (hOW : ∀ x ∈ O, x.2 ∈ W) {q : M} (hg : ∀ x ∈ O, flowMap D Θ x = q → g x ≠ 0)
    (hq : q ∉ flowMap D Θ '' O → D.field q ≠ 0) : patch D Θ ξ O g q ≠ 0 := by
  by_cases hqO : q ∈ flowMap D Θ '' O
  · obtain ⟨x, hx, rfl⟩ := hqO
    exact fun h0 => readout_ne_zero h (hξ0 _ (hOW x hx)) (hg x hx rfl)
      ((patch_flowMap h hx).symm.trans h0)
  · rw [patch_of_notMem hqO]
    exact hq hqO

/-- The given field satisfies the boundary condition. -/
theorem isBoundaryVector_patch (h : IsDiagramFlow D v Θ s) (q : M) :
    γ.IsBoundaryVector q (patch D Θ ξ O g q) := by
  by_cases hqO : q ∈ flowMap D Θ '' O
  · obtain ⟨x, -, rfl⟩ := hqO
    exact SuturedManifold.isBoundaryVector_of_isInteriorPoint (h.flowMap_mem_interior x) _
  · rw [patch_of_notMem hqO]
    exact D.isGradientLike.2.2.2.2.2.2.2.2 q

/-- **The sign of a zero read in the coordinates.**  Where `g` has a zero with derivative `L` in
the coordinates, the given field has a derivative in every flat chart whose determinant is a
positive multiple of that of `L`. -/
theorem exists_hasFDerivAt_flatRead_patch (h : IsDiagramFlow D v Θ s)
    (hξ : ContinuousOn (fun p => (⟨p, ξ p⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)) W)
    (hξ0 : ∀ p ∈ W, ξ p ≠ 0) (hW : IsOpen W) (hO : IsOpen O) {t₀ : ℝ} {p₀ : D.Surface}
    (hp₀ : p₀ ∈ W) (hxO : (t₀, p₀) ∈ O) (hg : g (t₀, p₀) = 0) {L : ℝ × ℂ →L[ℝ] ℝ × ℂ}
    (hL : HasFDerivAt (fun u : ℝ × ℂ => g (u.1, (chartAt ℂ p₀).symm u.2)) L
      (t₀, chartAt ℂ p₀ p₀))
    (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞) (hΦ : flowMap D Θ (t₀, p₀) ∈ Φ.source) :
    ∃ (G : E3 →L[ℝ] E3) (c : ℝ), 0 < c ∧
      HasFDerivAt (flatRead Φ (patch D Θ ξ O g)) G (Φ (flowMap D Θ (t₀, p₀))) ∧
        G.det = c * L.det := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
  set φ := chartAt ℂ p₀ with hφ
  set u₀ : ℝ × ℂ := (t₀, φ p₀) with hu₀
  let P : ℝ × ℂ → ℝ × D.Surface := fun u => (u.1, φ.symm u.2)
  have hP0 : P u₀ = (t₀, p₀) := Prod.ext rfl (φ.left_inv (mem_chart_source ℂ p₀))
  let H : ℝ × ℂ → E3 := fun u => Φ (flowMap D Θ (P u))
  have hPs : ∀ u : ℝ × ℂ, u.2 ∈ φ.target →
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ P u := fun u hu =>
    (contDiffAt_fst (𝕜 := ℝ)).contMDiffAt.prodMk
      ((((contMDiffOn_chart_symm (x := p₀)) u.2 hu).contMDiffAt (φ.open_target.mem_nhds hu)).comp
        u (contDiffAt_snd (𝕜 := ℝ)).contMDiffAt)
  have hev : ∀ᶠ u in 𝓝 u₀, u.2 ∈ φ.target ∧ P u ∈ O ∧ (P u).2 ∈ W ∧
      flowMap D Θ (P u) ∈ Φ.source := by
    have h2 : φ p₀ ∈ φ.target := mem_chart_target ℂ p₀
    have hc := (hPs u₀ h2).continuousAt
    exact ((continuous_snd.tendsto u₀).eventually (φ.open_target.mem_nhds h2)).and
      ((hc.eventually_mem (hO.mem_nhds (hP0 ▸ hxO))).and
        (((continuous_snd.continuousAt.comp hc).eventually_mem
          (hW.mem_nhds (by simp only [comp_apply, hP0]; exact hp₀))).and
          ((h.continuous_flowMap.continuousAt.comp hc).eventually_mem
            (Φ.open_source.mem_nhds (by simp only [comp_apply, hP0]; exact hΦ)))))
  have hHs : ∀ᶠ u in 𝓝 u₀, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ H u := hev.mono fun u hu =>
    (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hu.2.2.2)).comp u
      ((h.contMDiff_flowMap _).comp u (hPs u hu.1))
  have hH1 : ContDiffAt ℝ ∞ H u₀ := hHs.self_of_nhds.contDiffAt
  have hHd : ContinuousAt (fderiv ℝ H) u₀ := (hH1.fderiv_right (m := 0) (by simp)).continuousAt
  -- the multiplier of `ξ` in the chart at `p₀`
  let xr : D.Surface → ℂ := fun p => tangentCoordChange 𝓘(ℝ, ℂ) p p₀ p (ξ p)
  have hxr : ContinuousAt xr p₀ := by
    have h1 := ((FiberBundle.continuousWithinAt_totalSpace _ _).1 (hξ p₀ hp₀)).2
    simpa [xr, TangentBundle.trivializationAt_apply] using h1.continuousAt (hW.mem_nhds hp₀)
  have hxr0 : xr p₀ = ξ p₀ := tangentCoordChange_self (by simp)
  have hPd : ∀ u : ℝ × ℂ, u.2 ∈ φ.target → HasMFDerivAt 𝓘(ℝ, ℝ × ℂ)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) P u ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((tangentCoordChange 𝓘(ℝ, ℂ) p₀ (φ.symm u.2) (φ.symm u.2)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ))) := fun u hut => by
    set p := φ.symm u.2 with hp
    have hpq : p ∈ (extChartAt 𝓘(ℝ, ℂ) p₀).source ∩ (extChartAt 𝓘(ℝ, ℂ) p).source := by
      simpa [φ] using φ.map_target hut
    have hT := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, ℂ)) hpq
    simp only [mfld_simps, hasFDerivWithinAt_univ, φ, hp, φ.right_inv hut] at hT
    have hsymm : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm u.2
        (tangentCoordChange 𝓘(ℝ, ℂ) p₀ p p) := by
      refine ⟨φ.continuousAt_symm hut, ?_⟩
      simp only [writtenInExtChartAt, mfld_simps, comp_def, φ, hp]
      exact hT.hasFDerivWithinAt
    exact (ContinuousLinearMap.fst ℝ ℝ ℂ).hasMFDerivAt.prodMk
      (hsymm.comp u (ContinuousLinearMap.snd ℝ ℝ ℂ).hasMFDerivAt)
  -- the values of the field along the coordinates
  have hfield : ∀ᶠ u in 𝓝 u₀, flatRead Φ (patch D Θ ξ O g) (H u) =
      fderiv ℝ H u ((g (P u)).1, (g (P u)).2 * xr (P u).2) := by
    filter_upwards [hev, hHs] with u hu hHu
    obtain ⟨hut, huO, -, huΦ⟩ := hu
    have hd : fderiv ℝ H u = (mfderiv (𝓡∂ 3) (𝓡 3) Φ (flowMap D Θ (P u))).comp
        ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) (flowMap D Θ) (P u)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) P u)) := by
      rw [← mfderiv_eq_fderiv]
      rw [show H = Φ ∘ (flowMap D Θ ∘ P) from rfl, mfderiv_comp u
        (Φ.mdifferentiableAt (by simp) huΦ)
        (((h.contMDiff_flowMap _).comp u (hPs u hut)).mdifferentiableAt (by simp)),
        mfderiv_comp u ((h.contMDiff_flowMap _).mdifferentiableAt (by simp))
          ((hPs u hut).mdifferentiableAt (by simp))]
      rfl
    rw [flatRead_apply _ huΦ, hd]
    refine congrArg (mfderiv (𝓡∂ 3) (𝓡 3) Φ (flowMap D Θ (P u))) ?_
    refine (patch_flowMap h huO).trans ?_
    refine congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) (flowMap D Θ) (P u)) ?_
    rw [(hPd u hut).mfderiv]
    set p := φ.symm u.2 with hp
    have hpq : p ∈ (extChartAt 𝓘(ℝ, ℂ) p₀).source ∩ (extChartAt 𝓘(ℝ, ℂ) p).source := by
      simpa [φ] using φ.map_target hut
    refine Prod.ext rfl ?_
    show (g (P u)).2 * ξ p = tangentCoordChange 𝓘(ℝ, ℂ) p₀ p p ((g (P u)).2 * xr p)
    have hcc : tangentCoordChange 𝓘(ℝ, ℂ) p₀ p p (xr p) = ξ p := by
      simp only [xr]
      rw [tangentCoordChange_comp ⟨⟨hpq.2, hpq.1⟩, hpq.2⟩, tangentCoordChange_self hpq.2]
    rw [FloerAnalysis.tangentCoordChange_eq_mul hpq, mul_assoc]
    rw [FloerAnalysis.tangentCoordChange_eq_mul hpq] at hcc
    rw [hcc]
  -- the derivative in the coordinates
  let M₁ : ℂ → (ℝ × ℂ →L[ℝ] ℝ × ℂ) := fun c =>
    (ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((ContinuousLinearMap.mul ℝ ℂ c).comp
      (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hM₁ : Continuous M₁ := continuous_clm_apply.2 fun a =>
    continuous_const.prodMk (by
      show Continuous fun c : ℂ => c * a.2
      fun_prop)
  set S₁ : ℝ × ℂ → (ℝ × ℂ →L[ℝ] ℝ × ℂ) := fun u => M₁ (xr (P u).2) with hS₁
  have hS₁c : ContinuousAt S₁ u₀ := by
    refine hM₁.continuousAt.comp ?_
    refine ContinuousAt.comp (g := xr) ?_ (continuous_snd.continuousAt.comp
      (hPs u₀ (mem_chart_target ℂ p₀)).continuousAt)
    simp only [hP0]
    exact hxr
  have hgh : HasFDerivAt (fun u => flatRead Φ (patch D Θ ξ O g) (H u))
      (((fderiv ℝ H u₀).comp (S₁ u₀)).comp L) u₀ := by
    refine (hasFDerivAt_clm_apply_zero (F := fun u => (fderiv ℝ H u).comp (S₁ u))
      (hHd.clm_comp hS₁c) hL ?_).congr_of_eventuallyEq ?_
    · show g (P u₀) = 0
      rw [hP0, hg]
    · filter_upwards [hfield] with u hu
      rw [hu]
      refine congrArg (fderiv ℝ H u) (Prod.ext rfl ?_)
      exact mul_comm _ _
  -- the inverse of the coordinates
  have hinj : Injective (fderiv ℝ H u₀) := by
    have hd : fderiv ℝ H u₀ = (mfderiv (𝓡∂ 3) (𝓡 3) Φ (flowMap D Θ (P u₀))).comp
        ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) (flowMap D Θ) (P u₀)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) P u₀)) := by
      obtain ⟨hut, -, -, huΦ⟩ := hev.self_of_nhds
      rw [← mfderiv_eq_fderiv, show H = Φ ∘ (flowMap D Θ ∘ P) from rfl, mfderiv_comp u₀
        (Φ.mdifferentiableAt (by simp) huΦ)
        (((h.contMDiff_flowMap _).comp u₀ (hPs u₀ hut)).mdifferentiableAt (by simp)),
        mfderiv_comp u₀ ((h.contMDiff_flowMap _).mdifferentiableAt (by simp))
          ((hPs u₀ hut).mdifferentiableAt (by simp))]
      rfl
    have hΦ' : flowMap D Θ (P u₀) ∈ Φ.source := by rw [hP0]; exact hΦ
    intro a b hab
    rw [hd] at hab
    have hF := (isInvertible_mfderiv_flat hΦ').inverse_apply_self
    have h3 := h.injective_mfderiv_flowMap _ ((hF _).symm.trans
      ((congrArg (mfderiv (𝓡∂ 3) (𝓡 3) Φ (flowMap D Θ (P u₀))).inverse hab).trans (hF _)))
    rw [(hPd u₀ (mem_chart_target ℂ p₀)).mfderiv] at h3
    obtain ⟨h4, h5⟩ := Prod.mk.inj (show ((a.1, _) : ℝ × ℂ) = (b.1, _) from h3)
    refine Prod.ext h4 ?_
    simp only [show φ.symm u₀.2 = p₀ from φ.left_inv (mem_chart_source ℂ p₀)] at h5
    exact (tangentCoordChange_self (I := 𝓘(ℝ, ℂ)) (x := p₀) (z := p₀) (v := a.2)
      (by simp)).symm.trans (h5.trans (tangentCoordChange_self (by simp)))
  have hdim : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ E3 := by
    simp [Complex.finrank_real_complex]
  set e : (ℝ × ℂ) ≃L[ℝ] E3 :=
    (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ H u₀).toLinearMap hinj hdim).toContinuousLinearEquiv
    with he
  have heH : (e : ℝ × ℂ →L[ℝ] E3) = fderiv ℝ H u₀ := ContinuousLinearMap.ext fun _ => rfl
  have hstrict : HasStrictFDerivAt H (e : ℝ × ℂ →L[ℝ] E3) u₀ := by
    rw [heH]
    exact hH1.hasStrictFDerivAt (by simp)
  set Hinv := hstrict.localInverse H e u₀ with hHinv
  have hH0 : H u₀ = Φ (flowMap D Θ (t₀, p₀)) := by simp only [H, hP0]
  have hcomp : HasFDerivAt (flatRead Φ (patch D Θ ξ O g))
      ((((fderiv ℝ H u₀).comp (S₁ u₀)).comp L).comp (e.symm : E3 →L[ℝ] ℝ × ℂ)) (H u₀) := by
    have h1 := hstrict.to_localInverse.hasFDerivAt
    have h2 : HasFDerivAt (fun y => flatRead Φ (patch D Θ ξ O g) (H (Hinv y)))
        ((((fderiv ℝ H u₀).comp (S₁ u₀)).comp L).comp (e.symm : E3 →L[ℝ] ℝ × ℂ)) (H u₀) := by
      refine HasFDerivAt.comp (g := fun u => flatRead Φ (patch D Θ ξ O g) (H u)) (H u₀) ?_ h1
      rw [hHinv, hstrict.localInverse_apply_image]
      exact hgh
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hstrict.eventually_right_inverse] with y hy
    rw [hHinv, hy]
  refine ⟨_, Complex.normSq (ξ p₀), Complex.normSq_pos.2 (hξ0 _ hp₀), hH0 ▸ hcomp, ?_⟩
  have hconj : ((((fderiv ℝ H u₀).comp (S₁ u₀)).comp L).comp
      (e.symm : E3 →L[ℝ] ℝ × ℂ)).toLinearMap =
      e.toLinearEquiv.toLinearMap ∘ₗ ((S₁ u₀).toLinearMap ∘ₗ L.toLinearMap) ∘ₗ
        e.toLinearEquiv.symm.toLinearMap := by
    ext y
    rfl
  show LinearMap.det _ = _
  rw [hconj, LinearMap.det_conj, LinearMap.det_comp]
  refine congrArg (· * _) ?_
  have hS : (S₁ u₀).toLinearMap =
      LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (LinearMap.mul ℝ ℂ (ξ p₀)) := by
    ext a <;> simp [S₁, M₁, hP0, hxr0]
  rw [hS, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  exact (Algebra.norm_apply ℝ (ξ p₀)).symm.trans (Algebra.norm_complex_apply _)

end Sutured.CountedSpinc
