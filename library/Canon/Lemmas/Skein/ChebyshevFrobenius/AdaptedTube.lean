/-
Tubes around a band adapted to a ball which the band passes along a strip.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossModel
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Skein.Fibred.Implant

/-!
# Tubes adapted to a ball

Let a band `c` in an oriented three-manifold `M` pass an oriented ball `φ` along a strip
`(t, s) ↦ (t, s / 4, h t)`, and meet the ball only there.  This file constructs a tube around the
band which is *adapted* to the ball (`Skein.KCF.IsAdaptedTube`): on the window of the ball the
tube is the chart `φ` in the frame of the strip.

The construction starts from the extension `Ψ` of the band to `ℝ³` of
`Skein.CoreTube.exists_preservesAt_axis` and replaces it over the window, in the chart, by the
convex combination with the vertical extension of the band, with a weight equal to `1` near the
axis over the window (`Skein.KCF.adaptMap`).  At the points of the axis the Jacobian determinant
in the chart is the convex combination of two positive numbers.

## Main definitions and results

* `Skein.KCF.adaptMap`, `Skein.KCF.contMDiff_adaptMap`, `Skein.KCF.preservesAt_adaptMap_axis`: the
  replacement of an extension of a band by its vertical extension in a chart.
-/

open Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Skein.KCF

open Skein.CoreTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### Replacing an extension of a band by the vertical extension in a chart -/

/-- The map `Ψ` read in the chart `ι` and combined with the vertical extension of the band `b`
in the chart: the point `(1 - w q) • ι⁻¹ (Ψ q) + w q • (ι⁻¹ (b (q₀, q₁)) + q₂ • e₃)`. -/
def adaptChart (ι Ψ : EuclideanSpace ℝ (Fin 3) → M) (b : ℝ × ℝ → M)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 - w q) • Function.invFunOn ι univ (Ψ q) +
    w q • (Function.invFunOn ι univ (b (q 0, q 1)) +
      q 2 • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)))

/-- The map `Ψ` with the vertical extension of the band `b` in the chart `ι` put in with the
weight `w`: where `Ψ q` and `b (q₀, q₁)` lie in the range of the chart it is the chart at
`Skein.KCF.adaptChart`, elsewhere it is `Ψ`. -/
def adaptMap (ι Ψ : EuclideanSpace ℝ (Fin 3) → M) (b : ℝ × ℝ → M)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : M :=
  open Classical in
  if Ψ q ∈ range ι ∧ b (q 0, q 1) ∈ range ι then ι (adaptChart ι Ψ b w q) else Ψ q

section Adapt

variable {o : Manifold.Orientation I M} {ι Ψ : EuclideanSpace ℝ (Fin 3) → M} {b : ℝ × ℝ → M}
  {w : EuclideanSpace ℝ (Fin 3) → ℝ}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The adapted map at a point which `Ψ` and the band send into the range of the chart. -/
theorem adaptMap_of_mem {q : EuclideanSpace ℝ (Fin 3)}
    (hq : Ψ q ∈ range ι ∧ b (q 0, q 1) ∈ range ι) :
    adaptMap ι Ψ b w q = ι (adaptChart ι Ψ b w q) :=
  if_pos hq

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Where the weight vanishes the adapted map is `Ψ`. -/
theorem adaptMap_of_eq_zero {q : EuclideanSpace ℝ (Fin 3)} (h : w q = 0) :
    adaptMap ι Ψ b w q = Ψ q := by
  unfold adaptMap adaptChart
  split_ifs with hq
  · rw [h, sub_zero, one_smul, zero_smul, add_zero]
    obtain ⟨x, hx⟩ := hq.1
    exact Function.invFunOn_eq ⟨x, mem_univ x, hx⟩
  · rfl

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- On the plane of the first two coordinates the adapted map is the band. -/
theorem adaptMap_of_plane (hΨb : ∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → Ψ q = b (q 0, q 1))
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q 2 = 0) : adaptMap ι Ψ b w q = b (q 0, q 1) := by
  have hΨq := hΨb q hq
  unfold adaptMap adaptChart
  split_ifs with h
  · rw [hΨq, hq, zero_smul, add_zero, ← add_smul, sub_add_cancel, one_smul]
    obtain ⟨x, hx⟩ := h.2
    exact Function.invFunOn_eq ⟨x, mem_univ x, hx⟩
  · exact hΨq

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Where the weight is `1` the adapted map is the vertical extension of the band in the
chart. -/
theorem adaptMap_of_eq_one {q : EuclideanSpace ℝ (Fin 3)}
    (hq : Ψ q ∈ range ι ∧ b (q 0, q 1) ∈ range ι) (h : w q = 1) :
    adaptMap ι Ψ b w q = ι (Function.invFunOn ι univ (b (q 0, q 1)) +
      q 2 • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))) := by
  rw [adaptMap_of_mem hq, adaptChart, h, sub_self, zero_smul, zero_add, one_smul]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The adapted map keeps the period. -/
theorem adaptMap_add_single (hper : ∀ q, Ψ (q + EuclideanSpace.single 0 1) = Ψ q)
    (hbper : ∀ s t, b (s + 1, t) = b (s, t))
    (hwper : ∀ q, w (q + EuclideanSpace.single 0 1) = w q) (q : EuclideanSpace ℝ (Fin 3)) :
    adaptMap ι Ψ b w (q + EuclideanSpace.single 0 1) = adaptMap ι Ψ b w q := by
  have h0 : (q + (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 0 = q 0 + 1 := by simp
  have h1 : (q + (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 1 = q 1 := by simp
  have h2 : (q + (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 2 = q 2 := by simp
  unfold adaptMap adaptChart
  rw [hper, hwper, h0, h1, h2, hbper]

/-- The chart reading of the adapted map is smooth at a point which `Ψ` and the band send into
the range of the chart. -/
theorem contDiffAt_adaptChart (hι : ContMDiff (𝓡 3) I ∞ ι) (hinj : Function.Injective ι)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o ι) (hΨ : ContMDiff (𝓡 3) I ∞ Ψ)
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) (hw : ContDiff ℝ ∞ w) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : Ψ q ∈ range ι ∧ b (q 0, q 1) ∈ range ι) :
    ContDiffAt ℝ ∞ (adaptChart ι Ψ b w) q := by
  have hopen : IsOpen (range ι) := isOpen_range_of_preserves hι ho
  have h1 : ContDiffAt ℝ ∞ (fun q => Function.invFunOn ι univ (Ψ q)) q :=
    contMDiffAt_iff_contDiffAt.1
      (((contMDiffOn_invFunOn_of_preserves hι hinj ho).contMDiffAt (hopen.mem_nhds hq.1)).comp q
        hΨ.contMDiffAt)
  have h2 : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 3) => Function.invFunOn ι univ (b (q 0, q 1))) q :=
    contMDiffAt_iff_contDiffAt.1
      (((contMDiffOn_invFunOn_of_preserves hι hinj ho).contMDiffAt (hopen.mem_nhds hq.2)).comp q
        (hb.comp planeProj.contMDiff).contMDiffAt)
  have h3 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => q 2) q :=
    (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  unfold adaptChart
  exact ((contDiffAt_const.sub hw.contDiffAt).smul h1).add
    (hw.contDiffAt.smul (h2.add (h3.smul contDiffAt_const)))

/-- The adapted map is smooth, when `Ψ` and the band send the support of the weight into the
range of the chart. -/
theorem contMDiff_adaptMap (hι : ContMDiff (𝓡 3) I ∞ ι) (hinj : Function.Injective ι)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o ι) (hΨ : ContMDiff (𝓡 3) I ∞ Ψ)
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) (hw : ContDiff ℝ ∞ w)
    (hsupp : ∀ q ∈ tsupport w, Ψ q ∈ range ι ∧ b (q 0, q 1) ∈ range ι) :
    ContMDiff (𝓡 3) I ∞ (adaptMap ι Ψ b w) := by
  have hopen : IsOpen (range ι) := isOpen_range_of_preserves hι ho
  intro q
  by_cases hq : q ∈ tsupport w
  · have h := hsupp q hq
    have hG : ContMDiffAt (𝓡 3) I ∞ (fun q => ι (adaptChart ι Ψ b w q)) q :=
      hι.contMDiffAt.comp q (contDiffAt_adaptChart hι hinj ho hΨ hb hw h).contMDiffAt
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [(hopen.preimage hΨ.continuous).mem_nhds h.1,
      (hopen.preimage (hb.continuous.comp planeProj.continuous)).mem_nhds h.2] with q' h1 h2
    exact adaptMap_of_mem ⟨h1, h2⟩
  · refine hΨ.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hq] with q' hq'
    exact adaptMap_of_eq_zero (image_eq_zero_of_notMem_tsupport hq')

/-- **The adapted map preserves orientation along the axis.**  Let `Ψ` be a smooth extension of
the band `b` to `ℝ³` which preserves orientation at the point `(s, 0, 0)` of the first axis, and
let the weight `w` have values in `[0, 1]`.  If, where the weight does not vanish at this point,
the two tangent directions of the band read in the chart and the third basis vector form a
positive frame, then the adapted map preserves orientation at `(s, 0, 0)`: its Jacobian
determinant in the chart is the combination with the weights `1 - w` and `w` of the Jacobian
determinant of `Ψ` and of the determinant of that frame. -/
theorem preservesAt_adaptMap_axis (hι : ContMDiff (𝓡 3) I ∞ ι) (hinj : Function.Injective ι)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o ι) (hΨ : ContMDiff (𝓡 3) I ∞ Ψ)
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    (hΨb : ∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → Ψ q = b (q 0, q 1)) (hw : ContDiff ℝ ∞ w)
    (hw01 : ∀ q, 0 ≤ w q ∧ w q ≤ 1)
    (hsupp : ∀ q ∈ tsupport w, Ψ q ∈ range ι ∧ b (q 0, q 1) ∈ range ι) (s : ℝ)
    (hΨs : (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0])
    (hpos : w !₂[s, 0, 0] ≠ 0 →
      0 < ⟪Knot.cross (fderiv ℝ (Function.invFunOn ι univ ∘ b) (s, 0) (1, 0))
        (fderiv ℝ (Function.invFunOn ι univ ∘ b) (s, 0) (0, 1)),
          (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ) :
    (Manifold.Orientation.euclidean 3).PreservesAt o (adaptMap ι Ψ b w) !₂[s, 0, 0] := by
  have hopen : IsOpen (range ι) := isOpen_range_of_preserves hι ho
  have hsm : ContMDiff (𝓡 3) I ∞ (adaptMap ι Ψ b w) :=
    contMDiff_adaptMap hι hinj ho hΨ hb hw hsupp
  set p : EuclideanSpace ℝ (Fin 3) := !₂[s, 0, 0] with hp
  have hp0 : p 0 = s := by simp [hp]
  have hp1 : p 1 = 0 := by simp [hp]
  have hp2 : p 2 = 0 := by simp [hp]
  by_cases hps : p ∈ tsupport w
  · obtain ⟨h1, h2⟩ := hsupp p hps
    rw [hp0, hp1] at h2
    set κ : M → EuclideanSpace ℝ (Fin 3) := Function.invFunOn ι univ with hκ
    set G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := κ ∘ Ψ with hG
    set β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := κ ∘ b with hβ
    have hκsm : ∀ {y : M}, y ∈ range ι → ContMDiffAt I (𝓡 3) ∞ κ y := fun hy =>
      (contMDiffOn_invFunOn_of_preserves hι hinj ho).contMDiffAt (hopen.mem_nhds hy)
    have hGd : DifferentiableAt ℝ G p :=
      (contMDiffAt_iff_contDiffAt.1 ((hκsm h1).comp p hΨ.contMDiffAt)).differentiableAt (by simp)
    have hβd : DifferentiableAt ℝ β (s, 0) :=
      (contMDiffAt_iff_contDiffAt.1 ((hκsm h2).comp (s, 0) hb.contMDiffAt)).differentiableAt
        (by simp)
    have hwd : DifferentiableAt ℝ w p := hw.differentiable (by simp) p
    -- the derivative of the chart reading
    have hpp : planeProj p = (s, 0) := by rw [planeProj_apply, hp0, hp1]
    have hGp : G p = β (s, 0) := by
      simp only [hG, hβ, Function.comp_apply]
      rw [hΨb p hp2, hp0, hp1]
    have hd2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) =>
        β (planeProj q) + q 2 • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)))
        ((fderiv ℝ β (s, 0)).comp planeProj +
          (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
            (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))) p := by
      have h3 : HasFDerivAt β (fderiv ℝ β (s, 0)) (planeProj p) := by
        rw [hpp]
        exact hβd.hasFDerivAt
      exact (h3.comp p planeProj.hasFDerivAt).add
        ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.smul_const _)
    have hd : HasFDerivAt (adaptChart ι Ψ b w)
        ((1 - w p) • fderiv ℝ G p + w p • ((fderiv ℝ β (s, 0)).comp planeProj +
          (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
            (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)))) p := by
      have ha := ((hasFDerivAt_const (1 : ℝ) p).sub hwd.hasFDerivAt).smul hGd.hasFDerivAt
      have hb' := hwd.hasFDerivAt.smul hd2
      have hsum : HasFDerivAt (adaptChart ι Ψ b w) _ p := ha.add hb'
      refine hsum.congr_fderiv ?_
      ext v : 1
      simp [hpp, hp2, hGp]
      abel
    have hpl := fderiv_plane (g := G) (β := β) (fun v => by
      simp only [hG, hβ, Function.comp_apply]
      rw [hΨb _ (by simp)]
      simp) (v := (s, 0)) hGd
    obtain ⟨hβ0, hβ1⟩ := hpl
    have hpe0 : planeProj (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) = (1, 0) := by
      rw [planeProj_apply]
      simp
    have hpe1 : planeProj (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) = (0, 1) := by
      rw [planeProj_apply]
      simp
    have hpe2 : planeProj (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [planeProj_apply]
      simp
    set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ G p with hL
    have hmem : adaptMap ι Ψ b w p ∈ range ι := by
      rw [adaptMap_of_mem ⟨h1, by rwa [hp0, hp1]⟩]
      exact mem_range_self _
    have heq : Function.invFunOn ι univ ∘ adaptMap ι Ψ b w =ᶠ[𝓝 p] adaptChart ι Ψ b w := by
      filter_upwards [(hopen.preimage hΨ.continuous).mem_nhds h1,
        (hopen.preimage (hb.continuous.comp planeProj.continuous)).mem_nhds
          (show (b ∘ planeProj) p ∈ range ι by rwa [Function.comp_apply, hpp])] with q hq1 hq2
      rw [Function.comp_apply, adaptMap_of_mem ⟨hq1, hq2⟩]
      exact hinj.injOn.leftInvOn_invFunOn (mem_univ _)
    have hdetΨ : 0 < ⟪Knot.cross (fderiv ℝ β (s, 0) (1, 0)) (fderiv ℝ β (s, 0) (0, 1)),
        L (EuclideanSpace.single 2 1)⟫_ℝ := by
      have h := (preservesAt_iff_det_pos hι hinj ho hΨ.contMDiffAt h1).1 hΨs
      rw [det_apply_single] at h
      rw [hβ0, hβ1]
      exact h
    rw [preservesAt_iff_det_pos hι hinj ho hsm.contMDiffAt hmem, heq.fderiv_eq, hd.fderiv,
      det_apply_single]
    have hβ0' : fderiv ℝ β (s, 0) (1, 0) = L (EuclideanSpace.single 0 1) := hβ0
    have hβ1' : fderiv ℝ β (s, 0) (0, 1) = L (EuclideanSpace.single 1 1) := hβ1
    have e0 : ((1 - w p) • L + w p • ((fderiv ℝ β (s, 0)).comp planeProj +
        (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))))
        (EuclideanSpace.single 0 1) = fderiv ℝ β (s, 0) (1, 0) := by
      have e : ((1 - w p) • L + w p • ((fderiv ℝ β (s, 0)).comp planeProj +
          (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
            (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))))
          (EuclideanSpace.single 0 1) = (1 - w p) • L (EuclideanSpace.single 0 1) +
            w p • (fderiv ℝ β (s, 0) (planeProj (EuclideanSpace.single 0 1)) +
              ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) 2) •
                (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))) := rfl
      rw [e, hpe0, hβ0']
      simp only [PiLp.single_apply, Fin.reduceEq, if_false, zero_smul, add_zero]
      rw [← add_smul, sub_add_cancel, one_smul]
    have e1 : ((1 - w p) • L + w p • ((fderiv ℝ β (s, 0)).comp planeProj +
        (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))))
        (EuclideanSpace.single 1 1) = fderiv ℝ β (s, 0) (0, 1) := by
      have e : ((1 - w p) • L + w p • ((fderiv ℝ β (s, 0)).comp planeProj +
          (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
            (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))))
          (EuclideanSpace.single 1 1) = (1 - w p) • L (EuclideanSpace.single 1 1) +
            w p • (fderiv ℝ β (s, 0) (planeProj (EuclideanSpace.single 1 1)) +
              ((EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) 2) •
                (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))) := rfl
      rw [e, hpe1, hβ1']
      simp only [PiLp.single_apply, Fin.reduceEq, if_false, zero_smul, add_zero]
      rw [← add_smul, sub_add_cancel, one_smul]
    have e2 : ((1 - w p) • L + w p • ((fderiv ℝ β (s, 0)).comp planeProj +
        (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))))
        (EuclideanSpace.single 2 1) = (1 - w p) • L (EuclideanSpace.single 2 1) +
          w p • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) := by
      have e : ((1 - w p) • L + w p • ((fderiv ℝ β (s, 0)).comp planeProj +
          (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
            (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))))
          (EuclideanSpace.single 2 1) = (1 - w p) • L (EuclideanSpace.single 2 1) +
            w p • (fderiv ℝ β (s, 0) (planeProj (EuclideanSpace.single 2 1)) +
              ((EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) 2) •
                (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))) := rfl
      rw [e, hpe2, map_zero, zero_add]
      simp only [PiLp.single_apply, if_true, one_smul]
    rw [e0, e1, e2, inner_add_right, inner_smul_right, inner_smul_right]
    obtain ⟨hw0, hw1⟩ := hw01 p
    rcases hw0.eq_or_lt with hz | hz
    · rw [← hz]
      simpa using hdetΨ
    · have h5 := hpos hz.ne'
      have h6 : 0 ≤ (1 - w p) * ⟪Knot.cross (fderiv ℝ β (s, 0) (1, 0)) (fderiv ℝ β (s, 0) (0, 1)),
          L (EuclideanSpace.single 2 1)⟫_ℝ := mul_nonneg (by linarith) hdetΨ.le
      have h7 := mul_pos hz h5
      linarith
  · refine hΨs.congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hps] with q hq
    exact (adaptMap_of_eq_zero (image_eq_zero_of_notMem_tsupport hq)).symm

end Adapt

end Skein.KCF
