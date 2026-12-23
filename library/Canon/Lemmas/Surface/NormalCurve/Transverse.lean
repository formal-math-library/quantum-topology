/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.NormalCurve
import Canon.Lemmas.Surface.SmoothMulticurve
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Skein.Wall.WallSard
import Canon.Lemmas.Manifold.ChartImplant
import Canon.Lemmas.PlanarDomain.Diffeo.Basic
import Canon.Lemmas.Surface.Cut.InteriorEdges
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.Manifold.SmoothIsotopyRefl

/-!
# Closed curves are isotopic to curves transverse to the edges of a triangulation

Finitely many smooth closed curves of a surface are carried by a diffeomorphism of the surface,
smoothly isotopic to the identity and preserving every orientation, to curves which cross a
given wall curve (`Skein.IsWallCurve`) transversally, each curve staying in an open set.  For the
union of the interior edges of a smooth ideal triangulation these are curves which cross the
edges transversally.  In particular a curve system (`Surface.IsCurveSystem`: finitely many
pairwise disjoint smooth simple closed curves, with parametrisations) is carried to a curve
system all of whose curves cross the edges transversally, each curve freely homotopic to the
curve it comes from.

The wall points of the curves form a compact set, which is covered by the open unit discs of
finitely many charts onto the plane in which the wall is the line where the first coordinate
vanishes.  One push for each of these charts, the translation by a small vector across the wall
on the disc of radius `2`, damped to the identity outside the disc of radius `3`, makes the
curves transverse to the wall over the closed unit disc of the chart for almost every size of
the vector (Sard's lemma on the line, for the first coordinate along the curves), and for all
small sizes it keeps the transversality reached before over the earlier discs and keeps the
curves inside their open sets, the union of the open discs and the complement of the wall.
The pushes of the smaller sizes join the push to the identity.

## Main statements

* `Skein.exists_translationPush`: the push in a chart onto the plane.
* `Skein.ae_forall_isTransverseAtB_translationPush`: almost every push makes a curve transverse
  over the unit disc of the chart.
* `Skein.IsTransverseAtB.eventually_comp`, `Skein.eventually_forall_isTransverseAtB`:
  transversality is stable under a smooth family of maps starting at the identity.
* `Skein.IsWallCurve.exists_diffeomorph_isTransverseAtB_of_subset`: the same with an isotopy
  which fixes the complement of a given open set containing the wall curve.
* `Skein.IsWallCurve.exists_diffeomorph_isTransverseAtB`: closed curves in open sets are carried
  to curves transverse to a wall curve by a diffeomorphism smoothly isotopic to the identity.
* `Skein.IsWallCurve.exists_isCurveSystem_isTransverseAtB`: a curve system is carried to one
  transverse to a wall curve, each curve staying in its free homotopy class.
* `Surface.IdealTriangulation.exists_diffeomorph_isEdgeTransverse`: closed curves in open sets
  are carried to curves which cross the edges of a smooth ideal triangulation transversally, by
  a diffeomorphism smoothly isotopic to the identity.
* `Surface.IdealTriangulation.exists_isEdgeTransverse_loopHomotopic`: a curve system is carried
  to one all of whose curves cross the edges of a smooth ideal triangulation transversally.
-/

open scoped Manifold ContDiff Topology
open Set Function MeasureTheory

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-! ### The push in a chart -/

/-- **A push in a chart onto the plane.**  Let `e` be a chart of the Hausdorff surface onto the
whole plane, smooth with smooth inverse.  There is a smooth family `Φ (ε, ·)` of self-maps of
the surface, starting at the identity, which for `ε` near `0` are diffeomorphisms preserving
every orientation and smoothly isotopic to the identity, fix the points outside the domain of
the chart and preserve this domain, and read in the chart are the translation by `(ε, 0)` on the
closed disc of radius `2`; for `|ε| < 1` the points which arrive in the closed unit disc come
from the open disc of radius `2`. -/
theorem exists_translationPush [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} (het : e.target = univ)
    (hes : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    (hesymm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ e.symm) :
    ∃ Φ : ℝ × S → S, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Φ ∧ (∀ p, Φ (0, p) = p) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), ∃ φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S, (∀ p, φ p = Φ (ε, p)) ∧
        (∀ o : Manifold.Orientation (𝓡∂ 2) S, o.Preserves o φ) ∧
        Manifold.IsSmoothlyIsotopicRefl φ) ∧
      (∀ ε p, p ∈ e.source → Φ (ε, p) ∈ e.source) ∧ (∀ ε p, p ∉ e.source → Φ (ε, p) = p) ∧
      (∀ ε p, p ∈ e.source → ‖e p‖ ≤ 2 →
        e (Φ (ε, p)) = e p + ε • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∧
      ∀ ε p, |ε| < 1 → p ∈ e.source → ‖e (Φ (ε, p))‖ ≤ 1 → ‖e p‖ < 2 := by
  obtain ⟨χ, K, hχ, hK, h1, h0, hb⟩ :=
    PlaneDiffeo.exists_lipschitz_cutoff (E := EuclideanSpace ℝ (Fin 2)) (r := 2) (R := 3)
      (by norm_num) (by norm_num)
  set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ) with hv
  have hvn : ‖v‖ = 1 := by simp [hv]
  have hmt : ∀ q, q ∈ e.target := fun q => by rw [het]; exact mem_univ q
  have hg : ∀ q, e (e.symm q) = q := fun q => e.right_inv (hmt q)
  have hrange : range e.symm = e.source := by
    rw [← image_univ, ← het]
    exact e.symm_image_target_eq_source
  have hr : IsOpen (range e.symm) := hrange ▸ e.open_source
  have hgs : ∀ x ∈ range e.symm, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e x :=
    fun x hx => hes.contMDiffAt (e.open_source.mem_nhds (hrange ▸ hx))
  have hC : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3) :=
    isCompact_closedBall 0 3
  set h : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p => p.2 + (p.1 * χ p.2) • v with hh
  have hhs : ContDiff ℝ ∞ h :=
    contDiff_snd.add ((contDiff_fst.mul (hχ.comp contDiff_snd)).smul contDiff_const)
  have hout : ∀ q, q ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 → χ q = 0 :=
    fun q hq => h0 q (by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hq
      exact hq.le)
  have hid : ∀ ε : ℝ, ∀ q ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3, h (ε, q) = q :=
    fun ε q hq => by simp [hh, hout q hq]
  have hjoint := Manifold.contMDiff_implant (I := 𝓡∂ 2) hesymm hr hg hgs hC hhs hid
  have happ : ∀ ε p, p ∈ e.source →
      Manifold.implant e.symm e (fun q => h (ε, q)) p = e.symm (h (ε, e p)) := fun ε p hp =>
    Manifold.implant_of_mem _ (hrange ▸ hp)
  refine ⟨fun p => Manifold.implant e.symm e (fun q => h (p.1, q)) p.2, hjoint, fun p => ?_, ?_,
    fun ε p hp => ?_, fun ε p hp => Manifold.implant_of_notMem _ (hrange ▸ hp),
    fun ε p hp hn => ?_, fun ε p hε hp hn => ?_⟩
  · by_cases hp : p ∈ e.source
    · show Manifold.implant e.symm e (fun q => h (0, q)) p = p
      rw [happ 0 p hp]
      simp [hh, e.left_inv hp]
    · exact Manifold.implant_of_notMem _ (hrange ▸ hp)
  · -- the pushes of small size are diffeomorphisms
    have hdiff : ∀ ε : ℝ, |ε| < ((K : ℝ) + 1)⁻¹ → ∃ φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S,
        ∀ p, φ p = Manifold.implant e.symm e (fun q => h (ε, q)) p := by
      intro ε hε
      have hw : K * ‖ε • v‖₊ < 1 := by
        rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnnorm, NNReal.coe_one, norm_smul, hvn,
          mul_one, Real.norm_eq_abs]
        have hK0 : (0 : ℝ) ≤ K := K.2
        have h2 : (K : ℝ) * |ε| ≤ K * ((K : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_left hε.le hK0
        have h3 : (K : ℝ) * ((K : ℝ) + 1)⁻¹ < 1 := by
          rw [← div_eq_mul_inv, div_lt_one (by positivity)]
          linarith
        linarith
      obtain ⟨F, hF, hFz⟩ := PlaneDiffeo.exists_isOrientedDiffeo_step hχ hK 0 (ε • v) hw
      have hFh : (fun q => h (ε, q)) = F := by
        funext q
        rw [hFz q, sub_zero, smul_smul, mul_comm]
      obtain ⟨φ, -, hφ⟩ := Manifold.exists_diffeomorph_implant (I := 𝓡∂ 2) (V := ℝ) hesymm hr hg
        hgs hC (h := fun p : ℝ × EuclideanSpace ℝ (Fin 2) => F p.2)
        (hF.contDiff.comp contDiff_snd) (fun _ q hq => by rw [← hFh]; exact hid ε q hq)
        (fun _ => ⟨F.symm, hF.contDiff_symm, F.symm_apply_apply, F.apply_symm_apply⟩)
      refine ⟨φ 0, fun p => ?_⟩
      rw [hφ 0 p, ← hFh]
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < ((K : ℝ) + 1)⁻¹ := by
      have hpos : (0 : ℝ) < ((K : ℝ) + 1)⁻¹ := by positivity
      have := Metric.ball_mem_nhds (0 : ℝ) hpos
      filter_upwards [this] with ε hε
      simpa [Real.dist_eq] using hε
    filter_upwards [hev] with ε hε
    obtain ⟨φ, hφ⟩ := hdiff ε hε
    refine ⟨φ, hφ, fun o => ?_, ?_⟩
    · -- the push is the identity off a compact part of the connected domain of the chart
      have hCc : IsClosed (e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3) :=
        (hC.image hesymm.continuous).isClosed
      have hD : IsPreconnected e.source := by
        rw [← hrange, ← image_univ]
        exact isPreconnected_univ.image _ hesymm.continuous.continuousOn
      have hx₀ : e.symm ((4 : ℝ) • v) ∉
          e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
        rintro ⟨q, hq, hqe⟩
        have h4 : q = (4 : ℝ) • v := by
          rw [← hg q, hqe, hg]
        rw [h4, Metric.mem_closedBall, dist_zero_right, norm_smul, hvn] at hq
        norm_num at hq
      refine Manifold.Orientation.preserves_diffeomorph_of_eq_off (n := ∞) (by simp) o φ hD hCc
        (fun x hx => hrange ▸ image_subset_range _ _ hx) (fun x hx => ?_)
        (x₀ := e.symm ((4 : ℝ) • v)) (e.map_target (hmt _)) hx₀
      rw [hφ]
      by_cases hxs : x ∈ e.source
      · rw [happ ε x hxs, hid ε (e x) fun hmem => hx ⟨e x, hmem, e.left_inv hxs⟩, e.left_inv hxs]
      · exact Manifold.implant_of_notMem _ (hrange ▸ hxs)
    · -- the pushes of the sizes `σ u * ε`, `0 ≤ σ u ≤ 1`, join the identity to the push
      have hu : ∀ u : ℝ, |Real.smoothTransition u * ε| < ((K : ℝ) + 1)⁻¹ := fun u => by
        rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg u)]
        exact lt_of_le_of_lt
          (mul_le_of_le_one_left (abs_nonneg ε) (Real.smoothTransition.le_one u)) hε
      choose ψ hψ using fun u => hdiff _ (hu u)
      refine Manifold.IsSmoothlyIsotopicRefl.of_family (Ψ := ψ) ?_ (fun x => ?_) fun x => ?_
      · refine ContMDiff.congr (hjoint.comp
          (f := fun z : ℝ × S => (Real.smoothTransition z.1 * ε, z.2)) ?_) fun z => hψ z.1 z.2
        exact ((Real.smoothTransition.contDiff.mul contDiff_const).contMDiff.comp
          contMDiff_fst).prodMk contMDiff_snd
      · rw [hψ, Real.smoothTransition.zero, zero_mul]
        by_cases hxs : x ∈ e.source
        · rw [happ 0 x hxs]
          simp [hh, e.left_inv hxs]
        · exact Manifold.implant_of_notMem _ (hrange ▸ hxs)
      · rw [hψ, Real.smoothTransition.one, one_mul, hφ]
  · show Manifold.implant e.symm e (fun q => h (ε, q)) p ∈ e.source
    rw [happ ε p hp]
    exact e.map_target (hmt _)
  · show e (Manifold.implant e.symm e (fun q => h (ε, q)) p) = _
    rw [happ ε p hp, hg]
    simp [hh, h1 (e p) hn]
  · have hval : e (Manifold.implant e.symm e (fun q => h (ε, q)) p) = h (ε, e p) := by
      rw [happ ε p hp, hg]
    change ‖e (Manifold.implant e.symm e (fun q => h (ε, q)) p)‖ ≤ 1 at hn
    rw [hval] at hn
    have h2 : ‖(ε * χ (e p)) • v‖ ≤ |ε| := by
      rw [norm_smul, hvn, mul_one, Real.norm_eq_abs, abs_mul]
      have := hb (e p)
      have h3 : |χ (e p)| ≤ 1 := abs_le.2 ⟨by linarith, this.2⟩
      calc |ε| * |χ (e p)| ≤ |ε| * 1 := mul_le_mul_of_nonneg_left h3 (abs_nonneg ε)
        _ = |ε| := mul_one _
    have h3 : ‖e p‖ ≤ ‖h (ε, e p)‖ + ‖(ε * χ (e p)) • v‖ := by
      have : e p = h (ε, e p) - (ε * χ (e p)) • v := by simp [hh]
      calc ‖e p‖ = ‖h (ε, e p) - (ε * χ (e p)) • v‖ := by rw [← this]
        _ ≤ _ := norm_sub_le _ _
    linarith


/-! ### Stability of transversality -/

/-- Transversality of a closed curve of period `1` to a subset, at a parameter, depends only on
the parameter modulo the integers. -/
theorem IsTransverseAtB.of_sub_int {c : Set S} {γ : ℝ → S} (hper : Periodic γ 1) {t : ℝ}
    (k : ℤ) (h : IsTransverseAtB (𝓡∂ 2) c γ (t - k)) : IsTransverseAtB (𝓡∂ 2) c γ t := by
  obtain ⟨U, hU, φ, hφ, hc, d, hd, hder⟩ := h
  have hsub : ∀ s : ℝ, γ (s - k) = γ s := fun s => by
    simpa using hper.sub_int_mul_eq (x := s) k
  have hγ : γ (t - k) = γ t := hsub t
  refine ⟨U, hγ ▸ hU, φ, hφ, hc, d, hd, ?_⟩
  have h1 : HasDerivAt (fun s => (φ ∘ γ) (s - k)) d t := hder.comp_sub_const t k
  have h2 : (fun s => (φ ∘ γ) (s - k)) = φ ∘ γ := by
    funext s
    simp [hsub s]
  rwa [h2] at h1

/-- **Transversality is stable.**  Let `Φ (ε, ·)` be a smooth family of self-maps of the surface
with `Φ (0, ·)` the identity, and `g` a smooth curve which crosses `W` transversally at the
parameter `t₀`.  Then for all `(ε, t)` near `(0, t₀)` the curve `Φ (ε, g ·)` crosses `W`
transversally at `t`, whether or not it meets `W` there. -/
theorem IsTransverseAtB.eventually_comp {W : Set S} {Φ : ℝ × S → S}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Φ) (hΦ0 : ∀ p, Φ (0, p) = p)
    {g : ℝ → S} (hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g) {t₀ : ℝ}
    (htr : IsTransverseAtB (𝓡∂ 2) W g t₀) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t₀), IsTransverseAtB (𝓡∂ 2) W (fun s => Φ (z.1, g s)) z.2 := by
  obtain ⟨U, hU, φ, hφ, hWU, d, hd, hder⟩ := htr
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ fun z : ℝ × ℝ => Φ (z.1, g z.2) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞
        fun z : ℝ × ℝ => (z.1, g z.2) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact contMDiff_fst.prodMk (hg.comp contMDiff_snd)
    exact hΦ.comp h1
  set N : Set (ℝ × ℝ) := (fun z : ℝ × ℝ => Φ (z.1, g z.2)) ⁻¹' interior U with hN
  have hNo : IsOpen N := hG.continuous.isOpen_preimage _ isOpen_interior
  have h0N : ((0 : ℝ), t₀) ∈ N := by
    show Φ (0, g t₀) ∈ interior U
    rw [hΦ0]
    exact mem_interior_iff_mem_nhds.2 hU
  set f : ℝ × ℝ → ℝ := fun z => φ (Φ (z.1, g z.2)) with hf
  have hfs : ContDiffOn ℝ ∞ f N :=
    contMDiffOn_iff_contDiffOn.1
      ((hφ.mono interior_subset).comp hG.contMDiffOn fun z hz => hz)
  have hfd : ∀ z ∈ N, HasDerivAt (fun s => f (z.1, s)) (fderiv ℝ f z (0, 1)) z.2 := by
    intro z hz
    have h1 : HasFDerivAt f (fderiv ℝ f z) (z.1, z.2) :=
      ((hfs.contDiffAt (hNo.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => ((z.1, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact h1.comp_hasDerivAt z.2 h2
  have hcont : ContinuousOn (fun z => fderiv ℝ f z (0, 1)) N :=
    (hfs.continuousOn_fderiv_of_isOpen hNo (by simp)).clm_apply continuousOn_const
  have hd0 : fderiv ℝ f (0, t₀) (0, 1) = d := by
    have h1 := hfd (0, t₀) h0N
    have h2 : (fun s => f ((0 : ℝ), s)) = φ ∘ g := by
      funext s
      simp [hf, hΦ0]
    rw [h2] at h1
    exact h1.unique hder
  have hne : ∀ᶠ z in 𝓝 ((0 : ℝ), t₀), fderiv ℝ f z (0, 1) ≠ 0 :=
    (hcont.continuousAt (hNo.mem_nhds h0N)).eventually_ne (by rw [hd0]; exact hd)
  filter_upwards [hne, hNo.mem_nhds h0N] with z hz hzN
  refine ⟨interior U, isOpen_interior.mem_nhds hzN, φ, hφ.mono interior_subset, ?_,
    fderiv ℝ f z (0, 1), hz, hfd z hzN⟩
  ext y
  constructor
  · rintro ⟨hyW, hyU⟩
    have h1 : y ∈ {z ∈ U | φ z = 0} := hWU ▸ ⟨hyW, interior_subset hyU⟩
    exact ⟨hyU, h1.2⟩
  · rintro ⟨hyU, hy0⟩
    have h1 : y ∈ W ∩ U := hWU ▸ (⟨interior_subset hyU, hy0⟩ : y ∈ {z ∈ U | φ z = 0})
    exact ⟨h1.1, hyU⟩

/-- **Transversality over a closed set is stable.**  Let `Φ (ε, ·)` be a smooth family of
self-maps of the surface with `Φ (0, ·)` the identity, and `g` a smooth closed curve of period
`1` which crosses the closed set `W` transversally at its points in the closed set `A`.  Then
for all `ε` near `0` the curve `Φ (ε, g ·)` crosses `W` transversally at its points in `A`. -/
theorem eventually_forall_isTransverseAtB {W A : Set S} (hW : IsClosed W) (hA : IsClosed A)
    {Φ : ℝ × S → S} (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Φ) (hΦ0 : ∀ p, Φ (0, p) = p)
    {g : ℝ → S} (hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g) (hper : Periodic g 1)
    (htr : ∀ t, g t ∈ W → g t ∈ A → IsTransverseAtB (𝓡∂ 2) W g t) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t, Φ (ε, g t) ∈ W → Φ (ε, g t) ∈ A →
      IsTransverseAtB (𝓡∂ 2) W (fun s => Φ (ε, g s)) t := by
  have hGc : Continuous fun z : ℝ × ℝ => Φ (z.1, g z.2) :=
    hΦ.continuous.comp (continuous_fst.prodMk (hg.continuous.comp continuous_snd))
  have hloc : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t₀),
      Φ (z.1, g z.2) ∈ W → Φ (z.1, g z.2) ∈ A →
        IsTransverseAtB (𝓡∂ 2) W (fun s => Φ (z.1, g s)) z.2 := by
    intro t₀ _
    by_cases hmem : g t₀ ∈ W ∩ A
    · filter_upwards [(htr t₀ hmem.1 hmem.2).eventually_comp hΦ hΦ0 hg] with z hz _ _
      exact hz
    · have hopen : IsOpen ((fun z : ℝ × ℝ => Φ (z.1, g z.2)) ⁻¹' (W ∩ A)ᶜ) :=
        hGc.isOpen_preimage _ (hW.inter hA).isOpen_compl
      have h0 : ((0 : ℝ), t₀) ∈ (fun z : ℝ × ℝ => Φ (z.1, g z.2)) ⁻¹' (W ∩ A)ᶜ := by
        show Φ (0, g t₀) ∉ W ∩ A
        rwa [hΦ0]
      filter_upwards [hopen.mem_nhds h0] with z hz h1 h2
      exact absurd ⟨h1, h2⟩ hz
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun ε t => Φ (ε, g t) ∈ W → Φ (ε, g t) ∈ A →
      IsTransverseAtB (𝓡∂ 2) W (fun s => Φ (ε, g s)) t) hloc] with ε hε t h1 h2
  have hfr : g (t - ⌊t⌋) = g t := by simpa using hper.sub_int_mul_eq (x := t) ⌊t⌋
  have hmem : t - ⌊t⌋ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
  have hper' : Periodic (fun s => Φ (ε, g s)) 1 := fun s => by
    show Φ (ε, g (s + 1)) = Φ (ε, g s)
    rw [hper s]
  exact IsTransverseAtB.of_sub_int hper' ⌊t⌋ (hε (t - ⌊t⌋) hmem (by rwa [hfr]) (by rwa [hfr]))

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- **Staying in an open set is stable.**  Let `Φ (ε, ·)` be a continuous family of self-maps of
the surface with `Φ (0, ·)` the identity, and `g` a closed curve of period `1` in the open set
`V`.  Then for all `ε` near `0` the curve `Φ (ε, g ·)` lies in `V`. -/
theorem eventually_forall_mem_of_periodic {V : Set S} (hV : IsOpen V) {Φ : ℝ × S → S}
    (hΦ : Continuous Φ) (hΦ0 : ∀ p, Φ (0, p) = p) {g : ℝ → S} (hg : Continuous g)
    (hper : Periodic g 1) (hgV : ∀ t, g t ∈ V) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t, Φ (ε, g t) ∈ V := by
  have hGc : Continuous fun z : ℝ × ℝ => Φ (z.1, g z.2) :=
    hΦ.comp (continuous_fst.prodMk (hg.comp continuous_snd))
  have hloc : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t₀), Φ (z.1, g z.2) ∈ V := by
    intro t₀ _
    have h0 : ((0 : ℝ), t₀) ∈ (fun z : ℝ × ℝ => Φ (z.1, g z.2)) ⁻¹' V := by
      show Φ (0, g t₀) ∈ V
      rw [hΦ0]
      exact hgV t₀
    exact (hGc.isOpen_preimage _ hV).mem_nhds h0
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun ε t => Φ (ε, g t) ∈ V) hloc] with ε hε t
  have hfr : g (t - ⌊t⌋) = g t := by simpa using hper.sub_int_mul_eq (x := t) ⌊t⌋
  have hmem : t - ⌊t⌋ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
  rw [← hfr]
  exact hε (t - ⌊t⌋) hmem


/-! ### Transversality by a generic push -/

/-- **Transversality over the unit disc of a chart for almost every push.**  Let `e` be a chart
of the surface in which `W` is the line where the first coordinate vanishes, and `Φ (ε, ·)` a
family of self-maps which preserve the domain of the chart and read in the chart are the
translation by `(ε, 0)` on the closed disc of radius `2`, the points which arrive in the closed
unit disc coming from the open disc of radius `2` when `|ε| < 1`.  Then for almost every `ε`
with `|ε| < 1` the image under `Φ (ε, ·)` of a smooth curve crosses `W` transversally at its
points in the closed unit disc of the chart. -/
theorem ae_forall_isTransverseAtB_translationPush {W : Set S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    (hes : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    (hwall : ∀ y ∈ e.source, (y ∈ W ↔ e y 0 = 0)) {Φ : ℝ × S → S}
    (hsrc : ∀ ε p, p ∈ e.source → Φ (ε, p) ∈ e.source)
    (hmove : ∀ ε p, p ∈ e.source → ‖e p‖ ≤ 2 →
      e (Φ (ε, p)) = e p + ε • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    (hback : ∀ ε p, |ε| < 1 → p ∈ e.source → ‖e (Φ (ε, p))‖ ≤ 1 → ‖e p‖ < 2)
    {g : ℝ → S} (hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g) :
    ∀ᵐ ε ∂(volume : Measure ℝ), |ε| < 1 → ∀ t, g t ∈ e.source → Φ (ε, g t) ∈ W →
      ‖e (Φ (ε, g t))‖ ≤ 1 → IsTransverseAtB (𝓡∂ 2) W (fun s => Φ (ε, g s)) t := by
  set x : ℝ → ℝ := fun s => e (g s) 0 with hx
  set O : Set ℝ := g ⁻¹' (e.source ∩ e ⁻¹' Metric.ball 0 2) with hO
  have hOo : IsOpen O :=
    hg.continuous.isOpen_preimage _ (e.isOpen_inter_preimage Metric.isOpen_ball)
  have hxd : ∀ s ∈ O, DifferentiableAt ℝ x s := by
    intro s hs
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (e ∘ g) s :=
      (hes.contMDiffAt (e.open_source.mem_nhds hs.1)).comp s hg.contMDiffAt
    have h2 : DifferentiableAt ℝ (e ∘ g) s := h1.contDiffAt.differentiableAt (by simp)
    exact (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp
      s h2
  have hφ : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun y => e y 0) e.source :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contMDiff.comp_contMDiffOn
      hes
  filter_upwards [KRel.ae_forall_deriv_add_mul_ne_zero hxd (f := fun _ => (1 : ℝ))
    (fun s _ => differentiableAt_const _) fun s _ => one_ne_zero] with ε hε hε1 t hts htW htn
  have htO : t ∈ O := ⟨hts, by
    rw [mem_preimage, Metric.mem_ball, dist_zero_right]
    exact hback ε (g t) hε1 hts htn⟩
  have hval : ∀ s ∈ O, e (Φ (ε, g s)) 0 = x s + ε * 1 := by
    intro s hs
    have hn : ‖e (g s)‖ ≤ 2 := by
      have := hs.2
      rw [mem_preimage, Metric.mem_ball, dist_zero_right] at this
      exact this.le
    rw [hmove ε (g s) hs.1 hn]
    simp [hx]
  have h0 : x t + ε * 1 = 0 := by
    rw [← hval t htO]
    exact (hwall _ (hsrc ε (g t) hts)).1 htW
  refine ⟨e.source, e.open_source.mem_nhds (hsrc ε (g t) hts), fun y => e y 0, hφ, ?_,
    deriv (fun s => x s + ε * 1) t, hε t htO h0, ?_⟩
  · ext y
    constructor
    · rintro ⟨hyW, hys⟩
      exact ⟨hys, (hwall y hys).1 hyW⟩
    · rintro ⟨hys, hy0⟩
      exact ⟨(hwall y hys).2 hy0, hys⟩
  · have h1 : HasDerivAt (fun s => x s + ε * 1) (deriv (fun s => x s + ε * 1) t) t :=
      ((hxd t htO).add_const (ε * 1)).hasDerivAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hOo.mem_nhds htO] with s hs
    exact hval s hs

/-! ### One push, and the chain of pushes -/

/-- **One push.**  Let `e` be a chart of the Hausdorff surface onto the plane, smooth with smooth
inverse, in which the closed set `W` is the line where the first coordinate vanishes.  Let the
smooth closed curves `g i` of period `1` lie in the open sets `V i` and cross `W` transversally
at their points in the closed set `A`.  Then a diffeomorphism `φ` of the surface, the end of a
continuous family of maps `Ψ (u, ·)` starting at the identity, carries them to curves which lie
in the sets `V i` and cross `W` transversally at their points in `A` and in the closed unit disc
of the chart; moreover `φ` preserves every orientation and is smoothly isotopic to the identity. -/
theorem exists_diffeomorph_isTransverseAtB_step [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {W : Set S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} (het : e.target = univ)
    (hes : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    (hesymm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ e.symm)
    (hwall : ∀ y ∈ e.source, (y ∈ W ↔ e y 0 = 0)) (hW : IsClosed W) {n : ℕ}
    {g : Fin n → ℝ → S} (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (g i))
    (hper : ∀ i, Periodic (g i) 1) {A : Set S} {V : Fin n → Set S} (hA : IsClosed A)
    (hV : ∀ i, IsOpen (V i)) (hgV : ∀ i t, g i t ∈ V i)
    (htr : ∀ i t, g i t ∈ W → g i t ∈ A → IsTransverseAtB (𝓡∂ 2) W (g i) t) :
    ∃ (φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (Ψ : ℝ × S → S), Continuous Ψ ∧ (∀ p, Ψ (0, p) = p) ∧
      (∀ p, Ψ (1, p) = φ p) ∧ (∀ u p, p ∉ e.source → Ψ (u, p) = p) ∧
      (∀ u p, p ∈ e.source → Ψ (u, p) ∈ e.source) ∧ (∀ i t, φ (g i t) ∈ V i) ∧
      (∀ i t, φ (g i t) ∈ W → φ (g i t) ∈ A ∪ e.symm '' Metric.closedBall 0 1 →
        IsTransverseAtB (𝓡∂ 2) W (fun s => φ (g i s)) t) ∧
      (∀ o : Manifold.Orientation (𝓡∂ 2) S, o.Preserves o φ) ∧
      Manifold.IsSmoothlyIsotopicRefl φ := by
  obtain ⟨Φ, hΦ, hΦ0, hdiff, hsrc, hfix, hmove, hback⟩ := exists_translationPush het hes hesymm
  have hE1 : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with ε hε
    simpa [Real.dist_eq] using hε
  have hE2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i t, Φ (ε, g i t) ∈ V i :=
    Filter.eventually_all.2 fun i =>
      eventually_forall_mem_of_periodic (hV i) hΦ.continuous hΦ0 (hg i).continuous (hper i)
        (hgV i)
  have hE3 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i t, Φ (ε, g i t) ∈ W → Φ (ε, g i t) ∈ A →
      IsTransverseAtB (𝓡∂ 2) W (fun s => Φ (ε, g i s)) t :=
    Filter.eventually_all.2 fun i =>
      eventually_forall_isTransverseAtB hW hA hΦ hΦ0 (hg i) (hper i) (htr i)
  have hA1 : ∀ᵐ ε ∂(volume : Measure ℝ), ∀ i, |ε| < 1 → ∀ t, g i t ∈ e.source →
      Φ (ε, g i t) ∈ W → ‖e (Φ (ε, g i t))‖ ≤ 1 →
        IsTransverseAtB (𝓡∂ 2) W (fun s => Φ (ε, g i s)) t :=
    ae_all_iff.2 fun i =>
      ae_forall_isTransverseAtB_translationPush hes hwall hsrc hmove hback (hg i)
  obtain ⟨N, hNP, hNo, h0N⟩ := mem_nhds_iff.1 (((hdiff.and hE1).and hE2).and hE3)
  obtain ⟨ε, hε4, hεN⟩ := (Measure.dense_of_ae hA1).exists_mem_open hNo ⟨0, h0N⟩
  obtain ⟨⟨⟨⟨φ, hφ, hφo, hφi⟩, hε1⟩, hε2⟩, hε3⟩ := hNP hεN
  have hfun : ∀ i, (fun s => φ (g i s)) = fun s => Φ (ε, g i s) := fun i =>
    funext fun s => hφ _
  refine ⟨φ, fun z => Φ (z.1 * ε, z.2), ?_, fun p => ?_, fun p => ?_,
    fun u p hp => hfix _ p hp, fun u p hp => hsrc _ p hp, fun i t => ?_,
    fun i t htW htm => ?_, hφo, hφi⟩
  · exact hΦ.continuous.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd)
  · simp [hΦ0]
  · simp [hφ]
  · rw [hφ]
    exact hε2 i t
  · rw [hfun i]
    rw [hφ] at htW htm
    rcases htm with htA | ⟨q, hq, hqe⟩
    · exact hε3 i t htW htA
    · have hmt : q ∈ e.target := by
        rw [het]
        exact mem_univ q
      have hs : Φ (ε, g i t) ∈ e.source := hqe ▸ e.map_target hmt
      have hgs : g i t ∈ e.source := by
        by_contra hns
        rw [hfix ε _ hns] at hs
        exact hns hs
      have hn : ‖e (Φ (ε, g i t))‖ ≤ 1 := by
        rw [← hqe, e.right_inv hmt]
        simpa using hq
      exact hε4 i hε1 t hgs htW hn

/-- **The chain of pushes.**  Let `e j` be charts of the Hausdorff surface onto the plane,
smooth with smooth inverses, in each of which the closed set `W` is the line where the first
coordinate vanishes, and let the smooth closed curves `g i` of period `1` lie in the open sets
`V i`.  For every finite set `s` of the charts a diffeomorphism `φ` of the surface, the end of a
continuous family of maps `Ψ (u, ·)` starting at the identity, carries the curves to curves
which lie in the sets `V i` and cross `W` transversally at their points in the closed unit discs
of the charts of `s`; moreover `φ` preserves every orientation and is isotopic to the
identity. -/
theorem exists_diffeomorph_isTransverseAtB_chain [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {W : Set S}
    (hW : IsClosed W) {ι : Type*} {e : ι → OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    (het : ∀ j, (e j).target = univ)
    (hes : ∀ j, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (e j) (e j).source)
    (hesymm : ∀ j, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (e j).symm)
    (hwall : ∀ j, ∀ y ∈ (e j).source, (y ∈ W ↔ e j y 0 = 0)) {n : ℕ} {g : Fin n → ℝ → S}
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (g i)) (hper : ∀ i, Periodic (g i) 1)
    {V : Fin n → Set S} (hV : ∀ i, IsOpen (V i)) (hgV : ∀ i t, g i t ∈ V i) (s : Finset ι) :
    ∃ (φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (Ψ : ℝ × S → S), Continuous Ψ ∧ (∀ p, Ψ (0, p) = p) ∧
      (∀ p, Ψ (1, p) = φ p) ∧ (∀ u p, (∀ j, p ∉ (e j).source) → Ψ (u, p) = p) ∧
      (∀ O : Set S, (∀ j, (e j).source ⊆ O) → ∀ u, ∀ p ∈ O, Ψ (u, p) ∈ O) ∧
      (∀ i t, φ (g i t) ∈ V i) ∧
      (∀ i t, φ (g i t) ∈ W → φ (g i t) ∈ ⋃ j ∈ s, (e j).symm '' Metric.closedBall 0 1 →
        IsTransverseAtB (𝓡∂ 2) W (fun s => φ (g i s)) t) ∧
      (∀ o : Manifold.Orientation (𝓡∂ 2) S, o.Preserves o φ) ∧
      Manifold.IsSmoothlyIsotopicRefl φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Diffeomorph.refl (𝓡∂ 2) S ∞, Prod.snd, continuous_snd, fun _ => rfl, fun _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ _ hp => hp, hgV, fun i t _ hm => by simp at hm,
      fun o => o.preserves_diffeomorph_refl,
      Manifold.IsSmoothlyIsotopicRefl.refl⟩
  | insert j s hj ih =>
    obtain ⟨φ₀, Ψ₀, hΨ₀, hΨ₀0, hΨ₀1, hΨ₀f, hΨ₀O, hφ₀V, hφ₀tr, hφ₀o, hφ₀i⟩ := ih
    have hA : IsClosed (⋃ j ∈ s, (e j).symm '' Metric.closedBall 0 1) :=
      isClosed_biUnion_finset fun j _ =>
        ((isCompact_closedBall 0 1).image (hesymm j).continuous).isClosed
    obtain ⟨φ₁, Ψ₁, hΨ₁, hΨ₁0, hΨ₁1, hΨ₁f, hΨ₁s, hφ₁V, hφ₁tr, hφ₁o, hφ₁i⟩ :=
      exists_diffeomorph_isTransverseAtB_step (het j) (hes j) (hesymm j) (hwall j) hW
        (g := fun i t => φ₀ (g i t)) (fun i => φ₀.contMDiff.comp (hg i))
        (fun i t => congrArg φ₀ (hper i t)) hA hV hφ₀V hφ₀tr
    refine ⟨φ₀.trans φ₁, fun z => Ψ₁ (z.1, Ψ₀ z), hΨ₁.comp (continuous_fst.prodMk hΨ₀),
      fun p => ?_, fun p => ?_,
      fun u p hp => (congrArg (fun q => Ψ₁ (u, q)) (hΨ₀f u p hp)).trans (hΨ₁f u p (hp j)),
      fun O hO u p hp => ?_, hφ₁V, fun i t htW htm => ?_,
      fun o => (hφ₀o o).diffeomorph_trans (hφ₁o o), hφ₀i.trans hφ₁i⟩
    · show Ψ₁ (0, Ψ₀ (0, p)) = p
      rw [hΨ₀0, hΨ₁0]
    · show Ψ₁ (1, Ψ₀ (1, p)) = φ₁ (φ₀ p)
      rw [hΨ₀1, hΨ₁1]
    · by_cases hq : Ψ₀ (u, p) ∈ (e j).source
      · exact hO j (hΨ₁s u _ hq)
      · show Ψ₁ (u, Ψ₀ (u, p)) ∈ O
        rw [hΨ₁f u _ hq]
        exact hΨ₀O O hO u p hp
    · refine hφ₁tr i t htW ?_
      rw [Finset.set_biUnion_insert] at htm
      exact htm.symm

/-! ### General position -/

/-- **Closed curves are carried to curves transverse to a wall curve, inside an open set.**  Let
`W` be a wall curve of a Hausdorff surface contained in the open set `O`, and let the smooth
closed curves `g i` of period `1` lie in the open sets `V i`.  A diffeomorphism `φ` of the
surface, the end of a continuous family of maps `Ψ (u, ·)` which starts at the identity, fixes
the points outside `O` and keeps those of `O` in `O`, carries them to curves which lie in the
sets `V i` and cross `W` transversally; it preserves every orientation and is isotopic to the
identity. -/
theorem IsWallCurve.exists_diffeomorph_isTransverseAtB_of_subset [IsManifold (𝓡∂ 2) ∞ S]
    [T2Space S] {W : Set S} (hW : IsWallCurve (𝓡∂ 2) W) {O : Set S} (hO : IsOpen O)
    (hWO : W ⊆ O) {n : ℕ} {g : Fin n → ℝ → S}
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (g i)) (hper : ∀ i, Periodic (g i) 1)
    {V : Fin n → Set S} (hV : ∀ i, IsOpen (V i)) (hgV : ∀ i t, g i t ∈ V i) :
    ∃ (φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (Ψ : ℝ × S → S), Continuous Ψ ∧ (∀ p, Ψ (0, p) = p) ∧
      (∀ p, Ψ (1, p) = φ p) ∧ (∀ u, ∀ p ∉ O, Ψ (u, p) = p) ∧ (∀ u, ∀ p ∈ O, Ψ (u, p) ∈ O) ∧
      (∀ o : Manifold.Orientation (𝓡∂ 2) S, o.Preserves o φ) ∧
      Manifold.IsSmoothlyIsotopicRefl φ ∧ (∀ i t, φ (g i t) ∈ V i) ∧
      ∀ i t, φ (g i t) ∈ W → IsTransverseAtB (𝓡∂ 2) W (fun s => φ (g i s)) t := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  choose e he0 he1 heO het hes hesymm _ hwall using fun x : W =>
    hW.exists_openPartialHomeomorph hE x.2 (hO.mem_nhds (hWO x.2))
  set C : Set S := ⋃ i, g i '' Icc (0 : ℝ) 1 with hC
  have hCc : IsCompact C := isCompact_iUnion fun i => isCompact_Icc.image (hg i).continuous
  have hgC : ∀ i t, g i t ∈ C := by
    intro i t
    have hfr : g i (t - ⌊t⌋) = g i t := by
      simpa using (hper i).sub_int_mul_eq (x := t) ⌊t⌋
    exact mem_iUnion.2 ⟨i, t - ⌊t⌋,
      ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩, hfr⟩
  have hopen : ∀ x : W, IsOpen ((e x).symm '' Metric.ball 0 1) := fun x =>
    (e x).symm.isOpen_image_of_subset_source Metric.isOpen_ball (by
      rw [OpenPartialHomeomorph.symm_source, het x]
      exact subset_univ _)
  have hcover : W ∩ C ⊆ ⋃ x : W, (e x).symm '' Metric.ball 0 1 := by
    intro y hy
    refine mem_iUnion.2 ⟨⟨y, hy.1⟩, 0, Metric.mem_ball_self one_pos, ?_⟩
    rw [← he1 ⟨y, hy.1⟩]
    exact (e ⟨y, hy.1⟩).left_inv (he0 ⟨y, hy.1⟩)
  obtain ⟨s, hs⟩ := (hCc.inter_left hW.isClosed).elim_finite_subcover _ hopen hcover
  set V₀ : Set S := Wᶜ ∪ ⋃ x ∈ s, (e x).symm '' Metric.ball 0 1 with hV₀
  have hV₀o : IsOpen V₀ :=
    hW.isClosed.isOpen_compl.union (isOpen_biUnion fun x _ => hopen x)
  have hgV₀ : ∀ i t, g i t ∈ V₀ := by
    intro i t
    by_cases h : g i t ∈ W
    · exact Or.inr (hs ⟨h, hgC i t⟩)
    · exact Or.inl h
  obtain ⟨φ, Ψ, hΨ, hΨ0, hΨ1, hΨf, hΨO, hφV, hφtr, hφo, hφi⟩ :=
    exists_diffeomorph_isTransverseAtB_chain hW.isClosed het hes hesymm hwall hg hper
      (V := fun i => V i ∩ V₀) (fun i => (hV i).inter hV₀o) (fun i t => ⟨hgV i t, hgV₀ i t⟩) s
  refine ⟨φ, Ψ, hΨ, hΨ0, hΨ1, fun u p hp => hΨf u p fun x hx => hp (heO x hx),
    hΨO O heO, hφo, hφi,
    fun i t => (hφV i t).1, fun i t htW => ?_⟩
  rcases (hφV i t).2 with hnW | hU
  · exact absurd htW hnW
  · exact hφtr i t htW
      ((biUnion_mono (subset_refl _) fun x _ => image_mono Metric.ball_subset_closedBall) hU)

/-- **Closed curves are carried to curves transverse to a wall curve.**  Let `W` be a wall curve
of a Hausdorff surface and let the smooth closed curves `g i` of period `1` lie in the open sets
`V i`.  A diffeomorphism `φ` of the surface, the end of a continuous family of maps `Ψ (u, ·)`
starting at the identity, carries them to curves which lie in the sets `V i` and cross `W`
transversally; it preserves every orientation and is smoothly isotopic to the identity.  A constant
curve is allowed: a point of the open set `V i`, which then stays in `V i` and off `W`. -/
theorem IsWallCurve.exists_diffeomorph_isTransverseAtB [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
    {W : Set S} (hW : IsWallCurve (𝓡∂ 2) W) {n : ℕ} {g : Fin n → ℝ → S}
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (g i)) (hper : ∀ i, Periodic (g i) 1)
    {V : Fin n → Set S} (hV : ∀ i, IsOpen (V i)) (hgV : ∀ i t, g i t ∈ V i) :
    ∃ (φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (Ψ : ℝ × S → S), Continuous Ψ ∧ (∀ p, Ψ (0, p) = p) ∧
      (∀ p, Ψ (1, p) = φ p) ∧ (∀ o : Manifold.Orientation (𝓡∂ 2) S, o.Preserves o φ) ∧
      Manifold.IsSmoothlyIsotopicRefl φ ∧ (∀ i t, φ (g i t) ∈ V i) ∧
      ∀ i t, φ (g i t) ∈ W → IsTransverseAtB (𝓡∂ 2) W (fun s => φ (g i s)) t := by
  obtain ⟨φ, Ψ, hΨ, hΨ0, hΨ1, -, -, h⟩ :=
    hW.exists_diffeomorph_isTransverseAtB_of_subset isOpen_univ (subset_univ W) hg hper hV hgV
  exact ⟨φ, Ψ, hΨ, hΨ0, hΨ1, h⟩

/-- **A curve system is homotopic to one transverse to a wall curve.**  Let `W` be a wall curve
of a Hausdorff surface.  Every curve system is carried by a diffeomorphism of the surface to a
curve system all of whose curves cross `W` transversally, each curve being freely homotopic to
the curve it comes from. -/
theorem IsWallCurve.exists_isCurveSystem_isTransverseAtB [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
    {W : Set S} (hW : IsWallCurve (𝓡∂ 2) W) {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : Surface.IsCurveSystem γ) :
    ∃ γ' : Fin n → ℝ → S, Surface.IsCurveSystem γ' ∧
      (∀ i t, γ' i t ∈ W → IsTransverseAtB (𝓡∂ 2) W (γ' i) t) ∧
      ∀ i, Surface.LoopHomotopic (γ i) (γ' i) := by
  obtain ⟨φ, Ψ, hΨ, hΨ0, hΨ1, -, -, -, hφtr⟩ :=
    hW.exists_diffeomorph_isTransverseAtB hγ.contMDiff hγ.periodic
      (V := fun _ => univ) (fun _ => isOpen_univ) fun _ _ => mem_univ _
  refine ⟨fun i t => φ (γ i t), ⟨fun i => φ.contMDiff.comp (hγ.contMDiff i),
    fun i t => congrArg φ (hγ.periodic i t), fun i t => ?_,
    fun i j t t' h => hγ.eq_imp i j t t' (φ.injective h), fun i t => ?_⟩, hφtr,
    fun i => ⟨fun z => Ψ (z.1, γ i z.2), ?_, fun t => hΨ0 _, fun t => hΨ1 _, fun u t => ?_⟩⟩
  · have hφd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ (γ i t) :=
      φ.contMDiff.mdifferentiableAt (by simp)
    have hφsd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ.symm (φ (γ i t)) :=
      φ.symm.contMDiff.mdifferentiableAt (by simp)
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t :=
      (hγ.contMDiff i).mdifferentiableAt (by simp)
    have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => φ (γ i t)) t =
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (γ i t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t) :=
      mfderiv_comp t hφd hγd
    have hinj := Skein.injective_mfderiv_of_leftInverse hφd hφsd φ.symm_apply_apply
    intro h0
    rw [hcomp] at h0
    refine hγ.mfderiv_ne_zero i t (ContinuousLinearMap.ext fun v => hinj ?_)
    have h1 := DFunLike.congr_fun h0 v
    rw [ContinuousLinearMap.comp_apply] at h1
    rw [h1]
    simp
  · show (𝓡∂ 2).IsInteriorPoint (φ.toHomeomorph (γ i t))
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
      SurfaceDiagram.isBoundaryPoint_homeomorph_iff,
      ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact hγ.isInteriorPoint i t
  · exact hΨ.comp (continuous_fst.prodMk ((hγ.contMDiff i).continuous.comp continuous_snd))
  · show Ψ (u, γ i (t + 1)) = Ψ (u, γ i t)
    rw [hγ.periodic i t]

end Skein

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] {F E : Type*}
  {lam : Surface.IdealTriangulation S F E}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- On a surface without boundary, a curve which crosses the union of the interior edges of an
ideal triangulation transversally crosses each edge transversally: the other edges are closed
and disjoint from the edge. -/
theorem isEdgeTransverse_of_isTransverseAtB_iUnion [Finite E] {γ : ℝ → S}
    (htr : ∀ t, γ t ∈ ⋃ e : {e : E // ¬ lam.IsBoundaryEdge e}, lam.edgeSet e.1 →
      Skein.IsTransverseAtB (𝓡∂ 2)
        (⋃ e : {e : E // ¬ lam.IsBoundaryEdge e}, lam.edgeSet e.1) γ t) :
    lam.IsEdgeTransverse γ := by
  intro t e hte
  have hnb : ¬ lam.IsBoundaryEdge e := fun hb => by
    have h1 : γ t ∈ (𝓡∂ 2).boundary S := edgeSet_subset_boundary hb hte
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h1
    exact h1
  have hW : γ t ∈ ⋃ e : {e : E // ¬ lam.IsBoundaryEdge e}, lam.edgeSet e.1 :=
    mem_iUnion.2 ⟨⟨e, hnb⟩, hte⟩
  obtain ⟨U, hU, φ, hφ, hWU, d, hd, hder⟩ := htr t hW
  set Z : Set S := ⋃ e' : {e' : E // e' ≠ e}, lam.edgeSet e'.1 with hZ
  have hZc : IsClosed Z := isClosed_iUnion_of_finite fun e' => lam.isClosed_edgeSet e'.1
  have hnZ : γ t ∉ Z := fun hz => by
    obtain ⟨e', he'⟩ := mem_iUnion.1 hz
    exact Set.disjoint_left.1 (lam.edgeSet_disjoint e'.2) he' hte
  refine ⟨U ∩ Zᶜ, Filter.inter_mem hU (hZc.isOpen_compl.mem_nhds hnZ), φ,
    hφ.mono inter_subset_left, ?_, d, hd, hder⟩
  ext y
  constructor
  · rintro ⟨hye, hyU, hyZ⟩
    have h1 : y ∈ {z ∈ U | φ z = 0} := hWU ▸ ⟨mem_iUnion.2 ⟨⟨e, hnb⟩, hye⟩, hyU⟩
    exact ⟨⟨hyU, hyZ⟩, h1.2⟩
  · rintro ⟨⟨hyU, hyZ⟩, hy0⟩
    have h1 : y ∈ (⋃ e : {e : E // ¬ lam.IsBoundaryEdge e}, lam.edgeSet e.1) ∩ U :=
      hWU ▸ (⟨hyU, hy0⟩ : y ∈ {z ∈ U | φ z = 0})
    obtain ⟨e', he'⟩ := mem_iUnion.1 h1.1
    by_cases hee : e'.1 = e
    · exact ⟨hee ▸ he', hyU, hyZ⟩
    · exact absurd (mem_iUnion.2 ⟨⟨e'.1, hee⟩, he'⟩) hyZ

/-- **Transversality to the edges by an isotopy.**  On a Hausdorff surface without boundary with
a smooth ideal triangulation, let the smooth closed curves `g i` of period `1` lie in the open
sets `V i`.  A diffeomorphism `φ` of the surface which preserves every orientation and is
smoothly isotopic to the identity carries them to curves which lie in the sets `V i` and cross
the edges transversally.  A constant curve is allowed: a point of the open set `V i`, which then
stays in `V i` and off the edges. -/
theorem exists_diffeomorph_isEdgeTransverse [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {n : ℕ} {g : Fin n → ℝ → S}
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (g i)) (hper : ∀ i, Function.Periodic (g i) 1)
    {V : Fin n → Set S} (hV : ∀ i, IsOpen (V i)) (hgV : ∀ i t, g i t ∈ V i) :
    ∃ φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S, (∀ o' : Manifold.Orientation (𝓡∂ 2) S, o'.Preserves o' φ) ∧
      Manifold.IsSmoothlyIsotopicRefl φ ∧ (∀ i t, φ (g i t) ∈ V i) ∧
      ∀ i, lam.IsEdgeTransverse fun s => φ (g i s) := by
  have := lam.finite_edges
  obtain ⟨φ, -, -, -, -, hφo, hφi, hφV, hφtr⟩ :=
    h.isWallCurve_iUnion_interiorEdges.exists_diffeomorph_isTransverseAtB hg hper hV hgV
  exact ⟨φ, hφo, hφi, hφV, fun i => isEdgeTransverse_of_isTransverseAtB_iUnion (hφtr i)⟩

/-- **Transversality to the edges.**  On a surface without boundary with a smooth ideal
triangulation every curve system can be moved to a curve system all of whose curves cross the
edges transversally, each curve staying in its free homotopy class: the edges are interior
edges, their union is a wall curve, and a curve which crosses the union transversally crosses
each edge transversally. -/
theorem exists_isEdgeTransverse_loopHomotopic [T2Space S]
    {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {n : ℕ} {γ : Fin n → ℝ → S} (hγ : Surface.IsCurveSystem γ) :
    ∃ γ' : Fin n → ℝ → S, Surface.IsCurveSystem γ' ∧ (∀ i, lam.IsEdgeTransverse (γ' i)) ∧
      ∀ i, Surface.LoopHomotopic (γ i) (γ' i) := by
  have := lam.finite_edges
  obtain ⟨γ', hγ', htr, hH⟩ :=
    h.isWallCurve_iUnion_interiorEdges.exists_isCurveSystem_isTransverseAtB hγ
  exact ⟨γ', hγ', fun i => isEdgeTransverse_of_isTransverseAtB_iUnion (htr i), hH⟩

end Surface.IdealTriangulation
