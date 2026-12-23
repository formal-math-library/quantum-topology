/-
A topological disc of a piecewise-linear surface becomes piecewise linear near its centre.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.CommonDisc

/-!
# A disc is moved near its centre onto a piecewise-linear one

In an oriented piecewise-linear surface a topological disc is moved near its centre, by a family of
moves in a given neighbourhood of the centre, so that a smaller square in it becomes a
piecewise-linear disc.

## Main results

* `Links5.StringNet.exists_isEmbeddedSquare_homothety`: small topological discs.
* `Links5.StringNet.exists_isMoveFamily_disc`: the moves.
-/

open Set Filter Topology Function
open scoped Manifold

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation IsEmbeddedDisc unitSquare openUnitSquare)
open BordismPresentation.StringNets (squareCentre squareCentre_mem squareCentre_mem_interior
  isPiece_unitSquare interior_unitSquare openUnitSquare_subset isOpen_openUnitSquare)
open Canon.StringNet (IsEmbeddedSquare IsMoveFamily chartTransfer chartTransfer_apply)

universe s

section Square

variable {S : Type s} [TopologicalSpace S] {o : Canon.SurfaceOrientation S} {U : Set S} {h : ℂ → S}

/-- A topological disc after a positive injection of the square into itself. -/
theorem isEmbeddedSquare_comp (hh : IsEmbeddedSquare o U h) {f : ℂ → ℂ} (hc : Continuous f)
    (hi : Injective f) (hf : MapsTo f unitSquare unitSquare)
    (hf' : MapsTo f openUnitSquare openUnitSquare)
    (hp : ∀ z, Canon.IsPlaneOrientationPreservingAt f z) : IsEmbeddedSquare o U (h ∘ f) :=
  ⟨hh.isEmbedding_comp hc.continuousOn hi.injOn hf, hh.mapsTo.comp hf, fun z hz =>
    Canon.SurfaceOrientation.IsPositiveAt.comp (hh.positive _ (hf' hz)) (hp z) hc.continuousAt
      (isOpen_openUnitSquare.mem_nhds (hf' hz)) (hh.continuousOn.mono openUnitSquare_subset)
      (hh.injOn.mono openUnitSquare_subset)⟩

/-- **A topological disc shrunk towards its centre** lies near the image of the centre. -/
theorem exists_isEmbeddedSquare_homothety (hh : IsEmbeddedSquare o U h) {O : Set S}
    (hO : O ∈ 𝓝 (h squareCentre)) :
    ∃ r ∈ Ioo (0 : ℝ) 1,
      IsEmbeddedSquare o (O ∩ U) fun z => h (squareCentre + r • (z - squareCentre)) := by
  have hm := openUnitSquare_subset squareCentre_mem
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hh.continuousOn _ hm hO)
  obtain ⟨r, hr0, hr⟩ := exists_between (lt_min hδ one_pos)
  rw [lt_min_iff] at hr
  let f : ℂ → ℂ := fun z => squareCentre + r • (z - squareCentre)
  have hfs : MapsTo f unitSquare unitSquare := fun z hz =>
    isPiece_unitSquare.convex.add_smul_sub_mem hm hz ⟨hr0.le, hr.2.le⟩
  have hs : IsEmbeddedSquare o U (h ∘ f) := by
    refine isEmbeddedSquare_comp hh (by fun_prop) (fun z w e => by simpa [f, hr0.ne'] using e) hfs
      (fun z hz => ?_) fun z => ?_
    · rw [← interior_unitSquare] at hz ⊢
      exact isPiece_unitSquare.convex.interior.add_smul_sub_mem squareCentre_mem_interior hz
        ⟨hr0.le, hr.2.le⟩
    · refine (Canon.isPlaneOrientationPreservingAt_affine (a := r) (by exact_mod_cast hr0.ne')
        (squareCentre - r * squareCentre) z).congr (Eventually.of_forall fun w => ?_)
      simp only [f, Complex.real_smul]
      ring
  refine ⟨r, ⟨hr0, hr.2⟩, hs.isEmbedding, fun z hz => ⟨hball ⟨?_, hfs hz⟩, hs.mapsTo hz⟩,
    hs.positive⟩
  have hn : ‖z - squareCentre‖ ≤ 1 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : |(z - squareCentre).re| ≤ 1 / 2 := abs_le.2
      ⟨by simp [squareCentre]; linarith [hz.1.1], by simp [squareCentre]; linarith [hz.1.2]⟩
    have h2 : |(z - squareCentre).im| ≤ 1 / 2 := abs_le.2
      ⟨by simp [squareCentre]; linarith [hz.2.1], by simp [squareCentre]; linarith [hz.2.2]⟩
    linarith
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le]
  nlinarith

end Square

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

/-- In a positive plane of the surface the square is moved onto a piecewise-linear disc. -/
theorem exists_isMoveFamily_plane {P : ℂ → S} (hP : IsOpenEmbedding P)
    (hpos : ∀ z, (topOrientation σ).IsPositiveAt P z) (hPU : range P ⊆ U) :
    ∃ (H : ℝ → S → S) (g : ℂ → S), IsMoveFamily (topOrientation σ) U ∅ H ∧
      (∀ t, ∀ x ∉ range P, H t x = x) ∧ IsEmbeddedDisc σ (range P) g ∧
      ∀ z ∈ unitSquare, H 1 (P z) = g z := by
  have := σ.t2Space
  obtain ⟨τ, g, hτ, hg, hτg⟩ := exists_isPlaneMotion_disc hP hpos
  have hQt := hP.toOpenPartialHomeomorph_target P
  refine ⟨fun t => chartTransfer (hP.toOpenPartialHomeomorph P) (τ (projIcc 0 1 zero_le_one t)), g,
    isMoveFamily_of_isPlaneMotion rfl hpos (hQt ▸ hPU) hτ, fun t x hx => if_neg (hQt ▸ hx), hg,
    fun z hz => ?_⟩
  rw [← hτg z hz]
  exact (chartTransfer_apply _ (mem_univ z)).trans (by rw [projIcc_right]; rfl)

/-- **A topological disc is moved near its centre onto a piecewise-linear one.** -/
theorem exists_isMoveFamily_disc (hU : IsOpen U) {h : ℂ → S}
    (hh : IsEmbeddedSquare (topOrientation σ) U h) {O : Set S} (hO : O ∈ 𝓝 (h squareCentre)) :
    ∃ (H : ℝ → S → S) (g : ℂ → S), ∃ r ∈ Ioo (0 : ℝ) 1,
      IsMoveFamily (topOrientation σ) U ∅ H ∧ (∀ t, ∀ x ∉ O, H t x = x) ∧
      IsEmbeddedDisc σ (O ∩ U) g ∧
      ∀ z ∈ unitSquare, H 1 (h (squareCentre + r • (z - squareCentre))) = g z := by
  obtain ⟨r, hr, hs⟩ := exists_isEmbeddedSquare_homothety hh (interior_mem_nhds.2 hO)
  obtain ⟨P, hP, hPh, hPU, hpos⟩ := exists_isOpenEmbedding_isPositiveAt
    (isOpen_interior.inter hU) hs
  obtain ⟨H, g, hH, hf, hg, hHg⟩ := exists_isMoveFamily_plane hP hpos
    (hPU.trans inter_subset_right)
  refine ⟨H, g, r, hr, hH, fun t x hx => hf t x fun hm => hx (interior_subset (hPU hm).1),
    hg.mono (hPU.trans (inter_subset_inter_left _ interior_subset)), fun z hz => ?_⟩
  rw [← hHg z hz, hPh hz]

end Links5.StringNet

end
