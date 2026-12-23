/-
An isotopy of the surface which fixes the boundary carries the collared framings of the curve
systems in the section.
-/
import Canon.Lemmas.Skein.RelFibred.ArcTrack
import Canon.Lemmas.Skein.RelFibred.ZoneSeparation
import Canon.Lemmas.Skein.RelFibred.ZoneCompact
import Canon.Lemmas.Skein.RelFibred.LinkGerm
import Canon.Lemmas.Skein.RelFibred.ClosingGlue
import Canon.Lemmas.Skein.Relative.CurveCarry
import Canon.Lemmas.SurfaceDiagram.Image
import Canon.Lemmas.Surface.SmoothRelMulticurve

/-!
# Isotopies of the surface and collared framings in the section

Let `p : W → F` be a smooth map of a three-manifold to a surface with a smooth section `s`, and
let framed points be in standard position at the half-plane charts `χ i` of the surface.  Let
`(b, a)` parametrise a relative framed link whose rectangles are collared at the charts, whose
centre lines lie in the section, and which is clean over the zone of the charts.  Let `Φ` be an
isotopy of the surface which fixes the boundary points, and suppose that near the charts the
time-one images of the shadows of the centre lines are again the axes of the charts.

This file shows that the link is isotopic, by an isotopy of bands, to a collared link whose
centre lines are the images under `s ∘ Φ₁` of the shadows of the original centre lines
(`Skein.RelFibred.exists_diffeomorph_of_isotopy`).  The isotopy `Φ` does not fix a neighbourhood
of the boundary: the arcs may turn and stretch at their ends.  So the centre lines are not
moved by `s ∘ Φ_u ∘ p` itself but by the family of curves which near the two ends of every arc
is straightened (`Skein.RelFibred.arcTrack`) and does not move at all, and which is followed by
an ambient isotopy fixing the collars (`Skein.exists_diffeomorph_of_curves`).

## Main results

* `Skein.RelFibred.IsStandardEnds.exists_tracks`: uniform depths, widths and speeds for the
  tracks of the axes of all charts.
* `Skein.RelFibred.exists_diffeomorph_of_isotopy`: the theorem described above.
* `Skein.RelFibred.exists_diffeomorph_of_smoothIsotopicRelBoundary`: two clean collared
  framings in the section whose shadows are isotopic relative to the boundary: the first is
  isotopic to a collared framing with the centre lines of the second.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {F : Type*} [TopologicalSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]
  {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ : ℝ} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-! ### The axes of the charts and the centre lines -/

omit [IsManifold I ∞ W] [T2Space W] [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- **The axes of the charts are parts of the arcs.**  In a relative band germ with collars of
size `δ` at charts of framed points in standard position, every point of the axis of a chart at
a depth `d ≤ δ` is the shadow of the point of parameter `d` or `1 - d` of the centre line of a
rectangle. -/
theorem IsRelBandGerm.exists_proj_eq_symm_halfPoint (hba : IsRelBandGerm I s χ δ b a)
    (hps : ∀ y, p (s y) = y) (hst : IsStandardEnds s ξ χ) (i : Fin k) {d : ℝ}
    (hd : d ∈ Icc 0 δ) :
    ∃ j, ∃ σ ∈ Icc (0 : ℝ) 1, (σ = d ∨ σ = 1 - d) ∧
      p (a j (σ, 0)) = (χ i).symm (halfPoint d 0) := by
  obtain ⟨hδ, hδ2, hc⟩ := hba.isCollared
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h00 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨j, hj⟩ := hba.surjective i
  obtain ⟨i₀, i₁, hc⟩ := hc j
  rcases hj with hj | hj
  · have e : (χ i).symm (halfPoint 0 0) = (χ i₀).symm (halfPoint 0 0) := by
      have h1 := congrArg p (hj.symm.trans (hc 0 h00 0 h0).1)
      rw [proj_collarBand hps, proj_collarBand hps] at h1
      simpa using h1
    obtain ⟨rfl, -, -⟩ := hst.eq_of_symm_halfPoint_eq h01 (by norm_num) h01 (by norm_num) e
    refine ⟨j, d, ⟨hd.1, by linarith [hd.2]⟩, Or.inl rfl, ?_⟩
    rw [(hc d hd 0 h0).1, proj_collarBand hps]
    simp
  · have e : (χ i).symm (halfPoint 0 0) = (χ i₁).symm (halfPoint 0 0) := by
      have h2 := (hc 0 h00 0 h0).2
      rw [sub_zero] at h2
      have h1 := congrArg p (hj.symm.trans h2)
      rw [proj_collarBand hps, proj_collarBand hps] at h1
      exact h1
    obtain ⟨rfl, -, -⟩ := hst.eq_of_symm_halfPoint_eq h01 (by norm_num) h01 (by norm_num) e
    refine ⟨j, 1 - d, ⟨by linarith [hd.2], by linarith [hd.1]⟩, Or.inr rfl, ?_⟩
    rw [(hc d hd 0 h0).2, proj_collarBand hps]

omit [IsManifold I ∞ W] [T2Space W] [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- **Over the zone a clean system lies on the axes.**  If the shadow of a point of a centre
line of a clean system has the coordinates `(X, Y)`, `0 ≤ X ≤ δ` and `|Y| ≤ 1`, in a chart of
framed points in standard position, then `Y = 0`. -/
theorem IsClean.eq_zero (hclean : IsClean p s χ δ b a) (hps : ∀ y, p (s y) = y)
    (hst : IsStandardEnds s ξ χ) (hδ1 : δ ≤ 1) {x : W} (hx : x ∈ relCoreSet b a) {i : Fin k}
    {X Y : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ δ) (hY : |Y| ≤ 1)
    (he : p x = (χ i).symm (halfPoint X Y)) : Y = 0 := by
  obtain ⟨y, σ, hσ, rfl⟩ := mem_relCoreSet_iff.1 hx
  obtain ⟨i', τ', hτ', e⟩ := hclean y σ hσ (by
    rw [he]
    exact symm_halfPoint_mem_zone i hX0 hX hY)
  rw [e, proj_collarBand hps] at he
  obtain ⟨-, -, h2⟩ := hst.eq_of_symm_halfPoint_eq ⟨hτ'.1, hτ'.2.trans hδ1⟩ (by norm_num)
    ⟨hX0, hX.trans hδ1⟩ (hY.trans (by norm_num)) he
  exact h2.symm

omit [IsManifold I ∞ W] [T2Space W] [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- **The shadows of centre lines in the section are immersed**, and so are their images under
a diffeomorphism of the surface: the section is an immersion. -/
theorem IsRelBandGerm.injective_mfderiv_proj (hba : IsRelBandGerm I s χ δ b a)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hsec : ∀ x ∈ relCoreSet b a, s (p x) = x)
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) {x : Fin (n + m)} {σ : ℝ} (hσ : window (relPer n m) x ∈ 𝓝 σ) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => φ (p (relGerm b a x (t, 0)))) σ) := by
  -- the centre line is immersed
  have hg : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun t => relGerm b a x (t, 0)) σ :=
    (hba.eventually_contMDiffAt_core hσ).self_of_nhds
  have hginj : Function.Injective (mfderiv 𝓘(ℝ, ℝ) I (fun t => relGerm b a x (t, 0)) σ) := by
    have h2d : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (relGerm b a x) (σ, 0) :=
      (hba.eventually_contMDiffAt_relGerm hσ).self_of_nhds.mdifferentiableAt (by simp)
    have hι : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => ((t, 0) : ℝ × ℝ) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    have h1 : mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => relGerm b a x (t, 0)) σ =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (relGerm b a x) (σ, 0)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((t, 0) : ℝ × ℝ)) σ) :=
      mfderiv_comp σ h2d (hι.mdifferentiableAt (by simp))
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((t, 0) : ℝ × ℝ)) σ =
        (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ) := by
      rw [mfderiv_eq_fderiv]
      exact ((hasFDerivAt_id σ).prodMk (hasFDerivAt_const (0 : ℝ) σ)).fderiv
    rw [h1, h2]
    refine (hba.injective_mfderiv_relGerm hσ).comp ?_
    intro v w hvw
    exact congrArg Prod.fst hvw
  -- the shadow is immersed
  have hy : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => p (relGerm b a x (t, 0))) σ :=
    (hps.contMDiff_proj.contMDiffAt.comp σ hg).mdifferentiableAt (by simp)
  have hev : (fun t => relGerm b a x (t, 0)) =ᶠ[𝓝 σ] fun t => s (p (relGerm b a x (t, 0))) := by
    filter_upwards [hσ] with t ht
    exact (hsec _ (mem_relCoreSet_iff.2 ⟨x, t, ht, rfl⟩)).symm
  have hchain : mfderiv 𝓘(ℝ, ℝ) I (fun t => s (p (relGerm b a x (t, 0)))) σ =
      (mfderiv (𝓡∂ 2) I s (p (relGerm b a x (σ, 0)))).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => p (relGerm b a x (t, 0))) σ) :=
    mfderiv_comp σ (hps.contMDiff_section.mdifferentiable (by simp) _) hy
  have hyinj : Function.Injective
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => p (relGerm b a x (t, 0))) σ) := by
    rw [hev.mfderiv_eq, hchain] at hginj
    intro v w hvw
    exact hginj (congrArg (mfderiv (𝓡∂ 2) I s (p (relGerm b a x (σ, 0)))) hvw)
  -- the diffeomorphism is an immersion
  have hφd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ (p (relGerm b a x (σ, 0))) :=
    φ.contMDiff.mdifferentiable (by simp) _
  have hφinj := injective_mfderiv_of_leftInverse hφd
    (φ.symm.contMDiff.mdifferentiable (by simp) _) φ.symm_apply_apply
  have hchain2 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => φ (p (relGerm b a x (t, 0)))) σ =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (p (relGerm b a x (σ, 0)))).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => p (relGerm b a x (t, 0))) σ) :=
    mfderiv_comp σ hφd hy
  rw [hchain2]
  exact hφinj.comp hyinj

/-! ### Uniform constants -/

omit [IsManifold I ∞ W] [T2Space W] [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- **Uniform constants for the tracks of the axes.**  Let `Ψ u` be a smooth family of maps of
the surface which fix the boundary points, with a smooth family `Ψi u` of left inverses which
fix the boundary points, and let `δ, δ' > 0`.  There are depths `σ₀ ≤ σ₁ ≤ δ`, a half-width
`ρ ≤ δ'` and a speed `ε > 0` with `ε σ₀ < ρ` such that for every chart `χ i` of the framed
points in standard position: the track of the axis is transverse up to the depth `σ₁` within
the unit square and up to the depth `σ₀` within the square of half-width `ρ`; for `u` in
`[0, 1]` the map `Ψi u` sends the points of the square of half-width `ρ` to points with
coordinates `(x, y)`, `x < σ₁` and `|y| < 1`, of the same chart; and the axis run through at
the speed `ε` stays behind the track between the depths `σ₀ / 3` and `2 σ₀ / 3`. -/
theorem IsStandardEnds.exists_tracks (hst : IsStandardEnds s ξ χ) {Ψ Ψi : ℝ → F → F}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun q : ℝ × F => Ψ q.1 q.2)
    (hΨi : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun q : ℝ × F => Ψi q.1 q.2)
    (hinv : ∀ u y, Ψi u (Ψ u y) = y) (hb : ∀ u, ∀ y ∈ (𝓡∂ 2).boundary F, Ψ u y = y)
    (hbi : ∀ u, ∀ y ∈ (𝓡∂ 2).boundary F, Ψi u y = y) {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') :
    ∃ σ₁ σ₀ ρ ε : ℝ, 0 < σ₀ ∧ σ₀ ≤ σ₁ ∧ σ₁ ≤ δ ∧ ρ ≤ δ' ∧ 0 < ε ∧ ε * σ₀ < ρ ∧
      (∀ i, IsEndTrack (χ i) Ψ σ₁ 1) ∧ (∀ i, IsEndTrack (χ i) Ψ σ₀ ρ) ∧
      (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ X Y : ℝ, 0 ≤ X → X < ρ → |Y| < ρ →
        ∃ x y : ℝ, 0 ≤ x ∧ x < σ₁ ∧ |y| < 1 ∧
          Ψi u ((χ i).symm (halfPoint X Y)) = (χ i).symm (halfPoint x y)) ∧
      ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (σ₀ / 3) (2 * σ₀ / 3),
        ε * σ ≤ (collarTrack (χ i) Ψ (u, σ, 0)).1 := by
  have hfin : ∀ f : Fin k → ℝ, (∀ i, 0 < f i) → ∃ r > 0, ∀ i, r ≤ f i := by
    intro f hf
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
      exact ⟨f i₀, hf i₀, hi₀⟩
  -- the tracks in the unit square
  have h1 : ∀ i, ∃ σ, IsEndTrack (χ i) Ψ σ 1 := fun i =>
    hst.exists_isEndTrack i hΨ hΨi hinv hb hbi one_pos le_rfl
  choose σa hσa using h1
  obtain ⟨r₁, hr₁, hr₁le⟩ := hfin σa fun i => (hσa i).pos
  have hσ₁ : 0 < min r₁ (min δ 1) := lt_min hr₁ (lt_min hδ one_pos)
  have hT1 : ∀ i, IsEndTrack (χ i) Ψ (min r₁ (min δ 1)) 1 := fun i =>
    (hσa i).mono hσ₁ ((min_le_left _ _).trans (hr₁le i))
  -- the inverses keep the small squares near the axes
  have h2 : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ X Y : ℝ, 0 ≤ X → X < ρ →
      |Y| < ρ → ∃ x y : ℝ, 0 ≤ x ∧ x < min r₁ (min δ 1) ∧ x ≤ 1 ∧ |y| < 1 ∧
        Ψi u ((χ i).symm (halfPoint X Y)) = (χ i).symm (halfPoint x y) := fun i =>
    hst.exists_forall_symm_eq i hΨi.continuous hbi hσ₁
  choose ρa hρa hρa1 hsep using h2
  obtain ⟨r₂, hr₂, hr₂le⟩ := hfin ρa hρa
  have hρ : 0 < min r₂ (min δ' 1) := lt_min hr₂ (lt_min hδ' one_pos)
  have hρ1 : min r₂ (min δ' 1) ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  -- the tracks in the small square
  have h3 : ∀ i, ∃ σ, IsEndTrack (χ i) Ψ σ (min r₂ (min δ' 1)) := fun i =>
    hst.exists_isEndTrack i hΨ hΨi hinv hb hbi hρ hρ1
  choose σb hσb using h3
  obtain ⟨r₃, hr₃, hr₃le⟩ := hfin σb fun i => (hσb i).pos
  have hσ₀ : 0 < min r₃ (min r₁ (min δ 1)) := lt_min hr₃ hσ₁
  have hT : ∀ i, IsEndTrack (χ i) Ψ (min r₃ (min r₁ (min δ 1))) (min r₂ (min δ' 1)) := fun i =>
    (hσb i).mono hσ₀ ((min_le_left _ _).trans (hr₃le i))
  -- the speed
  have h4 : ∀ i, ∃ e > 0, ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ σ ∈ Icc (min r₃ (min r₁ (min δ 1)) / 3) (2 * min r₃ (min r₁ (min δ 1)) / 3),
        e ≤ (collarTrack (χ i) Ψ (u, σ, 0)).1 := by
    intro i
    have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ
        Icc (min r₃ (min r₁ (min δ 1)) / 3) (2 * min r₃ (min r₁ (min δ 1)) / 3)) :=
      isCompact_Icc.prod isCompact_Icc
    have hcont : ContinuousOn (fun q : ℝ × ℝ => (collarTrack (χ i) Ψ (q.1, q.2, 0)).1)
        (Icc (0 : ℝ) 1 ×ˢ
          Icc (min r₃ (min r₁ (min δ 1)) / 3) (2 * min r₃ (min r₁ (min δ 1)) / 3)) :=
      continuous_fst.comp_continuousOn ((hT i).contDiffOn.continuousOn.mono fun q hq =>
        ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
          ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩)
    obtain ⟨e, he, hle⟩ := hcomp.exists_forall_le' hcont (a := 0) (fun q hq =>
      (hT i).collarTrack_fst_pos hq.1 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)
    exact ⟨e, he, fun u hu σ hσ => hle (u, σ) ⟨hu, hσ⟩⟩
  choose ea hea hlowa using h4
  obtain ⟨r₄, hr₄, hr₄le⟩ := hfin ea hea
  have hε : 0 < min r₄ (min r₂ (min δ' 1) / 2) := lt_min hr₄ (half_pos hρ)
  have hσ₀1 : min r₃ (min r₁ (min δ 1)) ≤ 1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε1 : min r₄ (min r₂ (min δ' 1) / 2) * min r₃ (min r₁ (min δ 1)) ≤
      min r₄ (min r₂ (min δ' 1) / 2) :=
    mul_le_of_le_one_right hε.le hσ₀1
  refine ⟨min r₁ (min δ 1), min r₃ (min r₁ (min δ 1)), min r₂ (min δ' 1),
    min r₄ (min r₂ (min δ' 1) / 2), hσ₀, min_le_right _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_left _ _), hε,
    ?_, hT1, hT, fun i u hu X Y hX0 hX hY => ?_, fun i u hu σ hσ => ?_⟩
  · have := min_le_right r₄ (min r₂ (min δ' 1) / 2)
    linarith
  · obtain ⟨x, y, hx0, hx, -, hy, e⟩ := hsep i u hu X Y hX0
      (hX.trans_le ((min_le_left _ _).trans (hr₂le i)))
      (hY.trans_le ((min_le_left _ _).trans (hr₂le i)))
    exact ⟨x, y, hx0, hx, hy, e⟩
  · have h5 : min r₄ (min r₂ (min δ' 1) / 2) * σ ≤ min r₄ (min r₂ (min δ' 1) / 2) :=
      mul_le_of_le_one_right hε.le (by linarith [hσ.2])
    exact h5.trans (((min_le_left _ _).trans (hr₄le i)).trans (hlowa i u hu σ hσ))

/-! ### The isotopy -/

/-- **An isotopy of the surface moves a clean collared framing in the section.**  Let `(b, a)`
parametrise a relative framed link over a surface with a section `s`, with framed points in
standard position: the rectangles are collared of size `δ`, the system is clean over the zone
of size `δ`, and the centre lines lie in the section.  Let `Φ` be an isotopy of the surface
which starts at the identity and fixes the boundary points, and suppose that the image under
the time-one map `Φ₁` of the shadows of the centre lines meets the zone of some size `δ' > 0`
only in the axes of the charts.  Then there are a diffeomorphism `Θ` of the manifold and a size
`η` such that `(Θ ∘ b, Θ ∘ a)` parametrises a relative framed link, collared of size `η`, whose
closed centre lines are the curves `s ∘ Φ₁ ∘ p ∘ b i (·, 0)`, whose arcs have the images of the
arcs `s ∘ Φ₁ ∘ p ∘ a j (·, 0)`, and which is joined to the link of `(b, a)` by an isotopy of
bands. -/
theorem exists_diffeomorph_of_isotopy (hE : Module.finrank ℝ E = 3)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (h : IsRelLinkParam I univ ξ b a) (hcol : IsCollared s χ δ a)
    (hclean : IsClean p s χ δ b a) (hsec : ∀ x ∈ relCoreSet b a, s (p x) = x)
    (Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F))
    (hΦ1 : ∀ x, (Φ x).1 = x.1) (hΦ0 : ∀ y, Φ (0, y) = (0, y))
    (hΦb : ∀ t, ∀ y ∈ (𝓡∂ 2).boundary F, Φ (t, y) = (t, y)) {δ' : ℝ} (hδ' : 0 < δ')
    (hstd : ∀ i, ∀ x ∈ relCoreSet b a, ∀ X Y : ℝ, 0 ≤ X → X ≤ δ' → |Y| ≤ 1 →
      (Φ (1, p x)).2 = (χ i).symm (halfPoint X Y) → Y = 0) :
    ∃ (Θ : W ≃ₘ⟮I, I⟯ W) (η : ℝ),
      IsRelLinkParam I univ ξ (fun i q => Θ (b i q)) (fun j q => Θ (a j q)) ∧
      IsCollared s χ η (fun j q => Θ (a j q)) ∧
      (∀ i θ, Θ (b i (θ, 0)) = s (Φ (1, p (b i (θ, 0)))).2) ∧
      (∀ j, (fun σ => Θ (a j (σ, 0))) '' Icc 0 1 =
        (fun σ => s (Φ (1, p (a j (σ, 0)))).2) '' Icc 0 1) ∧
      Directed.RelBandIsotopic I univ ξ (bandSet b ∪ arcSet a)
        (bandSet (fun i q => Θ (b i q)) ∪ arcSet fun j q => Θ (a j q)) := by
  classical
  have hba := h.isRelBandGerm hst hcol
  obtain ⟨hδ, hδ2, hcoll⟩ := hcol
  have hpc : Continuous p := hps.contMDiff_proj.continuous
  have hsc : Continuous s := hps.contMDiff_section.continuous
  have h0m : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the time maps of the isotopy
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : ℝ → F → F, Ψ = fun u y => (Φ (u, y)).2 := ⟨_, rfl⟩
  obtain ⟨Ψi, hΨidef⟩ : ∃ Ψi : ℝ → F → F, Ψi = fun u y => (Φ.symm (u, y)).2 := ⟨_, rfl⟩
  have hΨapp : ∀ u y, Ψ u y = (Φ (u, y)).2 := fun u y => by rw [hΨdef]
  have hΨs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun q : ℝ × F => Ψ q.1 q.2 := by
    rw [hΨdef]
    exact contMDiff_snd.comp Φ.contMDiff
  have hΨis : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun q : ℝ × F => Ψi q.1 q.2 := by
    rw [hΨidef]
    exact contMDiff_snd.comp Φ.symm.contMDiff
  have hΦeq : ∀ u y, Φ (u, y) = (u, Ψ u y) := fun u y =>
    Prod.ext (hΦ1 (u, y)) (hΨapp u y).symm
  have hinv : ∀ u y, Ψi u (Ψ u y) = y := fun u y => by
    rw [hΨidef]
    simp only
    rw [← hΦeq, Φ.symm_apply_apply]
  have hΨinj : ∀ u y y', Ψ u y = Ψ u y' → y = y' := fun u y y' e => by
    rw [← hinv u y, e, hinv]
  have hΨ0 : ∀ y, Ψ 0 y = y := fun y => by rw [hΨapp, hΦ0]
  have hb : ∀ u, ∀ y ∈ (𝓡∂ 2).boundary F, Ψ u y = y := fun u y hy => by
    rw [hΨapp, hΦb u y hy]
  have hbi : ∀ u, ∀ y ∈ (𝓡∂ 2).boundary F, Ψi u y = y := fun u y hy => by
    rw [hΨidef]
    simp only
    rw [← hΦb u y hy, Φ.symm_apply_apply]
  have hΨφ : ∀ u, ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, ∀ y, φ y = Ψ u y := fun u =>
    ⟨timeDiffeo Φ hΦ1 u, fun y => (hΨapp u y).symm⟩
  have hΨint : ∀ u y, (𝓡∂ 2).IsInteriorPoint y → (𝓡∂ 2).IsInteriorPoint (Ψ u y) := by
    intro u y hy
    obtain ⟨φ, hφ⟩ := hΨφ u
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hy ⊢
    rw [← hφ]
    exact fun hcon => hy ((isBoundaryPoint_homeomorph_iff φ.toHomeomorph y).1 hcon)
  -- the centre lines
  have hpinj : ∀ x ∈ relCoreSet b a, ∀ x' ∈ relCoreSet b a, p x = p x' → x = x' :=
    fun x hx x' hx' e => by rw [← hsec x hx, e, hsec x' hx']
  have hcoreb : ∀ i σ, b i (σ, 0) ∈ relCoreSet b a := fun i σ => Or.inl ⟨i, σ, rfl⟩
  have hcorea : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, a j (σ, 0) ∈ relCoreSet b a := fun j σ hσ =>
    Or.inr ⟨j, σ, hσ.1, hσ.2, rfl⟩
  -- the time function
  obtain ⟨c₀, hc₀, -, hc₀id, hc₀b⟩ :=
    SmoothReparam.exists_clamp (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ → ℝ, τ = fun u => 1 / 2 + c₀ (u - 1 / 2) := ⟨_, rfl⟩
  have hτs : ContDiff ℝ ∞ τ := by
    rw [hτdef]
    exact contDiff_const.add (hc₀.comp (contDiff_id.sub contDiff_const))
  have hτm : ∀ u, τ u ∈ Ioo (-1 : ℝ) 2 := fun u => by
    have h1 := abs_lt.1 (hc₀b (u - 1 / 2))
    rw [hτdef]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hτ01 : ∀ u ∈ Icc (0 : ℝ) 1, τ u = u := fun u hu => by
    rw [hτdef]
    simp only
    rw [hc₀id _ (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)]
    ring
  -- the constants
  obtain ⟨σ₁, σ₀, ρ, ε, hσ₀, hσ₀₁, hσ₁δ, hρδ', hε, hερ, hT1, hT, hsep, hlow⟩ :=
    hst.exists_tracks hΨs hΨis hinv hb hbi hδ hδ'
  have hσ₀δ : σ₀ ≤ δ := hσ₀₁.trans hσ₁δ
  -- the ends of the arcs
  choose i₀ i₁ hi using hcoll
  have hstart : ∀ j, ∀ σ ∈ Icc 0 δ, p (a j (σ, 0)) = (χ (i₀ j)).symm (halfPoint σ 0) :=
    fun j σ hσ => by
      rw [(hi j σ hσ 0 h0m).1, proj_collarBand hps.proj_section]
      simp
  have hend : ∀ j, ∀ σ ∈ Icc 0 δ, p (a j (1 - σ, 0)) = (χ (i₁ j)).symm (halfPoint σ 0) :=
    fun j σ hσ => by
      rw [(hi j σ hσ 0 h0m).2, proj_collarBand hps.proj_section]
  have hat : ∀ j, IsArcTrack (χ (i₀ j)) (χ (i₁ j)) Ψ τ σ₀ ρ ε (fun σ => p (a j (σ, 0))) :=
    fun j =>
      { track₀ := hT _
        track₁ := hT _
        lt_half := by linarith
        contDiff_time := hτs
        time_mem := hτm
        time_eq := hτ01
        eps_pos := hε
        eps_lt := hερ
        low₀ := hlow _
        low₁ := hlow _
        apply_start := fun σ hσ => hstart j σ ⟨hσ.1, hσ.2.trans hσ₀δ⟩
        apply_end := fun σ hσ => hend j σ ⟨hσ.1, hσ.2.trans hσ₀δ⟩ }
  -- the family of the shadows
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → Fin (n + m) → ℝ → F, G = fun u => Fin.addCases
      (fun i σ => Ψ (τ u) (p (b i (σ, 0))))
      (fun j σ => arcTrack (χ (i₀ j)) (χ (i₁ j)) Ψ τ σ₀ ε (fun t => p (a j (t, 0))) u σ) :=
    ⟨_, rfl⟩
  have hGl : ∀ u i, G u (Fin.castAdd m i) = fun σ => Ψ (τ u) (p (b i (σ, 0))) := fun u i => by
    rw [hGdef]
    simp
  have hGr : ∀ u j, G u (Fin.natAdd n j) =
      arcTrack (χ (i₀ j)) (χ (i₁ j)) Ψ τ σ₀ ε (fun t => p (a j (t, 0))) u := fun u j => by
    rw [hGdef]
    simp
  obtain ⟨S, hSdef⟩ : ∃ S : Fin (n + m) → Set ℝ, S = Fin.addCases
      (fun _ : Fin n => Icc (0 : ℝ) 1) (fun _ : Fin m => Icc (σ₀ / 3) (1 - σ₀ / 3)) := ⟨_, rfl⟩
  obtain ⟨O, hOdef⟩ : ∃ O : Fin (n + m) → Set ℝ, O = Fin.addCases
      (fun _ : Fin n => univ) (fun _ : Fin m => Ioo (0 : ℝ) 1) := ⟨_, rfl⟩
  have hSl : ∀ i, S (Fin.castAdd m i) = Icc 0 1 := fun i => by
    rw [hSdef]
    simp
  have hSr : ∀ j, S (Fin.natAdd n j) = Icc (σ₀ / 3) (1 - σ₀ / 3) := fun j => by
    rw [hSdef]
    simp
  have hOl : ∀ i, O (Fin.castAdd m i) = univ := fun i => by
    rw [hOdef]
    simp
  have hOr : ∀ j, O (Fin.natAdd n j) = Ioo 0 1 := fun j => by
    rw [hOdef]
    simp
  -- the shadows of the parts of the centre lines which follow the isotopy
  obtain ⟨Km, hKmdef⟩ : ∃ Km : Set F, Km = (⋃ i, (fun σ => p (b i (σ, 0))) '' Icc (0 : ℝ) 1) ∪
      ⋃ j, (fun σ => p (a j (σ, 0))) '' Icc σ₀ (1 - σ₀) := ⟨_, rfl⟩
  have hKmc : IsCompact Km := by
    rw [hKmdef]
    refine (isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn ?_).union
      (isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn ?_)
    · exact (hpc.comp ((hba.isBandGerm.1 i).continuous.comp (by fun_prop))).continuousOn
    · exact hpc.comp_continuousOn ((hba.contMDiffOn j).continuousOn.comp (by fun_prop)
        fun σ hσ => ⟨⟨hσ₀.le.trans hσ.1, by linarith [hσ.2]⟩, h0m⟩)
  have hKmint : ∀ y ∈ Km, (𝓡∂ 2).IsInteriorPoint y := by
    intro y hy
    rw [hKmdef] at hy
    rcases hy with hy | hy
    · obtain ⟨i, hi'⟩ := mem_iUnion.1 hy
      obtain ⟨σ, -, rfl⟩ := hi'
      exact hps.isInteriorPoint_proj (hba.isBandGerm.2.2.2.2 i σ)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      obtain ⟨σ, hσ, rfl⟩ := hj
      exact hps.isInteriorPoint_proj
        (hba.isInteriorPoint j σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
  obtain ⟨K, hKdef⟩ : ∃ K : Set F,
      K = (fun q : ℝ × F => Ψ q.1 q.2) '' (Icc (0 : ℝ) 1 ×ˢ Km) := ⟨_, rfl⟩
  have hKc : IsCompact K := by
    rw [hKdef]
    exact (isCompact_Icc.prod hKmc).image hΨs.continuous
  have hKint : ∀ y ∈ K, (𝓡∂ 2).IsInteriorPoint y := by
    intro y hy
    rw [hKdef] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact hΨint _ _ (hKmint _ hq.2)
  obtain ⟨η₁, hη₁, hη₁1, hKd⟩ := hst.exists_pos_disjoint_zone hKc hKint one_pos
  have hKz : ∀ y ∈ K, y ∉ zone χ η₁ := fun y hy hz => Set.disjoint_left.1 hKd hz hy
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min η₁ (min (ε * σ₀ / 6) δ) := ⟨_, rfl⟩
  have hεσ : 0 < ε * σ₀ := mul_pos hε hσ₀
  have hη : 0 < η := by
    rw [hηdef]
    exact lt_min hη₁ (lt_min (by linarith) hδ)
  have hηη₁ : η ≤ η₁ := by
    rw [hηdef]
    exact min_le_left _ _
  have hηε : η < ε * σ₀ / 3 := by
    have h1 : η ≤ ε * σ₀ / 6 := by
      rw [hηdef]
      exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hηδ : η ≤ δ := by
    rw [hηdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  -- every parameter lies on a straightened end or follows the isotopy
  have haxis : ∀ i, ∀ d ∈ Icc 0 δ, ∃ j, ∃ σ ∈ Icc (0 : ℝ) 1, (σ = d ∨ σ = 1 - d) ∧
      p (a j (σ, 0)) = (χ i).symm (halfPoint d 0) := fun i d hd =>
    hba.exists_proj_eq_symm_halfPoint hps.proj_section hst i hd
  have hdesc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, ∀ σ ∈ Icc (0 : ℝ) 1,
      (∃ i, ∃ d ∈ Ico 0 σ₀, p (relGerm b a x (σ, 0)) = (χ i).symm (halfPoint d 0) ∧
        G u x σ = endPoint (χ i) Ψ τ σ₀ ε u d ∧ (σ ∈ S x → σ₀ / 3 ≤ d)) ∨
      ((∀ i, ∀ d ∈ Ico 0 σ₀, p (relGerm b a x (σ, 0)) ≠ (χ i).symm (halfPoint d 0)) ∧
        p (relGerm b a x (σ, 0)) ∈ Km ∧ G u x σ = Ψ u (p (relGerm b a x (σ, 0)))) := by
    intro u hu x σ hσ
    induction x using Fin.addCases with
    | left i =>
      refine Or.inr ⟨fun i' d hd hcon => ?_, ?_, ?_⟩
      · rw [relGerm_castAdd] at hcon
        obtain ⟨j, σ', hσ', -, e⟩ := haxis i' d ⟨hd.1, hd.2.le.trans hσ₀δ⟩
        exact hba.core_ne i j σ σ' hσ'
          (hpinj _ (hcoreb i σ) _ (hcorea j σ' hσ') (hcon.trans e.symm))
      · rw [relGerm_castAdd, hKmdef]
        exact Or.inl (mem_iUnion.2 ⟨i, σ, hσ, rfl⟩)
      · rw [relGerm_castAdd, hGl, hτ01 u hu]
    | right j =>
      rw [relGerm_natAdd, hGr, hSr]
      rcases lt_or_ge σ σ₀ with h1 | h1
      · exact Or.inl ⟨i₀ j, σ, ⟨hσ.1, h1⟩, hstart j σ ⟨hσ.1, h1.le.trans hσ₀δ⟩,
          (hat j).arcTrack_of_le u h1.le, fun hS => hS.1⟩
      · rcases lt_or_ge (1 - σ₀) σ with h2 | h2
        · refine Or.inl ⟨i₁ j, 1 - σ, ⟨by linarith [hσ.2], by linarith⟩, ?_,
            (hat j).arcTrack_of_ge u h2.le, fun hS => by linarith [hS.2]⟩
          have e := hend j (1 - σ) ⟨by linarith [hσ.2], by linarith⟩
          rwa [sub_sub_cancel] at e
        · refine Or.inr ⟨fun i' d hd hcon => ?_, ?_, ?_⟩
          · obtain ⟨j', σ', hσ', hor, e⟩ := haxis i' d ⟨hd.1, hd.2.le.trans hσ₀δ⟩
            obtain ⟨-, e'⟩ := hba.core_injective j j' σ hσ σ' hσ'
              (hpinj _ (hcorea j σ hσ) _ (hcorea j' σ' hσ') (hcon.trans e.symm))
            rcases hor with hor | hor
            · linarith [hd.2]
            · linarith [hd.2]
          · rw [hKmdef]
            exact Or.inr (mem_iUnion.2 ⟨j, σ, ⟨h1, h2⟩, rfl⟩)
          · rw [(hat j).arcTrack_of_mem u ⟨by linarith, by linarith⟩, hτ01 u hu]
  -- a straightened end does not meet the curves which follow the isotopy
  have hαβ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ d ∈ Ico 0 σ₀, ∀ x ∈ relCoreSet b a,
      (∀ i', ∀ d' ∈ Ico 0 σ₀, p x ≠ (χ i').symm (halfPoint d' 0)) →
      endPoint (χ i) Ψ τ σ₀ ε u d ≠ Ψ u (p x) := by
    intro u hu i d hd x hx hne heq
    have hd' : d ∈ Icc 0 σ₀ := ⟨hd.1, hd.2.le⟩
    obtain ⟨hX, hY⟩ := (hT i).endCoord_lt hτm hε.le hερ u hd'
    obtain ⟨x₁, y₁, hx0, hx1, hy1, e⟩ := hsep i u hu _ _
      (endCoord_fst_nonneg (χ i) Ψ τ σ₀ hε.le u hd.1) hX hY
    have e' : p x = (χ i).symm (halfPoint x₁ y₁) :=
      calc p x = Ψi u (Ψ u (p x)) := (hinv u (p x)).symm
        _ = Ψi u (endPoint (χ i) Ψ τ σ₀ ε u d) := by rw [heq]
        _ = (χ i).symm (halfPoint x₁ y₁) := e
    have hy0 : y₁ = 0 := hclean.eq_zero hps.proj_section hst (by linarith) hx hx0
      (hx1.le.trans hσ₁δ) hy1.le e'
    rw [hy0] at e'
    have hx₁ : σ₀ ≤ x₁ := by
      by_contra hcon
      exact hne i x₁ ⟨hx0, not_le.1 hcon⟩ e'
    exact (hT i).endPoint_ne (hT1 i) hτs hτm hτ01 hε hερ (hlow i) hu hd ⟨hx₁, hx1.le⟩
      (by rw [heq, e'])
  -- the curves are embedded and pairwise disjoint
  have hGinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x', ∀ σ' ∈ Icc (0 : ℝ) 1,
      G u x σ = G u x' σ' → relGerm b a x (σ, 0) = relGerm b a x' (σ', 0) := by
    intro u hu x σ hσ x' σ' hσ' heq
    have hm : relGerm b a x (σ, 0) ∈ relCoreSet b a :=
      mem_relCoreSet_iff.2 ⟨x, σ, Icc_subset_window _ x hσ, rfl⟩
    have hm' : relGerm b a x' (σ', 0) ∈ relCoreSet b a :=
      mem_relCoreSet_iff.2 ⟨x', σ', Icc_subset_window _ x' hσ', rfl⟩
    refine hpinj _ hm _ hm' ?_
    rcases hdesc u hu x σ hσ with ⟨i, d, hd, e1, e2, -⟩ | ⟨hne, -, e2⟩
    · rcases hdesc u hu x' σ' hσ' with ⟨i', d', hd', e1', e2', -⟩ | ⟨hne', -, e2'⟩
      · have hd1 : d ∈ Icc 0 σ₀ := ⟨hd.1, hd.2.le⟩
        have hd1' : d' ∈ Icc 0 σ₀ := ⟨hd'.1, hd'.2.le⟩
        have heq' : endPoint (χ i) Ψ τ σ₀ ε u d = endPoint (χ i') Ψ τ σ₀ ε u d' := by
          rw [← e2, ← e2', heq]
        have hii : i = i' := hst.eq_of_mem_source
          ((hT i).endPoint_mem_source hτm hε.le hερ u hd1)
          (heq' ▸ (hT i').endPoint_mem_source hτm hε.le hερ u hd1')
        subst hii
        have hc : endCoord (χ i) Ψ τ σ₀ ε (u, d) = endCoord (χ i) Ψ τ σ₀ ε (u, d') := by
          rw [← (hT i).collarCoord_endPoint hτm hε.le hερ u hd1,
            ← (hT i).collarCoord_endPoint hτm hε.le hερ u hd1', heq']
        have hdd : d = d' :=
          ((hT i).strictMonoOn_endCoord_fst hτs hτm hτ01 hε (hlow i) hu).injOn hd1 hd1'
            (congrArg Prod.fst hc)
        rw [e1, e1', hdd]
      · exact absurd (by rw [← e2, ← e2', heq]) (hαβ u hu i d hd _ hm' hne')
    · rcases hdesc u hu x' σ' hσ' with ⟨i', d', hd', e1', e2', -⟩ | ⟨hne', -, e2'⟩
      · exact absurd (by rw [← e2, ← e2', heq]) (hαβ u hu i' d' hd' _ hm hne)
      · exact hΨinj u _ _ (by rw [← e2, ← e2', heq])
  -- continuity and smoothness of the family
  have hbc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
      (fun q : ℝ × ℝ => Ψ (τ q.1) (p (b i (q.2, 0)))) := by
    intro i
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × ℝ => τ q.1) :=
      (hτs.comp contDiff_fst).contMDiff
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => p (b i (q.2, 0))) :=
      hps.contMDiff_proj.comp
        ((hba.isBandGerm.1 i).comp (contDiff_snd.prodMk contDiff_const).contMDiff)
    exact hΨs.comp (h1.prodMk h2)
  have hac : ∀ j, ContinuousOn (fun σ => p (a j (σ, 0))) (Icc (0 : ℝ) 1) := fun j =>
    hpc.comp_continuousOn ((hba.contMDiffOn j).continuousOn.comp (by fun_prop)
      fun σ hσ => ⟨hσ, h0m⟩)
  have has : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun σ => p (a j (σ, 0))) (Ioo (0 : ℝ) 1) :=
    fun j => hps.contMDiff_proj.comp_contMDiffOn
      ((hba.contMDiffOn j).comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
        fun σ hσ => ⟨Ioo_subset_Icc_self hσ, h0m⟩)
  have hGc : ∀ x, ContinuousOn (fun q : ℝ × ℝ => G q.1 x q.2) (univ ×ˢ Icc (0 : ℝ) 1) := by
    intro x
    induction x using Fin.addCases with
    | left i =>
      simp only [hGl]
      exact (hbc i).continuous.continuousOn
    | right j =>
      simp only [hGr]
      exact (hat j).continuousOn_arcTrack hΨs.continuous (hac j)
  have hGs : ∀ x, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => G q.1 x q.2)
      (univ ×ˢ O x) := by
    intro x
    induction x using Fin.addCases with
    | left i =>
      simp only [hGl]
      exact (hbc i).contMDiffOn
    | right j =>
      simp only [hGr, hOr]
      exact (hat j).contMDiffOn_arcTrack hΨs (has j)
  -- the moving parameters
  have hS : ∀ x, IsCompact (S x) := by
    intro x
    induction x using Fin.addCases with
    | left i =>
      rw [hSl]
      exact isCompact_Icc
    | right j =>
      rw [hSr]
      exact isCompact_Icc
  have hS01 : ∀ x, S x ⊆ Icc (0 : ℝ) 1 := by
    intro x
    induction x using Fin.addCases with
    | left i => rw [hSl]
    | right j =>
      rw [hSr]
      exact Icc_subset_Icc (by linarith) (by linarith)
  have hO : ∀ x, IsOpen (O x) := by
    intro x
    induction x using Fin.addCases with
    | left i =>
      rw [hOl]
      exact isOpen_univ
    | right j =>
      rw [hOr]
      exact isOpen_Ioo
  have hSO : ∀ x, S x ⊆ O x := by
    intro x
    induction x using Fin.addCases with
    | left i =>
      rw [hOl]
      exact subset_univ _
    | right j =>
      rw [hSr, hOr]
      exact fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hstat : ∀ x, ∀ σ ∈ Icc (0 : ℝ) 1, σ ∉ S x → ∀ u ∈ Icc (0 : ℝ) 1,
      s (G u x σ) = s (G 0 x σ) := by
    intro x σ hσ hσS u _
    induction x using Fin.addCases with
    | left i =>
      rw [hSl] at hσS
      exact absurd hσ hσS
    | right j =>
      rw [hSr] at hσS
      rw [hGr, hGr, (hat j).arcTrack_eq_of_notMem u 0 hσS]
  -- the closed set which does not move: the boundary and the collars of size `η`
  obtain ⟨Z, hZdef⟩ : ∃ Z : Set W,
      Z = I.boundary W ∪ ({x | s (p x) = x} ∩ p ⁻¹' zone χ η) := ⟨_, rfl⟩
  have hZ : IsClosed Z := by
    rw [hZdef]
    exact (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).union
      ((isClosed_eq (hsc.comp hpc) continuous_id).inter
        ((isClosed_zone hst (hηη₁.trans hη₁1)).preimage hpc))
  have hbd : I.boundary W ⊆ Z := by
    rw [hZdef]
    exact subset_union_left
  have hzone : ∀ y, y ∈ zone χ η → s y ∈ Z := fun y hy => by
    rw [hZdef]
    refine Or.inr ⟨?_, ?_⟩
    · change s (p (s y)) = s y
      rw [hps.proj_section]
    · change p (s y) ∈ zone χ η
      rw [hps.proj_section]
      exact hy
  have hnotZ : ∀ y, (𝓡∂ 2).IsInteriorPoint y → y ∉ zone χ η → s y ∉ Z := by
    intro y hy hyz hcon
    rw [hZdef] at hcon
    rcases hcon with hcon | hcon
    · exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hps.isInteriorPoint_section hy) hcon
    · have h1 : p (s y) ∈ zone χ η := hcon.2
      rw [hps.proj_section] at h1
      exact hyz h1
  -- the moving points are interior points off the fixed set, and the curves are immersed
  have hmove : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, ∀ σ ∈ S x, I.IsInteriorPoint (s (G u x σ)) ∧
      s (G u x σ) ∉ Z ∧ Function.Injective (mfderiv 𝓘(ℝ, ℝ) I (fun t => s (G u x t)) σ) := by
    intro u hu x σ hσS
    have hσ := hS01 x hσS
    have hpt : (𝓡∂ 2).IsInteriorPoint (G u x σ) ∧ G u x σ ∉ zone χ η := by
      rcases hdesc u hu x σ hσ with ⟨i, d, hd, -, e2, hS3⟩ | ⟨-, hKm, e2⟩
      · have hd1 : d ∈ Icc 0 σ₀ := ⟨hd.1, hd.2.le⟩
        have hd3 := hS3 hσS
        obtain ⟨hX, hY⟩ := (hT i).endCoord_lt hτm hε.le hερ u hd1
        have hρ1 := (hT i).rho_le_one
        have hX0 := endCoord_fst_nonneg (χ i) Ψ τ σ₀ hε.le u hd.1
        have hXlow : ε * σ₀ / 3 ≤ (endCoord (χ i) Ψ τ σ₀ ε (u, d)).1 := by
          have hm := ((hT i).strictMonoOn_endCoord_fst hτs hτm hτ01 hε (hlow i) hu).monotoneOn
            ⟨by linarith, by linarith⟩ hd1 hd3
          rw [endCoord_of_le (χ i) Ψ τ ε hσ₀ u le_rfl] at hm
          simp only at hm
          linarith
        rw [e2]
        constructor
        · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
          change ¬ (𝓡∂ 2).IsBoundaryPoint ((χ i).symm (halfPoint _ _))
          rw [hst.isBoundaryPoint_symm_halfPoint_iff i (hX.le.trans hρ1) (hY.le.trans hρ1)]
          linarith
        · intro hz
          obtain ⟨i', τ', hτ', t, ht, e⟩ := exists_of_mem_zone hz
          obtain ⟨-, hx, -⟩ := hst.eq_of_symm_halfPoint_eq (i := i) (i' := i')
            ⟨hX0, hX.le.trans hρ1⟩ ((hY.le.trans hρ1).trans (by norm_num))
            ⟨hτ'.1, hτ'.2.trans (hηη₁.trans hη₁1)⟩ (ht.trans (by norm_num)) e
          linarith [hτ'.2]
      · rw [e2]
        have hK : Ψ u (p (relGerm b a x (σ, 0))) ∈ K := by
          rw [hKdef]
          exact ⟨(u, _), ⟨hu, hKm⟩, rfl⟩
        exact ⟨hKint _ hK, fun hz => hKz _ hK (zone_mono χ hηη₁ hz)⟩
    refine ⟨hps.isInteriorPoint_section hpt.1, hnotZ _ hpt.1 hpt.2, ?_⟩
    -- the immersion
    have hGd : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (G u x) σ := by
      have hmap : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t : ℝ => ((u, t) : ℝ × ℝ)) :=
        (contDiff_const.prodMk contDiff_id).contMDiff
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => G u x t) (O x) :=
        ContMDiffOn.comp (g := fun q : ℝ × ℝ => G q.1 x q.2)
          (f := fun t : ℝ => ((u, t) : ℝ × ℝ)) (hGs x) hmap.contMDiffOn
          fun t ht => ⟨mem_univ _, ht⟩
      exact (h1 σ (hSO x hσS)).contMDiffAt ((hO x).mem_nhds (hSO x hσS))
    have hGi : Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (G u x) σ) := by
      obtain ⟨φ, hφ⟩ := hΨφ (τ u)
      induction x using Fin.addCases with
      | left i =>
        rw [hGl]
        have h1 := hba.injective_mfderiv_proj hps hsec φ (x := Fin.castAdd m i) (σ := σ) (by
          rw [window_eq_univ (relPer_castAdd i)]
          exact Filter.univ_mem)
        have hfun : (fun t => φ (p (relGerm b a (Fin.castAdd m i) (t, 0)))) =
            fun σ => Ψ (τ u) (p (b i (σ, 0))) := by
          funext t
          rw [relGerm_castAdd, hφ]
        rw [hfun] at h1
        exact h1
      | right j =>
        rw [hGr]
        rw [hSr] at hσS
        refine (hat j).injective_mfderiv_arcTrack hu hσS fun hmid => ?_
        have h1 := hba.injective_mfderiv_proj hps hsec φ (x := Fin.natAdd n j) (σ := σ) (by
          rw [window_eq_Icc (relPer_natAdd j)]
          exact Icc_mem_nhds (by linarith [hmid.1]) (by linarith [hmid.2]))
        have hfun : (fun t => φ (p (relGerm b a (Fin.natAdd n j) (t, 0)))) =
            fun t => Ψ (τ u) (p (a j (t, 0))) := by
          funext t
          rw [relGerm_natAdd, hφ]
        rw [hfun] at h1
        exact h1
    have hsd : MDifferentiableAt (𝓡∂ 2) I s (G u x σ) :=
      hps.contMDiff_section.mdifferentiable (by simp) _
    have hchain : mfderiv 𝓘(ℝ, ℝ) I (fun t => s (G u x t)) σ =
        (mfderiv (𝓡∂ 2) I s (G u x σ)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (G u x) σ) :=
      mfderiv_comp σ hsd (hGd.mdifferentiableAt (by simp))
    have hsinj : Function.Injective (mfderiv (𝓡∂ 2) I s (G u x σ)) :=
      injective_mfderiv_of_leftInverse hsd (hps.contMDiff_proj.mdifferentiable (by simp) _)
        hps.proj_section
    rw [hchain]
    exact hsinj.comp hGi
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x₀, ∀ s₀ ∈ S x₀, ∀ x, ∀ σ ∈ Icc (0 : ℝ) 1,
      s (G u x σ) = s (G u x₀ s₀) →
      x = x₀ ∧ ∃ k : ℤ, s₀ = σ + k ∧ ∀ u' t, s (G u' x₀ (t + k)) = s (G u' x₀ t) := by
    intro u hu x₀ s₀ hs₀ x σ hσ heq
    have heq' : G u x σ = G u x₀ s₀ := by
      have h1 := congrArg p heq
      rwa [hps.proj_section, hps.proj_section] at h1
    have hcore := hGinj u hu x σ hσ x₀ s₀ (hS01 x₀ hs₀) heq'
    obtain ⟨hxx, hk⟩ := hba.sameParam (Icc_subset_window _ x hσ)
      (Icc_subset_window _ x₀ (hS01 x₀ hs₀)) hcore
    subst hxx
    refine ⟨rfl, ?_⟩
    rcases hk with hk | ⟨hper, k, hk⟩
    · exact ⟨0, by rw [hk]; simp, fun u' t => by simp⟩
    · refine ⟨k, hk, fun u' t => ?_⟩
      induction x using Fin.addCases with
      | left i =>
        rw [hGl]
        simp only
        rw [h.1.apply_add_int i t 0 k]
      | right j => simp [relPer_natAdd] at hper
  -- the ambient isotopy
  obtain ⟨Θ, hΘZ, hΘC, hΘparam, hΘiso⟩ := exists_diffeomorph_of_curves (ξ := ξ) (R := univ) hE
    (C := fun u x σ => s (G u x σ)) (fun x => hsc.comp_continuousOn (hGc x)) hS hS01 hO hSO
    (fun x => hps.contMDiff_section.comp_contMDiffOn (hGs x)) hstat hZ (by simp) hbd hmove hinj
  refine ⟨Θ, η, hΘparam h, ⟨hη, by linarith, fun j => ⟨i₀ j, i₁ j, fun σ hσ t ht => ?_⟩⟩,
    fun i θ => ?_, fun j => ?_, ?_⟩
  · -- the collars do not move
    have hσδ : σ ∈ Icc 0 δ := ⟨hσ.1, hσ.2.trans hηδ⟩
    change Θ (a j (σ, t)) = _ ∧ Θ (a j (1 - σ, t)) = _
    rw [(hi j σ hσδ t ht).1, (hi j σ hσδ t ht).2]
    exact ⟨hΘZ _ (hzone _ (symm_halfPoint_mem_zone _ hσ.1 hσ.2 (by
        rw [abs_neg]
        exact abs_le.2 ht))),
      hΘZ _ (hzone _ (symm_halfPoint_mem_zone _ hσ.1 hσ.2 (abs_le.2 ht)))⟩
  · -- the closed curves
    have hfr : Int.fract θ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩
    have e1 : b i (θ, 0) = b i (Int.fract θ, 0) := by
      have h1 := h.1.apply_add_int i (Int.fract θ) 0 ⌊θ⌋
      rwa [Int.fract_add_floor] at h1
    have e2 := hΘC (Fin.castAdd m i) (Int.fract θ) hfr
    simp only [hGl] at e2
    rw [hτ01 0 hu0, hτ01 1 hu1, hΨ0, hsec _ (hcoreb i _)] at e2
    rw [e1, e2, hΨapp]
  · -- the arcs
    have hflat0 : ∀ i, ∀ σ ∈ Icc 0 σ₀, (collarTrack (χ i) Ψ (0, σ, 0)).2 = 0 := by
      intro i σ hσ
      change ((χ i) (Ψ 0 ((χ i).symm (halfPoint σ 0)))).1 1 = 0
      rw [hΨ0, (χ i).right_inv (hst.halfPoint_mem_target i (by linarith [hσ.2]) (by simp))]
      rfl
    have hflat1 : ∀ i, ∀ σ ∈ Icc 0 σ₀,
        (∃ x ∈ relCoreSet b a, p x = (χ i).symm (halfPoint σ 0)) →
        (collarTrack (χ i) Ψ (1, σ, 0)).2 = 0 := by
      rintro i σ hσ ⟨x, hx, e⟩
      have h12 : (1 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
      have hsrc := (hT i).mem_source 1 h12 σ hσ
      have hX := (hT i).abs_fst_lt 1 h12 σ hσ
      have hY := (hT i).abs_snd_lt 1 h12 σ hσ
      refine hstd i x hx _ _ (collarTrack_fst_nonneg (χ i) Ψ (1, σ, 0))
        ((le_abs_self _).trans (hX.le.trans hρδ')) (hY.le.trans (hT i).rho_le_one) ?_
      rw [← hΨapp, e]
      change _ = (χ i).symm (halfPoint ((χ i (Ψ 1 ((χ i).symm (halfPoint σ 0)))).1 0)
        ((χ i (Ψ 1 ((χ i).symm (halfPoint σ 0)))).1 1))
      rw [halfPoint_eta, (χ i).left_inv hsrc]
    have e0 := (hat j).image_arcTrack_eq hu0 (hflat0 _) (hflat0 _)
    have e1 := (hat j).image_arcTrack_eq hu1
      (fun σ hσ => hflat1 _ σ hσ ⟨a j (σ, 0), hcorea j σ ⟨hσ.1, by linarith [hσ.2]⟩,
        hstart j σ ⟨hσ.1, hσ.2.trans hσ₀δ⟩⟩)
      (fun σ hσ => hflat1 _ σ hσ ⟨a j (1 - σ, 0),
        hcorea j (1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩,
        hend j σ ⟨hσ.1, hσ.2.trans hσ₀δ⟩⟩)
    have hC0 : (fun σ => s (G 0 (Fin.natAdd n j) σ)) '' Icc (0 : ℝ) 1 =
        (fun σ => a j (σ, 0)) '' Icc (0 : ℝ) 1 := by
      have h1 : (fun σ => s (G 0 (Fin.natAdd n j) σ)) '' Icc (0 : ℝ) 1 =
          s '' (arcTrack (χ (i₀ j)) (χ (i₁ j)) Ψ τ σ₀ ε (fun t => p (a j (t, 0))) 0 ''
            Icc (0 : ℝ) 1) := by
        rw [image_image, hGr]
      rw [h1, e0, image_image]
      exact image_congr fun σ hσ => by rw [hΨ0, hsec _ (hcorea j σ hσ)]
    have hC1 : (fun σ => s (G 1 (Fin.natAdd n j) σ)) '' Icc (0 : ℝ) 1 =
        (fun σ => s (Φ (1, p (a j (σ, 0)))).2) '' Icc (0 : ℝ) 1 := by
      have h1 : (fun σ => s (G 1 (Fin.natAdd n j) σ)) '' Icc (0 : ℝ) 1 =
          s '' (arcTrack (χ (i₀ j)) (χ (i₁ j)) Ψ τ σ₀ ε (fun t => p (a j (t, 0))) 1 ''
            Icc (0 : ℝ) 1) := by
        rw [image_image, hGr]
      rw [h1, e1, image_image]
      exact image_congr fun σ _ => by rw [hΨapp]
    calc (fun σ => Θ (a j (σ, 0))) '' Icc (0 : ℝ) 1
        = Θ '' ((fun σ => a j (σ, 0)) '' Icc (0 : ℝ) 1) := (image_image _ _ _).symm
      _ = Θ '' ((fun σ => s (G 0 (Fin.natAdd n j) σ)) '' Icc (0 : ℝ) 1) := by rw [hC0]
      _ = (fun σ => Θ (s (G 0 (Fin.natAdd n j) σ))) '' Icc (0 : ℝ) 1 := image_image _ _ _
      _ = (fun σ => s (G 1 (Fin.natAdd n j) σ)) '' Icc (0 : ℝ) 1 :=
        image_congr fun σ hσ => hΘC (Fin.natAdd n j) σ hσ
      _ = (fun σ => s (Φ (1, p (a j (σ, 0)))).2) '' Icc (0 : ℝ) 1 := hC1
  · -- the isotopy of bands
    have h7 := hΘiso _ ⟨n, m, b, a, h, rfl⟩
    rwa [image_union, ← bandSet_comp, ← arcSet_map] at h7

/-- **Clean collared framings in the section with isotopic shadows.**  Let `(b, a)` and
`(b', a')` be two systems with centre lines in the section which are clean over the zones of
the charts of framed points in standard position, the first a collared parametrisation of a
relative framed link.  If the shadows of the centre lines are isotopic relative to the boundary
of the surface, then the first link is joined by an isotopy of bands to a collared link which
has the centre lines of the second system: `(Θ ∘ b, Θ ∘ a)` for a diffeomorphism `Θ`. -/
theorem exists_diffeomorph_of_smoothIsotopicRelBoundary (hE : Module.finrank ℝ E = 3)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (h : IsRelLinkParam I univ ξ b a) (hcol : IsCollared s χ δ a)
    (hclean : IsClean p s χ δ b a) (hsec : ∀ x ∈ relCoreSet b a, s (p x) = x)
    {δ' : ℝ} {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}
    (hδ' : 0 < δ') (hδ'1 : δ' ≤ 1) (hclean' : IsClean p s χ δ' b' a')
    (hsec' : ∀ x ∈ relCoreSet b' a', s (p x) = x)
    (hiso : Surface.SmoothIsotopicRelBoundary (p '' relCoreSet b a) (p '' relCoreSet b' a')) :
    ∃ (Θ : W ≃ₘ⟮I, I⟯ W) (η : ℝ),
      IsRelLinkParam I univ ξ (fun i q => Θ (b i q)) (fun j q => Θ (a j q)) ∧
      IsCollared s χ η (fun j q => Θ (a j q)) ∧
      relCoreSet (fun i q => Θ (b i q)) (fun j q => Θ (a j q)) = relCoreSet b' a' ∧
      Directed.RelBandIsotopic I univ ξ (bandSet b ∪ arcSet a)
        (bandSet (fun i q => Θ (b i q)) ∪ arcSet fun j q => Θ (a j q)) := by
  obtain ⟨Φ, hΦ1, hΦ0, hΦb, himg⟩ := hiso
  -- near the charts the images of the shadows are the axes
  have hstd : ∀ i, ∀ x ∈ relCoreSet b a, ∀ X Y : ℝ, 0 ≤ X → X ≤ δ' → |Y| ≤ 1 →
      (Φ (1, p x)).2 = (χ i).symm (halfPoint X Y) → Y = 0 := by
    intro i x hx X Y hX0 hX hY e
    have hmem : (Φ (1, p x)).2 ∈ p '' relCoreSet b' a' := by
      rw [← himg]
      exact ⟨p x, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨x', hx', e'⟩ := hmem
    exact hclean'.eq_zero hps.proj_section hst hδ'1 hx' hX0 hX hY (e'.trans e)
  obtain ⟨Θ, η, hparam, hcol', hclosed, harcs, hiso'⟩ :=
    exists_diffeomorph_of_isotopy hE hps hst h hcol hclean hsec Φ hΦ1 hΦ0 hΦb hδ' hstd
  refine ⟨Θ, η, hparam, hcol', ?_, hiso'⟩
  -- the new centre lines are the images of the old ones
  have hcore : relCoreSet (fun i q => Θ (b i q)) (fun j q => Θ (a j q)) =
      (fun x => s (Φ (1, p x)).2) '' relCoreSet b a := by
    ext x
    constructor
    · rintro (⟨i, θ, rfl⟩ | ⟨j, σ, h0, h1, rfl⟩)
      · exact ⟨b i (θ, 0), Or.inl ⟨i, θ, rfl⟩, (hclosed i θ).symm⟩
      · have h2 : Θ (a j (σ, 0)) ∈ (fun σ => Θ (a j (σ, 0))) '' Icc (0 : ℝ) 1 :=
          ⟨σ, ⟨h0, h1⟩, rfl⟩
        rw [harcs j] at h2
        obtain ⟨σ', hσ', e⟩ := h2
        exact ⟨a j (σ', 0), Or.inr ⟨j, σ', hσ'.1, hσ'.2, rfl⟩, e⟩
    · rintro ⟨y, (⟨i, θ, rfl⟩ | ⟨j, σ, h0, h1, rfl⟩), rfl⟩
      · exact Or.inl ⟨i, θ, hclosed i θ⟩
      · have h2 : s (Φ (1, p (a j (σ, 0)))).2 ∈
            (fun σ => s (Φ (1, p (a j (σ, 0)))).2) '' Icc (0 : ℝ) 1 := ⟨σ, ⟨h0, h1⟩, rfl⟩
        rw [← harcs j] at h2
        obtain ⟨σ', hσ', e⟩ := h2
        exact Or.inr ⟨j, σ', hσ'.1, hσ'.2, e⟩
  have h3 : (fun x => s (Φ (1, p x)).2) '' relCoreSet b a =
      s '' ((fun y => (Φ (1, y)).2) '' (p '' relCoreSet b a)) := by
    rw [image_image, image_image]
  rw [hcore, h3, himg, image_image]
  exact (image_congr hsec').trans (image_id' _)

end Skein.RelFibred
