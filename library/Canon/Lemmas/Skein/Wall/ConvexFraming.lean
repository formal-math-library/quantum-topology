/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ExactIsotopy
import Canon.Lemmas.Skein.Wall.WallChartChange
import Canon.Lemmas.Skein.Wall.FramingHomotopy
import Canon.Lemmas.Skein.Wall.OffWall
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.Wall.Tangency
import Canon.Lemmas.Skein.MarkedReidemeister.ChartMix
import Canon.Lemmas.Skein.BandWindow

/-!
# Two framings whose convex combinations are framings, along an arc over a wall chart

Let two germs of tangles have the same cores and coincide off one arc of one core, which lies
over a wall chart, and let both be exactly vertical at the wall.  If, along the arc, every
convex combination of the two transversal derivatives, read in the chart, is independent of the
velocity of the core, the first germ is moved to the second one, near the cores, through germs
of tangles with the same cores which are exactly vertical at the wall: read in the chart, the
points of the first germ move towards those of the second along straight segments
(`Skein.ChartMix.chartMix`).  Hence the thin bands of the two germs are joined by a wall isotopy.

## Main results

* `Skein.KRel.exists_periodic_arc_window`: a smooth window function of period `1` about an arc
  shorter than `1`.
* `Skein.ChartMix.contMDiffOn_chartMix_strip`, `Skein.ChartMix.injective_mfderiv_chartMix`: the
  mixed band is smooth on a strip, and immersed at a point where the two bands agree as soon as
  the convex combination of their derivatives, read in the chart, is injective.
* `Skein.KRel.exists_family_of_convex`: the family of germs.
* `Skein.KRel.thinWallEquiv_of_convex`: the thin bands of the two germs, of small widths, are
  equivalent under the moves of the wall presentation.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### A window of period `1` about an arc -/

/-- **A window of period `1` about an arc.**  For an arc `[s₁, s₂]` and `ε > 0` with
`s₂ - s₁ + 2 ε < 1` there are a smooth function `Λ` of period `1` with values in `[0, 1]`, equal
to `1` on the arc, and a closed set of parameters, invariant under `s ↦ s + 1`, off which `Λ`
vanishes and whose points have a translate by an integer in `[s₁ - ε, s₂ + ε]`. -/
theorem exists_periodic_arc_window {s₁ s₂ ε : ℝ} (hle : s₁ ≤ s₂) (hε : 0 < ε)
    (hlt : s₂ - s₁ + 2 * ε < 1) :
    ∃ (Λ : ℝ → ℝ) (Sμ : Set ℝ), ContDiff ℝ ∞ Λ ∧ (∀ s, Λ (s + 1) = Λ s) ∧
      (∀ s, Λ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s ∈ Icc s₁ s₂, Λ s = 1) ∧ IsClosed Sμ ∧
      (∀ s, s + 1 ∈ Sμ ↔ s ∈ Sμ) ∧ (∀ s, Λ s ≠ 0 → s ∈ Sμ) ∧
      ∀ s ∈ Sμ, ∃ z : ℤ, s + z ∈ Icc (s₁ - ε) (s₂ + ε) := by
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = (s₁ + s₂) / 2 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (s₂ - s₁) / 2 := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; linarith
  have hρε : ρ + ε < 1 / 2 := by rw [hρ]; linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : ℝ, κ₁ = Real.cos (2 * Real.pi * ρ) := ⟨_, rfl⟩
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : ℝ, κ₀ = Real.cos (2 * Real.pi * (ρ + ε)) := ⟨_, rfl⟩
  have hκ : κ₀ < κ₁ := by
    rw [hκ₀, hκ₁]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  -- the cosine near the centre of the arc and away from it
  have hcos_ge : ∀ x : ℝ, |x| ≤ ρ → κ₁ ≤ Real.cos (2 * Real.pi * x) := by
    intro x hx
    rw [← Real.cos_abs (2 * Real.pi * x), abs_mul, abs_of_pos h2π, hκ₁]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith)
      (mul_le_mul_of_nonneg_left hx h2π.le)
  have hcos_lt : ∀ x : ℝ, |x| ≤ 1 / 2 → ρ + ε < |x| → Real.cos (2 * Real.pi * x) < κ₀ := by
    intro x hx hx'
    rw [← Real.cos_abs (2 * Real.pi * x), abs_mul, abs_of_pos h2π, hκ₀]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith)
      (mul_lt_mul_of_pos_left hx' h2π)
  have hper : ∀ s : ℝ, Real.cos (2 * Real.pi * (s + 1 - s₀)) =
      Real.cos (2 * Real.pi * (s - s₀)) := by
    intro s
    rw [show 2 * Real.pi * (s + 1 - s₀) = 2 * Real.pi * (s - s₀) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  refine ⟨fun s => Real.smoothTransition ((Real.cos (2 * Real.pi * (s - s₀)) - κ₀) / (κ₁ - κ₀)),
    {s | κ₀ ≤ Real.cos (2 * Real.pi * (s - s₀))}, ?_, fun s => ?_, fun s => ?_, fun s hs => ?_,
    ?_, fun s => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact Real.smoothTransition.contDiff.comp (((Real.contDiff_cos.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub contDiff_const).div_const _)
  · simp only [hper]
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · have hx : |s - s₀| ≤ ρ := by
      rw [abs_le, hs₀, hρ]
      constructor <;> linarith [hs.1, hs.2]
    exact Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.2 hκ)).2 (by linarith [hcos_ge _ hx]))
  · exact isClosed_le continuous_const
      (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  · simp only [mem_ofPred_eq, hper]
  · by_contra hsS
    have hsS' : ¬κ₀ ≤ Real.cos (2 * Real.pi * (s - s₀)) := hsS
    exact hs (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 hsS']) (sub_pos.2 hκ).le))
  · refine ⟨-round (s - s₀), ?_⟩
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = s - s₀ - round (s - s₀) := ⟨_, rfl⟩
    have hx2 : |x| ≤ 1 / 2 := hx ▸ abs_sub_round (s - s₀)
    have hcosx : Real.cos (2 * Real.pi * (s - s₀)) = Real.cos (2 * Real.pi * x) := by
      rw [hx, show 2 * Real.pi * (s - s₀ - round (s - s₀)) =
        2 * Real.pi * (s - s₀) - round (s - s₀) * (2 * Real.pi) by ring,
        Real.cos_sub_int_mul_two_pi]
    have hxle : |x| ≤ ρ + ε := by
      by_contra hlt'
      have h1 : κ₀ ≤ Real.cos (2 * Real.pi * x) := hcosx ▸ hs
      exact absurd h1 (not_le.2 (hcos_lt x hx2 (not_le.1 hlt')))
    have h2 := abs_le.1 hxle
    push_cast
    constructor <;> linarith [h2.1, h2.2]

/-- A convex combination of two strictly increasing functions is strictly increasing. -/
theorem strictMonoOn_convex_combo {h₁ h₂ : ℝ → ℝ} {A : Set ℝ} (H₁ : StrictMonoOn h₁ A)
    (H₂ : StrictMonoOn h₂ A) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun t => (1 - r) * h₁ t + r * h₂ t) A := by
  intro x hx y hy hxy
  have e1 := H₁ hx hy hxy
  have e2 := H₂ hx hy hxy
  show (1 - r) * h₁ x + r * h₂ x < (1 - r) * h₁ y + r * h₂ y
  rcases hr.1.eq_or_lt with h0 | h0
  · rw [← h0]
    simpa using e1
  · nlinarith [mul_pos h0 (sub_pos.2 e2), mul_nonneg (sub_nonneg.2 hr.2) (sub_pos.2 e1).le]

end Skein.KRel

namespace Skein.ChartMix

open Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {φ : ℝ × ℝ → ℝ} {g g' : ℝ × ℝ → M}

/-! ### The mixed band on a strip -/

/-- The mixed band is smooth, jointly in the time and the parameters, at a parameter at which
the two bands are smooth and which they map into the chart. -/
theorem contMDiffAt_chartMix (hψ : IsFibreChart o p e ψ) {z : ℝ × ℝ × ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g z.2) (hg' : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g' z.2)
    (hφ : ContDiff ℝ ∞ φ) (h1 : g z.2 ∈ range ψ) (h2 : g' z.2 ∈ range ψ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun z : ℝ × ℝ × ℝ => chartMix ψ φ g g' z.1 z.2) z := by
  have hX : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => fibreInv ψ (g z.2)) z :=
    (contMDiffAt_iff_contDiffAt.1 ((hψ.contMDiffAt_fibreInv h1).comp z.2 hg)).comp z
      contDiffAt_snd
  have hX' : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => fibreInv ψ (g' z.2)) z :=
    (contMDiffAt_iff_contDiffAt.1 ((hψ.contMDiffAt_fibreInv h2).comp z.2 hg')).comp z
      contDiffAt_snd
  have hc : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => z.1 * φ z.2) z :=
    contDiffAt_fst.mul (hφ.contDiffAt.comp z contDiffAt_snd)
  have hY : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => fibreInv ψ (g z.2) +
      (z.1 * φ z.2) • (fibreInv ψ (g' z.2) - fibreInv ψ (g z.2))) z :=
    hX.add (hc.smul (hX'.sub hX))
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun z : ℝ × ℝ × ℝ => ψ (fibreInv ψ (g z.2) +
      (z.1 * φ z.2) • (fibreInv ψ (g' z.2) - fibreInv ψ (g z.2)))) z :=
    hψ.contMDiff.contMDiffAt.comp z hY.contMDiffAt
  refine h3.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun z : ℝ × ℝ × ℝ => g z.2) z :=
    ContinuousAt.comp (f := Prod.snd) hg.continuousAt continuousAt_snd
  filter_upwards [hcont.preimage_mem_nhds (hψ.isOpen_range.mem_nhds h1)] with w hw
  exact chartMix_of_mem_range hψ hw w.1

omit [IsManifold I ∞ M] in
/-- The mixed band is smooth, jointly in the time and the parameters, within a set on which the
first band is smooth, at the parameters which are not in the support of the cut-off. -/
theorem contMDiffWithinAt_chartMix_of_notMem {D : Set (ℝ × ℝ)} {z : ℝ × ℝ × ℝ}
    (hg : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) I ∞ g D z.2) (hz : z.2 ∉ tsupport φ) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun z : ℝ × ℝ × ℝ => chartMix ψ φ g g' z.1 z.2)
      (univ ×ˢ D) z := by
  have hsnd : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Prod.snd : ℝ × ℝ × ℝ → ℝ × ℝ)
      (univ ×ˢ D) z :=
    (contDiff_snd.contMDiff (n := ∞)).contMDiffAt.contMDiffWithinAt
  have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun z : ℝ × ℝ × ℝ => g z.2) (univ ×ˢ D) z :=
    ContMDiffWithinAt.comp (g := g) z hg hsnd fun w hw => hw.2
  refine h2.congr_of_eventuallyEq ?_
    (chartMix_of_eq_zero (image_eq_zero_of_notMem_tsupport hz) z.1)
  have hopen : IsOpen {w : ℝ × ℝ × ℝ | w.2 ∉ tsupport φ} :=
    (isClosed_tsupport φ).isOpen_compl.preimage continuous_snd
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hz)] with w hw
  exact chartMix_of_eq_zero (image_eq_zero_of_notMem_tsupport hw) w.1

/-- **The mixed band is smooth on a strip**, jointly in the time and the parameters, if the two
bands are smooth on the strip and map the points of the support of the cut-off, which are
interior points of the strip, into the chart. -/
theorem contMDiffOn_chartMix_strip (hψ : IsFibreChart o p e ψ) {D : Set (ℝ × ℝ)}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ g D) (hg' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ g' D)
    (hφ : ContDiff ℝ ∞ φ)
    (hR : ∀ q ∈ tsupport φ, q ∈ D → D ∈ 𝓝 q ∧ g q ∈ range ψ ∧ g' q ∈ range ψ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun z : ℝ × ℝ × ℝ => chartMix ψ φ g g' z.1 z.2)
      (univ ×ˢ D) := by
  intro z hz
  by_cases hzs : z.2 ∈ tsupport φ
  · obtain ⟨hD, h1, h2⟩ := hR _ hzs hz.2
    exact (contMDiffAt_chartMix hψ (hg.contMDiffAt hD) (hg'.contMDiffAt hD) hφ h1
      h2).contMDiffWithinAt
  · exact contMDiffWithinAt_chartMix_of_notMem (hg z.2 hz.2) hzs

/-! ### The differential of the mixed band -/

/-- The differential of a map of the plane of parameters into `M`, at a parameter at which the
map is smooth and which it maps into a fibre chart, is the differential of the chart applied to
the derivative of the map read in the chart. -/
theorem mfderiv_apply_of_contMDiffAt (hψ : IsFibreChart o p e ψ) {b : ℝ × ℝ → M} {x : ℝ × ℝ}
    (hb : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ b x) (hx : b x ∈ range ψ) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I b x v : E) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (fibreInv ψ (b x))
        (fderiv ℝ (fun y => fibreInv ψ (b y)) x v) := by
  have hev : b =ᶠ[𝓝 x] ψ ∘ fun y => fibreInv ψ (b y) := by
    filter_upwards [hb.continuousAt.preimage_mem_nhds (hψ.isOpen_range.mem_nhds hx)] with y hy
    exact (hψ.apply_fibreInv hy).symm
  have hB : ContDiffAt ℝ ∞ (fun y => fibreInv ψ (b y)) x :=
    contMDiffAt_iff_contDiffAt.1 ((hψ.contMDiffAt_fibreInv hx).comp x hb)
  have hBd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun y => fibreInv ψ (b y)) x :=
    (hB.differentiableAt (by simp)).mdifferentiableAt
  have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (fibreInv ψ (b x)) :=
    hψ.contMDiff.mdifferentiable (by simp) _
  have hcomp := mfderiv_comp x hψd hBd
  have h1 := hev.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)
  rw [mfderiv_eq_fderiv] at hcomp
  exact DFunLike.congr_fun (h1.trans hcomp) v

/-- The differential of a map of the plane of parameters into `M`, at a parameter at which the
map is smooth and which it maps into a fibre chart, is injective exactly when the derivative of
the map read in the chart is. -/
theorem injective_mfderiv_iff_fderiv_fibreInv (hψ : IsFibreChart o p e ψ) {b : ℝ × ℝ → M}
    {x : ℝ × ℝ} (hb : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ b x) (hx : b x ∈ range ψ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b x) ↔
      Injective (fderiv ℝ (fun y => fibreInv ψ (b y)) x) := by
  have happ := mfderiv_apply_of_contMDiffAt hψ hb hx
  have hinjψ : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (fibreInv ψ (b x))) :=
    injective_mfderiv_of_preservesAt (hψ.preserves (fibreInv ψ (b x)))
  constructor
  · intro h v w hvw
    apply h
    have hv := happ v
    rw [hvw] at hv
    exact hv.trans (happ w).symm
  · intro h v w hvw
    apply h
    apply hinjψ
    exact (happ v).symm.trans (hvw.trans (happ w))

/-- The derivative of a mix `P + w • (P' - P)` of two maps into a vector space, at a point where
the two maps agree: the mix of the derivatives. -/
theorem hasFDerivAt_add_smul_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P P' : ℝ × ℝ → V} {w : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {A B : ℝ × ℝ →L[ℝ] V}
    {w' : ℝ × ℝ →L[ℝ] ℝ} (hP : HasFDerivAt P A x) (hP' : HasFDerivAt P' B x)
    (hw : HasFDerivAt w w' x) (hx : P x = P' x) :
    HasFDerivAt (fun q => P q + w q • (P' q - P q)) ((1 - w x) • A + w x • B) x := by
  have h := hP.add (hw.smul (hP'.sub hP))
  have e : (1 - w x) • A + w x • B = A + (w x • (B - A) + w'.smulRight (P' x - P x)) := by
    rw [← hx, sub_self, ContinuousLinearMap.smulRight_zero, add_zero]
    module
  rw [e]
  exact h

/-- **The mixed band is immersed** at a parameter at which the two bands agree, are smooth and
lie in the chart, as soon as the convex combination of their derivatives read in the chart, with
the weight of the mix, is injective. -/
theorem injective_mfderiv_chartMix (hψ : IsFibreChart o p e ψ) {x : ℝ × ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g x) (hg' : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g' x)
    (hφ : ContDiff ℝ ∞ φ) (h1 : g x ∈ range ψ) (hx : g x = g' x) (u : ℝ)
    (hinj : Injective ((1 - u * φ x) • fderiv ℝ (fun y => fibreInv ψ (g y)) x +
      (u * φ x) • fderiv ℝ (fun y => fibreInv ψ (g' y)) x)) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (chartMix ψ φ g g' u) x) := by
  have h2 : g' x ∈ range ψ := hx ▸ h1
  have hι : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun y : ℝ × ℝ => (u, y)) x :=
    ((contDiff_const.prodMk contDiff_id).contMDiff (n := ∞)).contMDiffAt
  have hb : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (chartMix ψ φ g g' u) x :=
    ContMDiffAt.comp (g := fun z : ℝ × ℝ × ℝ => chartMix ψ φ g g' z.1 z.2) x
      (contMDiffAt_chartMix hψ (z := (u, x)) hg hg' hφ h1 h2) hι
  rw [injective_mfderiv_iff_fderiv_fibreInv hψ hb (chartMix_mem_range hψ h1 u)]
  have hP : ContDiffAt ℝ ∞ (fun y => fibreInv ψ (g y)) x :=
    contMDiffAt_iff_contDiffAt.1 ((hψ.contMDiffAt_fibreInv h1).comp x hg)
  have hP' : ContDiffAt ℝ ∞ (fun y => fibreInv ψ (g' y)) x :=
    contMDiffAt_iff_contDiffAt.1 ((hψ.contMDiffAt_fibreInv h2).comp x hg')
  have hw : HasFDerivAt (fun q => u * φ q) (u • fderiv ℝ φ x) x :=
    ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).const_mul u
  have hQ := hasFDerivAt_add_smul_sub (hP.differentiableAt (by simp)).hasFDerivAt
    (hP'.differentiableAt (by simp)).hasFDerivAt hw (congrArg (fibreInv ψ) hx)
  have hev : (fun y => fibreInv ψ (chartMix ψ φ g g' u y)) =ᶠ[𝓝 x] fun q =>
      fibreInv ψ (g q) + (u * φ q) • (fibreInv ψ (g' q) - fibreInv ψ (g q)) := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds (hψ.isOpen_range.mem_nhds h1)] with y hy
    exact fibreInv_chartMix hψ hy u
  rw [hev.fderiv_eq, hQ.fderiv]
  exact hinj

end Skein.ChartMix

namespace Skein.KRel

open Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}

/-! ### Germs of tangles along their cores -/

/-- The differential of a germ of a tangle is injective along the cores. -/
theorem IsTangleGerm.injective_modelDerivWithin (hg : IsTangleGerm I X c a)
    (k : Fin n ⊕ Fin m) {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k) :
    Injective (Manifold.modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) (Sum.elim c a k)
      (coreDom k ×ˢ univ) (s, 0)) := by
  rcases k with i | j
  · have h := hg.closed.2.2.1 i s
    rw [Manifold.modelDerivWithin, coreDom_inl, univ_prod_univ, mfderivWithin_univ]
    exact h
  · exact hg.injective_mfderivWithin j s hs

/-- The closed components of a germ of a tangle have period `1`. -/
theorem IsTangleGerm.elim_add_one (hg : IsTangleGerm I X c a) {k : Fin n ⊕ Fin m}
    (hk : k.isLeft) (s t : ℝ) : Sum.elim c a k (s + 1, t) = Sum.elim c a k (s, t) := by
  obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
  exact hg.closed.2.1 i s t

/-- A parameter of a component of a germ of a tangle one of whose translates by an integer is an
interior parameter is an interior parameter, with the same core point. -/
theorem IsTangleGerm.mem_interior_coreDom_of_add_intCast (hg : IsTangleGerm I X c a)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k) {z : ℤ}
    (hz : s + z ∈ interior (coreDom (n := n) (m := m) k)) :
    s ∈ interior (coreDom (n := n) (m := m) k) ∧ core c a k (s + z) = core c a k s := by
  rcases k with i | j
  · refine ⟨by simp, ?_⟩
    exact apply_add_int_of_periodic (hg.closed.2.1 i) z s 0
  · rw [coreDom_inr, interior_Icc] at hz
    rw [coreDom_inr] at hs
    have h1 : (-1 : ℝ) < z := by linarith [hz.1, hs.2]
    have h2 : (z : ℝ) < 1 := by linarith [hz.2, hs.1]
    have h3 : (-1 : ℤ) < z := by exact_mod_cast h1
    have h4 : z < 1 := by exact_mod_cast h2
    obtain rfl : z = 0 := by omega
    rw [Int.cast_zero, add_zero] at hz ⊢
    exact ⟨by rw [coreDom_inr, interior_Icc]; exact hz, rfl⟩

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- The sets swept out by the thin bands of a germ depend only on the germ near the cores. -/
theorem thinBand_sets_congr {L : Type*} {w τ : ℝ} (hw : 0 < w) (hwτ : w ≤ τ)
    (h : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t, |t| ≤ τ →
      Sum.elim c' a' k (s, t) = Sum.elim c a k (s, t)) (σ : Fin m → Bool → L) :
    (bandSystemSet (thinBand w c') (thinBand w a'), bandEnds (thinBand w a') σ) =
      (bandSystemSet (thinBand w c) (thinBand w a), bandEnds (thinBand w a) σ) := by
  have hwt : ∀ t : ℝ, |t| ≤ 1 → |w * t| ≤ τ := fun t ht => by
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le ht).trans hwτ
  have hc : ∀ i s t, |t| ≤ 1 → thinBand w c' i (s, t) = thinBand w c i (s, t) :=
    fun i s t ht => by
      rw [thinBand_apply, thinBand_apply]
      exact h (Sum.inl i) s (mem_univ s) _ (hwt t ht)
  have ha : ∀ j, ∀ p ∈ bandRect, thinBand w a' j p = thinBand w a j p := by
    rintro j ⟨s, t⟩ hp
    rw [thinBand_apply, thinBand_apply]
    exact h (Sum.inr j) s hp.1 _ (hwt t (abs_le.2 hp.2))
  have hset : bandSet (thinBand w c') = bandSet (thinBand w c) := by
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, (hc i s t ht).symm⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, hc i s t ht⟩
  rw [bandSystemSet, bandSystemSet, hset, arcBandSet_congr ha, bandEnds_congr ha σ]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-! ### The family -/

/-- **The family of the convex combinations.**  Let two germs of tangles have the same cores,
coincide off the arc `[s₁, s₂]` of the component `k₀`, which lies over a wall chart, and be
exactly vertical at the wall, and let every convex combination of their transversal derivatives
along the arc, read in the chart, be independent of the velocity of the core.  Then there is a
family of germs of tangles with the cores of the two germs, exactly vertical at the wall up to
one width at all times, which starts at the first germ and ends at a germ which agrees with the
second one near the cores. -/
theorem exists_family_of_convex {o : Manifold.Orientation I S} {W : Set S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) (hg' : IsTangleGerm I X c' a') (hcore : SameCores c c' a a')
    {k₀ : Fin n ⊕ Fin m} {s₁ s₂ : ℝ} (hle : s₁ ≤ s₂) (hlt : s₂ < s₁ + 1)
    (h12 : Icc s₁ s₂ ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hsrc : ∀ s ∈ Icc s₁ s₂, (core c a k₀ s).1 ∈ e.source)
    (hoff : EqOffArc c c' a a' k₀ s₁ s₂)
    {τ : ℝ} (hτ : 0 < τ) (hex : IsExactAtWall W c a τ) (hex' : IsExactAtWall W c' a' τ)
    (hconv : ∀ s ∈ Icc s₁ s₂, ∀ v J J' : EuclideanSpace ℝ (Fin 3),
      HasDerivAt (fun s' => fibreInv ψ (core c a k₀ s')) v s →
      HasDerivAt (fun t => fibreInv ψ (Sum.elim c a k₀ (s, t))) J 0 →
      HasDerivAt (fun t => fibreInv ψ (Sum.elim c' a' k₀ (s, t))) J' 0 →
      ∀ r ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![v, (1 - r) • J + r • J']) :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ) (τ' : ℝ), 0 < τ' ∧
      IsTangleGermFamily I X C A ∧ (∀ u ∈ Icc (0 : ℝ) 1, SameCores (C u) c (A u) a) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsExactAtWall W (C u) (A u) τ') ∧
      (∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t,
        Sum.elim (C 0) (A 0) k (s, t) = Sum.elim c a k (s, t)) ∧
      ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t, |t| ≤ τ' →
        Sum.elim (C 1) (A 1) k (s, t) = Sum.elim c' a' k (s, t) := by
  classical
  have hF := hψ.isFibreChart
  have hsm : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (Sum.elim c a k)
      (coreDom k ×ˢ univ) := IsTangleGerm.contMDiffOn_sum (γ := Sum.elim c a) hg
  have hsm' : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (Sum.elim c' a' k)
      (coreDom k ×ˢ univ) := IsTangleGerm.contMDiffOn_sum (γ := Sum.elim c' a') hg'
  obtain ⟨f, hf⟩ : ∃ f : ℝ × ℝ → S × ℝ, f = Sum.elim c a k₀ := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : ℝ × ℝ → S × ℝ, f' = Sum.elim c' a' k₀ := ⟨_, rfl⟩
  have hfsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ f (coreDom k₀ ×ˢ univ) :=
    hf ▸ hsm k₀
  have hfsm' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ f' (coreDom k₀ ×ˢ univ) :=
    hf' ▸ hsm' k₀
  have hper : k₀.isLeft → ∀ s t, f (s + 1, t) = f (s, t) := fun h s t => by
    rw [hf]
    exact hg.elim_add_one h s t
  have hper' : k₀.isLeft → ∀ s t, f' (s + 1, t) = f' (s, t) := fun h s t => by
    rw [hf']
    exact hg'.elim_add_one h s t
  have hfcore : ∀ s, f (s, 0) = core c a k₀ s := fun s => by rw [hf, core_eq_elim]
  have hcoref : ∀ s ∈ coreDom (n := n) (m := m) k₀, f (s, 0) = f' (s, 0) := fun s hs => by
    have h := hcore k₀ s hs
    rwa [core_eq_elim, core_eq_elim, ← hf, ← hf'] at h
  -- the width of the window in the parameter of the core
  obtain ⟨ε, hε, hε1, hεG⟩ : ∃ ε : ℝ, 0 < ε ∧ s₂ - s₁ + 2 * ε < 1 ∧
      ∀ s ∈ Icc (s₁ - ε) (s₂ + ε), s ∈ interior (coreDom (n := n) (m := m) k₀) ∧
        (core c a k₀ s).1 ∈ e.source := by
    have hGopen : IsOpen (interior (coreDom (n := n) (m := m) k₀) ∩
        (fun s => (core c a k₀ s).1) ⁻¹' e.source) :=
      (continuous_fst.comp_continuousOn
        ((hg.continuousOn_core k₀).mono interior_subset)).isOpen_inter_preimage
        isOpen_interior e.open_source
    obtain ⟨δ, hδ, hδG⟩ := isCompact_Icc.exists_thickening_subset_open hGopen
      (fun s hs => ⟨h12 hs, hsrc s hs⟩)
    have hεδ : min (δ / 2) ((1 - (s₂ - s₁)) / 4) < δ :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨min (δ / 2) ((1 - (s₂ - s₁)) / 4), lt_min (by positivity) (by linarith), ?_,
      fun s hs => hδG ?_⟩
    · have := min_le_right (δ / 2) ((1 - (s₂ - s₁)) / 4)
      linarith
    · rw [Metric.mem_thickening_iff]
      rcases lt_or_ge s s₁ with h | h
      · refine ⟨s₁, left_mem_Icc.2 hle, ?_⟩
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1]
      · rcases le_or_gt s s₂ with h' | h'
        · exact ⟨s, ⟨h, h'⟩, by rw [dist_self]; exact hδ⟩
        · refine ⟨s₂, right_mem_Icc.2 hle, ?_⟩
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hs.2]
  -- the window function
  obtain ⟨Λ, Sμ, hΛ, hΛper, hΛ01, hΛ1, hS, hSper, hΛS, hSz⟩ :=
    exists_periodic_arc_window hle hε hε1
  have hΛz : ∀ (z : ℤ) (s : ℝ), Λ (s + z) = Λ s := fun z s => by
    have h : Function.Periodic Λ 1 := hΛper
    simpa using h.int_mul z s
  -- the parameters of the window are interior parameters whose core points lie in the chart
  have hW3 : ∀ s ∈ Sμ ∩ coreDom (n := n) (m := m) k₀,
      s ∈ interior (coreDom (n := n) (m := m) k₀) ∧ f (s, 0) ∈ range ψ := by
    rintro s ⟨hsS, hsD⟩
    obtain ⟨z, hz⟩ := hSz s hsS
    obtain ⟨h1, h2⟩ := hεG _ hz
    obtain ⟨h3, h4⟩ := hg.mem_interior_coreDom_of_add_intCast hsD h1
    refine ⟨h3, hψ.mem_range_iff.2 ?_⟩
    rw [hfcore, ← h4]
    exact h2
  -- the width of the window across the cores
  obtain ⟨η₁, hη₁, hη₁R⟩ := exists_pos_forall_mem_of_core_mem k₀ hS (fun _ => hSper)
    hfsm.continuousOn hper hF.isOpen_range (fun s hs => (hW3 s hs).2)
  obtain ⟨η₂, hη₂, hη₂R⟩ := exists_pos_forall_mem_of_core_mem k₀ hS (fun _ => hSper)
    hfsm'.continuousOn hper' hF.isOpen_range
    (fun s hs => by rw [← hcoref s hs.2]; exact (hW3 s hs).2)
  obtain ⟨η, hη, hη1, hη2, hητ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ τ :=
    ⟨min (min η₁ η₂) τ, lt_min (lt_min hη₁ hη₂) hτ, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hR : ∀ s ∈ Sμ ∩ coreDom (n := n) (m := m) k₀, ∀ t, |t| ≤ η →
      f (s, t) ∈ range ψ ∧ f' (s, t) ∈ range ψ := fun s hs t ht =>
    ⟨hη₁R s hs t (ht.trans hη1), hη₂R s hs t (ht.trans hη2)⟩
  -- the cut-off
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℝ × ℝ → ℝ, φ = fun q => Λ q.1 * transBump η q.2 := ⟨_, rfl⟩
  have hφapp : ∀ s t, φ (s, t) = Λ s * transBump η t := fun s t => by rw [hφdef]
  have hφ : ContDiff ℝ ∞ φ := by
    rw [hφdef]
    exact (hΛ.comp contDiff_fst).mul ((contDiff_transBump η).comp contDiff_snd)
  have hφne : ∀ q : ℝ × ℝ, φ q ≠ 0 → q.1 ∈ Sμ ∧ |q.2| < η := by
    rintro ⟨s, t⟩ hq
    rw [hφapp] at hq
    refine ⟨hΛS _ fun h0 => hq (by rw [h0, zero_mul]), ?_⟩
    by_contra hlt'
    exact hq (by rw [transBump_of_le_abs hη (not_lt.1 hlt'), mul_zero])
  have hφR : ∀ q : ℝ × ℝ, q.1 ∈ coreDom (n := n) (m := m) k₀ → φ q ≠ 0 →
      f q ∈ range ψ ∧ f' q ∈ range ψ := fun q hq hne =>
    hR q.1 ⟨(hφne q hne).1, hq⟩ q.2 (hφne q hne).2.le
  have hφsupp : ∀ q ∈ tsupport φ, q.1 ∈ Sμ ∧ |q.2| ≤ η := by
    have hcl : IsClosed {q : ℝ × ℝ | q.1 ∈ Sμ ∧ |q.2| ≤ η} :=
      (hS.preimage continuous_fst).inter
        (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)
    have hsub : Function.support φ ⊆ {q : ℝ × ℝ | q.1 ∈ Sμ ∧ |q.2| ≤ η} := fun q hq =>
      ⟨(hφne q hq).1, (hφne q hq).2.le⟩
    exact fun q hq => closure_minimal hsub hcl hq
  have hφ01 : ∀ s, φ (s, 0) ∈ Icc (0 : ℝ) 1 := fun s => by
    rw [hφapp]
    exact ⟨mul_nonneg (hΛ01 s).1 (transBump_mem_Icc η 0).1,
      mul_le_one₀ (hΛ01 s).2 (transBump_mem_Icc η 0).1 (transBump_mem_Icc η 0).2⟩
  -- the mixed component
  obtain ⟨Fm, hFm⟩ : ∃ Fm : ℝ → ℝ × ℝ → S × ℝ, Fm = fun u => ChartMix.chartMix ψ φ f f' u :=
    ⟨_, rfl⟩
  have hFm_eq0 : ∀ u (q : ℝ × ℝ), φ q = 0 → Fm u q = f q := fun u q h => by
    rw [hFm]
    exact ChartMix.chartMix_of_eq_zero h u
  have hFm_of_eq : ∀ u (q : ℝ × ℝ), q.1 ∈ coreDom (n := n) (m := m) k₀ → f q = f' q →
      Fm u q = f q := fun u q hq h => by
    rw [hFm]
    exact ChartMix.chartMix_of_eq hF (fun hne => (hφR q hq hne).1) h u
  have hFm_core : ∀ u, ∀ s ∈ coreDom (n := n) (m := m) k₀, Fm u (s, 0) = f (s, 0) :=
    fun u s hs => hFm_of_eq u (s, 0) hs (hcoref s hs)
  have hFm_smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × ℝ × ℝ => Fm z.1 z.2) (univ ×ˢ (coreDom k₀ ×ˢ univ)) := by
    rw [hFm]
    refine ChartMix.contMDiffOn_chartMix_strip hF hfsm hfsm' hφ fun q hq hqD => ?_
    obtain ⟨hqS, hqη⟩ := hφsupp q hq
    obtain ⟨hint, -⟩ := hW3 q.1 ⟨hqS, hqD.1⟩
    obtain ⟨h1, h2⟩ := hR q.1 ⟨hqS, hqD.1⟩ q.2 hqη
    exact ⟨prod_mem_nhds (mem_interior_iff_mem_nhds.1 hint) Filter.univ_mem, h1, h2⟩
  -- the family
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ → Fin n ⊕ Fin m → ℝ × ℝ → S × ℝ,
      Γ = fun u => Function.update (Sum.elim c a) k₀ (Fm u) := ⟨_, rfl⟩
  have hΓself : ∀ u, Γ u k₀ = Fm u := fun u => by rw [hΓ]; exact Function.update_self ..
  have hΓne : ∀ u k, k ≠ k₀ → Γ u k = Sum.elim c a k := fun u k hk => by
    rw [hΓ]
    exact Function.update_of_ne hk ..
  have helim : ∀ u k, Sum.elim (fun i => Γ u (Sum.inl i)) (fun j => Γ u (Sum.inr j)) k = Γ u k :=
    fun u k => by cases k <;> rfl
  have hΓcore : ∀ u k, ∀ s ∈ coreDom (n := n) (m := m) k, Γ u k (s, 0) = core c a k s := by
    intro u k s hs
    by_cases hk : k = k₀
    · subst k
      rw [hΓself, hFm_core u s hs, hfcore]
    · rw [hΓne u k hk, core_eq_elim]
  have hΓ_smooth : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × ℝ × ℝ => Γ z.1 k z.2) (univ ×ˢ (coreDom k ×ˢ univ)) := by
    intro k
    by_cases hk : k = k₀
    · subst k
      simp only [hΓself]
      exact hFm_smooth
    · simp only [hΓne _ k hk]
      have hsnd : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
          (Prod.snd : ℝ × ℝ × ℝ → ℝ × ℝ) (univ ×ˢ (coreDom k ×ˢ univ)) :=
        (contDiff_snd.contMDiff (n := ∞)).contMDiffOn
      exact (hsm k).comp hsnd fun z hz => hz.2
  -- the ends of an arc are not parameters of the window
  have hend : ∀ j, Sum.inr j = k₀ → ∀ t ∈ ({0, 1} : Set ℝ), ∀ u s, Fm u (t, s) = a j (t, s) := by
    intro j hj t ht u s
    have hfj : f = a j := by rw [hf, ← hj]; rfl
    rw [← hfj]
    refine hFm_eq0 u (t, s) ?_
    by_contra hne
    have ht' : t ∈ coreDom (n := n) (m := m) k₀ := by
      rw [← hj, coreDom_inr]
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    have hint := (hW3 t ⟨(hφne _ hne).1, ht'⟩).1
    rw [← hj, coreDom_inr, interior_Icc] at hint
    rcases ht with rfl | rfl
    · exact lt_irrefl _ hint.1
    · exact lt_irrefl _ hint.2
  -- the members of the family are germs of tangles
  have hgerm : ∀ u ∈ Icc (0 : ℝ) 1,
      IsTangleGerm I X (fun i => Γ u (Sum.inl i)) fun j => Γ u (Sum.inr j) := by
    intro u hu
    refine hg.of_sameCores (γ := Γ u) (fun k => ?_) (fun i s t => ?_)
      (fun k s hs => hΓcore u k s hs) (fun k s hs => ?_) (fun j t ht s => ?_)
      (fun j t ht s => ?_) (fun j t ht => ?_)
    · have hι : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun q : ℝ × ℝ => (u, q))
          (coreDom (n := n) (m := m) k ×ˢ univ) :=
        ((contDiff_const.prodMk contDiff_id).contMDiff (n := ∞)).contMDiffOn
      exact (hΓ_smooth k).comp hι fun q hq => ⟨mem_univ _, hq⟩
    · by_cases hk : Sum.inl i = k₀
      · have hl : k₀.isLeft := by rw [← hk]; rfl
        rw [hk, hΓself, hFm]
        exact ChartMix.chartMix_congr (by rw [hφapp, hφapp, hΛper]) (hper hl s t)
          (hper' hl s t) u
      · rw [hΓne u _ hk]
        exact hg.closed.2.1 i s t
    · by_cases hk : k = k₀
      · subst k
        rw [hΓself]
        by_cases hsS : s ∈ Sμ
        · obtain ⟨hint, hr⟩ := hW3 s ⟨hsS, hs⟩
          have hD : coreDom (n := n) (m := m) k₀ ×ˢ (univ : Set ℝ) ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
            prod_mem_nhds (mem_interior_iff_mem_nhds.1 hint) Filter.univ_mem
          have hfs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ f (s, 0) :=
            hfsm.contMDiffAt hD
          have hfs' : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ f' (s, 0) :=
            hfsm'.contMDiffAt hD
          have hr' : f' (s, 0) ∈ range ψ := hcoref s hs ▸ hr
          rw [Manifold.modelDerivWithin, mfderivWithin_of_mem_nhds hD, hFm]
          refine ChartMix.injective_mfderiv_chartMix hF hfs hfs' hφ hr (hcoref s hs) u ?_
          -- the derivatives of the two germs read in the chart
          have hP : HasFDerivAt (fun y => fibreInv ψ (f y))
              (fderiv ℝ (fun y => fibreInv ψ (f y)) (s, 0)) (s, 0) :=
            ((contMDiffAt_iff_contDiffAt.1 ((hF.contMDiffAt_fibreInv hr).comp (s, 0)
              hfs)).differentiableAt (by simp)).hasFDerivAt
          have hP' : HasFDerivAt (fun y => fibreInv ψ (f' y))
              (fderiv ℝ (fun y => fibreInv ψ (f' y)) (s, 0)) (s, 0) :=
            ((contMDiffAt_iff_contDiffAt.1 ((hF.contMDiffAt_fibreInv hr').comp (s, 0)
              hfs')).differentiableAt (by simp)).hasFDerivAt
          obtain ⟨A, hA⟩ : ∃ A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
              A = fderiv ℝ (fun y => fibreInv ψ (f y)) (s, 0) := ⟨_, rfl⟩
          obtain ⟨B, hB⟩ : ∃ B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
              B = fderiv ℝ (fun y => fibreInv ψ (f' y)) (s, 0) := ⟨_, rfl⟩
          obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = u * φ (s, 0) := ⟨_, rfl⟩
          rw [← hA, ← hB, ← hrdef]
          rw [← hA] at hP
          rw [← hB] at hP'
          have hr01 : r ∈ Icc (0 : ℝ) 1 := by
            rw [hrdef]
            exact ⟨mul_nonneg hu.1 (hφ01 s).1, mul_le_one₀ hu.2 (hφ01 s).1 (hφ01 s).2⟩
          have hι1 : HasDerivAt (fun s' : ℝ => ((s', 0) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) s :=
            (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
          have hι2 : HasDerivAt (fun t : ℝ => ((s, t) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) 0 :=
            (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))
          have hv₀ := hP.comp_hasDerivAt s hι1
          have hv₀' := hP'.comp_hasDerivAt s hι1
          have hJ₀ := hP.comp_hasDerivAt (0 : ℝ) hι2
          have hJ₀' := hP'.comp_hasDerivAt (0 : ℝ) hι2
          have hv : HasDerivAt (fun s' => fibreInv ψ (f (s', 0))) (A (1, 0)) s := hv₀
          have hv' : HasDerivAt (fun s' => fibreInv ψ (f' (s', 0))) (B (1, 0)) s := hv₀'
          have hJ : HasDerivAt (fun t => fibreInv ψ (f (s, t))) (A (0, 1)) 0 := hJ₀
          have hJ' : HasDerivAt (fun t => fibreInv ψ (f' (s, t))) (B (0, 1)) 0 := hJ₀'
          have hBv : B (1, 0) = A (1, 0) := by
            have hev : (fun s' => fibreInv ψ (f (s', 0))) =ᶠ[𝓝 s]
                fun s' => fibreInv ψ (f' (s', 0)) := by
              filter_upwards [mem_interior_iff_mem_nhds.1 hint] with s' hs'
              rw [hcoref s' hs']
            exact (hv'.congr_of_eventuallyEq hev).unique hv
          have hlin : LinearIndependent ℝ ![A (1, 0), (1 - r) • A (0, 1) + r • B (0, 1)] := by
            by_cases harc : ∃ s' ∈ Icc s₁ s₂, SameParam k₀ k₀ s s'
            · obtain ⟨s', hs', -, hss'⟩ := harc
              -- a translate of `s` by an integer lies in the arc
              obtain ⟨z, hz, hzf, hzf'⟩ : ∃ z : ℤ, s' = s + z ∧
                  (∀ y t, f (y + z, t) = f (y, t)) ∧ ∀ y t, f' (y + z, t) = f' (y, t) := by
                rcases hss' with rfl | ⟨hleft, z, rfl⟩
                · exact ⟨0, by simp, fun y t => by simp, fun y t => by simp⟩
                · exact ⟨z, rfl, apply_add_int_of_periodic (hper hleft) z,
                    apply_add_int_of_periodic (hper' hleft) z⟩
              subst hz
              refine hconv (s + z) hs' (A (1, 0)) (A (0, 1)) (B (0, 1)) ?_ ?_ ?_ r hr01
              · have h1 : (fun s'' => fibreInv ψ (core c a k₀ s'')) =
                    fun s'' => fibreInv ψ (f (s'' - z, 0)) := by
                  funext s''
                  rw [← hfcore, ← hzf (s'' - z) 0, sub_add_cancel]
                rw [h1]
                exact HasDerivAt.comp_sub_const (s + z) (z : ℝ)
                  (f := fun s'' => fibreInv ψ (f (s'', 0)))
                  (by rw [add_sub_cancel_right]; exact hv)
              · have h1 : (fun t => fibreInv ψ (Sum.elim c a k₀ (s + z, t))) =
                    fun t => fibreInv ψ (f (s, t)) := funext fun t => by rw [← hf, hzf s t]
                rw [h1]
                exact hJ
              · have h1 : (fun t => fibreInv ψ (Sum.elim c' a' k₀ (s + z, t))) =
                    fun t => fibreInv ψ (f' (s, t)) := funext fun t => by rw [← hf', hzf' s t]
                rw [h1]
                exact hJ'
            · -- off the arc the two germs coincide
              have hJJ : B (0, 1) = A (0, 1) := by
                have h1 : (fun t => fibreInv ψ (f' (s, t))) = fun t => fibreInv ψ (f (s, t)) :=
                  funext fun t => by rw [hf, hf', hoff k₀ s hs harc t]
                rw [h1] at hJ'
                exact hJ'.unique hJ
              rw [hJJ, ← add_smul, sub_add_cancel, one_smul]
              refine Skein.linearIndependent_basis_of_injective A ?_
              rw [hA]
              refine (ChartMix.injective_mfderiv_iff_fderiv_fibreInv hF hfs hr).1 ?_
              have h2 := hg.injective_modelDerivWithin k₀ hs
              rwa [Manifold.modelDerivWithin, mfderivWithin_of_mem_nhds hD, ← hf] at h2
          refine Skein.injective_of_linearIndependent_basis _ ?_
          have e1 : ((1 - r) • A + r • B) (1, 0) = A (1, 0) := by
            rw [add_apply, smul_apply, smul_apply, hBv, ← add_smul, sub_add_cancel, one_smul]
          have e2 : ((1 - r) • A + r • B) (0, 1) = (1 - r) • A (0, 1) + r • B (0, 1) := rfl
          rw [e1, e2]
          exact hlin
        · -- off the window the mixed component is the given one
          have hev : Fm u =ᶠ[𝓝[coreDom k₀ ×ˢ univ] ((s, 0) : ℝ × ℝ)] f := by
            have hopen : IsOpen {q : ℝ × ℝ | q.1 ∉ Sμ} :=
              hS.isOpen_compl.preimage continuous_fst
            filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hsS)] with q hq
            exact hFm_eq0 u q (by_contra fun h => hq (hφne q h).1)
          rw [Manifold.modelDerivWithin, hev.mfderivWithin_eq (hFm_core u s hs), hf]
          exact hg.injective_modelDerivWithin k₀ hs
      · rw [hΓne u k hk]
        exact hg.injective_modelDerivWithin k hs
    · by_cases hk : Sum.inr j = k₀
      · have hfj : f = a j := by rw [hf, ← hk]; rfl
        have ht' : t ∈ coreDom (n := n) (m := m) k₀ := by rw [← hk]; exact ht
        rw [hk, hΓself]
        by_cases h0 : φ (t, s) = 0
        · rw [hFm_eq0 u _ h0, hfj]
          exact hg.mem_boundary_iff j t ht s
        · have hint := (hW3 t ⟨(hφne _ h0).1, ht'⟩).1
          rw [← hk, coreDom_inr, interior_Icc] at hint
          refine iff_of_false (fun hb => ?_) (fun h => ?_)
          · have h1 : Fm u (t, s) ∈ range ψ := by
              rw [hFm]
              exact ChartMix.chartMix_mem_range hF (hφR (t, s) ht' h0).1 u
            obtain ⟨q, hq⟩ := h1
            rw [← hq] at hb
            exact (ModelWithCorners.disjoint_interior_boundary (I := I.prod 𝓘(ℝ, ℝ))
              (M := S × ℝ)).le_bot ⟨hF.isInteriorPoint q, hb⟩
          · rcases h with rfl | rfl
            · exact lt_irrefl _ hint.1
            · exact lt_irrefl _ hint.2
      · rw [hΓne u _ hk]
        exact hg.mem_boundary_iff j t ht s
    · by_cases hk : Sum.inr j = k₀
      · rw [hk, hΓself, hend j hk t ht u s, hend j hk t ht u 0]
        exact (hg.end_vertical j t ht s).1
      · rw [hΓne u _ hk]
        exact (hg.end_vertical j t ht s).1
    · by_cases hk : Sum.inr j = k₀
      · have h1 : (fun s => (Γ u (Sum.inr j) (t, s)).2) = fun s => (a j (t, s)).2 :=
          funext fun s => by rw [hk, hΓself, hend j hk t ht u s]
        rw [h1]
        exact hg.end_upward j t ht
      · rw [hΓne u _ hk]
        exact hg.end_upward j t ht
  -- the family is exactly vertical at the wall
  have hτ' : 0 < η / 2 := by positivity
  have hexact : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      (core c a k s).1 ∈ W → (∀ t, |t| ≤ η / 2 → (Γ u k (s, t)).1 = (core c a k s).1) ∧
        StrictMonoOn (fun t => (Γ u k (s, t)).2) (Icc (-(η / 2)) (η / 2)) := by
    intro u hu k s hs hW
    obtain ⟨hv1, hm1⟩ := hex k s hs hW
    have hsub : Icc (-(η / 2)) (η / 2) ⊆ Icc (-τ) τ :=
      Icc_subset_Icc (by linarith) (by linarith)
    by_cases hk : k = k₀
    · subst k
      rw [hΓself]
      have hW' : (core c' a' k₀ s).1 ∈ W := by rw [← hcore k₀ s hs]; exact hW
      obtain ⟨hv2, hm2⟩ := hex' k₀ s hs hW'
      rw [← hcore k₀ s hs, ← hf'] at hv2
      rw [← hf'] at hm2
      rw [← hf] at hv1 hm1
      by_cases hΛ0 : Λ s = 0
      · have h0 : ∀ t, Fm u (s, t) = f (s, t) := fun t =>
          hFm_eq0 u (s, t) (by rw [hφapp, hΛ0, zero_mul])
        simp only [h0]
        exact ⟨fun t ht => hv1 t (by linarith), hm1.mono hsub⟩
      · have hsS : s ∈ Sμ := hΛS s hΛ0
        have hφt : ∀ t, |t| ≤ η / 2 → φ (s, t) = Λ s := fun t ht => by
          rw [hφapp, transBump_of_abs_le hη ht, mul_one]
        have hRt : ∀ t, |t| ≤ η / 2 → f (s, t) ∈ range ψ ∧ f' (s, t) ∈ range ψ :=
          fun t ht => hR s ⟨hsS, hs⟩ t (by linarith)
        have hfst : ∀ t, |t| ≤ η / 2 → (Fm u (s, t)).1 = (f (s, t)).1 := fun t ht => by
          rw [hFm]
          exact ChartMix.proj_chartMix hF (fun _ => hRt t ht)
            ((hv2 t (by linarith)).trans (hv1 t (by linarith)).symm) u
        have hh : ∀ x ∈ range ψ, chartHeight ψ x = x.2 := fun x hx => by
          rw [hF.chartHeight_eq hx, hψ.fibreInv_apply_two (hψ.mem_range_iff.1 hx)]
        have hsnd : ∀ t, |t| ≤ η / 2 → (Fm u (s, t)).2 =
            (1 - u * Λ s) * (f (s, t)).2 + u * Λ s * (f' (s, t)).2 := fun t ht => by
          obtain ⟨h1, h2⟩ := hRt t ht
          have h3 := ChartMix.chartHeight_chartMix (φ := φ) hF h1 h2 u
          rw [hh _ (ChartMix.chartMix_mem_range hF h1 u), hh _ h1, hh _ h2, hφt t ht] at h3
          rw [hFm]
          exact h3
        refine ⟨fun t ht => (hfst t ht).trans (hv1 t (by linarith)), ?_⟩
        have hr01 : u * Λ s ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hu.1 (hΛ01 s).1, mul_le_one₀ hu.2 (hΛ01 s).1 (hΛ01 s).2⟩
        exact (strictMonoOn_convex_combo (hm1.mono hsub) (hm2.mono hsub) hr01).congr
          fun t ht => (hsnd t (abs_le.2 ht)).symm
    · rw [hΓne u k hk]
      exact ⟨fun t ht => hv1 t (by linarith), hm1.mono hsub⟩
  refine ⟨fun u i => Γ u (Sum.inl i), fun u j => Γ u (Sum.inr j), η / 2, hτ',
    ⟨fun i => ?_, fun j => hΓ_smooth (Sum.inr j), hgerm⟩, fun u _ k s hs => ?_,
    fun u hu k s hs hW => ?_, fun k s hs t => ?_, fun k s hs t ht => ?_⟩
  · have h := hΓ_smooth (Sum.inl i)
    rw [coreDom_inl, univ_prod_univ, univ_prod_univ, contMDiffOn_univ] at h
    exact h
  · rw [core_eq_elim, helim]
    exact hΓcore u k s hs
  · have h1 : core (fun i => Γ u (Sum.inl i)) (fun j => Γ u (Sum.inr j)) k s = core c a k s := by
      rw [core_eq_elim, helim]
      exact hΓcore u k s hs
    rw [h1] at hW ⊢
    rw [helim]
    exact hexact u hu k s hs hW
  · rw [helim]
    by_cases hk : k = k₀
    · subst k
      rw [hΓself, hFm, ← hf]
      exact ChartMix.chartMix_zero hF fun hne => (hφR (s, t) hs hne).1
    · rw [hΓne 0 k hk]
  · rw [helim]
    by_cases hk : k = k₀
    · subst k
      rw [hΓself, ← hf']
      by_cases harc : ∃ s' ∈ Icc s₁ s₂, SameParam k₀ k₀ s s'
      · have hΛs : Λ s = 1 := by
          obtain ⟨s', hs', -, rfl | ⟨-, z, rfl⟩⟩ := harc
          · exact hΛ1 s hs'
          · rw [← hΛz z s]
            exact hΛ1 _ hs'
        have hφ1 : φ (s, t) = 1 := by
          rw [hφapp, hΛs, transBump_of_abs_le hη ht, mul_one]
        have hsS : s ∈ Sμ := hΛS s (by rw [hΛs]; exact one_ne_zero)
        rw [hFm]
        exact ChartMix.chartMix_one_of_eq_one hF (hR s ⟨hsS, hs⟩ t (by linarith)).2 hφ1
      · have h1 : f (s, t) = f' (s, t) := by rw [hf, hf', hoff k₀ s hs harc t]
        rw [hFm_of_eq 1 (s, t) hs h1, h1]
    · rw [hΓne 1 k hk]
      exact hoff k s hs (fun ⟨_, _, h, _⟩ => hk h) t

/-! ### The thin bands -/

/-- **Framings whose convex combinations are framings have equivalent thin bands.**  Two germs
of tangles with the same cores, which coincide off one arc of one core lying over a wall chart,
are both exactly vertical at the wall, and such that every convex combination of their two
transversal derivatives along the arc, read in the chart, is independent of the velocity of the
core: the stated tangles of their thin bands of small widths are equivalent under the moves of
the wall presentation, by a wall isotopy. -/
theorem thinWallEquiv_of_convex [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I (I.boundary S) c a) (hg' : IsTangleGerm I (I.boundary S) c' a')
    (hcore : SameCores c c' a a') (hgood : IsCoreGood o W c a)
    {k₀ : Fin n ⊕ Fin m} {s₁ s₂ : ℝ} (hle : s₁ ≤ s₂) (hlt : s₂ < s₁ + 1)
    (h12 : Icc s₁ s₂ ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hsrc : ∀ s ∈ Icc s₁ s₂, (core c a k₀ s).1 ∈ e.source)
    (hoff : EqOffArc c c' a a' k₀ s₁ s₂)
    {τ : ℝ} (hτ : 0 < τ) (hex : IsExactAtWall W c a τ) (hex' : IsExactAtWall W c' a' τ)
    (hconv : ∀ s ∈ Icc s₁ s₂, ∀ v J J' : EuclideanSpace ℝ (Fin 3),
      HasDerivAt (fun s' => fibreInv ψ (core c a k₀ s')) v s →
      HasDerivAt (fun t => fibreInv ψ (Sum.elim c a k₀ (s, t))) J 0 →
      HasDerivAt (fun t => fibreInv ψ (Sum.elim c' a' k₀ (s, t))) J' 0 →
      ∀ r ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![v, (1 - r) • J + r • J']) :
    ThinWallEquiv o W c c' a a' := by
  obtain ⟨C, A, τ', hτ', hG, hsame, hexact, h0, h1⟩ :=
    exists_family_of_convex hψ hg hg' hcore hle hlt h12 hsrc hoff hτ hex hex' hconv
  obtain ⟨w₀, hw₀, hw⟩ := hG.exists_pos_forall_isVerticalCrossing hE o hW
    (fun u hu => hgood.of_sameCores_on hg (hsame u hu)) hτ' hexact
  refine ⟨min w₀ τ', lt_min hw₀ hτ', fun w hwpos hwle σ T T' hT hT' => ?_⟩
  have hw0 : w ≤ w₀ := hwle.trans (min_le_left _ _)
  have hwτ : w ≤ τ' := hwle.trans (min_le_right _ _)
  refine wallEquiv_of_isWallIsotopic o (isWallIsotopic_of_thinBand_family (wd := fun _ => w)
    hG.contMDiff hG.contMDiffOn contDiff_const (fun u hu => (hw w hwpos hw0 u hu).1)
    (fun u hu => (hw w hwpos hw0 u hu).2) σ ?_ ?_)
  · rw [hT]
    exact (thinBand_sets_congr hwpos le_rfl (fun k s hs t _ => h0 k s hs t) σ).symm
  · rw [hT']
    exact (thinBand_sets_congr hwpos hwτ h1 σ).symm

end Skein.KRel
