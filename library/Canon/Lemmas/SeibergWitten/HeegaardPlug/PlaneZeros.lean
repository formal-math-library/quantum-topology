/-
Sections with the zeros of a page outside a plug.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurveSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagePlane
import Canon.Lemmas.SeibergWitten.VortexEnd.ExponentialSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.GraphEnds
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink

/-!
# Pages outside the plug as zeros

The pages outside a plug are holomorphic curves, so they are zeros of local sections of the spinor
line bundle. At late times such a page is a graph over the short orbit.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_mem_plane_iff`: a page near the short orbit.
* `SeibergWitten.HeegaardPlug.PlugField.exists_isPolynomialEnd_plane`: polynomials with these zeros.
* `SeibergWitten.HeegaardPlug.PlugField.exists_isMovingSectionAt_plane`: local sections.
-/

open Complex Filter Set Topology
open SeibergWitten.VortexEnd SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {σ : ℂ}

/-- **Pages near the short orbit.** In the coordinates of the tube a page outside the plug is the
graph of an exponential function. -/
theorem exists_mem_plane_iff (F : PlugField o ι a b c thin T L) (hT : 6 < T)
    (hTi : Irrational T) (σ₀ : ℂ) : ∃ k : ℂ, k ≠ 0 ∧ ∀ Z w : ℂ, ‖w‖ < F.short.radius →
      ((Z.re, F.short (Z.im, exp (F.short.rotation 0 * Z.im * I) * w)) ∈ F.plane σ₀ ↔
        w = expSheet (2 * π / T) (fun _ => k) Z) := by
  obtain ⟨κ, hκ, h1⟩ := F.exists_winding_tubeMap hT hTi
  refine ⟨κ * exp (2 * π / T * σ₀), mul_ne_zero hκ (exp_ne_zero _), fun Z w hw => ?_⟩
  have h2 := h1 Z w hw
  rw [F.tubeMap_eq, mul_comm (Z.im : ℂ)] at h2
  have h3 : exp (2 * π * Z / T) * exp (-((2 * π / T : ℝ) * Z)) = 1 := by
    rw [← exp_add]
    push_cast
    rw [← exp_zero]
    ring_nf
  change exp (2 * π / T * Z.re) * _ = _ ↔ _
  rw [mul_div_right_comm] at h2
  rw [h2, expSheet, div_eq_iff hκ]
  constructor
  · intro h
    linear_combination exp (-((2 * π / T : ℝ) * Z)) * h - w * h3
  · rintro rfl
    linear_combination exp (2 * π / T * σ₀) * κ * h3

/-- Pages outside the plug do not meet the short orbit. -/
theorem ne_short_of_mem_plane {p : ℝ × M} (h : p ∈ F.plane σ) (t : ℝ) :
    p.2 ≠ F.short (t, 0) := fun ht => by
  have h3 := mem_plane_iff.1 h
  rw [(F.winding_eq_zero_iff _).2 ⟨t, ht⟩] at h3
  exact exp_ne_zero _ h3.symm

/-- Pages outside the plug lie in the holomorphic coordinates there. -/
theorem mem_backBox (hT : 6 < T) (hσ : σ.im ∈ Ioo (5 / 2) (T + 1 / 2)) (w : ℂ) :
    (2 + I * σ, w) ∈
      {x : ℂ × ℂ | (x.2, 2 - x.1.re) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ} := by
  have h1 : 2 - (2 + I * σ).re = σ.im := by simp
  have h2 : (w, σ.im) ∈ F.back.source := by
    rw [F.back_source]
    exact ⟨⟨by linarith [hσ.1], hσ.2⟩, fun h => absurd h (not_le.2 hσ.1)⟩
  rw [mem_ofPred_eq, h1]
  refine ⟨h2, fun h => ?_⟩
  obtain ⟨t, ht, h3⟩ := F.winding_handles _ h
  rw [F.winding_back _ h2, ← zero_add (t * I : ℂ), ← ofReal_zero] at h3
  have h4 : σ.im = t := eq_of_exp_eq (by linarith) (abs_lt.2 ⟨by linarith [hσ.1, ht.2],
    by linarith [hσ.2, ht.1]⟩) h3
  linarith [hσ.1, ht.2]

variable [T2Space M]

/-- At late times a page outside the plug is **one more sheet** at the short orbit. -/
theorem exists_isPolynomialEnd_plane (F : PlugField o ι a b c thin T L) (hT : 6 < T)
    (hTi : Irrational T) {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    (hF : ∀ y ∈ F.short.image F.short.radius, ∀ k, e k y = F.frame k y)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ∀ y ∈ F.short.image F.short.radius, direction he u y = ![-1, 0, 0]) (σ₀ : ℂ) (k : ℕ)
    {r : ℝ} (hr : 0 < r) (hrF : r ≤ F.short.radius) :
    let T' := (F.short.congr hF).shrink hr hrF
    ∃ (c' : Unit → Fin (k + 1) → ℝ × ℝ → ℂ) (a' : Fin (k + 1) → ℂ → ℂ) (S₁ : ℝ),
      IsPolynomialEnd he u (fun _ => ![1, 0, 0]) (fun _ => T') (fun _ => k)
        (F.plane σ₀ ∩ {p | p.2 ∈ F.short.image r}) 1 c' ∧
      HasSheets T' (F.short.rotation 0) 1 S₁ (c' ()) a' ∧ HasRate (2 * π / T) S₁ a' 1 := by
  intro T'
  obtain ⟨m, hm⟩ := F.short_rotation
  obtain ⟨κ, hκ, hw⟩ := F.exists_mem_plane_iff hT hTi σ₀
  have hν : (F.short.rotation 0 : ℂ) = (2 * π / T : ℝ) + 2 * π * m := by
    rw [hm]
    push_cast
    ring
  obtain ⟨S₁, hS₁, hS₁0, hS₁r⟩ := exists_isSheets_expSheet (μ := 2 * π / T) (n := 1)
    (h := fun _ _ => κ) (by positivity) (fun _ => analyticAt_const) (fun _ => hκ)
    fun i j _ => Subsingleton.elim i j
  have hper (b : ℂ) : expSheet (2 * π / T) (fun _ => κ) (b + T'.period * I) =
      exp (-(F.short.rotation 0 * T'.period * I)) * expSheet (2 * π / T) (fun _ => κ) b := by
    have h1 : T'.period = 1 := F.short_period
    rw [h1, ofReal_one, one_mul, mul_one, expSheet_add_I, hν]
    congr 1
    exact exp_eq_exp_iff_exists_int.2 ⟨m, by ring⟩
  have hC : ∀ᶠ t₀ : ℝ in atTop, ∀ y, (t₀, y) ∈ F.plane σ₀ ∩ {p | p.2 ∈ F.short.image r} ↔
      ∃ _ : Fin 1, ∃ t : ℝ, y = T' (t, exp (F.short.rotation 0 * t * I) *
        expSheet (2 * π / T) (fun _ => κ) ⟨t₀, t⟩) := by
    filter_upwards [eventually_comap.1 ((hS₁.tendsto 0).norm.eventually_lt_const
      (by simpa using hr))] with t₀ hr' y
    constructor
    · rintro ⟨h1, ⟨t, w⟩, h2, rfl⟩
      have h3 := norm_exp_rotation (-t) (F.short.rotation 0) w
      have h4 : exp (F.short.rotation 0 * t * I) * (exp ((-t : ℝ) * F.short.rotation 0 * I) * w) =
          w := by
        rw [← mul_assoc, ← exp_add]
        simp [mul_comm]
      refine ⟨0, t, ?_⟩
      rw [← (hw ⟨t₀, t⟩ _ (h3.trans_lt (h2.trans_le hrF))).1 (by rwa [h4]), h4]
      rfl
    · rintro ⟨-, t, rfl⟩
      have h1 := hr' ⟨t₀, t⟩ rfl
      refine ⟨(hw ⟨t₀, t⟩ _ (h1.trans_le hrF)).2 rfl, _, ?_, rfl⟩
      change ‖exp _ * _‖ < _
      rwa [mul_comm (F.short.rotation 0 : ℂ), norm_exp_rotation]
  obtain ⟨c', a', h1, h2, h3⟩ := exists_hasSheets_of_graphs (he := he) (u := u)
    (v := fun _ => ![1, 0, 0]) (T := T') (ν := F.short.rotation 0) (S := S₁) (k := k)
    (C := F.plane σ₀ ∩ {p | p.2 ∈ F.short.image r})
    (a := fun _ : Fin 1 => expSheet (2 * π / T) fun _ => κ)
    (fun t => ⟨(hm t).trans (hm 0).symm, F.short_shear t⟩)
    (fun p hp => ⟨rfl, hu _ ⟨p, hp.trans_le hrF, rfl⟩⟩)
    ⟨hS₁.differentiableOn, ⟨1, fun j b _ => by simpa using hper b⟩, hS₁.tendsto, hS₁.exists_le⟩
    hS₁0 (fun _ => hper) (fun j => ⟨2 * π / T, by positivity, by
      rw [hν]
      exact hasDecay_expSheet analyticAt_const m⟩) (fun p hp t _ => ne_short_of_mem_plane hp.1 t) hC
  exact ⟨c', a', S₁, h1, h2, h3 _ hS₁r⟩

/-- **Local sections along the pages** outside the plug. -/
theorem exists_isMovingSectionAt_plane [CompactSpace M] (hT : 6 < T)
    (hσ : σ.im ∈ Ioo (5 / 2) (T + 1 / 2)) {p : ℝ × M} (hp : p ∈ F.plane σ)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {v : M → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hF : ∀ᶠ y in 𝓝 p.2, v y = F.field y ∧ ∀ k, e k y = F.frame k y) {C : Set (ℝ × M)}
    (hC : ∀ᶠ q in 𝓝 p, q ∈ C ↔ q ∈ F.plane σ) {ι' : Type*} [Finite ι'] {T' : ι' → LinearTube e}
    {k : ι' → ℕ} (hk : ∀ i t, k i ≠ 0 → p.2 ≠ T' i (t, 0)) :
    ∃ τ, IsMovingSectionAt he u T' k C (fun _ => v) τ p := by
  have hW := F.isOpen_backBox
  have hb := F.isBox_backMap
  set W := {x : ℂ × ℂ | (x.2, 2 - x.1.re) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ}
  have hW1 (w : ℂ) : (2 + I * σ, w) ∈ W := mem_backBox hT hσ w
  obtain ⟨w₀, rfl⟩ := (plane_eq_range (F := F) hT hσ).le hp
  let w (z : ℂ) : ℝ × M := F.backMap (2 + I * σ, w₀ + z)
  have hw0 : w 0 = F.backMap (2 + I * σ, w₀) := by simp [w]
  have hi (z : ℂ) : HasFDerivAt (fun z : ℂ => ((2 + I * σ, w₀ + z) : ℂ × ℂ)) (.inr ℝ ℂ ℂ) z :=
    (hasFDerivAt_const _ z).prodMk ((hasFDerivAt_id z).const_add w₀)
  have hs (z : ℂ) : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F.backMap (2 + I * σ, w₀ + z) :=
    hb.contMDiffOn.contMDiffAt (hW.mem_nhds (hW1 _))
  have hw (z : ℂ) : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) w z
      ((EmbeddedContact.boxDeriv F.backMap (2 + I * σ, w₀ + z)).comp (.inr ℝ ℂ ℂ)) :=
    (((hs z).mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv
      (hb.mfderiv_eq hW (hW1 _))).comp z (hi z).hasMFDerivAt
  have h1 : ∃ τ, IsMovingSectionAt he u T' k C (fun _ => v) τ (w 0) := by
    refine exists_isMovingSectionAt_of_immersion (w := w) hn hn1 (hv.comp contMDiff_snd)
      (fun _ => hv1) (.of_forall fun z => (hs z).comp z (contDiff_const.prodMk
        (contDiff_const.add contDiff_id)).contMDiff.contMDiffAt) ?_ ?_ ?_ (hw0 ▸ hk)
    · rw [(hw 0).mfderiv]
      exact (hb.injective_boxDeriv _ (hW1 _)).comp (Prod.mk_right_injective 0)
    · have h2 : Tendsto (fun z => (w z).2) (𝓝 0) (𝓝 (F.backMap (2 + I * σ, w₀)).2) :=
        hw0 ▸ (hw 0).continuousAt.snd
      filter_upwards [h2.eventually hF] with z hz a
      refine ⟨I * a, ?_⟩
      rw [(hw z).mfderiv, EmbeddedContact.Flat.leftMul_congr (he := F.isFrame) hz.2 hz.1]
      refine Eq.trans ?_ (hb.boxDeriv_apply _ (hW1 _) (0, a))
      exact congrArg (EmbeddedContact.boxDeriv F.backMap (2 + I * σ, w₀ + z))
        (show ((0 : ℂ), I * a) = I • ((0 : ℂ), a) by simp)
    · intro r hr
      obtain ⟨Θ, h1, h2, h3, h4, h5, -⟩ := hb.exists_openPartialHomeomorph hW
      have h6 (w : ℂ) : Θ (F.backMap (2 + I * σ, w)) = (2 + I * σ, w) := by
        rw [← h4]
        exact Θ.right_inv (h2 ▸ hW1 w)
      have h7 : ContinuousAt Θ (w 0) :=
        Θ.continuousAt (h1 ▸ ⟨_, hW1 w₀, hw0.symm⟩)
      have h8 : ∀ᶠ q in 𝓝 (w 0), ‖(Θ q).2 - w₀‖ < r :=
        (h7.snd.sub continuousAt_const).norm.eventually_lt_const (by simpa [hw0, h6] using hr)
      have h9 : ∀ᶠ q in 𝓝 (w 0), q ∈ C ↔ q ∈ F.plane σ := by
        rw [hw0]
        exact hC
      filter_upwards [h8, h9] with q h9 h10
      rw [h10, plane_eq_range hT hσ]
      refine ⟨fun ⟨w', hw'⟩ => ?_, fun ⟨z, _, hz⟩ => ⟨_, hz⟩⟩
      obtain rfl : F.backMap (2 + I * σ, w') = q := hw'
      rw [h6] at h9
      exact ⟨w' - w₀, h9, by simp [w]⟩
  rwa [hw0] at h1

end SeibergWitten.HeegaardPlug.PlugField
