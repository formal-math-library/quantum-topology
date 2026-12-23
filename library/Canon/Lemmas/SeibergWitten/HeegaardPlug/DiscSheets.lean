/-
The surface of a disc near the short orbit of a field of the plug.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.CleanCoordinate
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Basepoint
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines
import Canon.Lemmas.SeibergWitten.VortexEnd.ExponentialSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.GraphEnds
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink

/-!
# The surface of a disc near the short orbit

The surface of a holomorphic disc comes near the short orbit at late times only, where the points of
the disc are near the basepoint. If the disc is clean there, each of its points at the basepoint
gives one sheet of the surface, which is a graph over the half-cylinder of the orbit.

## Main results

* `SeibergWitten.HeegaardPlug.exists_sheetTime`: the time along the short orbit near a point of the
  disc at the basepoint.
* `SeibergWitten.HeegaardPlug.PlugField.exists_isPolynomialEnd`: the surface is given by
  polynomials.
-/

open Complex Filter FloerAnalysis.GenericCurves Metric SeibergWitten.VortexEnd
open SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {g d : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L : ℝ} {F : PlugField o ι a b c thin T L} (hD : IsPlugDiagram a b c T)

/-- **The time along the short orbit** near a point at which a clean disc meets the basepoint is a
coordinate of its curve. -/
theorem exists_sheetTime (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (h0 : 0 ∈ c.target)
    {q : ℂ → SymmetricProductSpace S d} {ζ : ℂ} (h : IsCleanPoint (c.symm 0) q ζ (c.symm 0))
    (hq : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) ω q ζ) (hp : c.symm 0 ∈ points (q ζ)) {η : ℂ → ℂ}
    (hη : AnalyticAt ℂ η 0) (hη0 : η 0 = 0) (hη' : deriv η 0 ≠ 0) : ∃ s w : ℂ → ℂ,
      AnalyticAt ℂ s 0 ∧ s 0 = I * (2 - ζ) ∧ ContinuousAt w 0 ∧ w 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, c.symm (w x) ∈ points (q (2 + I * s x)) ∧
        exp (-(2 * π * s x)) * η (w x) = x) ∧
      ∀ᶠ x : ℂ × S in 𝓝 (ζ, c.symm 0), x.2 ∈ points (q x.1) →
        s (exp (-(2 * π * (I * (2 - x.1)))) * η (c x.2)) = I * (2 - x.1) := by
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, σ₀ = I * (2 - ζ) := ⟨_, rfl⟩
  obtain rfl : 2 + I * σ₀ = ζ := by linear_combination I * hσ₀ + (2 - ζ) * I_mul_I
  obtain ⟨w, hw, hw0, hw', hwp⟩ := h.exists_coordinate hc h0 hq hp
  let f (σ : ℂ) : ℂ := exp (-(2 * π * σ)) * η (w (2 + I * σ))
  have hψ (σ : ℂ) : HasDerivAt (fun σ : ℂ => 2 + I * σ) I σ := by
    simpa using ((hasDerivAt_id σ).const_mul I).const_add 2
  have hwψ : AnalyticAt ℂ (fun σ : ℂ => w (2 + I * σ)) σ₀ :=
    AnalyticAt.fun_comp (f := fun σ : ℂ => 2 + I * σ) hw (by fun_prop)
  have hf : AnalyticAt ℂ f σ₀ :=
    AnalyticAt.mul (by fun_prop) (AnalyticAt.fun_comp (g := η) (by rwa [hw0]) hwψ)
  have hf0 : f σ₀ = 0 := by simp [f, hw0, hη0]
  have hfd : deriv f σ₀ ≠ 0 := by
    have h1 := ((hasDerivAt_id σ₀).const_mul (2 * π : ℂ)).neg.cexp.mul
      (hη.differentiableAt.hasDerivAt.comp_of_eq σ₀
        (hw.differentiableAt.hasDerivAt.comp_of_eq σ₀ (hψ σ₀) rfl) hw0.symm)
    have h2 : deriv f σ₀ = _ := h1.deriv
    rw [h2]
    simp [hw0, hη0, hη', hw']
  let s := hf.hasStrictDerivAt.localInverse _ _ _ hfd
  have hs : AnalyticAt ℂ s 0 := hf0 ▸ hf.analyticAt_localInverse hfd
  have hsf : ∀ᶠ σ in 𝓝 σ₀, s (f σ) = σ := hf.hasStrictDerivAt.eventually_left_inverse hfd
  have hfs : ∀ᶠ x in 𝓝 0, f (s x) = x := hf0 ▸ hf.hasStrictDerivAt.eventually_right_inverse hfd
  have hs0 : s 0 = σ₀ := hf0 ▸ hsf.self_of_nhds
  have hsw : ContinuousAt (fun x => w (2 + I * s x)) 0 :=
    ContinuousAt.comp (g := fun σ => w (2 + I * σ)) (by rw [hs0]; exact hwψ.continuousAt)
      hs.continuousAt
  refine ⟨s, fun x => w (2 + I * s x), hs, hs0.trans hσ₀, hsw, by simp only [hs0, hw0], ?_, ?_⟩
  · have h1 : ContinuousAt (fun x => (2 + I * s x, w (2 + I * s x))) 0 :=
      ((hψ _).continuousAt.comp hs.continuousAt).prodMk hsw
    simp only [ContinuousAt, hs0, hw0] at h1
    filter_upwards [h1.eventually hwp, hfs] with x hx hx'
    exact ⟨hx.2 rfl, hx'⟩
  · have h1 : ContinuousAt (fun x : ℂ × S => (x.1, c x.2)) (2 + I * σ₀, c.symm 0) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := c) (f := Prod.snd)
        (c.continuousAt (c.map_target h0)) continuousAt_snd)
    simp only [ContinuousAt, c.right_inv h0] at h1
    have h2 : ContinuousAt (fun x : ℂ × S => I * (2 - x.1)) (2 + I * σ₀, c.symm 0) := by fun_prop
    simp only [ContinuousAt, ← hσ₀] at h2
    filter_upwards [h1.eventually hwp, h2.eventually hsf, continuousAt_snd.eventually_mem
      (c.open_source.mem_nhds (c.map_target h0))] with x hx hx' hxc hxp
    rw [c.left_inv hxc] at hx
    have h3 : 2 + I * (I * (2 - x.1)) = x.1 := by linear_combination (2 - x.1) * I_mul_I
    rw [← hx.1 hxp]
    simpa only [f, h3] using hx'

include hD

variable [CompactSpace S]

/-- **The surface of a disc near the short orbit**: at early times it stays away, and at late times
it is given by polynomials with one sheet for each point of the disc at the basepoint. -/
theorem PlugField.exists_isPolynomialEnd {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    (hF : ∀ y ∈ F.short.image F.short.radius, ∀ k, e k y = F.frame k y)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ∀ y ∈ F.short.image F.short.radius, direction he u y = ![-1, 0, 0])
    {q : ℂ → SymmetricProductSpace S d} {α β R : ℝ} (hα : 0 < α) (hβ : β < 1)
    (hq : ContinuousOn q (re ⁻¹' Icc α β))
    (hc : ∀ ζ : ℂ, ζ.re ∈ Icc α β → c.symm 0 ∈ points (q ζ) → ζ.re ∈ Ioo α β ∧
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) ω q ζ ∧ IsCleanAt (c.symm 0) q ζ)
    (hR : ∀ ζ : ℂ, ζ.re ∈ Icc α β → ∀ p ∈ points (q ζ), p ∈ c.symm '' closedBall 0 1 → |ζ.im| ≤ R)
    {X : Set (ℝ × M)} (hX : ∀ x : ℝ × M, x.2 ∈ F.short.image F.short.radius → (x ∈ X ↔
      ∃ ζ : ℂ, ζ.re ∈ Icc α β ∧ ∃ p ∈ points (q ζ), p ≠ c.symm 0 ∧
        discMap F.height F.page (ζ, p) = x)) (k : ℕ) {r : ℝ} (hr : 0 < r)
    (hrF : r ≤ F.short.radius) :
    let T' := (F.short.congr hF).shrink hr hrF
    let n := {ζ : ℂ | ζ.re ∈ Icc α β ∧ c.symm 0 ∈ points (q ζ)}.ncard
    (∀ᶠ t in atBot, ∀ y ∈ F.short.image F.short.radius, (t, y) ∉ X) ∧
    ∃ (c' : Unit → Fin (k + n) → ℝ × ℝ → ℂ) (a' : Fin (k + n) → ℂ → ℂ) (S₁ : ℝ),
      IsPolynomialEnd he u (fun _ => ![1, 0, 0]) (fun _ => T') (fun _ => k)
        (X ∩ {p | p.2 ∈ F.short.image r}) 1 c' ∧
      HasSheets T' (F.short.rotation 0) 1 S₁ (c' ()) a' ∧ HasRate (2 * π / T) S₁ a' n := by
  classical
  intro T' n
  have hct := hD.closedBall_subset
  have hc0 : (0 : ℂ) ∈ c.target := hct (mem_closedBall_self zero_le_two)
  have hT := hD.lt
  have hT0 : 0 < T := by linarith
  obtain ⟨η, k₀, δ, hk₀, hδ, hδ1, hη, hη0, hη', -, hback⟩ :=
    F.exists_backMap_eq_tubeMap hct hT hD.irrational
  have hη₀ : AnalyticAt ℂ η 0 := hη 0 (mem_ball_self hδ)
  -- the points of the disc in the part of the strip that comes near the orbit
  let K : Set (ℂ × S) := {x | x.1 ∈ Icc α β ×ℂ Icc (-R) R ∧ x.2 ∈ points (q x.1)}
  have hKc : IsCompact K := by
    have h1 : IsCompact (Icc α β ×ℂ Icc (-R) R) := isCompact_Icc.reProdIm isCompact_Icc
    refine (h1.prod isCompact_univ).of_isClosed_subset (isClosed_iff_ultrafilter.2 fun x v hv hK =>
      ?_) fun x hx => ⟨hx.1, trivial⟩
    have h2 : ∀ᶠ y in (v : Filter (ℂ × S)), y ∈ K := hK
    have h3 : x.1 ∈ Icc α β ×ℂ Icc (-R) R :=
      h1.isClosed.mem_of_tendsto ((continuous_fst.tendsto x).comp hv) (h2.mono fun y hy => hy.1)
    exact ⟨h3, mem_points_of_tendsto ((hq _ h3.1).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(continuous_fst.tendsto x).comp hv, h2.mono fun y hy => hy.1.1⟩))
      ((continuous_snd.tendsto x).comp hv) (h2.mono fun y hy => hy.2)⟩
  have hXK (x : ℝ × M) (hx : x.2 ∈ F.short.image F.short.radius) (h : x ∈ X) :
      ∃ y ∈ K, y.2 ≠ c.symm 0 ∧ discMap F.height F.page y = x := by
    obtain ⟨ζ, hζ, p, hp, hpc, rfl⟩ := (hX x hx).1 h
    refine ⟨(ζ, p), ⟨⟨hζ, abs_le.1 (hR ζ hζ p hp ?_)⟩, hp⟩, hpc, rfl⟩
    obtain ⟨y, hy, hy'⟩ := hx
    by_contra h1
    exact F.page_ne_short hT hD.irrational ((closedBall_subset_closedBall one_le_two).trans hct)
      (q := (p, 2 - ζ.re)) h1 ⟨by linarith [hζ.2], by linarith [hζ.1]⟩ hy hy'.symm
  constructor
  · obtain ⟨B, hB, -⟩ := F.exists_height_le hT0
    filter_upwards [eventually_lt_atBot (-R - B)] with t ht y hy h
    obtain ⟨x, hx, hxc, hxy⟩ := hXK (t, y) hy h
    have h1 : x.1.im - F.height x.2 = t := congrArg Prod.fst hxy
    linarith [hx.1.2.1, hB (x.2, 3 / 2) (PlugField.mem_page_source_of_mem_Ioo hxc (by norm_num))]
  -- the sheets
  set Z : Set ℂ := {ζ | ζ.re ∈ Icc α β ∧ c.symm 0 ∈ points (q ζ)} with hZ
  have hex (ζ : ℂ) (hζ : ζ ∈ Z) := exists_sheetTime hD.mem_maximalAtlas hc0
    ((hc ζ hζ.1 hζ.2).2.2 _ hζ.2) (hc ζ hζ.1 hζ.2).2.1 hζ.2 hη₀ hη0 hη'
  have hZK {ζ : ℂ} (hζ : ζ ∈ Z) : (ζ, c.symm 0) ∈ K :=
    ⟨⟨hζ.1, abs_le.1 (hR ζ hζ.1 _ hζ.2 ⟨0, mem_closedBall_self zero_le_one, rfl⟩)⟩, hζ.2⟩
  have hZf : Z.Finite := by
    by_contra hZi
    obtain ⟨ζ, hζ, hacc⟩ := Infinite.exists_accPt_of_subset_isCompact hZi
      ((hKc.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst)
      fun ζ hζ => ⟨(ζ, c.symm 0), ⟨hZK hζ, rfl⟩, rfl⟩
    obtain ⟨⟨ζ, p⟩, ⟨hζ, hp⟩, rfl⟩ := hζ
    obtain rfl : p = c.symm 0 := hp
    obtain ⟨s, w, -, hs0, -, -, -, h1⟩ := hex ζ ⟨hζ.1.1, hζ.2⟩
    have h2 : Tendsto (fun ζ' : ℂ => (ζ', c.symm 0)) (𝓝 ζ) (𝓝 (ζ, c.symm 0)) :=
      (Continuous.prodMk_left _).tendsto ζ
    obtain ⟨ζ', ⟨h3, h4⟩, h5⟩ :=
      ((accPt_iff_frequently.1 hacc).and_eventually (h2.eventually h1)).exists
    have h6 := h5 h4.2
    simp only [c.right_inv hc0, hη0, mul_zero, hs0] at h6
    exact h3 (sub_right_injective (mul_left_cancel₀ I_ne_zero h6)).symm
  choose! s w hs hs0 hw hw0 hsw hsp using hex
  have : Finite Z := hZf
  let E : Z ≃ Fin n := Finite.equivFinOfCardEq rfl
  obtain ⟨m, hm⟩ := F.short_rotation
  let μ : ℝ := 2 * π / T
  have hν : (F.short.rotation 0 : ℂ) = μ + 2 * π * m := by
    rw [hm]
    simp only [μ]
    push_cast
    ring
  let H (j : Fin n) (x : ℂ) : ℂ := k₀ * exp (2 * π * s (E.symm j) x / T)
  -- a point of the disc near the basepoint lies on a sheet
  have key {σ w Z' : ℂ} {j : Fin n} (hσ : (2 + I * σ).re ∈ Icc α β) (hw0 : w ≠ 0) (hw : ‖w‖ < δ)
      (he : exp (-(2 * π * σ)) * η w = exp (-(2 * π * Z')))
      (hj : s (E.symm j) (exp (-(2 * π * Z'))) = σ) :
      discMap F.height F.page (2 + I * σ, c.symm w) = (Z'.re, F.short (Z'.im,
        exp (F.short.rotation 0 * Z'.im * I) * expSheet μ (H j) Z')) := by
    have h1 : (2 + I * σ).re = 2 - σ.im := by simp [sub_eq_add_neg]
    have h2 := (hback σ Z' w (by rw [h1] at hσ; constructor <;> linarith [hσ.1, hσ.2]) hw0 hw
      he.symm).2
    have h3 : k₀ * exp (2 * π * (σ - Z') / T) = expSheet μ (H j) Z' := by
      simp only [expSheet, H, hj, μ]
      rw [mul_left_comm, ← exp_add]
      congr 2
      push_cast
      ring
    rw [h3] at h2
    refine ((F.pageMap_symm hT hw0 (hw.trans hδ1) (hD.symm_mem_page_source F
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ hw0 (hw.trans hδ1))).trans h2).trans ?_
    rw [F.tubeMap_eq, mul_comm (Z'.im : ℂ)]
  have hH (j : Fin n) : AnalyticAt ℂ (H j) 0 :=
    analyticAt_const.mul (((analyticAt_const.mul (hs _ (E.symm j).2)).div_const).cexp)
  have hHi : Function.Injective fun j => H j 0 := fun i j hij => by
    have h1 := mul_left_cancel₀ hk₀ hij
    rw [hs0 _ (E.symm i).2, hs0 _ (E.symm j).2] at h1
    obtain ⟨l, hl⟩ := exp_eq_exp_iff_exists_int.1 h1
    have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
    have h2 : (E.symm j : ℂ) - E.symm i = (l * T : ℝ) := by
      field_simp at hl
      push_cast
      linear_combination hl
    have h3 : |(l : ℝ)| < 1 := by
      have h4 := congrArg re h2
      rw [sub_re, ofReal_re] at h4
      have h5 := (E.symm i).2.1
      have h6 := (E.symm j).2.1
      refine lt_of_mul_lt_mul_right ?_ hT0.le
      rw [← abs_of_pos hT0, ← abs_mul, abs_of_pos hT0, ← h4, abs_lt]
      constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
    obtain rfl : l = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    rw [Int.cast_zero, zero_mul, ofReal_zero, sub_eq_zero] at h2
    exact E.symm.injective (Subtype.ext h2.symm)
  obtain ⟨S₁, hS₁, hS₁0, hrate⟩ := exists_isSheets_expSheet (μ := μ) (by positivity) hH
    (fun j => mul_ne_zero hk₀ (exp_ne_zero _)) hHi
  have hpage (x : ℝ × M) (hx : x.2 ∈ F.short.image F.short.radius) (h : x ∈ X) (t : ℝ) :
      x.2 ≠ F.short (t, 0) := by
    obtain ⟨y, hy, hyc, rfl⟩ := hXK x hx h
    intro h1
    have h2 := (F.winding_eq_zero_iff _).2 ⟨t, h1⟩
    exact exp_ne_zero _ ((F.winding_page _ (PlugField.mem_page_source_of_mem_Ioo hyc
      ⟨by linarith [hy.1.1.2], by linarith [hy.1.1.1]⟩)).symm.trans h2)
  -- late points of the surface come from points of the disc near the basepoint
  have hmem : ∀ᶠ t : ℝ in atTop, ∀ y ∈ F.short.image F.short.radius, (t, y) ∈ X → ∃ j,
      ∃ σ w : ℂ, discMap F.height F.page (2 + I * σ, c.symm w) = (t, y) ∧
        (2 + I * σ).re ∈ Icc α β ∧ w ≠ 0 ∧ ‖w‖ < δ ∧ η w ≠ 0 ∧
        s (E.symm j) (exp (-(2 * π * σ)) * η w) = σ := by
    let P (ζ : ℂ) (x : ℂ × S) : Prop := x.2 ∈ c.source ∧ ‖c x.2‖ < δ ∧
      (c x.2 ≠ 0 → η (c x.2) ≠ 0) ∧ (x.2 ∈ points (q x.1) →
        s ζ (exp (-(2 * π * (I * (2 - x.1)))) * η (c x.2)) = I * (2 - x.1))
    have hP (ζ : ℂ) (hζ : ζ ∈ Z) : ∀ᶠ x in 𝓝 (ζ, c.symm 0), P ζ x := by
      have h1 : ContinuousAt (fun x : ℂ × S => c x.2) (ζ, c.symm 0) :=
        ContinuousAt.comp (g := c) (f := Prod.snd) (c.continuousAt (c.map_target hc0))
          continuousAt_snd
      have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → η w ≠ 0 := by
        have h3 := hη₀.differentiableAt.hasDerivAt.eventually_ne hη' (c := 0)
        rwa [eventually_nhdsWithin_iff] at h3
      simp only [ContinuousAt, c.right_inv hc0] at h1
      exact (continuousAt_snd.eventually_mem (c.open_source.mem_nhds (c.map_target hc0))).and
        ((h1.norm.eventually_lt_const (by simpa using hδ)).and ((h1.eventually h2).and (hsp ζ hζ)))
    let O : Set (ℂ × S) := interior {x | ∃ ζ ∈ Z, P ζ x}
    have hO : BddAbove ((fun x : ℂ × S => x.1.im - F.height x.2) '' (K \ O)) := by
      refine (hKc.diff isOpen_interior).bddAbove_image fun x hx => ?_
      have h1 : x.2 ≠ c.symm 0 := fun h => hx.2 (mem_interior_iff_mem_nhds.2 (by
        have h2 : x.1 ∈ Z := ⟨hx.1.1.1, h ▸ hx.1.2⟩
        obtain ⟨ζ, p⟩ := x
        obtain rfl : p = c.symm 0 := h
        exact (hP ζ h2).mono fun x hx => ⟨ζ, h2, hx⟩))
      exact ((continuous_im.continuousAt.comp continuousAt_fst).sub (ContinuousAt.comp
        (g := F.height) (F.continuousAt_height hT0 h1) continuousAt_snd)).continuousWithinAt
    obtain ⟨B, hB⟩ := hO
    filter_upwards [eventually_gt_atTop B] with t ht y hy h
    obtain ⟨x, hx, hxc, hxy⟩ := hXK (t, y) hy h
    have h1 : x.1.im - F.height x.2 = t := congrArg Prod.fst hxy
    have h2 : x ∈ O := by_contra fun h2 => (hB ⟨x, ⟨hx, h2⟩, h1⟩).not_gt ht
    obtain ⟨ζ, hζ, h3, h4, h5, h6⟩ := interior_subset h2
    have h7 : 2 + I * (I * (2 - x.1)) = x.1 := by linear_combination (2 - x.1) * I_mul_I
    have h8 : c x.2 ≠ 0 := fun h => hxc (by rw [← h, c.left_inv h3])
    refine ⟨E ⟨ζ, hζ⟩, I * (2 - x.1), c x.2, ?_, ?_, h8, h4, h5 h8, ?_⟩
    · rwa [h7, c.left_inv h3]
    · rw [h7]
      exact hx.1.1
    · rw [E.symm_apply_apply]
      exact h6 hx.2
  have him : F.short.image r ⊆ F.short.image F.short.radius :=
    image_mono fun _ hp => lt_of_lt_of_le hp hrF
  have hC : ∀ᶠ t₀ : ℝ in atTop, ∀ y, (t₀, y) ∈ X ∩ {p | p.2 ∈ F.short.image r} ↔ ∃ j, ∃ t : ℝ,
      y = T' (t, exp (F.short.rotation 0 * t * I) * expSheet μ (H j) ⟨t₀, t⟩) := by
    have h1 : ∀ᶠ x in 𝓝 (0 : ℂ), ∀ j,
        (c.symm (w (E.symm j) x) ∈ points (q (2 + I * s (E.symm j) x)) ∧
          exp (-(2 * π * s (E.symm j) x)) * η (w (E.symm j) x) = x) ∧
        ‖w (E.symm j) x‖ < δ ∧ (2 + I * s (E.symm j) x).re ∈ Ioo α β := by
      refine eventually_all.2 fun j => ?_
      have hj := (E.symm j).2
      have h2 : (2 + I * s (E.symm j) 0).re ∈ Ioo α β := by
        rw [hs0 _ hj, show 2 + I * (I * (2 - (E.symm j : ℂ))) = E.symm j by
          linear_combination (2 - (E.symm j : ℂ)) * I_mul_I]
        exact (hc _ hj.1 hj.2).1
      exact (hsw _ hj).and (((hw _ hj).norm.eventually_lt_const (by simpa [hw0 _ hj] using hδ)).and
        ((continuous_re.continuousAt.comp (((hs _ hj).continuousAt.const_mul I).const_add
          2)).eventually_mem (isOpen_Ioo.mem_nhds h2)))
    obtain ⟨B, hB⟩ := eventually_atTop.1 (eventually_comap.1
      (tendsto_exp_neg_two_pi_mul.eventually h1))
    filter_upwards [hmem, eventually_ge_atTop B, eventually_all.2 fun j => eventually_comap.1
      ((hS₁.tendsto j).norm.eventually_lt_const (by simpa using hr))] with t₀ h2 ht₀ hr' y
    constructor
    · rintro ⟨h3, h4⟩
      obtain ⟨j, σ, w', h5, h6, h7, h8, h9, h10⟩ := h2 y (him h4) h3
      obtain ⟨Z', hZ'⟩ : ∃ Z' : ℂ, exp (-(2 * π * Z')) = exp (-(2 * π * σ)) * η w' := by
        refine ⟨-(log (exp (-(2 * π * σ)) * η w') / (2 * π)), ?_⟩
        rw [mul_neg, neg_neg, mul_div_cancel₀ _ (by exact_mod_cast Real.two_pi_pos.ne'),
          exp_log (mul_ne_zero (exp_ne_zero _) h9)]
      have h11 := h5.symm.trans (key h6 h7 h8 hZ'.symm (hZ' ▸ h10))
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h11
      exact ⟨j, Z'.im, rfl⟩
    · rintro ⟨j, t, rfl⟩
      obtain ⟨⟨h3, h4⟩, h5, h6⟩ := hB t₀ ht₀ ⟨t₀, t⟩ rfl j
      have h7 : w (E.symm j) (exp (-(2 * π * ⟨t₀, t⟩))) ≠ 0 := fun h => by
        rw [h, hη0, mul_zero] at h4
        exact exp_ne_zero _ h4.symm
      have h9 : F.short (t, exp (F.short.rotation 0 * t * I) * expSheet μ (H j) ⟨t₀, t⟩) ∈
          F.short.image r := ⟨_, by
        change ‖exp _ * _‖ < _
        rw [mul_comm (F.short.rotation 0 : ℂ), PlugField.norm_exp_rotation]
        exact hr' j _ rfl, rfl⟩
      exact ⟨(hX _ (him h9)).2 ⟨_, Ioo_subset_Icc_self h6, _, h3, fun h => h7 (c.symm.injOn
        (hct (mem_closedBall_zero_iff.2 (by linarith))) hc0 h),
        key (Ioo_subset_Icc_self h6) h7 h5 h4 rfl⟩, h9⟩
  have hper (j : Fin n) (b : ℂ) : expSheet μ (H j) (b + T'.period * I) =
      exp (-(F.short.rotation 0 * T'.period * I)) * expSheet μ (H j) b := by
    have h1 : T'.period = 1 := F.short_period
    rw [h1, ofReal_one, one_mul, mul_one, expSheet_add_I, hν]
    congr 1
    exact exp_eq_exp_iff_exists_int.2 ⟨m, by ring⟩
  obtain ⟨c', a', h1, h2, h3⟩ := exists_hasSheets_of_graphs (he := he) (u := u)
    (v := fun _ => ![1, 0, 0]) (T := T') (ν := F.short.rotation 0) (S := S₁) (k := k)
    (C := X ∩ {p | p.2 ∈ F.short.image r}) (a := fun j => expSheet μ (H j))
    (fun t => ⟨(hm t).trans (hm 0).symm, F.short_shear t⟩)
    (fun p hp => ⟨rfl, hu _ ⟨p, hp.trans_le hrF, rfl⟩⟩)
    ⟨hS₁.differentiableOn, ⟨1, fun j b _ => by simpa using hper j b⟩, hS₁.tendsto, hS₁.exists_le⟩
    hS₁0 hper (fun j => ⟨μ, by positivity, by
      rw [hν]
      exact hasDecay_expSheet (hH j) m⟩) (fun p hp t _ => hpage p (him hp.2) hp.1 t) hC
  exact ⟨c', a', S₁, h1, h2, h3 _ hrate⟩

end SeibergWitten.HeegaardPlug
