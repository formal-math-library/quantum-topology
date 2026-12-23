/-
Isotopies of tangles that do not move the tangles near the top and bottom faces of the box:
isotopy extension with a cut-off, families of tangles with rigid collars, and the ambient isotopy
of a fixed-end isotopy between tangles with vertical ends.
-/
import Canon.Lemmas.Tangle.Straighten
import Canon.Lemmas.Tangle.CarrierInvariance
import Canon.Lemmas.Tangle.CollaredFamily
import Canon.Lemmas.Tangle.GenericFamily
import Canon.Lemmas.Tangle.IsotopyExtension
import Canon.Lemmas.Tangle.Product

/-!
# Isotopies that are rigid near the faces of the box

A fixed-end isotopy between two tangles whose arcs are vertical near their end points can be
realised by an ambient isotopy of space that is the identity near the top and bottom faces of
the box, and outside the box.  This is what is needed to stack isotopies of two tangles on top
of each other.

* `IsotopyExtension.exists_isAmbientIsotopyRel_of_family_of_cutoff`: isotopy extension for a
  moving family of curves, with a cut-off function: the ambient isotopy is the identity wherever
  the cut-off function vanishes, provided the points of the curves at which the function is not
  `1` do not move.
* `TangleB.Curve.rigidArc`, `TangleB.Curve.exists_isIncrDiffeo_rigidArc`: the end pieces of a curve
  that runs on vertical lines near its ends are replaced by vertical segments run at constant
  speed; the new curve is a reparametrisation of the old one.
* `TangleB.exists_rigid_collar_family`: a collared family of tangles is reparametrised, member by
  member, to a smooth family in which the end pieces of the arcs do not depend on the time.
* `TangleB.exists_isAmbientIsotopyRel_collar_of_family`: the ambient isotopy of a family with
  fixed end points; it carries every closed component to the closed component with the same
  index, parameter by parameter.
* `TangleB.FixedEndIsotopic.exists_isAmbientIsotopyRel_collar`: the ambient isotopy of a fixed-end
  isotopy.
-/

open Set Function Metric
open scoped ContDiff NNReal Topology

namespace IsotopyExtension

section Frozen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An ambient isotopy that fixes a set pointwise at all stages can be run backwards through
ambient isotopies that fix the set pointwise at all stages. -/
theorem IsAmbientIsotopyRel.exists_reverse_of_fixed {H : ℝ → E → E}
    (h : IsAmbientIsotopyRel (∅ : Set E) H) {Z : Set E} (hZ : ∀ u, ∀ x ∈ Z, H u x = x) :
    ∃ H' : ℝ → E → E, IsAmbientIsotopyRel (∅ : Set E) H' ∧ (∀ u, ∀ x ∈ Z, H' u x = x) ∧
      ∀ x, H' 1 (H 1 x) = x := by
  obtain ⟨⟨K₁, hK₁, hl₁, hr₁⟩, -⟩ := h.2.2 1
  have hK₁Z : ∀ x ∈ Z, K₁ x = x := by
    intro x hx
    have := hl₁ x
    rwa [hZ 1 x hx] at this
  refine ⟨fun u x => H (1 - u) (K₁ x), ⟨?_, fun x => ?_, fun u => ?_⟩, fun u x hx => ?_,
    fun x => ?_⟩
  · exact h.1.comp ((contDiff_const.sub contDiff_fst).prodMk (hK₁.comp contDiff_snd))
  · simp only [sub_zero]
    exact hr₁ x
  · obtain ⟨⟨K, hK, hl, hr⟩, -⟩ := h.2.2 (1 - u)
    refine ⟨⟨H 1 ∘ K, ?_, fun x => ?_, fun x => ?_⟩, fun x hx => ?_, fun x hx => hx,
      fun x hx => hx⟩
    · have h1 : ContDiff ℝ ∞ (H 1) := by
        have : H 1 = (fun p : ℝ × E => H p.1 p.2) ∘ (fun x => ((1 : ℝ), x)) := rfl
        rw [this]
        exact h.1.comp (contDiff_const.prodMk contDiff_id)
      exact h1.comp hK
    · simp only [comp_apply]
      rw [hl, hr₁]
    · simp only [comp_apply]
      rw [hl₁, hr]
    · rw [frontier_empty] at hx
      exact absurd hx (notMem_empty x)
  · simp only
    rw [hK₁Z x hx, hZ (1 - u) x hx]
  · simp only [sub_self]
    rw [hl₁, h.2.1]

/-- An ambient isotopy whose stages are the identity outside a set `W` is an ambient isotopy
relative to every set that contains `W` in its interior. -/
theorem IsAmbientIsotopyRel.of_fixed_off {H : ℝ → E → E}
    (h : IsAmbientIsotopyRel (∅ : Set E) H) {B W : Set E} (hW : ∀ u, ∀ x, x ∉ W → H u x = x)
    (hWB : W ⊆ interior B) : IsAmbientIsotopyRel B H := by
  refine ⟨h.1, h.2.1, fun u => ⟨(h.2.2 u).1, fun x hx => hW u x fun hxW => hx.2 (hWB hxW),
    fun x hx => ?_, fun x hx => ?_⟩⟩
  · by_cases hxW : x ∈ W
    · obtain ⟨⟨K, -, hl, -⟩, -⟩ := h.2.2 u
      by_contra hcon
      have h1 : H u x ∉ W := fun h2 => hcon (interior_subset (hWB h2))
      have h2 : H u (H u x) = H u x := hW u _ h1
      have h3 : H u x = x := by
        have := congrArg K h2
        rwa [hl, hl] at this
      rw [h3] at h1
      exact h1 hxW
    · rw [hW u x hxW]
      exact hx
  · have hxW : x ∉ W := fun hxW => hx (interior_subset (hWB hxW))
    rw [hW u x hxW]
    exact hx

variable [FiniteDimensional ℝ E]

/-- Isotopy extension with a cut-off. The curves `c i s t` are jointly smooth in the time `s` and
the parameter `t`, the union of the curves at every time is compact and embedded in the sense of
`hsep`, and all velocities are nonzero. Let `lam` be a smooth function such that every point of a
curve at which `lam` is not `1` stays fixed during the motion. Then an ambient isotopy whose
stages are the identity wherever `lam` vanishes carries the curves at time `0` to the curves at
time `1`, parameter by parameter. -/
theorem exists_isAmbientIsotopyRel_of_family_of_cutoff {I : Type*} (D : I → Set ℝ)
    (c : I → ℝ → ℝ → E) (hc : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => c i p.1 p.2))
    (hcompact : ∀ s₀, IsCompact (⋃ i, c i s₀ '' D i))
    (hsep : ∀ s₀ i, ∀ t₁ ∈ D i, ∀ ε > 0, ∃ U ∈ 𝓝 (c i s₀ t₁), ∀ i', ∀ t' ∈ D i',
      c i' s₀ t' ∈ U → ∃ t, |t - t₁| < ε ∧ ∀ s, c i' s t' = c i s t)
    (hreg : ∀ s₀ i, ∀ t₁ ∈ D i, deriv (c i s₀) t₁ ≠ 0)
    {lam : E → ℝ} (hlam : ContDiff ℝ ∞ lam)
    (hfix : ∀ s₀ i, ∀ t ∈ D i, lam (c i s₀ t) ≠ 1 → ∀ s, c i s t = c i s₀ t) :
    ∃ H : ℝ → E → E, IsAmbientIsotopyRel (∅ : Set E) H ∧ (∀ u x, lam x = 0 → H u x = x) ∧
      ∀ i, ∀ t ∈ D i, H 1 (c i 0 t) = c i 1 t := by
  let Rel : ℝ → ℝ → Prop := fun s s' =>
    ∃ H : ℝ → E → E, IsAmbientIsotopyRel (∅ : Set E) H ∧ (∀ u x, lam x = 0 → H u x = x) ∧
      ∀ i, ∀ t ∈ D i, H 1 (c i s t) = c i s' t
  have hrefl : ∀ s, Rel s s :=
    fun s => ⟨_, IsAmbientIsotopyRel.refl ∅, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hsymm : ∀ s s', Rel s s' → Rel s' s := by
    rintro s s' ⟨H, hH, hZ, h1⟩
    obtain ⟨H', hH', hZ', hrev⟩ :=
      hH.exists_reverse_of_fixed (Z := {x | lam x = 0}) (fun u x hx => hZ u x hx)
    refine ⟨H', hH', fun u x hx => hZ' u x hx, fun i t ht => ?_⟩
    rw [← h1 i t ht, hrev]
  have htrans : ∀ s s' s'', Rel s s' → Rel s' s'' → Rel s s'' := by
    rintro s s' s'' ⟨H₁, hH₁, hZ₁, h1⟩ ⟨H₂, hH₂, hZ₂, h2⟩
    refine ⟨_, hH₁.comp hH₂, fun u x hx => ?_, fun i t ht => ?_⟩
    · show H₂ u (H₁ u x) = x
      rw [hZ₁ u x hx, hZ₂ u x hx]
    · rw [h1 i t ht, h2 i t ht]
  have hlocal : ∀ s₀, ∃ δ > 0, ∀ s', |s' - s₀| < δ → Rel s₀ s' := by
    intro s₀
    obtain ⟨g₀, hg₀, hg₀0, -, hg₀c, R, hR⟩ :=
      exists_displacement_field (∅ : Set E) D c s₀ hc (hcompact s₀) (hsep s₀)
        (fun i t₁ ht₁ => Or.inl ⟨hreg s₀ i t₁ ht₁, by simp⟩)
    let g : ℝ × E → E := fun p => lam p.2 • g₀ p
    have hg : ContDiff ℝ ∞ g := (hlam.comp contDiff_snd).smul hg₀
    have hg0 : ∀ x, g (s₀, x) = 0 := fun x => by
      show lam x • g₀ (s₀, x) = 0
      rw [hg₀0, smul_zero]
    have hgR : ∀ s x, R ≤ ‖x‖ → g (s, x) = 0 := fun s x hx => by
      show lam x • g₀ (s, x) = 0
      rw [hR s x hx, smul_zero]
    have hgc : ∀ s i, ∀ t ∈ D i, g (s, c i s₀ t) = c i s t - c i s₀ t := by
      intro s i t ht
      show lam (c i s₀ t) • g₀ (s, c i s₀ t) = c i s t - c i s₀ t
      rw [hg₀c s i t ht]
      by_cases h1 : lam (c i s₀ t) = 1
      · rw [h1, one_smul]
      · rw [hfix s₀ i t ht h1 s, sub_self, smul_zero]
    obtain ⟨δ, hδ, hsmall⟩ :=
      exists_forall_nnnorm_fderiv_le hg hg0 hgR (η := 1 / 2) (by norm_num)
    refine ⟨δ, hδ, fun s' hs' => ?_⟩
    let τ : ℝ → ℝ := fun u => s₀ + Real.smoothTransition u * (s' - s₀)
    have hτ : ContDiff ℝ ∞ τ :=
      contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
    have hτ0 : τ 0 = s₀ := by simp [τ, Real.smoothTransition.zero]
    have hτ1 : τ 1 = s' := by simp [τ, Real.smoothTransition.one]
    have hτδ : ∀ u, |τ u - s₀| < δ := by
      intro u
      have h1 : τ u - s₀ = Real.smoothTransition u * (s' - s₀) := by simp [τ]
      rw [h1, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg u)]
      calc Real.smoothTransition u * |s' - s₀| ≤ 1 * |s' - s₀| :=
            mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one u) (abs_nonneg _)
        _ < δ := by rw [one_mul]; exact hs'
    refine ⟨fun u x => x + g (τ u, x),
      isAmbientIsotopyRel_id_add isClosed_empty hg hτ ?_ (fun s x hx => ?_) ?_, ?_, ?_⟩
    · intro x
      rw [hτ0]
      exact hg0 x
    · rw [frontier_empty] at hx
      exact absurd hx (notMem_empty x)
    · intro u x
      exact hsmall (τ u) (hτδ u) x
    · intro u x hx
      show x + lam x • g₀ (τ u, x) = x
      rw [hx, zero_smul, add_zero]
    · intro i t ht
      simp only
      rw [hτ1, hgc s' i t ht]
      abel
  have hopen : IsOpen {s | Rel 0 s} := by
    rw [Metric.isOpen_iff]
    intro s₀ hs₀
    obtain ⟨δ, hδ, hloc⟩ := hlocal s₀
    refine ⟨δ, hδ, fun s' hs' => ?_⟩
    exact htrans 0 s₀ s' hs₀ (hloc s' (by simpa [Real.dist_eq] using hs'))
  have hclosed : IsClosed {s | Rel 0 s} := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro s₀ hs₀
    obtain ⟨δ, hδ, hloc⟩ := hlocal s₀
    refine ⟨δ, hδ, fun s' hs' hcon => ?_⟩
    exact hs₀ (htrans 0 s' s₀ hcon (hsymm s₀ s' (hloc s' (by simpa [Real.dist_eq] using hs'))))
  have huniv : {s | Rel 0 s} = univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hrefl 0⟩
  have h1 : (1 : ℝ) ∈ {s | Rel 0 s} := by rw [huniv]; exact mem_univ _
  exact h1

end Frozen

end IsotopyExtension

namespace TangleB

namespace Curve

/-- The cut-off function is decreasing. -/
theorem endBump_antitone {η : ℝ} (hη : 0 < η) : Antitone (endBump η) := by
  intro s t hst
  have h : s / η - 1 ≤ t / η - 1 := by gcongr
  have := Real.smoothTransition.monotone h
  unfold endBump
  linarith

/-- Interpolation between a line through the origin and an increasing function `f` vanishing at
`0`, by the cut-off function with scale `η / 3`: if the slope `κ` of the line is small enough, the
interpolated function is increasing on `[0, η]`, takes its values there between `0` and `f η`,
and is at least `κ * η / 3` from `η / 3` on. -/
theorem interp_line {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h0 : f 0 = 0) {η κ : ℝ} (hη : 0 < η)
    (hκ : 0 < κ) (hd : ∀ τ ∈ Icc 0 η, 0 < deriv f τ) (hκη : κ * η ≤ f (η / 3)) :
    (∀ τ ∈ Icc 0 η, 0 < deriv (fun τ => f τ + endBump (η / 3) τ * (κ * τ - f τ)) τ) ∧
    (∀ τ ∈ Icc 0 η, 0 ≤ f τ + endBump (η / 3) τ * (κ * τ - f τ) ∧
      f τ + endBump (η / 3) τ * (κ * τ - f τ) ≤ f η) ∧
    ∀ τ ∈ Icc (η / 3) η, κ * η / 3 ≤ f τ + endBump (η / 3) τ * (κ * τ - f τ) := by
  have hη3 : 0 < η / 3 := by positivity
  have hmono : StrictMonoOn f (Icc 0 η) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 η) hf.continuous.continuousOn
      (fun x hx => hd x (interior_subset hx))
  have hz : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, hη.le⟩
  have hη' : η ∈ Icc 0 η := ⟨hη.le, le_rfl⟩
  have h3 : η / 3 ∈ Icc 0 η := ⟨hη3.le, by linarith⟩
  have hf0 : ∀ τ ∈ Icc 0 η, 0 ≤ f τ := fun τ hτ => by
    rw [← h0]
    exact hmono.monotoneOn hz hτ hτ.1
  have hfη : ∀ τ ∈ Icc 0 η, f τ ≤ f η := fun τ hτ => hmono.monotoneOn hτ hη' hτ.2
  have hf3 : ∀ τ ∈ Icc (η / 3) η, f (η / 3) ≤ f τ := fun τ hτ =>
    hmono.monotoneOn h3 ⟨by linarith [hτ.1], hτ.2⟩ hτ.1
  have hb0 := endBump_nonneg (η / 3)
  have hb1 := endBump_le_one (η / 3)
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have hbd : HasDerivAt (endBump (η / 3)) (deriv (endBump (η / 3)) τ) τ :=
      (((contDiff_endBump (η / 3)).differentiable (by simp)) τ).hasDerivAt
    have hfd : HasDerivAt f (deriv f τ) τ := (hf τ).hasDerivAt
    have hlin : HasDerivAt (fun τ : ℝ => κ * τ - f τ) (κ - deriv f τ) τ := by
      have h : HasDerivAt (fun τ : ℝ => κ * τ - f τ) (κ * 1 - deriv f τ) τ :=
        ((hasDerivAt_id' τ).const_mul κ).sub hfd
      rwa [mul_one] at h
    have hn : HasDerivAt (fun τ => f τ + endBump (η / 3) τ * (κ * τ - f τ))
        (deriv f τ + (deriv (endBump (η / 3)) τ * (κ * τ - f τ) +
          endBump (η / 3) τ * (κ - deriv f τ))) τ := hfd.add (hbd.mul hlin)
    rw [hn.deriv]
    have hb' : deriv (endBump (η / 3)) τ ≤ 0 := (endBump_antitone hη3).deriv_nonpos
    have hterm : 0 ≤ deriv (endBump (η / 3)) τ * (κ * τ - f τ) := by
      rcases lt_or_ge τ (η / 3) with hlt | hge
      · have he : endBump (η / 3) =ᶠ[𝓝 τ] fun _ => (1 : ℝ) := by
          filter_upwards [Iio_mem_nhds hlt] with x hx
          exact endBump_of_le hη3 (le_of_lt hx)
        rw [he.deriv_eq, deriv_const, zero_mul]
      · have h1 : κ * τ ≤ f τ := by
          have := hf3 τ ⟨hge, hτ.2⟩
          nlinarith [hτ.2]
        exact mul_nonneg_of_nonpos_of_nonpos hb' (by linarith)
    have hpos : 0 < (1 - endBump (η / 3) τ) * deriv f τ + endBump (η / 3) τ * κ := by
      rcases le_or_gt (endBump (η / 3) τ) (1 / 2) with h | h
      · have h1 : 0 < (1 - endBump (η / 3) τ) * deriv f τ := mul_pos (by linarith) (hd τ hτ)
        have h2 : 0 ≤ endBump (η / 3) τ * κ := mul_nonneg (hb0 τ) hκ.le
        linarith
      · have h1 : 0 ≤ (1 - endBump (η / 3) τ) * deriv f τ :=
          mul_nonneg (by linarith [hb1 τ]) (hd τ hτ).le
        have h2 : 0 < endBump (η / 3) τ * κ := mul_pos (by linarith) hκ
        linarith
    nlinarith
  · have e : f τ + endBump (η / 3) τ * (κ * τ - f τ) =
        (1 - endBump (η / 3) τ) * f τ + endBump (η / 3) τ * (κ * τ) := by ring
    rw [e]
    have h1 : 0 ≤ 1 - endBump (η / 3) τ := by linarith [hb1 τ]
    have h2 : κ * τ ≤ f η := by
      have := hfη _ h3
      nlinarith [hτ.2]
    constructor
    · exact add_nonneg (mul_nonneg h1 (hf0 τ hτ)) (mul_nonneg (hb0 τ) (by nlinarith [hτ.1]))
    · nlinarith [hfη τ hτ, hb0 τ]
  · have e : f τ + endBump (η / 3) τ * (κ * τ - f τ) =
        (1 - endBump (η / 3) τ) * f τ + endBump (η / 3) τ * (κ * τ) := by ring
    rw [e]
    have h1 : 0 ≤ 1 - endBump (η / 3) τ := by linarith [hb1 τ]
    have h2 : κ * η / 3 ≤ f τ := by
      have := hf3 τ hτ
      nlinarith
    have h4 : κ * η / 3 ≤ κ * τ := by nlinarith [hτ.1]
    nlinarith [hb0 τ]

/-- The curve `δ` with its initial piece replaced, through the cut-off function with scale
`η / 3`, by the segment `τ ↦ p + τ • v` run at constant velocity. -/
noncomputable def rigidEnd (δ : ℝ → ℝ × ℝ × ℝ) (η : ℝ) (p v : ℝ × ℝ × ℝ) (τ : ℝ) : ℝ × ℝ × ℝ :=
  δ τ + endBump (η / 3) τ • (p + τ • v - δ τ)

/-- Up to the time `η / 3` the new curve is the segment. -/
theorem rigidEnd_of_le {δ : ℝ → ℝ × ℝ × ℝ} {η : ℝ} (p v : ℝ × ℝ × ℝ) {τ : ℝ} (hη : 0 < η)
    (h : τ ≤ η / 3) : rigidEnd δ η p v τ = p + τ • v := by
  rw [rigidEnd, endBump_of_le (by positivity) h, one_smul]
  abel

/-- The new curve is smooth. -/
theorem contDiff_rigidEnd {δ : ℝ → ℝ × ℝ × ℝ} (hδ : ContDiff ℝ ∞ δ) (η : ℝ) (p v : ℝ × ℝ × ℝ) :
    ContDiff ℝ ∞ (rigidEnd δ η p v) :=
  hδ.add ((contDiff_endBump (η / 3)).smul
    ((contDiff_const.add (contDiff_id.smul contDiff_const)).sub hδ))

/-- **Making a collar rigid.**  Let the curve `δ` run on a vertical line for the times in
`[0, η]`, with nonvanishing velocity, towards the side given by the sign `ι`.  If the speed `κ`
is small enough, the curve whose initial piece is replaced by the vertical segment run at speed
`κ` has nonvanishing velocity on `[0, η]`, is injective there, runs there inside the image of
`[0, η]` under `δ`, and from the time `η / 3` on it is at least `κ * η / 3` away from the
height of the initial point. -/
theorem rigidEnd_collar {δ : ℝ → ℝ × ℝ × ℝ} (hδ : ContDiff ℝ ∞ δ) {η κ ι : ℝ} (hη : 0 < η)
    (hκ : 0 < κ) (hι : ι * ι = 1)
    (h1 : ∀ τ ∈ Icc 0 η, (δ τ).1 = (δ 0).1 ∧ (δ τ).2.1 = (δ 0).2.1)
    (h2 : ∀ τ ∈ Icc 0 η, deriv δ τ ≠ 0)
    (h3 : 0 < ι * ((δ η).2.2 - (δ 0).2.2))
    (h4 : κ * η ≤ ι * ((δ (η / 3)).2.2 - (δ 0).2.2)) :
    (∀ τ ∈ Icc 0 η, deriv (rigidEnd δ η (δ 0) (0, 0, κ * ι)) τ ≠ 0) ∧
    InjOn (rigidEnd δ η (δ 0) (0, 0, κ * ι)) (Icc 0 η) ∧
    (∀ τ ∈ Icc 0 η, ∃ τ' ∈ Icc 0 η, rigidEnd δ η (δ 0) (0, 0, κ * ι) τ = δ τ') ∧
    ∀ τ ∈ Icc (η / 3) η,
      κ * η / 3 ≤ ι * ((rigidEnd δ η (δ 0) (0, 0, κ * ι) τ).2.2 - (δ 0).2.2) ∧
      ι * ((rigidEnd δ η (δ 0) (0, 0, κ * ι) τ).2.2 - (δ 0).2.2) ≤
        ι * ((δ η).2.2 - (δ 0).2.2) := by
  have hι0 : ι ≠ 0 := fun h => by simp [h] at hι
  have hδd : Differentiable ℝ δ := hδ.differentiable (by simp)
  have hzd : Differentiable ℝ fun τ => (δ τ).2.2 :=
    differentiable_snd.comp (differentiable_snd.comp hδd)
  set f : ℝ → ℝ := fun τ => ι * ((δ τ).2.2 - (δ 0).2.2) with hf
  have hfdiff : Differentiable ℝ f := (hzd.sub_const _).const_mul ι
  have hf0 : f 0 = 0 := by simp [hf]
  have hfderiv : ∀ τ, deriv f τ = ι * (deriv δ τ).2.2 := by
    intro τ
    rw [deriv_snd_snd (hδd τ)]
    exact (((hzd τ).hasDerivAt.sub_const _).const_mul ι).deriv
  -- the velocity is vertical on the collar
  have hconst : ∀ {g : ℝ → ℝ}, Differentiable ℝ g → ∀ c : ℝ, (∀ τ ∈ Icc 0 η, g τ = c) →
      ∀ τ ∈ Icc 0 η, deriv g τ = 0 := by
    intro g hg c hgc τ hτ
    have hu : UniqueDiffWithinAt ℝ (Icc 0 η) τ := uniqueDiffOn_Icc hη τ hτ
    have hd1 : HasDerivWithinAt g (deriv g τ) (Icc 0 η) τ := (hg τ).hasDerivAt.hasDerivWithinAt
    have hd2 : HasDerivWithinAt g 0 (Icc 0 η) τ :=
      (hasDerivWithinAt_const τ (Icc 0 η) c).congr (fun s hs => hgc s hs) (hgc τ hτ)
    exact hu.eq_deriv _ hd1 hd2
  have hx : ∀ τ ∈ Icc 0 η, (deriv δ τ).1 = 0 := fun τ hτ => by
    rw [deriv_fst (hδd τ)]
    exact hconst (differentiable_fst.comp hδd) _ (fun s hs => (h1 s hs).1) τ hτ
  have hy : ∀ τ ∈ Icc 0 η, (deriv δ τ).2.1 = 0 := fun τ hτ => by
    rw [deriv_snd_fst (hδd τ)]
    exact hconst (differentiable_fst.comp (differentiable_snd.comp hδd)) _
      (fun s hs => (h1 s hs).2) τ hτ
  have hzne : ∀ τ ∈ Icc 0 η, (deriv δ τ).2.2 ≠ 0 := fun τ hτ h =>
    h2 τ hτ (Prod.ext (hx τ hτ) (Prod.ext (hy τ hτ) h))
  have hmem : ∀ τ, |τ - η / 2| ≤ η / 2 ↔ τ ∈ Icc 0 η := fun τ => by
    rw [abs_le, mem_Icc]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h, h'⟩
      exact ⟨by linarith, by linarith⟩
  have hfne : ∀ τ, |τ - η / 2| ≤ η / 2 → deriv f τ ≠ 0 := fun τ hτ => by
    rw [hfderiv]
    exact mul_ne_zero hι0 (hzne τ ((hmem τ).1 hτ))
  have hfcont : Continuous (deriv f) := by
    have e : deriv f = fun τ => ι * (deriv δ τ).2.2 := funext hfderiv
    rw [e]
    exact continuous_const.mul
      (continuous_snd.comp (continuous_snd.comp (hδ.continuous_deriv (by simp))))
  have hsign : ∀ τ ∈ Icc 0 η, 0 < deriv f (η / 2) * deriv f τ := fun τ hτ =>
    mul_pos_of_forall_ne_zero hfcont hfne ((hmem τ).2 hτ)
  have hfpos : ∀ τ ∈ Icc 0 η, 0 < deriv f τ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨τ₀, hτ₀, hle⟩ := hcon
    have hc : deriv f (η / 2) < 0 := by
      have := hsign τ₀ hτ₀
      by_contra hge
      push Not at hge
      nlinarith
    have hall : ∀ τ ∈ Icc 0 η, deriv f τ < 0 := fun τ hτ => by
      have := hsign τ hτ
      by_contra hge
      push Not at hge
      nlinarith
    have hanti : StrictAntiOn f (Icc 0 η) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 η) hfdiff.continuous.continuousOn
        (fun x hx => hall x (interior_subset hx))
    have h5 := hanti ⟨le_rfl, hη.le⟩ ⟨hη.le, le_rfl⟩ hη
    have h6 : 0 < f η := h3
    linarith
  obtain ⟨hn1, hn2, hn3⟩ := interp_line hfdiff hf0 hη hκ hfpos h4
  set M := rigidEnd δ η (δ 0) (0, 0, κ * ι) with hM
  have hMd : Differentiable ℝ M := (contDiff_rigidEnd hδ η _ _).differentiable (by simp)
  -- the coordinates of the new curve
  have hMz : ∀ τ, ι * ((M τ).2.2 - (δ 0).2.2) = f τ + endBump (η / 3) τ * (κ * τ - f τ) := by
    intro τ
    show ι * ((δ τ + endBump (η / 3) τ • (δ 0 + τ • ((0 : ℝ), (0 : ℝ), κ * ι) - δ τ)).2.2 -
      (δ 0).2.2) = _
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, hf]
    linear_combination (endBump (η / 3) τ * τ * κ) * hι
  have hMx : ∀ τ ∈ Icc 0 η, (M τ).1 = (δ 0).1 := by
    intro τ hτ
    show (δ τ + endBump (η / 3) τ • (δ 0 + τ • ((0 : ℝ), (0 : ℝ), κ * ι) - δ τ)).1 = _
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, mul_zero, add_zero]
    rw [(h1 τ hτ).1]
    ring
  have hMy : ∀ τ ∈ Icc 0 η, (M τ).2.1 = (δ 0).2.1 := by
    intro τ hτ
    show (δ τ + endBump (η / 3) τ • (δ 0 + τ • ((0 : ℝ), (0 : ℝ), κ * ι) - δ τ)).2.1 = _
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.snd_sub,
      Prod.fst_sub, smul_eq_mul, mul_zero, add_zero]
    rw [(h1 τ hτ).2]
    ring
  have hn : (fun τ => f τ + endBump (η / 3) τ * (κ * τ - f τ)) =
      fun τ => ι * ((M τ).2.2 - (δ 0).2.2) := funext fun τ => (hMz τ).symm
  have hMzd : Differentiable ℝ fun τ => (M τ).2.2 :=
    differentiable_snd.comp (differentiable_snd.comp hMd)
  have hnmono : StrictMonoOn (fun τ => f τ + endBump (η / 3) τ * (κ * τ - f τ)) (Icc 0 η) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 η) ?_ (fun x hx => hn1 x (interior_subset hx))
    rw [hn]
    exact ((hMzd.sub_const _).const_mul ι).continuous.continuousOn
  refine ⟨fun τ hτ h0 => ?_, fun τ hτ τ' hτ' heq => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have h5 := hn1 τ hτ
    rw [hn] at h5
    have h6 : deriv (fun τ => ι * ((M τ).2.2 - (δ 0).2.2)) τ = ι * (deriv M τ).2.2 := by
      rw [deriv_snd_snd (hMd τ)]
      exact (((hMzd τ).hasDerivAt.sub_const _).const_mul ι).deriv
    rw [h6, h0] at h5
    simp at h5
  · refine hnmono.injOn hτ hτ' ?_
    show f τ + endBump (η / 3) τ * (κ * τ - f τ) = f τ' + endBump (η / 3) τ' * (κ * τ' - f τ')
    rw [← hMz, ← hMz, heq]
  · obtain ⟨τ', hτ', hfτ'⟩ : ∃ τ' ∈ Icc 0 η, f τ' = f τ + endBump (η / 3) τ * (κ * τ - f τ) :=
      intermediate_value_Icc hη.le hfdiff.continuous.continuousOn
        ⟨by rw [hf0]; exact (hn2 τ hτ).1, (hn2 τ hτ).2⟩
    refine ⟨τ', hτ', Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · rw [hMx τ hτ, (h1 τ' hτ').1]
    · rw [hMy τ hτ, (h1 τ' hτ').2]
    · have h5 : ι * ((M τ).2.2 - (δ 0).2.2) = ι * ((δ τ').2.2 - (δ 0).2.2) := by
        rw [hMz]
        exact hfτ'.symm
      have h6 := mul_left_cancel₀ hι0 h5
      linarith
  · rw [hMz]
    exact ⟨hn3 τ hτ, (hn2 τ ⟨by linarith [hτ.1], hτ.2⟩).2⟩

/-- The curve `γ` with both end pieces made rigid: its initial piece is replaced by the segment
from `γ 0` run at the velocity `v₀`, and its final piece by the segment into `γ 1` run at the
velocity `v₁`. -/
noncomputable def rigidArc (γ : ℝ → ℝ × ℝ × ℝ) (η : ℝ) (v₀ v₁ : ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  γ t + endBump (η / 3) t • (γ 0 + t • v₀ - γ t) +
    endBump (η / 3) (1 - t) • (γ 1 + (t - 1) • v₁ - γ t)

/-- In the first half of the time only the initial piece is changed. -/
theorem rigidArc_of_le {γ : ℝ → ℝ × ℝ × ℝ} {η : ℝ} (v₀ v₁ : ℝ × ℝ × ℝ) {t : ℝ} (hη : 0 < η)
    (hη2 : η < 1 / 2) (ht : t ≤ 1 / 2) : rigidArc γ η v₀ v₁ t = rigidEnd γ η (γ 0) v₀ t := by
  rw [rigidArc, endBump_of_ge (t := 1 - t) (by positivity) (by linarith), zero_smul, add_zero,
    rigidEnd]

/-- In the second half of the time only the final piece is changed. -/
theorem rigidArc_of_ge {γ : ℝ → ℝ × ℝ × ℝ} {η : ℝ} (v₀ v₁ : ℝ × ℝ × ℝ) {t : ℝ} (hη : 0 < η)
    (hη2 : η < 1 / 2) (ht : 1 / 2 ≤ t) :
    rigidArc γ η v₀ v₁ t = rigidEnd (fun τ => γ (1 - τ)) η (γ 1) (-v₁) (1 - t) := by
  rw [rigidArc, endBump_of_ge (t := t) (by positivity) (by linarith), zero_smul, add_zero,
    rigidEnd]
  have e1 : (1 : ℝ) - (1 - t) = t := by ring
  have e2 : (1 - t) • -v₁ = (t - 1) • v₁ := by
    rw [smul_neg, ← neg_smul]
    congr 1
    ring
  simp only [e1, e2]

/-- Up to the time `η / 3` the new curve is the segment from `γ 0`. -/
theorem rigidArc_of_le_third {γ : ℝ → ℝ × ℝ × ℝ} {η : ℝ} (v₀ v₁ : ℝ × ℝ × ℝ) {t : ℝ}
    (hη : 0 < η) (hη2 : η < 1 / 2) (ht : t ≤ η / 3) : rigidArc γ η v₀ v₁ t = γ 0 + t • v₀ := by
  rw [rigidArc_of_le v₀ v₁ hη hη2 (by linarith), rigidEnd_of_le _ _ hη ht]

/-- From the time `1 - η / 3` on the new curve is the segment into `γ 1`. -/
theorem rigidArc_of_ge_third {γ : ℝ → ℝ × ℝ × ℝ} {η : ℝ} (v₀ v₁ : ℝ × ℝ × ℝ) {t : ℝ}
    (hη : 0 < η) (hη2 : η < 1 / 2) (ht : 1 - η / 3 ≤ t) :
    rigidArc γ η v₀ v₁ t = γ 1 + (t - 1) • v₁ := by
  rw [rigidArc_of_ge v₀ v₁ hη hη2 (by linarith), rigidEnd_of_le _ _ hη (by linarith)]
  rw [smul_neg, ← neg_smul]
  congr 2
  ring

/-- Away from the two ends the curve is unchanged. -/
theorem rigidArc_of_mid {γ : ℝ → ℝ × ℝ × ℝ} {η : ℝ} (v₀ v₁ : ℝ × ℝ × ℝ) {t : ℝ} (hη : 0 < η)
    (h1 : 2 * (η / 3) ≤ t) (h2 : t ≤ 1 - 2 * (η / 3)) : rigidArc γ η v₀ v₁ t = γ t := by
  rw [rigidArc, endBump_of_ge (by positivity) h1, endBump_of_ge (by positivity) (by linarith),
    zero_smul, zero_smul, add_zero, add_zero]

/-- The new curves are smooth, jointly in the time and a parameter on which the curve depends
smoothly. -/
theorem contDiff_rigidArc {Γ : ℝ × ℝ → ℝ × ℝ × ℝ} (hΓ : ContDiff ℝ ∞ Γ) (η : ℝ)
    (v₀ v₁ : ℝ × ℝ × ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => rigidArc (fun t => Γ (q.1, t)) η v₀ v₁ q.2 := by
  have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ (q.1, 0) :=
    hΓ.comp (contDiff_fst.prodMk contDiff_const)
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ (q.1, 1) :=
    hΓ.comp (contDiff_fst.prodMk contDiff_const)
  have hb0 : ContDiff ℝ ∞ fun q : ℝ × ℝ => endBump (η / 3) q.2 :=
    (contDiff_endBump _).comp contDiff_snd
  have hb1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => endBump (η / 3) (1 - q.2) :=
    (contDiff_endBump _).comp (contDiff_const.sub contDiff_snd)
  have hΓ' : ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ (q.1, q.2) := hΓ
  exact (hΓ'.add (hb0.smul ((h0.add (contDiff_snd.smul contDiff_const)).sub hΓ'))).add
    (hb1.smul ((h1.add ((contDiff_snd.sub contDiff_const).smul contDiff_const)).sub hΓ'))

/-- **Rigid ends.**  Let the embedded curve `γ` run on vertical lines for the times within `η`
of `0` and of `1`, towards the sides given by the signs `ι₀` and `ι₁`.  If the speed `κ` is
small enough, the curve whose end pieces are replaced by the vertical segments run at speed `κ`
is `γ` composed with an increasing diffeomorphism of the line that fixes `0` and `1`; between
the times `η / 3` and `η`, and between `1 - η` and `1 - η / 3`, it is at least `κ * η / 3` away
from the heights of the end points. -/
theorem exists_isIncrDiffeo_rigidArc {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hinj : InjOn γ (Icc (0 : ℝ) 1)) (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0) {η κ ι₀ ι₁ : ℝ}
    (hη : 0 < η) (hη2 : η < 1 / 2) (hκ : 0 < κ) (hι₀ : ι₀ * ι₀ = 1) (hι₁ : ι₁ * ι₁ = 1)
    (c0 : ∀ t ∈ Icc 0 η, (γ t).1 = (γ 0).1 ∧ (γ t).2.1 = (γ 0).2.1)
    (c1 : ∀ t ∈ Icc (1 - η) 1, (γ t).1 = (γ 1).1 ∧ (γ t).2.1 = (γ 1).2.1)
    (i0 : 0 < ι₀ * ((γ η).2.2 - (γ 0).2.2)) (i1 : 0 < ι₁ * ((γ (1 - η)).2.2 - (γ 1).2.2))
    (k0 : κ * η ≤ ι₀ * ((γ (η / 3)).2.2 - (γ 0).2.2))
    (k1 : κ * η ≤ ι₁ * ((γ (1 - η / 3)).2.2 - (γ 1).2.2)) :
    (∃ φ : ℝ → ℝ, IsIncrDiffeo φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      rigidArc γ η (0, 0, κ * ι₀) (0, 0, -(κ * ι₁)) t = γ (φ t)) ∧
    (∀ t ∈ Icc (η / 3) η,
      κ * η / 3 ≤ ι₀ * ((rigidArc γ η (0, 0, κ * ι₀) (0, 0, -(κ * ι₁)) t).2.2 - (γ 0).2.2) ∧
      ι₀ * ((rigidArc γ η (0, 0, κ * ι₀) (0, 0, -(κ * ι₁)) t).2.2 - (γ 0).2.2) ≤
        ι₀ * ((γ η).2.2 - (γ 0).2.2)) ∧
    ∀ t ∈ Icc (1 - η) (1 - η / 3),
      κ * η / 3 ≤ ι₁ * ((rigidArc γ η (0, 0, κ * ι₀) (0, 0, -(κ * ι₁)) t).2.2 - (γ 1).2.2) ∧
      ι₁ * ((rigidArc γ η (0, 0, κ * ι₀) (0, 0, -(κ * ι₁)) t).2.2 - (γ 1).2.2) ≤
        ι₁ * ((γ (1 - η)).2.2 - (γ 1).2.2) := by
  set δ₁ : ℝ → ℝ × ℝ × ℝ := fun τ => γ (1 - τ) with hδ₁
  have hδ₁c : ContDiff ℝ ∞ δ₁ := hγ.comp (contDiff_const.sub contDiff_id)
  have hδ₁0 : δ₁ 0 = γ 1 := by simp [hδ₁]
  have hneg : (-((0 : ℝ), (0 : ℝ), -(κ * ι₁)) : ℝ × ℝ × ℝ) = (0, 0, κ * ι₁) := by
    ext <;> simp
  obtain ⟨a0, b0, e0, z0⟩ := rigidEnd_collar hγ hη hκ hι₀ c0
    (fun τ hτ => hd τ ⟨hτ.1, by linarith [hτ.2]⟩) i0 k0
  obtain ⟨a1, b1, e1, z1⟩ := rigidEnd_collar hδ₁c hη hκ hι₁
    (fun τ hτ => by
      rw [hδ₁0]
      exact c1 (1 - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
    (fun τ hτ => by
      have e : deriv δ₁ τ = -deriv γ (1 - τ) := deriv_comp_const_sub γ 1 τ
      rw [e]
      exact neg_ne_zero.2 (hd (1 - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩))
    (by rw [hδ₁0]; exact i1) (by rw [hδ₁0]; exact k1)
  rw [hδ₁0] at a1 b1 e1 z1
  set β := rigidArc γ η (0, 0, κ * ι₀) (0, 0, -(κ * ι₁)) with hβ
  have hβ0 : ∀ t, t ≤ 1 / 2 → β t = rigidEnd γ η (γ 0) (0, 0, κ * ι₀) t := fun t ht =>
    rigidArc_of_le _ _ hη hη2 ht
  have hβ1 : ∀ t, 1 / 2 ≤ t → β t = rigidEnd δ₁ η (γ 1) (0, 0, κ * ι₁) (1 - t) := fun t ht => by
    rw [hβ, rigidArc_of_ge _ _ hη hη2 ht, hneg]
  have hβm : ∀ t, 2 * (η / 3) ≤ t → t ≤ 1 - 2 * (η / 3) → β t = γ t := fun t h1 h2 =>
    rigidArc_of_mid _ _ hη h1 h2
  have hβc : ContDiff ℝ ∞ β := by
    have h := contDiff_rigidArc (Γ := fun q : ℝ × ℝ => γ q.2) (hγ.comp contDiff_snd) η
      (0, 0, κ * ι₀) (0, 0, -(κ * ι₁))
    exact h.comp (contDiff_prodMk_right (0 : ℝ))
  -- the new curve runs inside the old one, zone by zone
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, β t = γ s ∧ (t ≤ η → s ≤ η) ∧
      (1 - η ≤ t → 1 - η ≤ s) ∧ (η < t → t < 1 - η → s = t) := by
    intro t ht
    rcases le_or_gt t η with h | h
    · obtain ⟨s, hs, hst⟩ := e0 t ⟨ht.1, h⟩
      exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, by rw [hβ0 t (by linarith), hst], fun _ => hs.2,
        fun h' => by linarith, fun h' => by linarith⟩
    · rcases le_or_gt (1 - η) t with h' | h'
      · obtain ⟨s, hs, hst⟩ := e1 (1 - t) ⟨by linarith [ht.2], by linarith⟩
        exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
          by rw [hβ1 t (by linarith), hst], fun h'' => by linarith, fun _ => by linarith [hs.2],
          fun _ h'' => by linarith⟩
      · exact ⟨t, ht, hβm t (by linarith) (by linarith), fun h'' => by linarith,
          fun h'' => by linarith, fun _ _ => rfl⟩
  have hβinj : InjOn β (Icc (0 : ℝ) 1) := by
    intro t ht t' ht' heq
    obtain ⟨s, hs, hst, p1, p2, p3⟩ := key t ht
    obtain ⟨s', hs', hst', q1, q2, q3⟩ := key t' ht'
    have hss : s = s' := hinj hs hs' (by rw [← hst, ← hst', heq])
    rcases le_or_gt t η with h | h
    · have h' : t' ≤ η := by
        by_contra hcon
        push Not at hcon
        rcases le_or_gt (1 - η) t' with h'' | h''
        · linarith [p1 h, q2 h'']
        · linarith [p1 h, q3 hcon h'']
      refine b0 ⟨ht.1, h⟩ ⟨ht'.1, h'⟩ ?_
      rw [← hβ0 t (by linarith), ← hβ0 t' (by linarith), heq]
    · rcases le_or_gt (1 - η) t with h' | h'
      · have h'' : 1 - η ≤ t' := by
          by_contra hcon
          push Not at hcon
          rcases le_or_gt t' η with h3 | h3
          · linarith [p2 h', q1 h3]
          · linarith [p2 h', q3 h3 hcon]
        have h5 : 1 - t = 1 - t' := b1 ⟨by linarith [ht.2], by linarith⟩
          ⟨by linarith [ht'.2], by linarith⟩
          (by rw [← hβ1 t (by linarith), ← hβ1 t' (by linarith), heq])
        linarith
      · have h3 := p3 h h'
        rcases le_or_gt t' η with h4 | h4
        · linarith [q1 h4]
        · rcases le_or_gt (1 - η) t' with h5 | h5
          · linarith [q2 h5]
          · rw [← h3, ← q3 h4 h5, hss]
  have hβd : ∀ t ∈ Icc (0 : ℝ) 1, deriv β t ≠ 0 := by
    intro t ht
    rcases le_or_gt t η with h | h
    · have he : β =ᶠ[𝓝 t] rigidEnd γ η (γ 0) (0, 0, κ * ι₀) := by
        filter_upwards [Iio_mem_nhds (show t < 1 / 2 by linarith)] with x hx
        exact hβ0 x (le_of_lt hx)
      rw [he.deriv_eq]
      exact a0 t ⟨ht.1, h⟩
    · rcases le_or_gt (1 - η) t with h' | h'
      · have he : β =ᶠ[𝓝 t] fun x => rigidEnd δ₁ η (γ 1) (0, 0, κ * ι₁) (1 - x) := by
          filter_upwards [Ioi_mem_nhds (show 1 / 2 < t by linarith)] with x hx
          exact hβ1 x (le_of_lt hx)
        rw [he.deriv_eq, deriv_comp_const_sub]
        exact neg_ne_zero.2 (a1 (1 - t) ⟨by linarith [ht.2], by linarith⟩)
      · have he : β =ᶠ[𝓝 t] γ := by
          filter_upwards [Ioo_mem_nhds (show 2 * (η / 3) < t by linarith)
            (show t < 1 - 2 * (η / 3) by linarith)] with x hx
          exact hβm x hx.1.le hx.2.le
        rw [he.deriv_eq]
        exact hd t ht
  have hsub : β '' Icc (0 : ℝ) 1 ⊆ γ '' Icc (0 : ℝ) 1 := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, hst, -⟩ := key t ht
    exact ⟨s, hs, hst.symm⟩
  have h0 : β 0 = γ 0 := by
    rw [hβ0 0 (by norm_num), rigidEnd_of_le _ _ hη (by positivity), zero_smul, add_zero]
  have h1 : β 1 = γ 1 := by
    rw [hβ1 1 (by norm_num), sub_self, rigidEnd_of_le _ _ hη (by positivity), zero_smul,
      add_zero]
  refine ⟨exists_isIncrDiffeo_of_image_subset hγ hβc hinj hβinj hd hβd hsub h0 h1,
    fun t ht => ?_, fun t ht => ?_⟩
  · rw [hβ0 t (by linarith [ht.2])]
    exact z0 t ht
  · rw [hβ1 t (by linarith [ht.1])]
    have h5 := z1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have e : δ₁ η = γ (1 - η) := rfl
    rw [e] at h5
    exact h5

end Curve

variable {a c : ℕ}

/-! ### Families with rigid collars -/

/-- A positive continuous function of the time that is constant before the time `0` and after
the time `1` is bounded below by a positive number. -/
theorem exists_pos_forall_le_of_const {d : ℝ → ℝ} (hd : Continuous d) (hpos : ∀ u, 0 < d u)
    (h0 : ∀ u ≤ 0, d u = d 0) (h1 : ∀ u, 1 ≤ u → d u = d 1) : ∃ m > 0, ∀ u, m ≤ d u := by
  obtain ⟨u₀, -, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ)) hd.continuousOn
  refine ⟨d u₀, hpos u₀, fun u => ?_⟩
  rcases le_or_gt u 0 with h | h
  · rw [h0 u h]
    exact isMinOn_iff.1 hmin 0 ⟨le_rfl, zero_le_one⟩
  · rcases le_or_gt 1 u with h' | h'
    · rw [h1 u h']
      exact isMinOn_iff.1 hmin 1 ⟨zero_le_one, le_rfl⟩
    · exact isMinOn_iff.1 hmin u ⟨h.le, h'.le⟩

/-- The sign of the direction that points from an end point of a tangle into the box. -/
theorem exists_inward_sign {w h : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ endLines w h) :
    ∃ ι : ℝ, ι * ι = 1 ∧ ((p.2.2 = 0 ∧ ι = 1) ∨ (p.2.2 = h ∧ ι = -1)) := by
  rcases hp.2.2.2 with h0 | h1
  · exact ⟨1, by norm_num, Or.inl ⟨h0, rfl⟩⟩
  · exact ⟨-1, by norm_num, Or.inr ⟨h1, rfl⟩⟩

/-- **Rigid collars.**  A collared smooth family of tangles with fixed end points that is
constant before the time `0` and after the time `1` can be reparametrised, member by member, to
a smooth family in which the end pieces of the arcs do not depend on the time, as parametrised
curves, while all the other points of the members stay at a fixed positive distance from the top
and bottom faces of the box.  The closed components keep their parametrisations. -/
theorem exists_rigid_collar_family {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    (hE : HasFixedEnds G) (h0 : ∀ u ≤ 0, G u = G 0) (h1 : ∀ u, 1 ≤ u → G u = G 1) {η ζ : ℝ}
    (hcol : IsCollared G η ζ) :
    ∃ (R : ℝ → TangleB a c) (ε ρ : ℝ), 0 < ε ∧ ε < 1 / 2 ∧ 0 < ρ ∧ IsSmoothFamily R ∧
      (∀ u, (G u).IsReparam (R u)) ∧ (∀ u ≤ 0, R u = R 0) ∧ (∀ u, 1 ≤ u → R u = R 1) ∧
      (∀ u i t, t ≤ ε ∨ 1 - ε ≤ t → (R u).arc i t = (R 0).arc i t) ∧
      (∀ u i, ∀ t ∈ Icc ε (1 - ε),
        ρ ≤ ((R u).arc i t).2.2 ∧ ((R u).arc i t).2.2 ≤ (G 0).height - ρ) ∧
      (∀ u j t, ρ ≤ ((R u).circle j t).2.2 ∧ ((R u).circle j t).2.2 ≤ (G 0).height - ρ) ∧
      ∀ u j, (R u).circle j = (G u).circle j := by
  obtain ⟨hη, hη2, hζ, hc0, hc1, hmid, hcirc⟩ := hcol
  have hht : ∀ u, (G u).height = (G 0).height := fun u => hG.height_eq u 0
  have hp0 : ∀ u i, (G u).arc i 0 = (G 0).arc i 0 := fun u i => hE.arc_zero u 0 i
  have hp1 : ∀ u i, (G u).arc i 1 = (G 0).arc i 1 := fun u i => hE.arc_one u 0 i
  choose ι₀ hι₀ hs₀ using fun i => exists_inward_sign ((G 0).arc_zero_mem i)
  choose ι₁ hι₁ hs₁ using fun i => exists_inward_sign ((G 0).arc_one_mem i)
  -- the points of the open box lie on the inner side of the end points
  have hin₀ : ∀ u i, ∀ t ∈ Ioo (0 : ℝ) 1,
      0 < ι₀ i * (((G u).arc i t).2.2 - ((G 0).arc i 0).2.2) := by
    intro u i t ht
    obtain ⟨-, -, -, -, hz1, hz2⟩ := (G u).arc_mem_openBox i t ht
    rw [hht u] at hz2
    rcases hs₀ i with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
      linarith
    · rw [e1, e2]
      linarith
  have hin₁ : ∀ u i, ∀ t ∈ Ioo (0 : ℝ) 1,
      0 < ι₁ i * (((G u).arc i t).2.2 - ((G 0).arc i 1).2.2) := by
    intro u i t ht
    obtain ⟨-, -, -, -, hz1, hz2⟩ := (G u).arc_mem_openBox i t ht
    rw [hht u] at hz2
    rcases hs₁ i with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
      linarith
    · rw [e1, e2]
      linarith
  have hη3 : η / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hη3' : 1 - η / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- a speed that is small enough at all times
  have hzc : ∀ (i : Fin a) (t : ℝ), Continuous fun u : ℝ => ((G u).arc i t).2.2 := fun i t =>
    continuous_snd.comp (continuous_snd.comp
      ((hG.contDiff_arc i).continuous.comp (continuous_id.prodMk continuous_const)))
  have hm₀ : ∀ i, ∃ m > 0, ∀ u, m ≤ ι₀ i * (((G u).arc i (η / 3)).2.2 - ((G 0).arc i 0).2.2) :=
    fun i => exists_pos_forall_le_of_const
      (continuous_const.mul ((hzc i (η / 3)).sub continuous_const))
      (fun u => hin₀ u i _ hη3) (fun u hu => by rw [h0 u hu]) (fun u hu => by rw [h1 u hu])
  have hm₁ : ∀ i, ∃ m > 0, ∀ u,
      m ≤ ι₁ i * (((G u).arc i (1 - η / 3)).2.2 - ((G 0).arc i 1).2.2) :=
    fun i => exists_pos_forall_le_of_const
      (continuous_const.mul ((hzc i (1 - η / 3)).sub continuous_const))
      (fun u => hin₁ u i _ hη3') (fun u hu => by rw [h0 u hu]) (fun u hu => by rw [h1 u hu])
  choose m₀ hm₀pos hm₀le using hm₀
  choose m₁ hm₁pos hm₁le using hm₁
  have hsmall : ∀ m : ℝ, 0 < m → ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ * η ≤ m := fun m hm => by
    filter_upwards [Ioo_mem_nhdsGT (div_pos hm hη)] with κ hκ
    exact ((lt_div_iff₀ hη).1 hκ.2).le
  obtain ⟨κ, ⟨hκ₀, hκ₁⟩, hκ⟩ := (((Filter.eventually_all.2 fun i => hsmall _ (hm₀pos i)).and
    (Filter.eventually_all.2 fun i => hsmall _ (hm₁pos i))).and self_mem_nhdsWithin).exists
  have hκ : 0 < κ := hκ
  -- the new component maps
  set A : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ := fun u i =>
    Curve.rigidArc ((G u).arc i) η (0, 0, κ * ι₀ i) (0, 0, -(κ * ι₁ i)) with hA
  set C : ℝ → Fin c → ℝ → ℝ × ℝ × ℝ := fun u j => (G u).circle j with hC
  have key : ∀ u i, (∃ φ : ℝ → ℝ, IsIncrDiffeo φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        A u i t = (G u).arc i (φ t)) ∧
      (∀ t ∈ Icc (η / 3) η,
        κ * η / 3 ≤ ι₀ i * ((A u i t).2.2 - ((G 0).arc i 0).2.2) ∧
        ι₀ i * ((A u i t).2.2 - ((G 0).arc i 0).2.2) ≤
          ι₀ i * (((G u).arc i η).2.2 - ((G 0).arc i 0).2.2)) ∧
      ∀ t ∈ Icc (1 - η) (1 - η / 3),
        κ * η / 3 ≤ ι₁ i * ((A u i t).2.2 - ((G 0).arc i 1).2.2) ∧
        ι₁ i * ((A u i t).2.2 - ((G 0).arc i 1).2.2) ≤
          ι₁ i * (((G u).arc i (1 - η)).2.2 - ((G 0).arc i 1).2.2) := by
    intro u i
    have hy0 : ((G u).arc i 0).2.1 = 0 := (hc0 u i 0 ⟨le_rfl, hη.le⟩).2
    have hy1 : ((G u).arc i 1).2.1 = 0 := (hc1 u i 1 ⟨by linarith, le_rfl⟩).2
    have h := Curve.exists_isIncrDiffeo_rigidArc ((G u).arc_contDiff i)
      (fun t ht t' ht' heq => ((G u).arc_injective i i t ht t' ht' heq).2)
      ((G u).arc_deriv_ne_zero i) hη hη2 hκ (hι₀ i) (hι₁ i)
      (fun t ht => ⟨(hc0 u i t ht).1, by rw [(hc0 u i t ht).2, hy0]⟩)
      (fun t ht => ⟨(hc1 u i t ht).1, by rw [(hc1 u i t ht).2, hy1]⟩)
      (by rw [hp0 u i]; exact hin₀ u i η ⟨hη, by linarith⟩)
      (by rw [hp1 u i]; exact hin₁ u i (1 - η) ⟨by linarith, by linarith⟩)
      (by rw [hp0 u i]; exact (hκ₀ i).trans (hm₀le i u))
      (by rw [hp1 u i]; exact (hκ₁ i).trans (hm₁le i u))
    rw [hp0 u i, hp1 u i] at h
    exact h
  have harc : ∀ u i, ContDiff ℝ ∞ (A u i) := fun u i => by
    have h := Curve.contDiff_rigidArc (Γ := fun q : ℝ × ℝ => (G u).arc i q.2)
      (((G u).arc_contDiff i).comp contDiff_snd) η (0, 0, κ * ι₀ i) (0, 0, -(κ * ι₁ i))
    exact h.comp (contDiff_prodMk_right (0 : ℝ))
  have hrep : ∀ u, (G u).IsReparamOf (G 0).width (G 0).height (A u) (C u) := by
    intro u
    choose φ hφ hφ0 hφ1 hφeq using fun i => (key u i).1
    exact ⟨Equiv.refl _, Equiv.refl _, φ, fun _ t => t, hG.width_eq u 0, hht u,
      fun i => ⟨hφ i, hφ0 i, hφ1 i, hφeq i⟩,
      fun j => ⟨isIncrDiffeo_id, fun _ => rfl, fun _ => rfl⟩⟩
  have hex : ∀ u, ∃ T : TangleB a c, T.IsReparamOf (G 0).width (G 0).height (A u) (C u) :=
    fun u => ⟨G u, hrep u⟩
  set R : ℝ → TangleB a c := fun u =>
    mkOfReparam (G 0).width (G 0).height (A u) (C u) (harc u) (hex u) with hR
  have hRarc : ∀ u i t, (R u).arc i t = A u i t := fun _ _ _ => rfl
  have hRcirc : ∀ u j t, (R u).circle j t = (G u).circle j t := fun _ _ _ => rfl
  have hconst : ∀ u u', G u = G u' → R u = R u' := by
    intro u u' h
    refine ext_of rfl rfl (fun i t => ?_) (fun j t => ?_)
    · rw [hRarc, hRarc, hA]
      simp only [h]
    · rw [hRcirc, hRcirc, h]
  have hρ : 0 < min (κ * η / 3) ζ := lt_min (by positivity) hζ
  refine ⟨R, η / 3, min (κ * η / 3) ζ, by positivity, by linarith, hρ, ?_,
    fun u => isReparam_mkOfReparam (harc u) (hex u) (hrep u), fun u hu => hconst u 0 (h0 u hu),
    fun u hu => hconst u 1 (h1 u hu), fun u i t ht => ?_, fun u i t ht => ?_, fun u j t => ?_,
    fun _ _ => rfl⟩
  · refine isSmoothFamily_mkOfReparam A C harc hex (fun i => ?_) (fun j => hG.contDiff_circle j)
    exact Curve.contDiff_rigidArc (Γ := fun q : ℝ × ℝ => (G q.1).arc i q.2)
      (hG.contDiff_arc i) η (0, 0, κ * ι₀ i) (0, 0, -(κ * ι₁ i))
  · rw [hRarc, hRarc]
    show Curve.rigidArc ((G u).arc i) η _ _ t = Curve.rigidArc ((G 0).arc i) η _ _ t
    rcases ht with ht | ht
    · rw [Curve.rigidArc_of_le_third _ _ hη hη2 ht, Curve.rigidArc_of_le_third _ _ hη hη2 ht,
        hp0 u i]
    · rw [Curve.rigidArc_of_ge_third _ _ hη hη2 ht, Curve.rigidArc_of_ge_third _ _ hη hη2 ht,
        hp1 u i]
  · rw [hRarc]
    have hmin1 := min_le_left (κ * η / 3) ζ
    have hmin2 := min_le_right (κ * η / 3) ζ
    rcases le_or_gt t η with h | h
    · obtain ⟨z1, z2⟩ := (key u i).2.1 t ⟨ht.1, h⟩
      obtain ⟨m1, m2⟩ := hmid u i η ⟨le_rfl, by linarith⟩
      rw [hht u] at m2
      rcases hs₀ i with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2] at z1 z2
        constructor <;> linarith
      · rw [e1, e2] at z1 z2
        constructor <;> linarith
    · rcases le_or_gt (1 - η) t with h' | h'
      · obtain ⟨z1, z2⟩ := (key u i).2.2 t ⟨h', ht.2⟩
        obtain ⟨m1, m2⟩ := hmid u i (1 - η) ⟨by linarith, le_rfl⟩
        rw [hht u] at m2
        rcases hs₁ i with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2] at z1 z2
          constructor <;> linarith
        · rw [e1, e2] at z1 z2
          constructor <;> linarith
      · rw [hA]
        simp only
        rw [Curve.rigidArc_of_mid _ _ hη (by linarith) (by linarith)]
        obtain ⟨m1, m2⟩ := hmid u i t ⟨h.le, h'.le⟩
        rw [hht u] at m2
        constructor <;> linarith [min_le_right (κ * η / 3) ζ]
  · rw [hRcirc]
    obtain ⟨m1, m2⟩ := hcirc u j t
    rw [hht u] at m2
    constructor <;> linarith [min_le_right (κ * η / 3) ζ]

/-! ### The ambient isotopy -/

/-- A change of parametrisation keeps the arcs vertical near their end points. -/
theorem IsReparam.hasVerticalEnds {T T' : TangleB a c} (h : T.IsReparam T')
    (hT : T.HasVerticalEnds) : T'.HasVerticalEnds := by
  obtain ⟨σ, τ, φ, ψ, h⟩ := h
  intro i'
  obtain ⟨i, rfl⟩ := σ.surjective i'
  obtain ⟨ε, hε, hv⟩ := hT i
  have hd := h.arc_diffeo i
  have hgd : IsIncrDiffeo (Function.invFun (φ i)) := hd.invFun
  have hg0 : Function.invFun (φ i) 0 = 0 := by
    conv_lhs => rw [← h.arc_zero i]
    exact hd.invFun_apply 0
  have hg1 : Function.invFun (φ i) 1 = 1 := by
    conv_lhs => rw [← h.arc_one i]
    exact hd.invFun_apply 1
  have hgε : 0 < Function.invFun (φ i) ε := by
    rw [← hg0]
    exact hgd.strictMono hε
  have hgε' : Function.invFun (φ i) (1 - ε) < 1 := by
    rw [← hg1]
    exact hgd.strictMono (by linarith)
  refine ⟨min (min (Function.invFun (φ i) ε) (1 - Function.invFun (φ i) (1 - ε))) 1,
    lt_min (lt_min hgε (by linarith)) one_pos, fun t ht => ?_⟩
  have hle1 := min_le_right (min (Function.invFun (φ i) ε)
    (1 - Function.invFun (φ i) (1 - ε))) 1
  have hle2 := (min_le_left (min (Function.invFun (φ i) ε)
    (1 - Function.invFun (φ i) (1 - ε))) 1).trans (min_le_left _ _)
  have hle3 := (min_le_left (min (Function.invFun (φ i) ε)
    (1 - Function.invFun (φ i) (1 - ε))) 1).trans (min_le_right _ _)
  have ht01 : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with ht | ht
    · exact ⟨ht.1, ht.2.trans hle1⟩
    · exact ⟨by linarith [ht.1], ht.2⟩
  have hmem : φ i t ∈ Icc 0 ε ∪ Icc (1 - ε) 1 := by
    rcases ht with ht | ht
    · refine Or.inl ⟨?_, ?_⟩
      · rw [← h.arc_zero i]
        exact hd.strictMono.monotone ht.1
      · rw [← hd.apply_invFun ε]
        exact hd.strictMono.monotone (ht.2.trans hle2)
    · refine Or.inr ⟨?_, ?_⟩
      · rw [← hd.apply_invFun (1 - ε)]
        exact hd.strictMono.monotone (by linarith [ht.1])
      · rw [← h.arc_one i]
        exact hd.strictMono.monotone ht.2
  obtain ⟨e1, e2⟩ := hv _ hmem
  rw [h.deriv_arc_eq i ht01]
  exact ⟨by rw [Prod.smul_fst, e1, smul_zero],
    by rw [Prod.smul_snd, Prod.smul_fst, e2, smul_zero]⟩

/-- The oriented image of the image of a tangle under a stage of an ambient isotopy is the image
of the oriented image of the tangle under the stage and its derivative. -/
theorem orientedCarrier_stageImage (T : TangleB a c) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hH : IsotopyExtension.IsAmbientIsotopyRel (closedBox T.width T.height) H) (u : ℝ) :
    (T.stageImage H hH u).orientedCarrier =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (H u q.1, fderiv ℝ (H u) q.1 q.2)) ''
        T.orientedCarrier := by
  have hHd : Differentiable ℝ (H u) :=
    (contDiff_stage_of_isAmbientIsotopyRel hH u).differentiable (by simp)
  have hcirc : ∀ j t, deriv ((T.stageImage H hH u).circle j) t =
      fderiv ℝ (H u) (T.circle j t) (deriv (T.circle j) t) := by
    intro j t
    have h1 : HasDerivAt (T.circle j) (deriv (T.circle j) t) t :=
      (((T.circle_contDiff j).differentiable (by simp)) t).hasDerivAt
    exact ((hHd _).hasFDerivAt.comp_hasDerivAt t h1).deriv
  ext q
  constructor
  · rintro (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩)
    · refine ⟨(T.arc i t, k • deriv (T.arc i) t), Or.inl ⟨i, t, ht, k, hk, rfl⟩, ?_⟩
      rw [deriv_stageImage_arc]
      simp only [map_smul]
      rfl
    · refine ⟨(T.circle j t, k • deriv (T.circle j) t), Or.inr ⟨j, t, k, hk, rfl⟩, ?_⟩
      rw [hcirc]
      simp only [map_smul]
      rfl
  · rintro ⟨_, ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩, rfl⟩
    · refine Or.inl ⟨i, t, ht, k, hk, ?_⟩
      rw [deriv_stageImage_arc]
      simp only [map_smul]
      rfl
    · refine Or.inr ⟨j, t, k, hk, ?_⟩
      rw [hcirc]
      simp only [map_smul]
      rfl

/-- A smooth function on the line that is `1` on `[a, b]` and vanishes outside
`(a - δ, b + δ)`. -/
theorem exists_contDiff_plateau (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ (∀ t ∈ Icc a b, P t = 1) ∧
      ∀ t, t ∉ Ioo (a - δ) (b + δ) → P t = 0 := by
  refine ⟨fun t => Real.smoothTransition ((t - a) / δ + 1) *
    Real.smoothTransition ((b - t) / δ + 1), ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp
      (((contDiff_id.sub contDiff_const).div_const δ).add contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp
        (((contDiff_const.sub contDiff_id).div_const δ).add contDiff_const))
  · have h1 : 1 ≤ (t - a) / δ + 1 := by
      have : 0 ≤ (t - a) / δ := div_nonneg (by linarith [ht.1]) hδ.le
      linarith
    have h2 : 1 ≤ (b - t) / δ + 1 := by
      have : 0 ≤ (b - t) / δ := div_nonneg (by linarith [ht.2]) hδ.le
      linarith
    simp only
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, one_mul]
  · simp only
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    rcases ht with ht | ht
    · have h1 : (t - a) / δ + 1 ≤ 0 := by
        have : (t - a) / δ ≤ -1 := by
          rw [div_le_iff₀ hδ]
          linarith
        linarith
      rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]
    · have h1 : (b - t) / δ + 1 ≤ 0 := by
        have : (b - t) / δ ≤ -1 := by
          rw [div_le_iff₀ hδ]
          linarith
        linarith
      rw [Real.smoothTransition.zero_of_nonpos h1, mul_zero]

/-- **The ambient isotopy of a family with fixed end points, rigid near the faces.**  Let a
smooth family of tangles with fixed end points be given whose members at the times `0` and `1`
have arcs that are vertical near their end points.  Then an ambient isotopy of space carries the
oriented image of the member at the time `0` to that of the member at the time `1`, and every
closed component to the closed component with the same index, parameter by parameter; all its
stages are the identity outside a smaller box, at a positive distance `ρ` from all faces of the
box of the tangles: in particular near the top and bottom faces, where the tangles coincide. -/
theorem exists_isAmbientIsotopyRel_collar_of_family {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hE : HasFixedEnds F) (hv : (F 0).HasVerticalEnds) (hv' : (F 1).HasVerticalEnds) :
    ∃ (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (ρ : ℝ), 0 < ρ ∧
      IsotopyExtension.IsAmbientIsotopyRel (∅ : Set (ℝ × ℝ × ℝ)) H ∧
      (∀ u x,
        x ∉ Ioo ρ ((F 0).width - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ ((F 0).height - ρ)) →
          H u x = x) ∧
      (∀ j t, H 1 ((F 0).circle j t) = (F 1).circle j t) ∧
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (H 1 q.1, fderiv ℝ (H 1) q.1 q.2)) ''
        (F 0).orientedCarrier = (F 1).orientedCarrier := by
  set S : TangleB a c := F 0 with hSdef
  set S' : TangleB a c := F 1 with hS'def
  have hS0 : S.IsReparam (F 0) := IsReparam.refl _
  have h1S' : (F 1).IsReparam S' := IsReparam.refl _
  obtain ⟨G, hG, hGE, hG0, hG1, η, ζ, hcol⟩ := exists_isCollared_family hF hE hv hv'
  have hG00 : G 0 = F 0 := hG0 0 le_rfl
  have hG11 : G 1 = F 1 := hG1 1 le_rfl
  obtain ⟨R, ε, ρ₀, hε, hε2, hρ₀, hR, hGR, hR0, hR1, hrig, hzarc, hzcirc, hRc⟩ :=
    exists_rigid_collar_family hG hGE (fun u hu => (hG0 u hu).trans hG00.symm)
      (fun u hu => (hG1 u hu).trans hG11.symm) hcol
  obtain ⟨m, hm, hmargin⟩ := exists_family_margin hR hR0 hR1
  have hSR : S.IsReparam (R 0) := hS0.trans (by rw [← hG00]; exact hGR 0)
  have hRS' : (R 1).IsReparam S' := IsReparam.trans (by rw [← hG11]; exact (hGR 1).symm) h1S'
  have hw : (R 0).width = S.width := hSR.width_eq.symm
  have hh : (R 0).height = S.height := hSR.height_eq.symm
  have hGh : (G 0).height = S.height := congrArg TangleB.height hG00
  rw [hGh] at hzarc hzcirc
  rw [hw] at hmargin
  set ρ := min m ρ₀ / 2 with hρdef
  have hρ : 0 < ρ := half_pos (lt_min hm hρ₀)
  have hρm : 2 * ρ ≤ m := by
    rw [hρdef]
    linarith [min_le_left m ρ₀]
  have hρρ : 2 * ρ ≤ ρ₀ := by
    rw [hρdef]
    linarith [min_le_right m ρ₀]
  -- the cut-off function
  obtain ⟨P₁, hP₁, hP₁1, hP₁0⟩ := exists_contDiff_plateau (2 * ρ) (S.width - 2 * ρ) hρ
  obtain ⟨P₂, hP₂, hP₂1, hP₂0⟩ := exists_contDiff_plateau (-1 + 2 * ρ) (1 - 2 * ρ) hρ
  obtain ⟨P₃, hP₃, hP₃1, hP₃0⟩ := exists_contDiff_plateau (2 * ρ) (S.height - 2 * ρ) hρ
  have e1 : Ioo (2 * ρ - ρ) (S.width - 2 * ρ + ρ) = Ioo ρ (S.width - ρ) := by
    congr 1 <;> ring
  have e2 : Ioo (-1 + 2 * ρ - ρ) (1 - 2 * ρ + ρ) = Ioo (-1 + ρ) (1 - ρ) := by
    congr 1 <;> ring
  have e3 : Ioo (2 * ρ - ρ) (S.height - 2 * ρ + ρ) = Ioo ρ (S.height - ρ) := by
    congr 1 <;> ring
  rw [e1] at hP₁0
  rw [e2] at hP₂0
  rw [e3] at hP₃0
  set lam : ℝ × ℝ × ℝ → ℝ := fun p => P₁ p.1 * P₂ p.2.1 * P₃ p.2.2 with hlam
  have hlamc : ContDiff ℝ ∞ lam :=
    ((hP₁.comp contDiff_fst).mul (hP₂.comp (contDiff_fst.comp contDiff_snd))).mul
      (hP₃.comp (contDiff_snd.comp contDiff_snd))
  have hlam1 : ∀ p : ℝ × ℝ × ℝ, m < p.1 → p.1 < S.width - m → -1 + m < p.2.1 → p.2.1 < 1 - m →
      ρ₀ ≤ p.2.2 → p.2.2 ≤ S.height - ρ₀ → lam p = 1 := by
    intro p a1 a2 a3 a4 a5 a6
    show P₁ p.1 * P₂ p.2.1 * P₃ p.2.2 = 1
    rw [hP₁1 _ ⟨by linarith, by linarith⟩, hP₂1 _ ⟨by linarith, by linarith⟩,
      hP₃1 _ ⟨by linarith, by linarith⟩]
    norm_num
  have hlam0 : ∀ p : ℝ × ℝ × ℝ,
      p ∉ Ioo ρ (S.width - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ (S.height - ρ)) →
        lam p = 0 := by
    intro p hp
    show P₁ p.1 * P₂ p.2.1 * P₃ p.2.2 = 0
    by_cases h1 : p.1 ∈ Ioo ρ (S.width - ρ)
    · by_cases h2 : p.2.1 ∈ Ioo (-1 + ρ) (1 - ρ)
      · have h3 : p.2.2 ∉ Ioo ρ (S.height - ρ) := fun h3 => hp ⟨h1, h2, h3⟩
        rw [hP₃0 _ h3, mul_zero]
      · rw [hP₂0 _ h2, mul_zero, zero_mul]
    · rw [hP₁0 _ h1, zero_mul, zero_mul]
  -- isotopy extension with the cut-off
  obtain ⟨H, hH, hfz, hcarry⟩ := IsotopyExtension.exists_isAmbientIsotopyRel_of_family_of_cutoff
    (familyDomain (a := a) (c := c)) (familyCurve R) hR.contDiff_familyCurve
    (fun s₀ => by
      refine isCompact_iUnion ?_
      rintro (i | j)
      · exact isCompact_Icc.image ((R s₀).arc_contDiff i).continuous
      · have : familyCurve R (Sum.inr j) s₀ '' familyDomain (a := a) (c := c) (Sum.inr j) =
            range ((R s₀).circle j) := image_univ
        rw [this]
        exact ((R s₀).circle_periodic j).compact_of_continuous one_ne_zero
          ((R s₀).circle_contDiff j).continuous)
    (by
      rintro s₀ (i | j) t₁ ht₁ ε' hε'
      · obtain ⟨U, hU, hUarc, hUcirc⟩ := (R s₀).arc_separated i ht₁ hε'
        refine ⟨U, hU, ?_⟩
        rintro (i' | j') t' ht' hmem
        · obtain ⟨hi', hlt⟩ := hUarc i' t' ht' hmem
          subst hi'
          exact ⟨t', hlt, fun s => rfl⟩
        · exact absurd hmem (hUcirc j' t')
      · obtain ⟨U, hU, hUarc, hUcirc⟩ := (R s₀).circle_separated j t₁ hε'
        refine ⟨U, hU, ?_⟩
        rintro (i' | j') t' ht' hmem
        · exact absurd hmem (hUarc i' t' ht')
        · obtain ⟨hj', n, hlt⟩ := hUcirc j' t' hmem
          subst hj'
          refine ⟨t' - n, hlt, fun s => ?_⟩
          have := (R s).circle_add_int j' (t' - n) n
          rw [sub_add_cancel] at this
          exact this)
    (by
      rintro s₀ (i | j) t₁ ht₁
      · exact (R s₀).arc_deriv_ne_zero i t₁ ht₁
      · exact (R s₀).circle_deriv_ne_zero j t₁)
    hlamc
    (by
      rintro s₀ (i | j) t ht hne s
      · by_cases hmid : t ∈ Icc ε (1 - ε)
        · exfalso
          apply hne
          obtain ⟨x1, x2, y1, y2⟩ := hmargin s₀ (Sum.inl i) t ht
          obtain ⟨z1, z2⟩ := hzarc s₀ i t hmid
          exact hlam1 _ x1 x2 y1 y2 z1 z2
        · have ht' : t ≤ ε ∨ 1 - ε ≤ t := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hmid
            exact hmid.imp le_of_lt le_of_lt
          show (R s).arc i t = (R s₀).arc i t
          rw [hrig s i t ht', hrig s₀ i t ht']
      · exfalso
        apply hne
        obtain ⟨x1, x2, y1, y2⟩ := hmargin s₀ (Sum.inr j) t ht
        obtain ⟨z1, z2⟩ := hzcirc s₀ j t
        exact hlam1 _ x1 x2 y1 y2 z1 z2)
  have hoff : ∀ u x,
      x ∉ Ioo ρ (S.width - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ (S.height - ρ)) → H u x = x :=
    fun u x hx => hfz u x (hlam0 x hx)
  have hB : IsotopyExtension.IsAmbientIsotopyRel (closedBox (R 0).width (R 0).height) H := by
    refine hH.of_fixed_off hoff ?_
    rw [interior_closedBox, hw, hh]
    rintro p ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hT₁ : ((R 0).stageImage H hB 1).IsReparam (R 1) :=
    isReparam_of_eqOn (hR.width_eq 0 1) (hR.height_eq 0 1)
      (fun i t ht => (hcarry (Sum.inl i) t ht).symm)
      (fun j t => (hcarry (Sum.inr j) t (mem_univ t)).symm)
  refine ⟨H, ρ, hρ, hH, hoff, fun j t => ?_, ?_⟩
  · have h := hcarry (Sum.inr j) t (mem_univ t)
    have e0 : familyCurve R (Sum.inr j) 0 t = (F 0).circle j t := by
      show (R 0).circle j t = (F 0).circle j t
      rw [hRc 0 j, hG00]
    have e1 : familyCurve R (Sum.inr j) 1 t = (F 1).circle j t := by
      show (R 1).circle j t = (F 1).circle j t
      rw [hRc 1 j, hG11]
    rw [e0, e1] at h
    exact h
  · rw [← hSR.orientedCarrier_eq, hRS'.orientedCarrier_eq, hT₁.orientedCarrier_eq,
      orientedCarrier_stageImage]

/-- **The ambient isotopy of a fixed-end isotopy, rigid near the faces.**  Let two tangles whose
arcs are vertical near their end points be fixed-end isotopic.  Then an ambient isotopy of space
carries the oriented image of the first to that of the second, and all its stages are the
identity outside a smaller box, at a positive distance `ρ` from all faces of the box of the
tangles: in particular near the top and bottom faces, where the tangles coincide. -/
theorem FixedEndIsotopic.exists_isAmbientIsotopyRel_collar {S S' : TangleB a c}
    (h : S.FixedEndIsotopic S') (hv : S.HasVerticalEnds) (hv' : S'.HasVerticalEnds) :
    ∃ (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (ρ : ℝ), 0 < ρ ∧
      IsotopyExtension.IsAmbientIsotopyRel (∅ : Set (ℝ × ℝ × ℝ)) H ∧
      (∀ u x, x ∉ Ioo ρ (S.width - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ (S.height - ρ)) →
        H u x = x) ∧
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (H 1 q.1, fderiv ℝ (H 1) q.1 q.2)) ''
        S.orientedCarrier = S'.orientedCarrier := by
  obtain ⟨F, hF, hE, hS0, h1S'⟩ := h
  obtain ⟨H, ρ, hρ, hH, hoff, -, himg⟩ := exists_isAmbientIsotopyRel_collar_of_family hF hE
    (hS0.hasVerticalEnds hv) (h1S'.symm.hasVerticalEnds hv')
  refine ⟨H, ρ, hρ, hH, ?_, ?_⟩
  · rw [hS0.width_eq, hS0.height_eq]
    exact hoff
  · rw [← hS0.orientedCarrier_eq, himg, h1S'.orientedCarrier_eq]

end TangleB
