/-
Levels of a tangle whose points lie on curves over the height.
-/
import Canon.Lemmas.Tangle.CarrierJets
import Canon.Lemmas.Tangle.LevelStraighten
import Canon.Lemmas.Tangle.MorseWordStandard

/-!
# Levels of a tangle read from its image

A tangle is often known as a set: near a level its image is a union of curves over the height,
`z ↦ γ k z` with `(γ k z).2.2 = z`.  The velocity of the tangle at a point of such a curve is a
multiple of the velocity of the curve (`TangleB.exists_mem_jets_of_eventually_mem_carrier`), so
the point is a regular point of the height, and the level is read from the curves.

## Main results

* `TangleB.exists_mem_jets_of_curve`: the velocity of a tangle at a point of a curve over the
  height inside its image is not horizontal.
* `TangleB.exists_isStrandWord_of_curves`, `TangleB.exists_isLevelWord_of_curves`: a level whose
  points, in a window, are the points of `n` curves over the height inside the image, with
  increasing abscissas, is regular in the window and reads a word of length `n`.
* `TangleB.isVerticalAt_of_lines`, `TangleB.isVerticalAt_height_of_lines`,
  `TangleB.isVerticalAt_zero_of_lines`: a tangle whose image near a level, the top or the bottom
  of the box consists of vertical segments in the plane `y = 0` is vertical there.
* `TangleB.IsVerticalAt.exists_isLevelWord`: a level near which the tangle is vertical is
  regular; in particular the top and the bottom level.
-/

open Set Filter
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-- **The velocity of a tangle along a curve over the height.**  Let the curve `γ`, with
`(γ z).2.2 = z` near `z₁`, be differentiable at `z₁` and stay in the image of the tangle `T`
near `z₁`.  Then the velocity of `T` at the point `γ z₁` is not horizontal, and the velocity of
`γ` is a nonzero multiple of it. -/
theorem exists_mem_jets_of_curve (T : TangleB a c) {γ : ℝ → ℝ × ℝ × ℝ} {z₁ : ℝ}
    (hγ : DifferentiableAt ℝ γ z₁) (hγz : ∀ᶠ z in 𝓝 z₁, (γ z).2.2 = z)
    (hmem : ∀ᶠ z in 𝓝 z₁, γ z ∈ T.carrier) :
    ∃ (l : ℝ) (v : ℝ × ℝ × ℝ), l ≠ 0 ∧ (γ z₁, v) ∈ T.jets ∧ deriv γ z₁ = l • v ∧
      v.2.2 ≠ 0 := by
  obtain ⟨l, v, hv, hl⟩ := T.exists_mem_jets_of_eventually_mem_carrier hγ hmem
  have h1 : (deriv γ z₁).2.2 = 1 := by
    have h2 : HasDerivAt (fun z => (γ z).2.2) (deriv γ z₁).2.2 z₁ :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt z₁ hγ.hasDerivAt
    exact h2.unique ((hasDerivAt_id z₁).congr_of_eventuallyEq hγz)
  have h3 : l * v.2.2 = 1 := by
    rw [hl] at h1
    exact h1
  exact ⟨l, v, left_ne_zero_of_mul_eq_one h3, hv, hl, right_ne_zero_of_mul_eq_one h3⟩

/-- **A level read from curves, in a window.**  Let the curves `γ k`, `k < n`, over the height
be differentiable at `z₁` and stay in the image of the tangle `T` near `z₁`.  If their points at
the height `z₁` lie in the window from `x₀` to `x₁`, with increasing abscissas, and are all
points of `T` at this height in the window, then the strands of the level `z₁` in the window
have a word, of length `n`. -/
theorem exists_isStrandWord_of_curves (T : TangleB a c) {x₀ x₁ z₁ : ℝ} {n : ℕ}
    (γ : Fin n → ℝ → ℝ × ℝ × ℝ) (hγ : ∀ k, DifferentiableAt ℝ (γ k) z₁)
    (hγz : ∀ k, ∀ᶠ z in 𝓝 z₁, (γ k z).2.2 = z)
    (hmem : ∀ k, ∀ᶠ z in 𝓝 z₁, γ k z ∈ T.carrier)
    (hwin : ∀ k, x₀ < (γ k z₁).1 ∧ (γ k z₁).1 < x₁)
    (hcar : ∀ q ∈ T.carrier, q.2.2 = z₁ → x₀ < q.1 → q.1 < x₁ → ∃ k, q = γ k z₁)
    (hord : StrictMono fun k => (γ k z₁).1) :
    ∃ l : List Bool, l.length = n ∧ T.IsStrandWord x₀ x₁ z₁ l := by
  have key := fun k => T.exists_mem_jets_of_curve (hγ k) (hγz k) (hmem k)
  choose l v hl hv hd hvz using key
  refine ⟨jetSigns (List.ofFn fun k => (γ k z₁, v k)), by simp [jetSigns],
    List.ofFn fun k => (γ k z₁, v k), fun j => ?_, ?_, ?_, rfl⟩
  · rw [List.mem_ofFn]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨hv k, (hγz k).self_of_nhds, hwin k⟩
    · rintro ⟨hj, hz, h0, h1⟩
      have hc : j.1 ∈ T.carrier := by
        rw [carrier_eq_image_jets]
        exact ⟨j, hj, rfl⟩
      obtain ⟨k, hk⟩ := hcar j.1 hc hz h0 h1
      exact ⟨k, (T.jets_ext hj (hv k) hk).symm⟩
  · rw [List.pairwise_ofFn]
    exact fun i j hij => hord hij
  · intro j hj
    obtain ⟨k, rfl⟩ := (List.mem_ofFn).1 hj
    exact hvz k

/-- **A level read from curves.**  Let the curves `γ k`, `k < n`, over the height be
differentiable at `z₁` and stay in the image of the tangle `T` near `z₁`.  If their points at
the height `z₁` have increasing abscissas and are all points of `T` at this height, then the
level `z₁` is regular and reads a word of length `n`. -/
theorem exists_isLevelWord_of_curves (T : TangleB a c) {z₁ : ℝ} {n : ℕ}
    (γ : Fin n → ℝ → ℝ × ℝ × ℝ) (hγ : ∀ k, DifferentiableAt ℝ (γ k) z₁)
    (hγz : ∀ k, ∀ᶠ z in 𝓝 z₁, (γ k z).2.2 = z)
    (hmem : ∀ k, ∀ᶠ z in 𝓝 z₁, γ k z ∈ T.carrier)
    (hcar : ∀ q ∈ T.carrier, q.2.2 = z₁ → ∃ k, q = γ k z₁)
    (hord : StrictMono fun k => (γ k z₁).1) :
    ∃ l : List Bool, l.length = n ∧ T.IsLevelWord 0 T.width z₁ l := by
  obtain ⟨l, hl, h⟩ := T.exists_isStrandWord_of_curves (x₀ := 0) (x₁ := T.width) γ hγ hγz hmem
    (fun k => by
      obtain ⟨j, hj, e⟩ := (T.carrier_eq_image_jets ▸ (hmem k).self_of_nhds :
        γ k z₁ ∈ Prod.fst '' T.jets)
      rw [← e]
      exact T.fst_mem_Ioo_of_mem_jets hj)
    (fun q hq hz _ _ => hcar q hq hz) hord
  exact ⟨l, hl, T.isClearLevel_zero_width z₁, h⟩

/-! ### Vertical ends -/

/-- The velocity of a tangle at an inner point of a vertical segment of its image is
vertical. -/
theorem fst_eq_zero_of_segment (T : TangleB a c) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ T.jets) (hmem : ∀ᶠ z in 𝓝 j.1.2.2, (j.1.1, j.1.2.1, z) ∈ T.carrier) :
    j.2.1 = 0 ∧ j.2.2.1 = 0 := by
  have hd : HasDerivAt (fun z : ℝ => ((j.1.1, j.1.2.1, z) : ℝ × ℝ × ℝ)) (0, 0, 1) j.1.2.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  obtain ⟨l, v, hl, hv, e, -⟩ := T.exists_mem_jets_of_curve (γ := fun z => (j.1.1, j.1.2.1, z))
    hd.differentiableAt (Eventually.of_forall fun _ => rfl) hmem
  have hjv : j.2 = v := T.snd_eq_of_mem_jets hj hv rfl
  rw [hd.deriv, ← hjv] at e
  have h1 : l * j.2.1 = 0 := (congrArg Prod.fst e).symm
  have h2 : l * j.2.2.1 = 0 := (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e).symm
  exact ⟨(mul_eq_zero.1 h1).resolve_left hl, (mul_eq_zero.1 h2).resolve_left hl⟩

/-- The velocities of a component of a tangle are vertical at an end of the parameter interval
if they are vertical at the inner parameters near it. -/
theorem fst_eq_zero_of_eventually (T : TangleB a c) (κ : Fin a ⊕ Fin c) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ∀ᶠ s in 𝓝[Ioo (0 : ℝ) 1] t, (deriv (T.comp κ) s).1 = 0 ∧ (deriv (T.comp κ) s).2.1 = 0) :
    (deriv (T.comp κ) t).1 = 0 ∧ (deriv (T.comp κ) t).2.1 = 0 := by
  have hne : (𝓝[Ioo (0 : ℝ) 1] t).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact ht
  have hcont : Continuous (deriv (T.comp κ)) :=
    ((T.comp_contDiff κ).continuous_deriv (by simp))
  have h1 : Tendsto (fun s => (deriv (T.comp κ) s).1) (𝓝[Ioo (0 : ℝ) 1] t)
      (𝓝 (deriv (T.comp κ) t).1) :=
    ((continuous_fst.comp hcont).tendsto t).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s => (deriv (T.comp κ) s).2.1) (𝓝[Ioo (0 : ℝ) 1] t)
      (𝓝 (deriv (T.comp κ) t).2.1) :=
    ((continuous_fst.comp (continuous_snd.comp hcont)).tendsto t).mono_left nhdsWithin_le_nhds
  exact ⟨tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h.mono fun s hs => hs.1.symm)),
    tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (h.mono fun s hs => hs.2.symm))⟩

/-- A tangle is vertical near a height `ζ'` of its box if, at the heights in an open interval
`(ζ₀, ζ₁)` around `ζ'`, its points lie in the plane `y = 0`, each with the vertical segment
through it at the heights of the interval inside the box. -/
theorem isVerticalAt_of_lines (T : TangleB a c) {ζ₀ ζ₁ ζ' : ℝ} (h0 : ζ₀ < ζ') (h1 : ζ' < ζ₁)
    (h : ∀ q ∈ T.carrier, ζ₀ < q.2.2 → q.2.2 < ζ₁ → q.2.1 = 0 ∧
      ∀ z, ζ₀ < z → z < ζ₁ → 0 < z → z < T.height → (q.1, 0, z) ∈ T.carrier) :
    T.IsVerticalAt ζ' := by
  refine ⟨min (ζ' - ζ₀) (ζ₁ - ζ'), lt_min (sub_pos.2 h0) (sub_pos.2 h1), fun j hj hjz => ?_⟩
  have hz0 : ζ₀ < j.1.2.2 := by
    have := (abs_lt.1 hjz).1
    have := min_le_left (ζ' - ζ₀) (ζ₁ - ζ')
    linarith
  have hz1 : j.1.2.2 < ζ₁ := by
    have := (abs_lt.1 hjz).2
    have := min_le_right (ζ' - ζ₀) (ζ₁ - ζ')
    linarith
  have hc : ∀ {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}, j ∈ T.jets → j.1 ∈ T.carrier := fun hj => by
    rw [carrier_eq_image_jets]
    exact ⟨_, hj, rfl⟩
  refine ⟨(h j.1 (hc hj) hz0 hz1).1, ?_⟩
  -- the inner points
  have inner : ∀ j ∈ T.jets, ζ₀ < j.1.2.2 → j.1.2.2 < ζ₁ → 0 < j.1.2.2 →
      j.1.2.2 < T.height → j.2.1 = 0 ∧ j.2.2.1 = 0 := by
    intro j hj hz0 hz1 hpos hlt
    obtain ⟨hy, hseg⟩ := h j.1 (hc hj) hz0 hz1
    refine T.fst_eq_zero_of_segment hj ?_
    rw [hy]
    filter_upwards [Ioo_mem_nhds hz0 hz1, Ioo_mem_nhds hpos hlt] with z hz hz'
    exact hseg z hz.1 hz.2 hz'.1 hz'.2
  obtain ⟨κ, t, ht, rfl⟩ := T.mem_jets_iff_comp.1 hj
  refine T.fst_eq_zero_of_eventually κ ht ?_
  have hcont : ContinuousAt (fun s => (T.comp κ s).2.2) t :=
    (T.contDiff_comp_height κ).continuous.continuousAt
  have hev : ∀ᶠ s in 𝓝 t, (T.comp κ s).2.2 ∈ Ioo ζ₀ ζ₁ := hcont (Ioo_mem_nhds hz0 hz1)
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs hs'
  have hbox := T.comp_mem_openBox κ hs'
  exact inner _ (T.mem_jets_iff_comp.2 ⟨κ, s, ⟨hs'.1.le, hs'.2.le⟩, rfl⟩) hs.1 hs.2
    hbox.2.2.2.2.1 hbox.2.2.2.2.2

/-- A tangle whose points at the heights above `ζ` lie in the plane `y = 0`, each with the
vertical segment through it above `ζ`, is vertical near the top of its box. -/
theorem isVerticalAt_height_of_lines (T : TangleB a c) {ζ : ℝ} (hζ : ζ < T.height)
    (h : ∀ q ∈ T.carrier, ζ < q.2.2 → q.2.1 = 0 ∧
      ∀ z, ζ < z → z < T.height → (q.1, 0, z) ∈ T.carrier) :
    T.IsVerticalAt T.height :=
  T.isVerticalAt_of_lines hζ (lt_add_one T.height) fun q hq h0 _ =>
    ⟨(h q hq h0).1, fun z hz _ _ hz' => (h q hq h0).2 z hz hz'⟩

/-- A tangle whose points at the heights below `ζ` lie in the plane `y = 0`, each with the
vertical segment through it below `ζ`, is vertical near the bottom of its box. -/
theorem isVerticalAt_zero_of_lines (T : TangleB a c) {ζ : ℝ} (hζ : 0 < ζ)
    (h : ∀ q ∈ T.carrier, q.2.2 < ζ → q.2.1 = 0 ∧
      ∀ z, 0 < z → z < ζ → (q.1, 0, z) ∈ T.carrier) :
    T.IsVerticalAt 0 :=
  T.isVerticalAt_of_lines (neg_one_lt_zero) hζ fun q hq _ h1 =>
    ⟨(h q hq h1).1, fun z _ hz hz' _ => (h q hq h1).2 z hz' hz⟩

/-- A level near which the tangle is vertical is regular: its points lie in the plane `y = 0`,
over different points of the plane, and have vertical velocities.  This applies to the top and
to the bottom level of the box. -/
theorem IsVerticalAt.exists_isLevelWord {T : TangleB a c} {ζ : ℝ} (h : T.IsVerticalAt ζ) :
    ∃ l, T.IsLevelWord 0 T.width ζ l := by
  obtain ⟨δ, hδ, hv⟩ := h
  refine T.exists_isLevelWord_of_alone fun j hj hz => ?_
  have hj0 := hv j hj (by rw [hz, sub_self, abs_zero]; exact hδ)
  refine ⟨fun h0 => ?_, fun j' hj' hp => ?_⟩
  · obtain ⟨κ, t, ht, rfl⟩ := T.mem_jets_iff_comp.1 hj
    exact T.comp_deriv_ne_zero κ ht (Prod.ext hj0.2.1 (Prod.ext hj0.2.2 h0))
  · have hz' : j'.1.2.2 = ζ := by
      have := congrArg Prod.snd hp
      exact this.trans hz
    have hj0' := hv j' hj' (by rw [hz', sub_self, abs_zero]; exact hδ)
    exact Prod.ext (Prod.ext_iff.1 hp).1 (Prod.ext (hj0'.1.trans hj0.1.symm) (hz'.trans hz.symm))

end TangleB
