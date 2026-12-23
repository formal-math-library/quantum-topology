/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.Defs
import Canon.Lemmas.Skein.StripExtension
import Canon.Lemmas.Skein.TangleStack

/-!
# Systems of pieces in normal form

A system of pieces no two different pieces of which are mated is in normal form: each piece is
mated to itself, and sweeps out a closed band, or has no mate, and is a rectangle.  This is the
base case of the gluing of a system of pieces to a system of bands.

## Main statements

* `Skein.RibbonSurgery.injective_mfderivWithin_of_eventuallyEq_window`: a map which agrees near
  a point with a lengthwise window of an immersed strip is immersed at this point.
* `Skein.RibbonSurgery.exists_bands_of_forall_mate_self`: the bands of a system of pieces in
  normal form, as the pieces read at constant speed.
* `Skein.RibbonSurgery.IsPieceSystem.exists_closedBand`: a piece whose two ends are mated to
  each other sweeps out a closed band.
* `Skein.RibbonSurgery.exists_isBandSystem_of_isPieceSystem_of_forall_mate_self`: a system of
  pieces in normal form is swept out by a system of bands.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace RibbonSurgery

open KRel

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M]

/-- **Windows of an immersed strip are immersed.**  Let the map `g` agree near the point `z`,
within the set `s`, with the strip `R` read through the affine change `(x, t) ↦ (τ + w x, t)` of
the lengthwise variable, `w ≠ 0`.  If `R` is differentiable within a set `G` which contains,
near the image point, both the image of `s` and the set `D`, and if the differential of `R`
within `D` is injective at the image point, then the differential of `g` within `s` is injective
at `z`. -/
theorem injective_mfderivWithin_of_eventuallyEq_window {g R : ℝ × ℝ → M} {s D G : Set (ℝ × ℝ)}
    {z : ℝ × ℝ} {τ w : ℝ} (hw : w ≠ 0) (hs : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) s z)
    (hg : g =ᶠ[𝓝[s] z] fun q => R (τ + w * q.1, q.2)) (hgz : g z = R (τ + w * z.1, z.2))
    (hR : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J R G (τ + w * z.1, z.2))
    (hsG : ∀ᶠ q in 𝓝[s] z, ((τ + w * q.1, q.2) : ℝ × ℝ) ∈ G)
    (hDG : ∀ᶠ q in 𝓝[D] ((τ + w * z.1, z.2) : ℝ × ℝ), q ∈ G)
    (hD : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) D (τ + w * z.1, z.2))
    (hinj : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J R D (τ + w * z.1, z.2))) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J g s z) := by
  set A : ℝ × ℝ → ℝ × ℝ := fun q => (τ + w * q.1, q.2) with hA
  -- the affine change of the lengthwise variable
  have hAd : HasFDerivAt A ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    ((hasFDerivAt_fst.const_mul w).const_add τ).prodMk hasFDerivAt_snd
  have hAm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) A z :=
    hAd.differentiableAt.mdifferentiableAt
  have hinjA : Injective ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    intro x y hxy
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hxy
    have e1' : w * x.1 = w * y.1 := e1
    exact Prod.ext (mul_left_cancel₀ hw e1') e2
  -- neighbourhoods on which the two inclusions hold
  obtain ⟨U, hU, hUG⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hsG
  obtain ⟨V, hV, hVG⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hDG
  have hsU : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (s ∩ U) z := hs.inter hU
  have hDV : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (D ∩ V) (A z) := hD.inter hV
  have h1 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) J g s z =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (R ∘ A) (s ∩ U) z := by
    rw [mfderivWithin_inter hU]
    exact hg.mfderivWithin_eq hgz
  have h2 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (R ∘ A) (s ∩ U) z =
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J R G (A z)).comp
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) A (s ∩ U) z) :=
    mfderivWithin_comp z hR hAm.mdifferentiableWithinAt
      (fun q hq => hUG ⟨hq.2, hq.1⟩) hsU
  have h3 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) A (s ∩ U) z =
      (w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    rw [mfderivWithin_eq_mfderiv hsU hAm, mfderiv_eq_fderiv]
    exact hAd.fderiv
  have h4 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) J R G (A z) = mfderivWithin 𝓘(ℝ, ℝ × ℝ) J R D (A z) := by
    rw [← mfderivWithin_inter (s := D) hV]
    exact (hR.mfderivWithin_mono hDV fun q hq => hVG ⟨hq.2, hq.1⟩).symm
  rw [h1, h2, h3, h4]
  exact hinj.comp hinjA

/-! ### Pieces mated to themselves -/

section Normal

variable {P : Type*} {R : P → ℝ × ℝ → M} {ℓ : P → ℝ} {mate : P × Bool → Option (P × Bool)}
  {ρ : ℝ}

/-- The pieces of a system have positive lengths. -/
theorem IsPieceSystem.len_pos (h : IsPieceSystem J R ℓ mate ρ) (p : P) : 0 < ℓ p :=
  h.rho_pos.trans (h.rho_lt p)

/-- If no two different pieces are mated, the mate of an end is the other end of its piece. -/
theorem IsPieceSystem.mate_eq_of_self (h : IsPieceSystem J R ℓ mate ρ)
    (hself : ∀ e e', mate e = some e' → e'.1 = e.1) {p : P} {β : Bool} {e' : P × Bool}
    (he : mate (p, β) = some e') : e' = (p, !β) := by
  obtain ⟨q, γ⟩ := e'
  obtain rfl : q = p := hself _ _ he
  have hne : (q, γ) ≠ (q, β) := h.mate_ne _ _ he
  have hγ : γ ≠ β := fun e => hne (by rw [e])
  cases β <;> cases γ <;> simp_all

/-- If no two different pieces are mated, a piece one of whose ends is mated has its two ends
mated to each other. -/
theorem IsPieceSystem.mate_eq_of_ne_none (h : IsPieceSystem J R ℓ mate ρ)
    (hself : ∀ e e', mate e = some e' → e'.1 = e.1) {p : P} {β : Bool}
    (hp : mate (p, β) ≠ none) (γ : Bool) : mate (p, γ) = some (p, !γ) := by
  obtain ⟨e', he⟩ := Option.ne_none_iff_exists'.1 hp
  have h1 : mate (p, β) = some (p, !β) := by rw [he, h.mate_eq_of_self hself he]
  have h2 : mate (p, !β) = some (p, β) := h.mate_symm _ _ h1
  cases β <;> cases γ <;> simp_all

/-- A piece whose two ends are mated to each other continues itself: it has its length as a
period, near its ends. -/
theorem IsPieceSystem.apply_len_add (h : IsPieceSystem J R ℓ mate ρ) {p : P}
    (hp : mate (p, false) = some (p, true)) {y t : ℝ} (hy : |y| < ρ) (ht : |t| ≤ 1) :
    R p (ℓ p + y, t) = R p (y, t) := by
  have := h.join _ _ hp (-y) t (by rwa [abs_neg]) ht
  simpa [endChart] using this

/-- The closed band of a piece mated to itself is, near every parameter, the piece read through
an affine change of the lengthwise variable. -/
theorem IsPieceSystem.exists_fract_eq (h : IsPieceSystem J R ℓ mate ρ) {p : P}
    (hp : mate (p, false) = some (p, true)) (s : ℝ) :
    ∃ (k : ℤ) (δ : ℝ), 0 < δ ∧ ℓ p * (s - k) ∈ Ico 0 (ℓ p) ∧ ∀ s' t : ℝ, |s' - s| < δ →
      |t| ≤ 1 → R p (ℓ p * Int.fract s', t) = R p (ℓ p * (s' - k), t) := by
  have hℓ := h.len_pos p
  have hρℓ : ρ / ℓ p < 1 := (div_lt_one hℓ).2 (h.rho_lt p)
  have hρℓ0 : 0 < ρ / ℓ p := div_pos h.rho_pos hℓ
  have hk1 : (⌊s⌋ : ℝ) ≤ s := Int.floor_le s
  have hk2 : s < ⌊s⌋ + 1 := Int.lt_floor_add_one s
  refine ⟨⌊s⌋, min (s - ⌊s⌋ + ρ / ℓ p) (⌊s⌋ + 1 - s), lt_min (by linarith) (by linarith),
    ⟨mul_nonneg hℓ.le (by linarith), ?_⟩, fun s' t hs' ht => ?_⟩
  · calc ℓ p * (s - ⌊s⌋) < ℓ p * 1 := mul_lt_mul_of_pos_left (by linarith) hℓ
      _ = ℓ p := mul_one _
  · obtain ⟨h1, h2⟩ := abs_lt.1 hs'
    have h3 := min_le_left (s - ⌊s⌋ + ρ / ℓ p) (⌊s⌋ + 1 - s)
    have h4 := min_le_right (s - ⌊s⌋ + ρ / ℓ p) (⌊s⌋ + 1 - s)
    rcases le_or_gt (⌊s⌋ : ℝ) s' with hle | hlt
    · have hfl : ⌊s'⌋ = ⌊s⌋ := Int.floor_eq_iff.2 ⟨hle, by linarith⟩
      rw [Int.fract, hfl]
    · have hfl : ⌊s'⌋ = ⌊s⌋ - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by
        push_cast; linarith⟩
      have hy : |ℓ p * (s' - ⌊s⌋)| < ρ := by
        rw [abs_mul, abs_of_pos hℓ, abs_of_neg (by linarith)]
        calc ℓ p * -(s' - ⌊s⌋) < ℓ p * (ρ / ℓ p) := mul_lt_mul_of_pos_left (by linarith) hℓ
          _ = ρ := mul_div_cancel₀ ρ hℓ.ne'
      rw [Int.fract, hfl, ← h.apply_len_add hp hy ht]
      congr 2
      push_cast
      ring

/-- A piece whose two ends are mated to each other is, on its length and a margin beyond its
ends, its closed band read at constant speed. -/
theorem IsPieceSystem.apply_fract_div (h : IsPieceSystem J R ℓ mate ρ) {p : P}
    (hp : mate (p, false) = some (p, true)) {x t : ℝ} (hx : x ∈ Ioo (-ρ) (ℓ p + ρ))
    (ht : |t| ≤ 1) : R p (ℓ p * Int.fract (x / ℓ p), t) = R p (x, t) := by
  have hℓ := h.len_pos p
  have hρ := h.rho_lt p
  have hρ0 := h.rho_pos
  rcases lt_or_ge x 0 with h0 | h0
  · have hfl : ⌊x / ℓ p⌋ = -1 := Int.floor_eq_iff.2 ⟨by
      push_cast
      rw [le_div_iff₀ hℓ]
      linarith [hx.1], by
      push_cast
      rw [div_lt_iff₀ hℓ]
      linarith⟩
    rw [Int.fract, hfl, ← h.apply_len_add hp (y := x) (abs_lt.2 ⟨hx.1, by linarith⟩) ht]
    congr 2
    push_cast
    field_simp
    ring
  · rcases lt_or_ge x (ℓ p) with h1 | h1
    · have hfl : ⌊x / ℓ p⌋ = 0 := Int.floor_eq_iff.2 ⟨by
        push_cast
        exact div_nonneg h0 hℓ.le, by
        push_cast
        rw [zero_add, div_lt_one hℓ]
        exact h1⟩
      rw [Int.fract, hfl, Int.cast_zero, sub_zero, mul_div_cancel₀ x hℓ.ne']
    · have hfl : ⌊x / ℓ p⌋ = 1 := Int.floor_eq_iff.2 ⟨by
        push_cast
        rw [le_div_iff₀ hℓ]
        linarith, by
        push_cast
        rw [div_lt_iff₀ hℓ]
        linarith [hx.2]⟩
      have hy : |x - ℓ p| < ρ := abs_lt.2 ⟨by linarith, by linarith [hx.2]⟩
      have e : R p (ℓ p + (x - ℓ p), t) = R p (x, t) := by
        congr 2
        ring
      rw [Int.fract, hfl, ← e, h.apply_len_add hp hy ht, Int.cast_one, mul_sub,
        mul_div_cancel₀ x hℓ.ne', mul_one]

variable [IsManifold J ∞ M]

/-- **The closed band of a piece mated to itself.**  A piece whose two ends are mated to each
other sweeps out a closed band: there is a smooth map of the plane, of period `1` in the
lengthwise variable and immersed along the strip, which on the strip is the piece read at
constant speed. -/
theorem IsPieceSystem.exists_closedBand (h : IsPieceSystem J R ℓ mate ρ) {p : P}
    (hp : mate (p, false) = some (p, true)) (hp' : mate (p, true) = some (p, false)) :
    ∃ b : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ b ∧ (∀ s t, b (s + 1, t) = b (s, t)) ∧
      (∀ s t, |t| ≤ 1 → b (s, t) = R p (ℓ p * Int.fract s, t)) ∧
      ∀ s t, |t| ≤ 1 → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J b (s, t)) := by
  have hℓ := h.len_pos p
  have hnb : ∀ x ∈ Icc 0 (ℓ p), ∀ t ∈ Icc (-1 : ℝ) 1, R p (x, t) ∉ J.boundary M := by
    intro x hx t ht hb
    obtain ⟨β, hβ, -⟩ := (h.mem_boundary_iff p x hx t ht).1 hb
    cases β
    · rw [hp] at hβ
      exact Option.some_ne_none _ hβ
    · rw [hp'] at hβ
      exact Option.some_ne_none _ hβ
  have hfr : ∀ s : ℝ, ℓ p * Int.fract s ∈ Icc 0 (ℓ p) := fun s =>
    ⟨mul_nonneg hℓ.le (Int.fract_nonneg s), mul_le_of_le_one_right hℓ.le (Int.fract_lt_one s).le⟩
  obtain ⟨b, hb, hbper, hbF⟩ := exists_contMDiff_periodic_eqOn_strip (I := J)
    (fun q : ℝ × ℝ => R p (ℓ p * Int.fract q.1, q.2))
    (fun s t _ => by simp only [Int.fract_add_one])
    (fun s t ht => (J.isInteriorPoint_iff_not_isBoundaryPoint _).2
      (hnb _ (hfr s) t (abs_le.1 ht)))
    (fun s t ht => by
      obtain ⟨k, δ, hδ, hk, hkeq⟩ := h.exists_fract_eq hp s
      obtain ⟨O, hO, R', hR', hRR'⟩ := h.exists_extension p _ ⟨hk.1, hk.2.le⟩ t (abs_le.1 ht)
        (hnb _ ⟨hk.1, hk.2.le⟩ t (abs_le.1 ht))
      have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => (ℓ p * (q.1 - k), q.2) := by fun_prop
      have hopen : IsOpen {q : ℝ × ℝ | |q.1 - s| < δ} :=
        isOpen_lt (by fun_prop) continuous_const
      exact ⟨(fun q : ℝ × ℝ => (ℓ p * (q.1 - k), q.2)) ⁻¹' O ∩ {q | |q.1 - s| < δ},
        Filter.inter_mem (hA.continuous.continuousAt.preimage_mem_nhds hO)
          (hopen.mem_nhds (by simpa using hδ)),
        fun q => R' (ℓ p * (q.1 - k), q.2),
        hR'.comp hA.contMDiff.contMDiffOn (fun q hq => hq.1),
        fun q hq hq2 => (hkeq q.1 q.2 hq.2 hq2).trans (hRR' _ hq.1 hq2)⟩)
  refine ⟨b, hb, hbper, hbF, fun s t ht => ?_⟩
  -- the band is immersed: near each point of the strip it is a window of the piece
  have hstrip : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (univ ×ˢ Icc (-1 : ℝ) 1) (s, t) :=
    uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num)))
      _ ⟨mem_univ _, abs_le.1 ht⟩
  rw [← mfderivWithin_eq_mfderiv hstrip (hb.mdifferentiableAt (by simp))]
  obtain ⟨k, δ, hδ, hk, hkeq⟩ := h.exists_fract_eq hp s
  have hwin : ∀ u : ℝ, ℓ p * (u - k) = -(ℓ p * k) + ℓ p * u := fun u => by ring
  have hopenδ : IsOpen {q : ℝ × ℝ | |q.1 - s| < δ} := isOpen_lt (by fun_prop) continuous_const
  have hev : ∀ᶠ q in 𝓝[univ ×ˢ Icc (-1 : ℝ) 1] ((s, t) : ℝ × ℝ), |q.1 - s| < δ :=
    nhdsWithin_le_nhds (hopenδ.mem_nhds (by simpa using hδ))
  have hD : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) (Icc 0 (ℓ p) ×ˢ Icc (-1 : ℝ) 1) :=
    uniqueMDiffOn_iff_uniqueDiffOn.2 ((uniqueDiffOn_Icc hℓ).prod (uniqueDiffOn_Icc (by norm_num)))
  have hzD : ((-(ℓ p * k) + ℓ p * s, t) : ℝ × ℝ) ∈ Icc 0 (ℓ p) ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨by rw [← hwin]; exact ⟨hk.1, hk.2.le⟩, abs_le.1 ht⟩
  have hg : b =ᶠ[𝓝[univ ×ˢ Icc (-1 : ℝ) 1] ((s, t) : ℝ × ℝ)]
      fun q => R p (-(ℓ p * k) + ℓ p * q.1, q.2) := by
    filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs
    have hq2 : |q.2| ≤ 1 := abs_le.2 hqs.2
    exact (hbF q.1 q.2 hq2).trans ((hkeq q.1 q.2 hq hq2).trans (by rw [hwin]))
  have hgz : b (s, t) = R p (-(ℓ p * k) + ℓ p * s, t) :=
    (hbF s t ht).trans ((hkeq s t (by simpa using hδ) ht).trans (by rw [hwin]))
  rcases hk.1.eq_or_lt with h0 | h0
  · -- at the seam the piece is smooth on both sides of its end
    have hx0 : -(ℓ p * k) + ℓ p * s = 0 := by rw [← hwin, ← h0]
    have hend : endChart R ℓ (p, false) = R p := by
      funext q
      simp [endChart]
    have hRG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (R p) (Ioo (-ρ) ρ ×ˢ Icc (-1 : ℝ) 1) := by
      have := h.contMDiffOn_endChart _ _ hp
      rwa [hend] at this
    refine injective_mfderivWithin_of_eventuallyEq_window
      (G := Ioo (-ρ) ρ ×ˢ Icc (-1 : ℝ) 1) hℓ.ne' hstrip hg hgz
      (hRG.mdifferentiableOn (by simp) _ ⟨by rw [hx0]; exact ⟨by linarith [h.rho_pos],
        h.rho_pos⟩, abs_le.1 ht⟩) ?_ ?_ (hD _ hzD) (h.injective_mfderivWithin p _ hzD)
    · have hopen' : IsOpen {q : ℝ × ℝ | |-(ℓ p * k) + ℓ p * q.1| < ρ} :=
        isOpen_lt (by fun_prop) continuous_const
      have hopen : {q : ℝ × ℝ | |-(ℓ p * k) + ℓ p * q.1| < ρ} ∈ 𝓝 ((s, t) : ℝ × ℝ) :=
        hopen'.mem_nhds (by
          show |-(ℓ p * k) + ℓ p * s| < ρ
          rw [hx0, abs_zero]
          exact h.rho_pos)
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with q hq hqs
      exact ⟨abs_lt.1 hq, hqs.2⟩
    · have hopen : {q : ℝ × ℝ | q.1 < ρ} ∈ 𝓝 ((-(ℓ p * k) + ℓ p * s, t) : ℝ × ℝ) :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds (by
          show -(ℓ p * k) + ℓ p * s < ρ
          rw [hx0]
          exact h.rho_pos)
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with q hq hqD
      exact ⟨⟨by linarith [h.rho_pos, hqD.1.1], hq⟩, hqD.2⟩
  · -- at the other points the window stays in the piece
    refine injective_mfderivWithin_of_eventuallyEq_window
      (G := Icc 0 (ℓ p) ×ˢ Icc (-1 : ℝ) 1) hℓ.ne' hstrip hg hgz
      ((h.contMDiffOn p).mdifferentiableOn (by simp) _ hzD) ?_ eventually_mem_nhdsWithin
      (hD _ hzD) (h.injective_mfderivWithin p _ hzD)
    have hopen₁ : IsOpen {q : ℝ × ℝ | 0 < -(ℓ p * k) + ℓ p * q.1} :=
      isOpen_lt continuous_const (by fun_prop)
    have hopen₂ : IsOpen {q : ℝ × ℝ | -(ℓ p * k) + ℓ p * q.1 < ℓ p} :=
      isOpen_lt (by fun_prop) continuous_const
    have hopen : {q : ℝ × ℝ | 0 < -(ℓ p * k) + ℓ p * q.1} ∩
        {q : ℝ × ℝ | -(ℓ p * k) + ℓ p * q.1 < ℓ p} ∈ 𝓝 ((s, t) : ℝ × ℝ) :=
      (hopen₁.inter hopen₂).mem_nhds (by
        show 0 < -(ℓ p * k) + ℓ p * s ∧ -(ℓ p * k) + ℓ p * s < ℓ p
        rw [← hwin]
        exact ⟨h0, hk.2⟩)
    filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with q hq hqs
    exact ⟨⟨hq.1.le, hq.2.le⟩, hqs.2⟩

/-- **The bands of a system of pieces in normal form.**  In the system of bands that sweeps out
a system of pieces no two different pieces of which are mated, the closed bands are the pieces
mated to themselves and the rectangles the pieces without mates, each read at constant speed. -/
theorem exists_bands_of_forall_mate_self [Finite P]
    (h : IsPieceSystem J R ℓ mate ρ) (hself : ∀ e e', mate e = some e' → e'.1 = e.1) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M), IsBandSystem J c a ∧
      (∃ (ec : Fin n ≃ {p // mate (p, false) ≠ none}) (ea : Fin m ≃ {p // mate (p, false) = none}),
        (∀ i x t, x ∈ Ioo (-ρ) (ℓ (ec i).1 + ρ) → |t| ≤ 1 →
          c i (x / ℓ (ec i).1, t) = R (ec i).1 (x, t)) ∧
        ∀ j x t, a j (x / ℓ (ea j).1, t) = R (ea j).1 (x, t)) ∧
      bandSystemSet c a = ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) ∧
      (∀ p, ∃ (k : Fin n ⊕ Fin m) (s₀ w : ℝ), w ≠ 0 ∧
        ∀ x, (0 ≤ x ∨ (mate (p, false) ≠ none ∧ -ρ < x)) →
          (x ≤ ℓ p ∨ (mate (p, true) ≠ none ∧ x < ℓ p + ρ)) →
          s₀ + w * x ∈ coreDom (n := n) (m := m) k ∧
          ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c a k (s₀ + w * x, t) = R p (x, t)) ∧
      (∀ (j : Fin m) (η : Bool), ∃ e, mate e = none ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
        a j (if η then 1 else 0, t) = R e.1 (endPos ℓ e, t)) ∧
      ∀ e, mate e = none → ∃ (j : Fin m) (η : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
        a j (if η then 1 else 0, t) = R e.1 (endPos ℓ e, t) := by
  classical
  have hℓ := h.len_pos
  have hρ := h.rho_pos
  -- the two kinds of pieces
  have hclosed : ∀ p, mate (p, false) ≠ none → ∀ γ, mate (p, γ) = some (p, !γ) :=
    fun p hp => h.mate_eq_of_ne_none hself hp
  have hopen : ∀ p, mate (p, false) = none → ∀ γ, mate (p, γ) = none := by
    intro p hp γ
    by_contra hγ
    have := h.mate_eq_of_ne_none hself hγ false
    rw [hp] at this
    exact Option.some_ne_none _ this.symm
  have hfr : ∀ (p : P) (s : ℝ), ℓ p * Int.fract s ∈ Icc 0 (ℓ p) := fun p s =>
    ⟨mul_nonneg (hℓ p).le (Int.fract_nonneg s),
      mul_le_of_le_one_right (hℓ p).le (Int.fract_lt_one s).le⟩
  have hscale : ∀ (p : P), ∀ q ∈ bandRect,
      ((ℓ p * q.1, q.2) : ℝ × ℝ) ∈ Icc 0 (ℓ p) ×ˢ Icc (-1 : ℝ) 1 := fun p q hq =>
    ⟨⟨mul_nonneg (hℓ p).le hq.1.1, mul_le_of_le_one_right (hℓ p).le hq.1.2⟩, hq.2⟩
  -- coincidences of points of the pieces
  have hK : ∀ p q x y t t', x ∈ Icc 0 (ℓ p) → y ∈ Icc 0 (ℓ q) → t ∈ Icc (-1 : ℝ) 1 →
      t' ∈ Icc (-1 : ℝ) 1 → R p (x, t) = R q (y, t') →
      t = t' ∧ p = q ∧ (x = y ∨
        (mate (p, false) ≠ none ∧ ((x = 0 ∧ y = ℓ p) ∨ (x = ℓ p ∧ y = 0)))) := by
    intro p q x y t t' hx hy ht ht' e
    obtain ⟨htt, hcase⟩ := h.inj p q x y t t' hx hy ht ht' e
    refine ⟨htt, ?_⟩
    rcases hcase with ⟨rfl, rfl⟩ | ⟨β, γ, hm, rfl, rfl⟩
    · exact ⟨rfl, Or.inl rfl⟩
    · have hq := h.mate_eq_of_self hself hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      refine ⟨rfl, Or.inr ⟨fun hne => ?_, ?_⟩⟩
      · rw [hopen _ hne β] at hm
        exact Option.some_ne_none _ hm.symm
      · cases β <;> simp [endPos]
  -- the boundary points of the pieces
  have hbdy : ∀ p, ∀ x ∈ Icc 0 (ℓ p), ∀ t ∈ Icc (-1 : ℝ) 1,
      (R p (x, t) ∈ J.boundary M ↔ mate (p, false) = none ∧ (x = 0 ∨ x = ℓ p)) := by
    intro p x hx t ht
    rw [h.mem_boundary_iff p x hx t ht]
    constructor
    · rintro ⟨β, hβ, rfl⟩
      have hp : mate (p, false) = none := by
        by_contra hne
        rw [hclosed p hne β] at hβ
        exact Option.some_ne_none _ hβ
      exact ⟨hp, by cases β <;> simp [endPos]⟩
    · rintro ⟨hp, rfl | rfl⟩
      · exact ⟨false, hp, by simp [endPos]⟩
      · exact ⟨true, hopen p hp true, by simp [endPos]⟩
  -- the closed bands
  have hband : ∀ p : {p : P // mate (p, false) ≠ none}, ∃ b : ℝ × ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ b ∧ (∀ s t, b (s + 1, t) = b (s, t)) ∧
      (∀ s t, |t| ≤ 1 → b (s, t) = R p.1 (ℓ p.1 * Int.fract s, t)) ∧
      ∀ s t, |t| ≤ 1 → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J b (s, t)) := fun p =>
    h.exists_closedBand (hclosed p.1 p.2 false) (hclosed p.1 p.2 true)
  choose bc hbc hbcper hbcF hbcimm using hband
  -- the indices
  let ec := Finite.equivFin {p : P // mate (p, false) ≠ none}
  let ea := Finite.equivFin {p : P // mate (p, false) = none}
  let c : Fin (Nat.card {p : P // mate (p, false) ≠ none}) → ℝ × ℝ → M := fun i => bc (ec.symm i)
  let a : Fin (Nat.card {p : P // mate (p, false) = none}) → ℝ × ℝ → M := fun j q =>
    R (ea.symm j).1 (ℓ (ea.symm j).1 * q.1, q.2)
  have hcF : ∀ i s t, |t| ≤ 1 →
      c i (s, t) = R (ec.symm i).1 (ℓ (ec.symm i).1 * Int.fract s, t) := fun i s t ht =>
    hbcF _ s t ht
  have hD : ∀ p, UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) (Icc 0 (ℓ p) ×ˢ Icc (-1 : ℝ) 1) := fun p =>
    uniqueMDiffOn_iff_uniqueDiffOn.2
      ((uniqueDiffOn_Icc (hℓ p)).prod (uniqueDiffOn_Icc (by norm_num)))
  -- the family of closed bands
  have hcfam : IsBandFamily J c := by
    refine ⟨fun i => hbc _, fun i s t => hbcper _ s t, fun i s t ht => hbcimm _ s t ht, ?_, ?_⟩
    · intro i i' s t s' t' ht ht' e
      rw [hcF i s t ht, hcF i' s' t' ht'] at e
      obtain ⟨htt, hpq, hxy⟩ := hK _ _ _ _ _ _ (hfr _ s) (hfr _ s') (abs_le.1 ht)
        (abs_le.1 ht') e
      obtain rfl : i = i' := ec.symm.injective (Subtype.ext hpq)
      refine ⟨rfl, htt, ?_⟩
      have hs := Int.fract_lt_one s
      have hs' := Int.fract_lt_one s'
      have hpos := hℓ (ec.symm i).1
      rcases hxy with hxy | ⟨-, ⟨-, h2⟩ | ⟨h1, -⟩⟩
      · have hf : Int.fract s = Int.fract s' := mul_left_cancel₀ hpos.ne' hxy
        refine ⟨⌊s'⌋ - ⌊s⌋, ?_⟩
        have e1 := Int.fract_add_floor s
        have e2 := Int.fract_add_floor s'
        push_cast
        linarith
      · exfalso
        have : ℓ (ec.symm i).1 * Int.fract s' < ℓ (ec.symm i).1 * 1 :=
          mul_lt_mul_of_pos_left hs' hpos
        linarith
      · exfalso
        have : ℓ (ec.symm i).1 * Int.fract s < ℓ (ec.symm i).1 * 1 :=
          mul_lt_mul_of_pos_left hs hpos
        linarith
    · intro i s t ht
      rw [hcF i s t ht]
      refine (J.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
      exact (ec.symm i).2 ((hbdy _ _ (hfr _ s) t (abs_le.1 ht)).1 hb).1
  have hsys : IsBandSystem J c a := by
    refine ⟨hcfam, fun j => ?_, fun j z hz => ?_, fun j j' z hz z' hz' e => ?_,
      fun j z hz => ?_, ?_⟩
    · have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => (ℓ (ea.symm j).1 * q.1, q.2) := by fun_prop
      exact (h.contMDiffOn _).comp hA.contMDiff.contMDiffOn fun q hq => hscale _ q hq
    · have hmem : ((0 + ℓ (ea.symm j).1 * z.1, z.2) : ℝ × ℝ) ∈
          Icc 0 (ℓ (ea.symm j).1) ×ˢ Icc (-1 : ℝ) 1 := by
        rw [zero_add]
        exact hscale _ z hz
      refine injective_mfderivWithin_of_eventuallyEq_window (τ := 0)
        (G := Icc 0 (ℓ (ea.symm j).1) ×ˢ Icc (-1 : ℝ) 1) (hℓ _).ne'
        (TangleStack.uniqueMDiffOn_bandRect z hz)
        (Filter.Eventually.of_forall fun q => by simp only [zero_add]; rfl)
        (by simp only [zero_add]; rfl) ((h.contMDiffOn _).mdifferentiableOn (by simp) _ hmem)
        (eventually_nhdsWithin_of_forall fun q hq => by
          rw [zero_add]
          exact hscale _ q hq)
        eventually_mem_nhdsWithin (hD _ _ hmem) (h.injective_mfderivWithin _ _ hmem)
    · obtain ⟨htt, hpq, hxy⟩ := hK _ _ _ _ _ _ (hscale _ z hz).1 (hscale _ z' hz').1 hz.2
        hz'.2 e
      obtain rfl : j = j' := ea.symm.injective (Subtype.ext hpq)
      refine ⟨rfl, Prod.ext ?_ htt⟩
      rcases hxy with hxy | ⟨hne, -⟩
      · exact mul_left_cancel₀ (hℓ _).ne' hxy
      · exact absurd (ea.symm j).2 hne
    · rw [hbdy _ _ (hscale _ z hz).1 z.2 hz.2]
      have hpos := hℓ (ea.symm j).1
      constructor
      · rintro ⟨-, h0 | h1⟩
        · exact Or.inl ((mul_eq_zero.1 h0).resolve_left hpos.ne')
        · exact Or.inr (mul_left_cancel₀ hpos.ne' (h1.trans (mul_one _).symm))
      · rintro (h0 | h1)
        · exact ⟨(ea.symm j).2, Or.inl (by rw [h0, mul_zero])⟩
        · exact ⟨(ea.symm j).2, Or.inr (by rw [h1, mul_one])⟩
    · rw [disjoint_left]
      rintro x ⟨i, s, t, ht, rfl⟩ hx
      obtain ⟨j, z, hz, e⟩ := mem_iUnion.1 hx
      rw [hcF i s t ht] at e
      obtain ⟨-, hpq, -⟩ := hK _ _ _ _ _ _ (hscale _ z hz).1 (hfr _ s) hz.2 (abs_le.1 ht) e
      exact (ec.symm i).2 (hpq ▸ (ea.symm j).2)
  -- the pieces as windows
  have hwinc : ∀ (p : P) (hp : mate (p, false) ≠ none) (x t : ℝ), x ∈ Ioo (-ρ) (ℓ p + ρ) →
      |t| ≤ 1 → c (ec ⟨p, hp⟩) (0 + 1 / ℓ p * x, t) = R p (x, t) := by
    intro p hp x t hx ht
    rw [hcF _ _ t ht, ec.symm_apply_apply]
    have e : 0 + 1 / ℓ p * x = x / ℓ p := by ring
    rw [e]
    exact h.apply_fract_div (hclosed p hp false) hx ht
  have hwina : ∀ (p : P) (hp : mate (p, false) = none) (x t : ℝ),
      a (ea ⟨p, hp⟩) (0 + 1 / ℓ p * x, t) = R p (x, t) := by
    intro p hp x t
    show R (ea.symm (ea ⟨p, hp⟩)).1 (ℓ (ea.symm (ea ⟨p, hp⟩)).1 * (0 + 1 / ℓ p * x), t) = _
    rw [ea.symm_apply_apply]
    congr 2
    rw [zero_add, one_div, ← mul_assoc, mul_inv_cancel₀ (hℓ p).ne', one_mul]
  refine ⟨_, _, c, a, hsys, ⟨ec.symm, ea.symm, fun i x t hx ht => ?_, fun j x t => ?_⟩, ?_,
    fun p => ?_, fun j η => ?_, fun e he => ?_⟩
  · -- the closed bands
    have h1 := hwinc _ (ec.symm i).2 x t hx ht
    rwa [Subtype.coe_eta, ec.apply_symm_apply, zero_add, one_div_mul_eq_div] at h1
  · -- the rectangles
    have h1 := hwina _ (ea.symm j).2 x t
    rwa [Subtype.coe_eta, ea.apply_symm_apply, zero_add, one_div_mul_eq_div] at h1
  · -- the set swept out
    ext x
    simp only [bandSystemSet, mem_union, mem_iUnion, mem_image]
    constructor
    · rintro (⟨i, s, t, ht, rfl⟩ | hx)
      · exact ⟨_, (ℓ _ * Int.fract s, t), ⟨hfr _ s, abs_le.1 ht⟩, (hcF i s t ht).symm⟩
      · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hx
        exact ⟨_, (ℓ _ * z.1, z.2), hscale _ z hz, rfl⟩
    · rintro ⟨p, ⟨x₀, t⟩, ⟨hx₀, ht⟩, rfl⟩
      by_cases hp : mate (p, false) = none
      · refine Or.inr (mem_iUnion.2 ⟨ea ⟨p, hp⟩, (0 + 1 / ℓ p * x₀, t), ⟨⟨?_, ?_⟩, ht⟩,
          hwina p hp x₀ t⟩)
        · rw [zero_add, one_div, inv_mul_eq_div]
          exact div_nonneg hx₀.1 (hℓ p).le
        · rw [zero_add, one_div, inv_mul_eq_div]
          exact (div_le_one (hℓ p)).2 hx₀.2
      · exact Or.inl ⟨ec ⟨p, hp⟩, 0 + 1 / ℓ p * x₀, t, abs_le.2 ht,
          hwinc p hp x₀ t ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩ (abs_le.2 ht)⟩
  · -- windows
    by_cases hp : mate (p, false) = none
    · refine ⟨Sum.inr (ea ⟨p, hp⟩), 0, 1 / ℓ p, one_div_ne_zero (hℓ p).ne', fun x hx1 hx2 => ?_⟩
      have h0 : 0 ≤ x := hx1.resolve_right fun hh => hh.1 hp
      have h1 : x ≤ ℓ p := hx2.resolve_right fun hh => hh.1 (hopen p hp true)
      refine ⟨⟨?_, ?_⟩, fun t _ => hwina p hp x t⟩
      · rw [zero_add, one_div, inv_mul_eq_div]
        exact div_nonneg h0 (hℓ p).le
      · rw [zero_add, one_div, inv_mul_eq_div]
        exact (div_le_one (hℓ p)).2 h1
    · refine ⟨Sum.inl (ec ⟨p, hp⟩), 0, 1 / ℓ p, one_div_ne_zero (hℓ p).ne', fun x hx1 hx2 =>
        ⟨mem_univ _, fun t ht => hwinc p hp x t ⟨?_, ?_⟩ (abs_le.2 ht)⟩⟩
      · rcases hx1 with hx1 | hx1
        · linarith
        · exact hx1.2
      · rcases hx2 with hx2 | hx2
        · linarith
        · exact hx2.2
  · -- the ends of the rectangles
    refine ⟨((ea.symm j).1, η), hopen _ (ea.symm j).2 η, fun t _ => ?_⟩
    show R (ea.symm j).1 (ℓ (ea.symm j).1 * (if η then 1 else 0), t) = _
    cases η <;> simp [endPos]
  · -- the ends without mates
    obtain ⟨p, β⟩ := e
    have hp : mate (p, false) = none := by
      by_contra hne
      rw [hclosed p hne β] at he
      exact Option.some_ne_none _ he
    refine ⟨ea ⟨p, hp⟩, β, fun t _ => ?_⟩
    show R (ea.symm (ea ⟨p, hp⟩)).1 (ℓ (ea.symm (ea ⟨p, hp⟩)).1 * (if β then 1 else 0), t) = _
    rw [ea.symm_apply_apply]
    cases β <;> simp [endPos]

/-- **Systems of pieces in normal form.**  A finite system of pieces no two different pieces of
which are mated is swept out by a system of bands: a piece mated to itself gives a closed band,
a piece without mates a rectangle.  Every piece is a lengthwise piece of one of the bands, run
through at constant speed with the same transversals, on its whole length and, at its mated
ends, a little beyond; the ends of the rectangles are the ends without mates of the pieces. -/
theorem exists_isBandSystem_of_isPieceSystem_of_forall_mate_self [Finite P]
    (h : IsPieceSystem J R ℓ mate ρ) (hself : ∀ e e', mate e = some e' → e'.1 = e.1) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M), IsBandSystem J c a ∧
      bandSystemSet c a = ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) ∧
      (∀ p, ∃ (k : Fin n ⊕ Fin m) (s₀ w : ℝ), w ≠ 0 ∧
        ∀ x, (0 ≤ x ∨ (mate (p, false) ≠ none ∧ -ρ < x)) →
          (x ≤ ℓ p ∨ (mate (p, true) ≠ none ∧ x < ℓ p + ρ)) →
          s₀ + w * x ∈ coreDom (n := n) (m := m) k ∧
          ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c a k (s₀ + w * x, t) = R p (x, t)) ∧
      (∀ (j : Fin m) (η : Bool), ∃ e, mate e = none ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
        a j (if η then 1 else 0, t) = R e.1 (endPos ℓ e, t)) ∧
      ∀ e, mate e = none → ∃ (j : Fin m) (η : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
        a j (if η then 1 else 0, t) = R e.1 (endPos ℓ e, t) :=
  let ⟨n, m, c, a, hsys, _, hrest⟩ := exists_bands_of_forall_mate_self h hself
  ⟨n, m, c, a, hsys, hrest⟩

end Normal

end RibbonSurgery

end Skein
