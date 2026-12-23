/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.BaseArc
import Canon.Lemmas.Skein.RelKauffman.BaseZone
import Canon.Lemmas.Skein.RelKauffman.CanonBand
import Canon.Lemmas.Skein.RelKauffman.JetMove

/-!
# The base of the induction: the standard bands

A gated family whose arcs have the cores of the standard bands is moved, through gated families,
to one whose arcs are pieces of standard bands with full twists.

The cores do not move.  Along every arc the field of the band is turned, about the velocity of
the core, onto the field of a standard band with full twists
(`Skein.RelKauffmanCylinder.exists_arc_canonForm`); the bands follow by a family of germs
(`Skein.RelKauffmanCylinder.IsGated.exists_cutClass_eq_of_fields`).

The germs and the fields of the arcs are put together, with period `1` on every band, by
cut-offs which vanish near the ends of the arcs, where the standard band is the band itself.

## Main definitions

* `Skein.RelKauffmanCylinder.wrap`: a parameter moved by an integer into a given period.
* `Skein.RelKauffmanCylinder.arcBlend`: the blend of maps of the bands with maps of the arcs.

## Main results

* `Skein.RelKauffmanCylinder.contDiff_comp_wrap`: periodisation of a smooth map which vanishes
  near the ends of a period.
* `Skein.RelKauffmanCylinder.exists_isGated_canonForm`: the standard bands.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-! ### Periodic blends along the arcs -/

/-- The real number `s` moved by an integer into the interval `[c, c + 1)`. -/
def wrap (c s : ℝ) : ℝ := c + Int.fract (s - c)

/-- Moving into the interval `[c, c + 1)` has period `1`. -/
theorem wrap_add_one (c s : ℝ) : wrap c (s + 1) = wrap c s := by
  rw [wrap, wrap, show s + 1 - c = s - c + 1 by ring, Int.fract_add_one]

/-- The number moved into the interval `[c, c + 1)` differs from the given one by an integer. -/
theorem wrap_eq_add_intCast (c s : ℝ) : wrap c s = s + ((-⌊s - c⌋ : ℤ) : ℝ) := by
  rw [wrap, Int.fract]
  push_cast
  ring

/-- A number of the interval `[c, c + 1)` is not moved. -/
theorem wrap_of_mem {c s : ℝ} (h0 : c ≤ s) (h1 : s < c + 1) : wrap c s = s := by
  have h : Int.fract (s - c) = s - c :=
    Int.fract_eq_iff.2 ⟨sub_nonneg.2 h0, by linarith, 0, by simp⟩
  rw [wrap, h]
  ring

/-- **Periodisation.**  A smooth map of the line and a parameter space which vanishes near the
two ends of the interval `[c, c + 1]` stays smooth when the first variable is moved by integers
into that interval. -/
theorem contDiff_comp_wrap {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {f : ℝ × P → E} (hf : ContDiff ℝ ∞ f) {c ε : ℝ}
    (hε : 0 < ε) (h0 : ∀ s p, s ≤ c + ε ∨ c + 1 - ε ≤ s → f (s, p) = 0) :
    ContDiff ℝ ∞ fun q : ℝ × P => f (wrap c q.1, q.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨s₀, p₀⟩
  by_cases hfr : Int.fract (s₀ - c) = 0
  · -- near an end of the interval the map vanishes
    obtain ⟨δ, hδ, hδε, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ 1 / 2 :=
      ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_left _ _, min_le_right _ _⟩
    obtain ⟨N, hN⟩ := Int.fract_eq_zero_iff.1 hfr
    have hev : (fun q : ℝ × P => f (wrap c q.1, q.2)) =ᶠ[nhds (s₀, p₀)] fun _ => 0 := by
      have hopen : IsOpen {q : ℝ × P | |q.1 - s₀| < δ} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds (by simpa using hδ)] with q hq
      rw [abs_lt] at hq
      apply h0
      rcases le_or_gt s₀ q.1 with hle | hlt
      · left
        have h : Int.fract (q.1 - c) = q.1 - s₀ :=
          Int.fract_eq_iff.2 ⟨by linarith, by linarith, N, by rw [hN]; ring⟩
        rw [wrap, h]
        linarith
      · right
        have h : Int.fract (q.1 - c) = 1 - (s₀ - q.1) :=
          Int.fract_eq_iff.2 ⟨by linarith, by linarith, N - 1, by push_cast; rw [hN]; ring⟩
        rw [wrap, h]
        linarith
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · -- inside the interval the integer is locally constant
    have hpos : 0 < Int.fract (s₀ - c) := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hfr)
    have hlt := Int.fract_lt_one (s₀ - c)
    set N : ℤ := ⌊s₀ - c⌋ with hNdef
    have hfN : Int.fract (s₀ - c) = s₀ - c - N := rfl
    have hev : (fun q : ℝ × P => f (wrap c q.1, q.2)) =ᶠ[nhds (s₀, p₀)]
        fun q : ℝ × P => f (q.1 - N, q.2) := by
      have hopen : IsOpen {q : ℝ × P | (N : ℝ) < q.1 - c ∧ q.1 - c < N + 1} :=
        (isOpen_lt continuous_const (continuous_fst.sub continuous_const)).and
          (isOpen_lt (continuous_fst.sub continuous_const) continuous_const)
      have hmem : ((s₀, p₀) : ℝ × P) ∈ {q : ℝ × P | (N : ℝ) < q.1 - c ∧ q.1 - c < N + 1} :=
        ⟨by show (N : ℝ) < s₀ - c; linarith, by show s₀ - c < N + 1; linarith⟩
      filter_upwards [hopen.mem_nhds hmem] with q hq
      have h : Int.fract (q.1 - c) = q.1 - c - N :=
        Int.fract_eq_iff.2 ⟨by linarith [hq.1], by linarith [hq.2], N, by ring⟩
      show f (wrap c q.1, q.2) = f (q.1 - N, q.2)
      rw [wrap, h]
      congr 2
      ring
    have hsm : ContDiff ℝ ∞ fun q : ℝ × P => f (q.1 - N, q.2) :=
      hf.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
    exact hsm.contDiffAt.congr_of_eventuallyEq hev

/-- The blend of the maps `F₀ i`, of period `1` on the bands, with the maps `F j` along the
arcs: along the arc after the gap `j` the map `F₀ (iW j)` is replaced by
`(1 - ν j) F₀ (iW j) + ν j F j`, where the cut-off `ν j` vanishes near the ends of the arc. -/
def arcBlend {n k : ℕ} {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (iW : Fin n → Fin k) (ent : Fin n → ℝ) (ν : Fin n → ℝ → ℝ) (F₀ : Fin k → ℝ × P → E)
    (F : Fin n → ℝ × P → E) (i : Fin k) (q : ℝ × P) : E :=
  F₀ i q + ∑ j, if iW j = i then
    ν j (wrap (ent j) q.1) • (F j (wrap (ent j) q.1, q.2) - F₀ i q) else 0

section Blend

variable {n k : ℕ} {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {iW : Fin n → Fin k} {ent ext : Fin n → ℝ} {ν : Fin n → ℝ → ℝ} {F₀ : Fin k → ℝ × P → E}
  {F : Fin n → ℝ × P → E}

/-- The blend is smooth. -/
theorem contDiff_arcBlend [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hF₀ : ∀ i, ContDiff ℝ ∞ (F₀ i)) (hF : ∀ j, ContDiff ℝ ∞ (F j))
    (hν : ∀ j, ContDiff ℝ ∞ (ν j))
    (hν0 : ∀ j, ∃ ε : ℝ, 0 < ε ∧ ∀ s, s ≤ ent j + ε ∨ ent j + 1 - ε ≤ s → ν j s = 0)
    (i : Fin k) : ContDiff ℝ ∞ (arcBlend iW ent ν F₀ F i) := by
  unfold arcBlend
  refine (hF₀ i).add (ContDiff.sum fun j _ => ?_)
  by_cases hj : iW j = i
  · simp only [if_pos hj]
    obtain ⟨ε, hε, h0⟩ := hν0 j
    have h1 : ContDiff ℝ ∞ fun q : ℝ × P => ν j (wrap (ent j) q.1) :=
      contDiff_comp_wrap (f := fun q : ℝ × P => ν j q.1) ((hν j).comp contDiff_fst) hε
        fun s _ hs => h0 s hs
    have h2 : ContDiff ℝ ∞ fun q : ℝ × P =>
        ν j (wrap (ent j) q.1) • F j (wrap (ent j) q.1, q.2) :=
      contDiff_comp_wrap (f := fun q : ℝ × P => ν j q.1 • F j q)
        (((hν j).comp contDiff_fst).smul (hF j)) hε fun s p hs => by
          show ν j s • F j (s, p) = 0
          rw [h0 s hs, zero_smul]
    have e : (fun q : ℝ × P => ν j (wrap (ent j) q.1) • (F j (wrap (ent j) q.1, q.2) - F₀ i q)) =
        fun q : ℝ × P => ν j (wrap (ent j) q.1) • F j (wrap (ent j) q.1, q.2) -
          ν j (wrap (ent j) q.1) • F₀ i q := funext fun q => smul_sub _ _ _
    rw [e]
    exact h2.sub (h1.smul (hF₀ i))
  · simp only [if_neg hj]
    exact contDiff_const

/-- The blend has period `1`. -/
theorem arcBlend_add_one (hper : ∀ i s p, F₀ i (s + 1, p) = F₀ i (s, p)) (i : Fin k) (s : ℝ)
    (p : P) : arcBlend iW ent ν F₀ F i (s + 1, p) = arcBlend iW ent ν F₀ F i (s, p) := by
  simp only [arcBlend, wrap_add_one, hper]

/-- Where every cut-off vanishes or the map of the arc is the map of the band, the blend is the
map of the band. -/
theorem arcBlend_of_eq {i : Fin k} {s : ℝ} {p : P}
    (h : ∀ j, iW j = i → ν j (wrap (ent j) s) ≠ 0 → F j (wrap (ent j) s, p) = F₀ i (s, p)) :
    arcBlend iW ent ν F₀ F i (s, p) = F₀ i (s, p) := by
  rw [arcBlend, add_eq_left]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : iW j = i
  · rw [if_pos hj]
    by_cases hν : ν j (wrap (ent j) s) = 0
    · rw [hν, zero_smul]
    · rw [h j hj hν, sub_self, smul_zero]
  · rw [if_neg hj]

/-- Along an arc the blend is the blend of the map of the band with the map of the arc. -/
theorem arcBlend_of_mem (hgap : IsGapFamily iW ent ext)
    (hνsupp : ∀ j s, ν j s ≠ 0 → ent j < s ∧ s < ent j + arcLen iW ent ext j) {j : Fin n}
    {s : ℝ} (hs : s ∈ Icc (ent j) (ent j + arcLen iW ent ext j)) (p : P) :
    arcBlend iW ent ν F₀ F (iW j) (s, p) =
      F₀ (iW j) (s, p) + ν j s • (F j (s, p) - F₀ (iW j) (s, p)) := by
  have hw : wrap (ent j) s = s :=
    wrap_of_mem hs.1 (by linarith [hs.2, arcLen_lt_one iW ent ext j])
  rw [arcBlend]
  congr 1
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl, hw]
  · intro j₂ _ hne
    by_cases hj : iW j₂ = iW j
    · rw [if_pos hj]
      by_cases hν : ν j₂ (wrap (ent j₂) s) = 0
      · rw [hν, zero_smul]
      · exfalso
        obtain ⟨h1, h2⟩ := hνsupp j₂ _ hν
        rw [wrap_eq_add_intCast] at h1 h2
        exact hne (hgap.arc_disjoint hj.symm hs.1 hs.2 h1.le h2.le).1.symm
    · rw [if_neg hj]
  · intro h
    exact absurd (Finset.mem_univ j) h

end Blend

/-! ### The arcs of a gated family -/

/-- The cut-off of an arc from `a` to `a + L` with the scales `c₁` and `c₂` at its two ends: `0`
up to the distances `c₁ / 16` and `c₂ / 16` from the ends, `1` from the distances `c₁ / 8` and
`c₂ / 8` on. -/
private def arcCut (a L c₁ c₂ s : ℝ) : ℝ :=
  Real.smoothTransition (16 * ((s - a) / c₁) - 1) *
    Real.smoothTransition (16 * ((a + L - s) / c₂) - 1)

/-- The cut-off of an arc is smooth. -/
private theorem contDiff_arcCut (a L c₁ c₂ : ℝ) : ContDiff ℝ ∞ (arcCut a L c₁ c₂) := by
  unfold arcCut
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The cut-off of an arc vanishes up to the distances `c₁ / 16` and `c₂ / 16` from the two ends
of the arc, and outside the arc. -/
private theorem arcCut_eq_zero {a L c₁ c₂ s : ℝ} (h1 : 0 < c₁) (h2 : 0 < c₂)
    (h : s ≤ a + c₁ / 16 ∨ a + L - c₂ / 16 ≤ s) : arcCut a L c₁ c₂ s = 0 := by
  rcases h with h | h
  · have h3 : (s - a) / c₁ ≤ 1 / 16 := by rw [div_le_iff₀ h1]; linarith
    rw [arcCut, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have h3 : (a + L - s) / c₂ ≤ 1 / 16 := by rw [div_le_iff₀ h2]; linarith
    rw [arcCut, Real.smoothTransition.zero_of_nonpos (x := 16 * ((a + L - s) / c₂) - 1)
      (by linarith), mul_zero]

/-- The cut-off of an arc is `1` from the distances `c₁ / 8` and `c₂ / 8` from the two ends of the
arc on. -/
private theorem arcCut_eq_one {a L c₁ c₂ s : ℝ} (h1 : 0 < c₁) (h2 : 0 < c₂)
    (h : a + c₁ / 8 ≤ s) (h' : s ≤ a + L - c₂ / 8) : arcCut a L c₁ c₂ s = 1 := by
  have h3 : 1 / 8 ≤ (s - a) / c₁ := by rw [le_div_iff₀ h1]; linarith
  have h4 : 1 / 8 ≤ (a + L - s) / c₂ := by rw [le_div_iff₀ h2]; linarith
  rw [arcCut, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- **The standard bands.**  A gated family whose arcs have the cores of the standard bands
can be moved, through gated families, to one whose arcs are lengthwise pieces, of smaller width,
of standard bands with full twists. -/
theorem exists_isGated_canonForm (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {H : Fin k → ℝ → ℝ} (hH : IsLayering iW tW cW H)
    (hz : ∀ i s, Ψ i (s, 0) 2 = H i s) (hbox : IsBoxed iW Ψ)
    (hcore : IsCanonCore θ w iW tW cW H Ψ) :
    ∃ (Ψ₄ : Fin k → ℝ × ℝ → E3) (hg₄ : IsGated σ Ψ₄ iW tW cW eW),
      hg.cutClass hσ = hg₄.cutClass hσ ∧ IsBoxed iW Ψ₄ ∧
      IsCanonForm θ w iW tW cW H Ψ₄ := by
  classical
  have hgap := hg.isGapFamily hσ
  have hband := hg.band
  have hΨsm : ∀ i, ContDiff ℝ ∞ (Ψ i) := fun i => contMDiff_iff_contDiff.1 (hband.1 i)
  have hΨd : ∀ i, Differentiable ℝ (Ψ i) := fun i => (hΨsm i).differentiable (by simp)
  have hΨper : ∀ i s τ, Ψ i (s + 1, τ) = Ψ i (s, τ) := hband.2.1
  have hΨimm : ∀ i s, Function.Injective (fderiv ℝ (Ψ i) (s, 0)) := by
    intro i s
    have h1 := hband.2.2.1 i s 0 (by simp)
    rwa [mfderiv_eq_fderiv] at h1
  have hcpos : ∀ l, 0 < |cW l| := fun l => abs_pos.2 (left_ne_zero_of_mul (hg.sign l).1.ne')
  -- the arcs, and the data of `exists_arc_canonForm` along each of them
  choose jn mn harc using fun j => exists_add_arcLen_eq iW (entryAt tW cW) (exitAt tW cW) j
  have harc' : ∀ j, IsArc iW tW cW j (jn j) (mn j) := harc
  choose K τ R VF hτs hRs hVFs hRpos hτ1 hτ2 hτ3 hcoreA hRle hentry hexit hVF0 hVF1 hVFT using
    fun j => exists_arc_canonForm hθ hσ hg hH hz hcore (harc' j)
  have hinner : ∀ j, innerStart tW cW j < innerEnd iW tW cW j (jn j) :=
    fun j => hg.innerStart_lt_innerEnd hθ hσ (harc' j)
  obtain ⟨a, ha⟩ : ∃ a : Fin n → ℝ, a = entryAt tW cW := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Fin n → ℝ, L = arcLen iW (entryAt tW cW) (exitAt tW cW) := ⟨_, rfl⟩
  have hL' : L = arcLen iW a (exitAt tW cW) := by rw [hL, ha]
  have hgap' : IsGapFamily iW a (exitAt tW cW) := by rw [ha]; exact hgap
  simp only [← hL] at harc hτ2 hcoreA hRle hentry hexit hVF0 hVF1 hVFT
  simp only [← ha] at harc hτ1 hτ2 hcoreA hRle hentry hexit hVF0 hVF1 hVFT
  have hLpos : ∀ j, 0 < L j := fun j => by rw [hL]; exact hgap.arcLen_pos j
  have hL1 : ∀ j, L j < 1 := fun j => by rw [hL]; exact arcLen_lt_one _ _ _ j
  have hin : ∀ j, a j + 3 / 8 * |cW j| < a j + L j - 3 / 8 * |cW (jn j)| := by
    intro j
    have := hinner j
    rwa [innerStart, innerEnd, ← hL, ← ha] at this
  -- the cut-offs of the arcs
  obtain ⟨ν, hνdef⟩ : ∃ ν : Fin n → ℝ → ℝ,
      ∀ j, ν j = arcCut (a j) (L j) |cW j| |cW (jn j)| := ⟨_, fun _ => rfl⟩
  have hνs : ∀ j, ContDiff ℝ ∞ (ν j) := fun j => by rw [hνdef]; exact contDiff_arcCut _ _ _ _
  have hν0' : ∀ j s, s ≤ a j + |cW j| / 16 ∨ a j + L j - |cW (jn j)| / 16 ≤ s → ν j s = 0 :=
    fun j s h => by rw [hνdef]; exact arcCut_eq_zero (hcpos j) (hcpos (jn j)) h
  have hν1 : ∀ j s, a j + |cW j| / 8 ≤ s → s ≤ a j + L j - |cW (jn j)| / 8 → ν j s = 1 :=
    fun j s h h' => by rw [hνdef]; exact arcCut_eq_one (hcpos j) (hcpos (jn j)) h h'
  have hν0 : ∀ j, ∃ ε : ℝ, 0 < ε ∧ ∀ s, s ≤ a j + ε ∨ a j + 1 - ε ≤ s → ν j s = 0 := by
    intro j
    refine ⟨min |cW j| |cW (jn j)| / 16, by have := lt_min (hcpos j) (hcpos (jn j)); positivity,
      fun s hs => hν0' j s ?_⟩
    have h1 := min_le_left |cW j| |cW (jn j)|
    have h2 := min_le_right |cW j| |cW (jn j)|
    rcases hs with hs | hs
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith [hL1 j])
  have hνsupp : ∀ j s, ν j s ≠ 0 → a j < s ∧ s < a j + L j := by
    intro j s hs
    by_contra hcon
    refine hs (hν0' j s ?_)
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    exact hcon ⟨by linarith [hcpos j], by linarith [hcpos (jn j)]⟩
  have hνsupp' : ∀ j s, ν j s ≠ 0 →
      a j < s ∧ s < a j + arcLen iW a (exitAt tW cW) j := by
    intro j s hs
    have := hνsupp j s hs
    rwa [hL'] at this
  -- a point of an arc where the cut-off is not `1` is near one of its ends
  have hends : ∀ j s, s ∈ Icc (a j) (a j + L j) → ν j s = 1 ∨
      (∃ d ∈ Icc (0 : ℝ) (5 / 16), s = a j + |cW j| * d) ∨
      ∃ d ∈ Icc (0 : ℝ) (5 / 16), s = a j + L j - |cW (jn j)| * d := by
    intro j s hs
    rcases lt_or_ge s (a j + |cW j| / 8) with h1 | h1
    · refine Or.inr (Or.inl ⟨(s - a j) / |cW j|, ⟨div_nonneg (by linarith [hs.1]) (hcpos j).le,
        ?_⟩, ?_⟩)
      · rw [div_le_iff₀ (hcpos j)]
        linarith [hcpos j]
      · have := (hcpos j).ne'
        field_simp
        ring
    rcases lt_or_ge (a j + L j - |cW (jn j)| / 8) s with h2 | h2
    · refine Or.inr (Or.inr ⟨(a j + L j - s) / |cW (jn j)|,
        ⟨div_nonneg (by linarith [hs.2]) (hcpos (jn j)).le, ?_⟩, ?_⟩)
      · rw [div_le_iff₀ (hcpos (jn j))]
        linarith [hcpos (jn j)]
      · have := (hcpos (jn j)).ne'
        field_simp
        ring
    · exact Or.inl (hν1 j s h1 h2)
  -- a point of an arc over a window or a collar piece is near one of its ends
  have hzone : ∀ j s, s ∈ Icc (a j) (a j + L j) →
      InWindow iW tW cW (-(1 / 16)) (17 / 16) (iW j) s →
      (∃ d ∈ Icc (0 : ℝ) (5 / 16), s = a j + |cW j| * d) ∨
      ∃ d ∈ Icc (0 : ℝ) (5 / 16), s = a j + L j - |cW (jn j)| * d := by
    intro j s hs hW
    have h := hg.arc_inWindow_cases hθ hσ (harc' j) (s := s) (by rw [← hL, ← ha]; exact hs) hW
    rwa [← hL, ← ha] at h
  -- the periodicity of the band and of its field and velocity, by integers
  have hΨint : ∀ i (m : ℤ) (s t : ℝ), Ψ i (s + m, t) = Ψ i (s, t) :=
    fun i m s t => apply_add_int_of_periodic (hΨper i) m s t
  have hcfs : ∀ i, ContDiff ℝ ∞ (coreField (Ψ i)) := fun i => contDiff_coreField (hΨsm i)
  -- the target germs
  have hAB : ∀ j, ContDiff ℝ ∞ (arcBand θ w cW j (jn j) (K j) (τ j) (R j)) := by
    intro j
    unfold arcBand
    exact contDiff_canonBand_comp (X := ℝ × ℝ) _ _ w n _
      (Γ := fun _ => canonTwist (θ (arcLo cW j (jn j))) (θ (arcHi cW j (jn j))) (K j))
      ((contDiff_canonTwist _ _ _).comp contDiff_snd) ((hτs j).comp contDiff_fst)
      ((contDiff_const.mul ((hRs j).comp contDiff_fst)).mul contDiff_snd)
  obtain ⟨C, hCdef⟩ : ∃ C : Fin k → ℝ × ℝ → E3, C = arcBlend iW a ν Ψ
      (fun j => arcBand θ w cW j (jn j) (K j) (τ j) (R j)) := ⟨_, rfl⟩
  have hC : ∀ i, ContDiff ℝ ∞ (C i) := fun i => by
    rw [hCdef]
    exact contDiff_arcBlend hΨsm hAB hνs hν0 i
  have hCd : ∀ i, Differentiable ℝ (C i) := fun i => (hC i).differentiable (by simp)
  have hCper : ∀ i s t, C i (s + 1, t) = C i (s, t) := fun i s t => by
    rw [hCdef]
    exact arcBlend_add_one hΨper i s t
  -- along an arc the target germ is the standard band
  have hCarc : ∀ j s t, s ∈ Icc (a j) (a j + L j) → |t| ≤ 1 →
      C (iW j) (s, t) = arcBand θ w cW j (jn j) (K j) (τ j) (R j) (s, t) := by
    intro j s t hs ht
    rw [hCdef, arcBlend_of_mem hgap' hνsupp' (by rw [← hL']; exact hs)]
    rcases hends j s hs with h1 | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · rw [h1, one_smul]
      abel
    · rw [(hentry j d hd).1 t ht, sub_self, smul_zero, add_zero]
    · rw [(hexit j d hd).1 t ht, sub_self, smul_zero, add_zero]
  have hCcore : ∀ i s, C i (s, 0) = Ψ i (s, 0) := by
    intro i s
    rw [hCdef]
    refine arcBlend_of_eq fun j hj hν => ?_
    obtain ⟨h1, h2⟩ := hνsupp j _ hν
    rw [hcoreA j _ ⟨h1.le, h2.le⟩, hj, wrap_eq_add_intCast, hΨint]
  have hCwin : ∀ l x t, -(1 / 16) ≤ x → x ≤ 17 / 16 → |t| ≤ 1 →
      C (iW l) (tW l + cW l * x, t) = Ψ (iW l) (tW l + cW l * x, t) := by
    intro l x t hx hx' ht
    rw [hCdef]
    refine arcBlend_of_eq fun j hj hν => ?_
    obtain ⟨h1, h2⟩ := hνsupp j _ hν
    have hW : InWindow iW tW cW (-(1 / 16)) (17 / 16) (iW j)
        (wrap (a j) (tW l + cW l * x)) :=
      ⟨l, -⌊tW l + cW l * x - a j⌋, x, hj.symm, hx, hx', wrap_eq_add_intCast _ _⟩
    have e : Ψ (iW j) (wrap (a j) (tW l + cW l * x), t) = Ψ (iW l) (tW l + cW l * x, t) := by
      rw [hj, wrap_eq_add_intCast, hΨint]
    rcases hzone j _ ⟨h1.le, h2.le⟩ hW with ⟨d, hd, hs⟩ | ⟨d, hd, hs⟩
    · rw [← e, hs]
      exact (hentry j d hd).1 t ht
    · rw [← e, hs]
      exact (hexit j d hd).1 t ht
  -- the family of fields
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ → Fin k → ℝ → E3, ∀ u i s, V u i s =
      arcBlend iW a ν (fun i (q : ℝ × ℝ) => coreField (Ψ i) q.1)
        (fun j (q : ℝ × ℝ) => VF j q.2 q.1) i (s, u) := ⟨_, fun _ _ _ => rfl⟩
  have hV : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => V q.1 i q.2 := by
    intro i
    have e : (fun q : ℝ × ℝ => V q.1 i q.2) = fun q : ℝ × ℝ =>
        arcBlend iW a ν (fun i (q : ℝ × ℝ) => coreField (Ψ i) q.1)
          (fun j (q : ℝ × ℝ) => VF j q.2 q.1) i (q.2, q.1) := funext fun q => hVdef _ _ _
    rw [e]
    exact (contDiff_arcBlend (fun i => (hcfs i).comp contDiff_fst)
      (fun j => (hVFs j).comp (contDiff_snd.prodMk contDiff_fst)) hνs hν0 i).comp
      (contDiff_snd.prodMk contDiff_fst)
  have hcfper : ∀ i (m : ℤ) (s : ℝ), coreField (Ψ i) (s + m) = coreField (Ψ i) s :=
    fun i m s => coreField_add_intCast (hΨper i) s m
  have hVper : ∀ u i s, V u i (s + 1) = V u i s := by
    intro u i s
    rw [hVdef, hVdef]
    refine arcBlend_add_one (fun i s _ => ?_) i s u
    have := hcfper i 1 s
    rwa [Int.cast_one] at this
  have hVint : ∀ u i (m : ℤ) (s : ℝ), V u i (s + m) = V u i s := fun u i m s => by
    have h : Function.Periodic (V u i) 1 := hVper u i
    simpa using h.int_mul m s
  -- along an arc the fields are the fields of `exists_arc_canonForm`
  have hVarc : ∀ j u s, s ∈ Icc (a j) (a j + L j) → V u (iW j) s = VF j u s := by
    intro j u s hs
    rw [hVdef, arcBlend_of_mem hgap' hνsupp' (by rw [← hL']; exact hs)]
    rcases hends j s hs with h1 | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · rw [h1, one_smul]
      abel
    · show coreField (Ψ (iW j)) _ + _ • (VF j u _ - coreField (Ψ (iW j)) _) = _
      rw [(hentry j d hd).2 u, sub_self, smul_zero, add_zero]
    · show coreField (Ψ (iW j)) _ + _ • (VF j u _ - coreField (Ψ (iW j)) _) = _
      rw [(hexit j d hd).2 u, sub_self, smul_zero, add_zero]
  have hV0 : ∀ i s, V 0 i s = coreField (Ψ i) s := by
    intro i s
    rw [hVdef]
    refine arcBlend_of_eq fun j hj hν => ?_
    obtain ⟨h1, h2⟩ := hνsupp j _ hν
    show VF j 0 _ = coreField (Ψ i) s
    rw [hVF0 j _ ⟨h1.le, h2.le⟩, hj, wrap_eq_add_intCast, hcfper]
  have hV1 : ∀ i s, V 1 i s = coreField (C i) s := by
    intro i s
    refine HasDerivAt.unique ?_ (hasDerivAt_coreField (hCd i) s)
    have e : (fun t => C i (s, t)) = fun t => Ψ i (s, t) + ∑ j, if iW j = i then
        ν j (wrap (a j) s) • (arcBand θ w cW j (jn j) (K j) (τ j) (R j) (wrap (a j) s, t) -
          Ψ i (s, t)) else 0 := by
      funext t
      rw [hCdef]
      rfl
    rw [e, hVdef]
    refine (hasDerivAt_coreField (hΨd i) s).add (HasDerivAt.fun_sum fun j _ => ?_)
    by_cases hj : iW j = i
    · simp only [if_pos hj]
      by_cases hν : ν j (wrap (a j) s) = 0
      · simp only [hν, zero_smul]
        exact hasDerivAt_const _ _
      · obtain ⟨h1, h2⟩ := hνsupp j _ hν
        exact ((hVF1 j _ ⟨h1.le, h2.le⟩).sub (hasDerivAt_coreField (hΨd i) s)).const_smul
          (ν j (wrap (a j) s))
    · simp only [if_neg hj]
      exact hasDerivAt_const _ _
  have hVwin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x, -(1 / 16) ≤ x → x ≤ 17 / 16 →
      V u (iW l) (tW l + cW l * x) = coreField (Ψ (iW l)) (tW l + cW l * x) := by
    intro u _ l x hx hx'
    rw [hVdef]
    refine arcBlend_of_eq fun j hj hν => ?_
    obtain ⟨h1, h2⟩ := hνsupp j _ hν
    have hW : InWindow iW tW cW (-(1 / 16)) (17 / 16) (iW j)
        (wrap (a j) (tW l + cW l * x)) :=
      ⟨l, -⌊tW l + cW l * x - a j⌋, x, hj.symm, hx, hx', wrap_eq_add_intCast _ _⟩
    have e : coreField (Ψ (iW j)) (wrap (a j) (tW l + cW l * x)) =
        coreField (Ψ (iW l)) (tW l + cW l * x) := by
      rw [hj, wrap_eq_add_intCast, hcfper]
    show VF j u _ = coreField (Ψ (iW l)) _
    rcases hzone j _ ⟨h1.le, h2.le⟩ hW with ⟨d, hd, hs⟩ | ⟨d, hd, hs⟩
    · rw [← e, hs]
      exact (hentry j d hd).2 u
    · rw [← e, hs]
      exact (hexit j d hd).2 u
  have hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s (x y : ℝ),
      x • coreVel (Ψ i) s + y • V u i s = 0 → x = 0 ∧ y = 0 := by
    intro u hu i s x y hxy
    by_cases hex : ∃ j, iW j = i ∧ ν j (wrap (a j) s) ≠ 0
    · obtain ⟨j, hj, hν⟩ := hex
      obtain ⟨h1, h2⟩ := hνsupp j _ hν
      subst hj
      have e1 : V u (iW j) s = VF j u (wrap (a j) s) := by
        rw [← hVarc j u _ ⟨h1.le, h2.le⟩, wrap_eq_add_intCast, hVint]
      have e2 : coreVel (Ψ (iW j)) s = coreVel (Ψ (iW j)) (wrap (a j) s) := by
        rw [wrap_eq_add_intCast]
        exact coreVel_add_intCast (hΨper (iW j)) s _
      rw [e1, e2] at hxy
      exact hVFT j u hu _ ⟨h1.le, h2.le⟩ x y hxy
    · have e1 : V u i s = coreField (Ψ i) s := by
        rw [hVdef]
        exact arcBlend_of_eq fun j hj hν => absurd ⟨j, hj, hν⟩ hex
      rw [e1] at hxy
      have e : fderiv ℝ (Ψ i) (s, 0) (x, y) = 0 := by
        have e3 : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [e3, map_add, map_smul, map_smul]
        exact hxy
      have e2 := hΨimm i s (e.trans (map_zero _).symm)
      exact ⟨congrArg Prod.fst e2, congrArg Prod.snd e2⟩
  -- the thin bands along the target germs
  obtain ⟨w₀, hw₀, hmaster⟩ := hg.exists_cutClass_eq_of_fields hθ hσ hC hCper hCcore hCwin hV
    hVper hV0 hV1 hVwin hind
  -- a bound of the width factors along the arcs
  have hbd : ∀ j, ∃ M : ℝ, ∀ s ∈ Icc (a j) (a j + L j), R j s ≤ M := by
    intro j
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := a j) (b := a j + L j)).bddAbove_image
      (hRs j).continuous.continuousOn
    exact ⟨M, fun s hs => hM ⟨s, hs, rfl⟩⟩
  choose Mj hMj using hbd
  obtain ⟨M, hM1, hMle⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ j, Mj j ≤ M := by
    refine ⟨1 + ∑ j, |Mj j|, by
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (Mj j)
      linarith, fun j => ?_⟩
    have h1 := Finset.single_le_sum (fun j _ => abs_nonneg (Mj j)) (Finset.mem_univ j)
    have h2 := le_abs_self (Mj j)
    linarith
  have hMpos : 0 < M := by linarith
  obtain ⟨π, hπs, hπper, hπb, hπW, hπ0, hg₁, hclass⟩ := hmaster (min w₀ (1 / M))
    (lt_min hw₀ (by positivity)) (min_le_left _ _)
  have hw'M : min w₀ (1 / M) * M ≤ 1 := by
    have h1 : min w₀ (1 / M) ≤ 1 / M := min_le_right _ _
    calc min w₀ (1 / M) * M ≤ 1 / M * M := mul_le_mul_of_nonneg_right h1 hMpos.le
      _ = 1 := by field_simp
  have hw'pos : 0 < min w₀ (1 / M) := lt_min hw₀ (by positivity)
  have hπpos : ∀ i s, 0 < π i s := fun i s => hw'pos.trans_le (hπb i s).1
  have hπabs : ∀ i s t, |t| ≤ 1 → |π i s * t| ≤ 1 := fun i s t ht => by
    rw [abs_mul, abs_of_pos (hπpos i s)]
    exact mul_le_one₀ (hπb i s).2 (abs_nonneg t) ht
  refine ⟨fun i p => C i (p.1, π i p.1 * p.2), hg₁, hclass, fun i hi s t ht => ?_,
    K, fun j s => R j s * π (iW j) s, fun j => (hRs j).mul (hπs (iW j)), fun j s => ⟨?_, ?_⟩,
    fun j j' m hA => ?_⟩
  · -- the bands without window are not touched
    show 1 / 16 < C i (s, π i s * t) 2 ∧ C i (s, π i s * t) 2 < 7 / 16
    have e : C i (s, π i s * t) = Ψ i (s, π i s * t) := by
      rw [hCdef]
      exact arcBlend_of_eq fun j hj _ => absurd hj (hi j)
    rw [e]
    exact hbox i hi s _ (hπabs i s t ht)
  · exact mul_pos (hRpos j s) (hπpos _ _)
  · show R j s * π (iW j) s ≤ 1
    by_cases hdeep : s ≤ a j + |cW j| * (5 / 16) ∨ a j + L j - |cW (jn j)| * (5 / 16) ≤ s
    · exact mul_le_one₀ (hRle j s hdeep) (hπpos _ _).le (hπb _ _).2
    · rw [not_or, not_le, not_le] at hdeep
      have hs : s ∈ Icc (a j) (a j + L j) :=
        ⟨by nlinarith [hcpos j, hdeep.1], by nlinarith [hcpos (jn j), hdeep.2]⟩
      have hnW : ¬ InWindow iW tW cW (-(1 / 16)) (17 / 16) (iW j) s := by
        intro hW
        rcases hzone j s hs hW with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
        · nlinarith [hcpos j, hd.2, hdeep.1]
        · nlinarith [hcpos (jn j), hd.2, hdeep.2]
      rw [hπ0 _ _ hnW]
      calc R j s * min w₀ (1 / M) ≤ M * min w₀ (1 / M) :=
            mul_le_mul_of_nonneg_right ((hMj j s hs).trans (hMle j)) hw'pos.le
        _ = min w₀ (1 / M) * M := mul_comm _ _
        _ ≤ 1 := hw'M
  · -- the arc after the window `j` is the arc of the construction
    have hjj : j' = jn j := (hg.isArc_unique hθ hσ hA (harc' j)).1
    subst hjj
    have hpt : ∀ s t, s ∈ Icc (a j) (a j + L j) → |t| ≤ 1 →
        C (iW j) (s, π (iW j) s * t) = canonBand (θ (arcLo cW j (jn j))) (θ (arcHi cW j (jn j))) w n
          (arcLo cW j (jn j)) (canonTwist (θ (arcLo cW j (jn j))) (θ (arcHi cW j (jn j))) (K j))
          (τ j s, arcSign cW j (jn j) * (R j s * π (iW j) s) * t) := by
      intro s t hs ht
      rw [hCarc j s _ hs (hπabs _ _ t ht), arcBand]
      congr 2
      ring
    have h38 := hin j
    refine ⟨fun d hd t ht => ?_, fun d hd t ht => ?_, fun s hs t ht => ?_⟩
    · show C (iW j) (entryAt tW cW j + |cW j| * d, _) = _
      rw [← ha, hpt _ t ⟨by nlinarith [hcpos j, hd.1], by nlinarith [hcpos j, hcpos (jn j),
        hd.2]⟩ ht, hτ1 j d hd]
    · show C (iW j) (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j -
        |cW (jn j)| * d, _) = _
      rw [← hL, ← ha, hpt _ t ⟨by nlinarith [hcpos j, hcpos (jn j), hd.2],
        by nlinarith [hcpos (jn j), hd.1]⟩ ht, hτ2 j d hd]
    · show C (iW j) (s, _) = _
      rw [innerStart, innerEnd, ← hL, ← ha] at hs
      rw [hpt s t ⟨by nlinarith [hcpos j, hs.1], by nlinarith [hcpos (jn j), hs.2]⟩ ht,
        hτ3 j s (by rw [innerStart, innerEnd, ← hL, ← ha]; exact hs)]

end RelKauffmanCylinder

end Skein
