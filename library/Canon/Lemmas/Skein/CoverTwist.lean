/-
Twists of frame bands modulo a lattice: two framings of the same cores differ by a power of
`-A³` in the Kauffman bracket skein module of the quotient.
-/
import Canon.Lemmas.Skein.CoverTube

/-!
# Framings of the same cores modulo a lattice

Let `π : ℝ³ → M` be an orientation-preserving cover with fibres the cosets of a subgroup `Γ`
(`Skein.IsLatticeCover`).  Two families of bands modulo `Γ` with the same cores sweep out framed
links downstairs which differ only in their framings, and in the Kauffman bracket skein module
of `M` the class of one is a power of `-A³` times the class of the other.

The proof turns the bands one component at a time.  Both families are isotopic to frame bands
(`Skein.frameBand`) along the cores of the first, turned by an angle system
(`Skein.IsAngleSystem`).  An angle system which vanishes on one component is replaced, without
changing the other components, by one which makes `m` full turns on this component, all of them
inside the window of a tube chart (`Skein.tubeChart`) along the core, following the smooth
staircase `Skein.twistStair`.  In the chart the old band is the flat strip and the new one a
strip with `m` full turns, so the two framed links are surgeries along these strips, whose
classes differ by the factor `(-A³)^m` (`Skein.StripSurgery.mk_surgeryLink_angleStrip`).

## Main definitions and results

* `Skein.twistStair`: the smooth staircase with steps of half-width `l` at the integers.
* `Skein.IsLatticeCover.frameBand_window`: on the window of the tube chart a frame band is the
  strip turning by its angle.
* `Skein.IsLatticeCover.exists_pos_tubeMap_avoid`: a small tube meets the frame bands only along
  its own core.
* `Skein.IsLatticeCover.exists_mk_frameBand_update`: turning one band by `m` full turns
  multiplies the class by `(-A³)^m`.
* `Skein.IsLatticeCover.exists_zpow_smul_mk_frameBand_eq`: the class of a frame band turned by
  an angle system is a power of `-A³` times the class of the frame band without turning.
* `Skein.IsLatticeCover.exists_zpow_smul_mk_eq_of_core_eq`: two families of bands modulo the
  subgroup with the same cores have classes differing by a power of `-A³`.
-/

open Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The staircase of twists -/

/-- The smooth staircase with steps of half-width `l` at the integers. -/
def twistStair (l x : ℝ) : ℝ :=
  round x + Real.smoothTransition (((x - round x) / l + 1) / 2)

/-- The staircase commutes with the translations by integers. -/
theorem twistStair_add_int (l x : ℝ) (k : ℤ) : twistStair l (x + k) = twistStair l x + k := by
  unfold twistStair
  rw [round_add_intCast]
  push_cast
  rw [show x + (k : ℝ) - ((round x : ℝ) + k) = x - round x by ring]
  ring

/-- The staircase commutes with the translation by `1`. -/
theorem twistStair_add_one (l x : ℝ) : twistStair l (x + 1) = twistStair l x + 1 := by
  simpa using twistStair_add_int l x 1

/-- Within `3/4` of the integer `k` the staircase is the step at `k`. -/
theorem twistStair_eq_of_abs_sub_le {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 4) {x : ℝ} {k : ℤ}
    (hx : |x - k| ≤ 3 / 4) :
    twistStair l x = k + Real.smoothTransition (((x - k) / l + 1) / 2) := by
  unfold twistStair
  have h1 := abs_le.1 (abs_sub_round x)
  have h2 := abs_le.1 hx
  have hm : (round x : ℝ) - k < 2 ∧ -2 < (round x : ℝ) - k := by
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hm' : round x - k < 2 ∧ -2 < round x - k := by
    constructor
    · exact_mod_cast hm.1
    · exact_mod_cast hm.2
  have hcases : round x = k ∨ round x = k + 1 ∨ round x = k - 1 := by omega
  rcases hcases with h | h | h
  · rw [h]
  · rw [h]
    push_cast
    have ha : ((x - ((k : ℝ) + 1)) / l + 1) / 2 ≤ 0 := by
      have : (x - ((k : ℝ) + 1)) / l ≤ -1 := by
        rw [div_le_iff₀ hl]
        have := h1.2
        rw [h] at this
        push_cast at this
        nlinarith [h2.2]
      linarith
    have hb : 1 ≤ ((x - (k : ℝ)) / l + 1) / 2 := by
      have : 1 ≤ (x - (k : ℝ)) / l := by
        rw [le_div_iff₀ hl]
        have := h1.1
        rw [h] at this
        push_cast at this
        linarith
      linarith
    rw [Real.smoothTransition.zero_of_nonpos ha, Real.smoothTransition.one_of_one_le hb]
    ring
  · rw [h]
    push_cast
    have ha : 1 ≤ ((x - ((k : ℝ) - 1)) / l + 1) / 2 := by
      have : 1 ≤ (x - ((k : ℝ) - 1)) / l := by
        rw [le_div_iff₀ hl]
        linarith [h2.1]
      linarith
    have hb : ((x - (k : ℝ)) / l + 1) / 2 ≤ 0 := by
      have : (x - (k : ℝ)) / l ≤ -1 := by
        rw [div_le_iff₀ hl]
        have := h1.2
        rw [h] at this
        push_cast at this
        linarith
      linarith
    rw [Real.smoothTransition.zero_of_nonpos hb, Real.smoothTransition.one_of_one_le ha]
    ring

/-- The staircase with steps of half-width at most `1/4` is smooth. -/
theorem contDiff_twistStair {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 4) :
    ContDiff ℝ ∞ (twistStair l) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  have hF : ContDiff ℝ ∞ fun x : ℝ =>
      (round x₀ : ℝ) + Real.smoothTransition (((x - round x₀) / l + 1) / 2) :=
    contDiff_const.add (Real.smoothTransition.contDiff.comp (by fun_prop))
  refine hF.contDiffAt.congr_of_eventuallyEq ?_
  have hopen : IsOpen {x : ℝ | |x - round x₀| < 3 / 4} :=
    isOpen_lt (by fun_prop) continuous_const
  have hmem : x₀ ∈ {x : ℝ | |x - round x₀| < 3 / 4} :=
    lt_of_le_of_lt (abs_sub_round x₀) (by norm_num)
  filter_upwards [hopen.mem_nhds hmem] with x hx
  exact twistStair_eq_of_abs_sub_le hl hl' (le_of_lt hx)

/-- In the window of the integer `k`, in the coordinate `t` with `x = k + l * t`, the staircase
times `2π` is `k` full turns plus the angle of the twisted strip. -/
theorem two_pi_mul_twistStair_window {l : ℝ} (hl : 0 < l) {t : ℝ} (ht : |l * t| < 1 / 2) (k : ℤ) :
    2 * Real.pi * twistStair l (k + l * t) = k * (2 * Real.pi) + twistAngle t := by
  have hr : round ((k : ℝ) + l * t) = k :=
    StripSurgery.round_eq_of_abs_sub_lt (by rwa [add_sub_cancel_left])
  unfold twistStair twistAngle
  rw [hr, add_sub_cancel_left, mul_div_cancel_left₀ _ hl.ne']
  ring

/-- Outside the steps the staircase is an integer. -/
theorem twistStair_of_one_le {l x : ℝ} (h : 1 ≤ |(x - round x) / l|) :
    ∃ j : ℤ, twistStair l x = j := by
  rcases le_abs.1 h with h | h
  · refine ⟨round x + 1, ?_⟩
    unfold twistStair
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    push_cast
    ring
  · refine ⟨round x, ?_⟩
    unfold twistStair
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]

section Step

variable {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n}

/-! ### Frame bands in the tube chart -/

/-- In the tube chart the strip turning by the angle `Θ` is the frame band turned by `Θ`. -/
theorem tubeChart_angleStrip (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n)
    (l w : ℝ) (Θ : ℝ → ℝ) {t s : ℝ} (ht : |t| ≤ 3) (hs : |s| ≤ 1) :
    tubeChart b i l w (StripSurgery.angleStrip Θ (t, s)) = b i (l * t, 0) +
      (w * s) • Knot.normalRot (coreVel b i (l * t)) (coreNormal b i (l * t)) (Θ t) := by
  have hmem : StripSurgery.angleStrip Θ (t, s) ∈ standardBall := by
    intro k
    have h12 := StripSurgery.abs_angleStrip_le Θ t hs
    fin_cases k
    · simpa [StripSurgery.angleStrip] using ht
    · exact h12.1
    · exact h12.2
  rw [tubeChart_of_mem_standardBall b i l w hmem, tubeScale_apply]
  simp only [tubeMap, StripSurgery.angleStrip, Knot.normalRot, coreBinormal,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, smul_add, smul_smul, add_assoc]
  congr 2
  · congr 1
    ring
  · congr 1
    ring

variable [IsManifold I ∞ M] {π : EuclideanSpace ℝ (Fin 3) → M}
  {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))}

/-- The image downstairs of a frame band along the core of a germ of a band modulo the subgroup
of a cover has period `1`. -/
theorem IsLatticeCover.frameBand_add_int (hπ : IsLatticeCover I π Γ) (hb : IsBandGermMod Γ b)
    (w : ℝ) {θ : Fin n → ℝ → ℝ} {k : Fin n → ℤ} (hθ : IsAngleSystem θ k) (i : Fin n) (τ : ℝ)
    (j : ℤ) (s : ℝ) : π (frameBand b w θ i (τ + j, s)) = π (frameBand b w θ i (τ, s)) := by
  refine apply_add_int_of_periodic (f := fun p => π (frameBand b w θ i p)) (fun τ s => ?_) j τ s
  rw [hπ.2.2.2, hπ.frameBand_add_one_sub hb w hθ]
  exact hb.2.1 i τ 0

/-- **The frame band in the tube chart.**  On the window of the tube chart, the image downstairs
of the frame band with the angle `Θ` in the coordinate of the chart is the image of the strip
turning by `Θ`. -/
theorem IsLatticeCover.frameBand_window (hπ : IsLatticeCover I π Γ) (hb : IsBandGermMod Γ b)
    (w : ℝ) {θ : Fin n → ℝ → ℝ} {k : Fin n → ℤ} (hθ : IsAngleSystem θ k) (i : Fin n) (l : ℝ)
    {Θ : ℝ → ℝ} {t s : ℝ} (ht : |t| ≤ 3) (hs : |s| ≤ 1) (hΘ : θ i (l * t) = Θ t) (j : ℤ) :
    π (frameBand b w θ i (l * t + j, s)) =
      π (tubeChart b i l w (StripSurgery.angleStrip Θ (t, s))) := by
  rw [hπ.frameBand_add_int hb w hθ, tubeChart_angleStrip b i l w Θ ht hs, ← hΘ]
  rfl

/-! ### Changing a frame band inside the tube chart -/

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- The sets swept out by two families of bands which differ only in the window of a chart `φ`,
where the first is the flat strip and the second the strip turning by the angle `Θ`: the second
set is the first outside the image of the standard ball, together with the image of the turning
strip. -/
theorem bandSet_eq_of_window {f f' : Fin n → ℝ × ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M}
    {i₀ : Fin n} {l : ℝ} (hl : 0 < l) (hl' : 3 * l < 1 / 2) {Θ : ℝ → ℝ}
    (hinj : ∀ i j s t s' t', |t| ≤ 1 → |t'| ≤ 1 → f i (s, t) = f j (s', t') →
      i = j ∧ t = t' ∧ ∃ k : ℤ, s' = s + k)
    (hflat : ∀ t s (j : ℤ), |t| ≤ 3 → |s| ≤ 1 → f i₀ (l * t + j, s) = φ (flatStrip (t, s)))
    (hturn : ∀ t s (j : ℤ), |t| ≤ 3 → |s| ≤ 1 →
      f' i₀ (l * t + j, s) = φ (StripSurgery.angleStrip Θ (t, s)))
    (hout : ∀ τ s, 3 < |(τ - round τ) / l| → f' i₀ (τ, s) = f i₀ (τ, s))
    (hne : ∀ i, i ≠ i₀ → f' i = f i)
    (hinter : bandSet f ∩ φ '' standardBall ⊆ φ '' (flatStrip '' stripDomain ∩ standardBall)) :
    bandSet f' = (bandSet f \ φ '' standardBall) ∪
      φ '' (StripSurgery.angleStrip Θ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
  have hτ : ∀ τ : ℝ, l * ((τ - round τ) / l) + round τ = τ := fun τ => by
    field_simp
    ring
  have key : ∀ i τ s, |s| ≤ 1 → f i (τ, s) ∈ φ '' standardBall →
      i = i₀ ∧ |(τ - round τ) / l| ≤ 3 := by
    intro i τ s hs hmem
    obtain ⟨p, ⟨⟨⟨t', s'⟩, hs', rfl⟩, hp⟩, hpx⟩ := hinter ⟨⟨i, τ, s, hs, rfl⟩, hmem⟩
    have ht' : |t'| ≤ 3 := by simpa [flatStrip] using hp 0
    rw [← hflat t' s' 0 ht' hs'] at hpx
    obtain ⟨hi, -, k, hk⟩ := hinj _ _ _ _ _ _ hs hs' hpx.symm
    refine ⟨hi, ?_⟩
    have hk' : τ - ((-k : ℤ) : ℝ) = l * t' := by
      push_cast at hk ⊢
      linarith
    have habs : |l * t'| < 1 / 2 := by
      rw [abs_mul, abs_of_pos hl]
      nlinarith
    have hr : round τ = -k := StripSurgery.round_eq_of_abs_sub_lt (by rw [hk']; exact habs)
    rw [hr, hk', mul_div_cancel_left₀ _ hl.ne']
    exact ht'
  ext x
  constructor
  · rintro ⟨i, τ, s, hs, rfl⟩
    by_cases hi : i = i₀
    · subst hi
      by_cases ht : |(τ - round τ) / l| ≤ 3
      · refine Or.inr ⟨_, ⟨((τ - round τ) / l, s), ⟨abs_le.1 ht, abs_le.1 hs⟩, rfl⟩, ?_⟩
        rw [← hturn _ s (round τ) ht hs, hτ]
      · refine Or.inl ⟨⟨i, τ, s, hs, (hout τ s (not_le.1 ht)).symm⟩, fun hmem => ht ?_⟩
        rw [hout τ s (not_le.1 ht)] at hmem
        exact (key i τ s hs hmem).2
    · rw [hne i hi]
      exact Or.inl ⟨⟨i, τ, s, hs, rfl⟩, fun hmem => hi (key i τ s hs hmem).1⟩
  · rintro (⟨⟨i, τ, s, hs, rfl⟩, hnot⟩ | ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩)
    · by_cases hi : i = i₀
      · subst hi
        by_cases ht : |(τ - round τ) / l| ≤ 3
        · refine absurd ⟨_, StripSurgery.flat_mem_standardBall ht hs, ?_⟩ hnot
          have := hflat _ s (round τ) ht hs
          rw [hτ] at this
          exact this.symm
        · exact ⟨i, τ, s, hs, hout τ s (not_le.1 ht)⟩
      · exact ⟨i, τ, s, hs, by rw [hne i hi]⟩
    · exact ⟨i₀, l * t + (0 : ℤ), s, abs_le.2 hs, hturn t s 0 (abs_le.2 ht) (abs_le.2 hs)⟩

variable [T2Space M]

omit [IsManifold I ∞ M] in
/-- **A small tube meets the bands only along its own core.**  A small cube about the origin is
sent by the tube map along the core of the `i₀`-th band, modulo the subgroup of a cover, only
to points of the `i₀`-th frame band with the first parameter within `r` of an integer. -/
theorem IsLatticeCover.exists_pos_tubeMap_avoid (hπ : IsLatticeCover I π Γ)
    (hb : IsBandGermMod Γ b) {θ : Fin n → ℝ → ℝ} {ε : ℝ}
    (hε : IsBandFamilyMod Γ (frameBand b ε θ)) (i₀ : Fin n) {r : ℝ} (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q : EuclideanSpace ℝ (Fin 3), (∀ j, |q j| ≤ ρ) → ∀ i τ s, |s| ≤ 1 →
      π (frameBand b ε θ i (τ, s)) = π (tubeMap b i₀ q) → i = i₀ ∧ |τ - round τ| < r := by
  have hfam := hπ.isBandFamily hε
  set f₀ : Fin n → ℝ × ℝ → M := fun i p => π (frameBand b ε θ i p) with hf₀
  set T : Fin n → Set ℝ := fun i => if i = i₀ then Icc r (1 - r) else Icc 0 1 with hT
  have hTc : ∀ i, IsCompact (T i) := fun i => by
    simp only [hT]
    split_ifs <;> exact isCompact_Icc
  set K₀ : Set M := ⋃ i, f₀ i '' (T i ×ˢ Icc (-1 : ℝ) 1) with hK₀
  have hK₀c : IsCompact K₀ := isCompact_iUnion fun i =>
    ((hTc i).prod isCompact_Icc).image (hfam.1 i).continuous
  have hΨ : Continuous fun q => π (tubeMap b i₀ q) :=
    hπ.1.continuous.comp (contDiff_tubeMap (hb.1 i₀) (hb.2.2.1 i₀)).continuous
  have h0 : π (tubeMap b i₀ 0) ∉ K₀ := by
    intro hmem
    obtain ⟨i, ⟨τ, s⟩, ⟨hτ, hs⟩, heq⟩ := mem_iUnion.1 hmem
    have e0 : tubeMap b i₀ 0 = frameBand b ε θ i₀ (0, 0) := by
      simp [tubeMap, frameBand]
    rw [e0] at heq
    obtain ⟨hi, -, k, hk⟩ := hfam.2.2.2.1 i i₀ τ s 0 0 (abs_le.2 hs) (by simp) heq
    subst hi
    simp only [hT, if_true] at hτ
    have hτk : τ = ((-k : ℤ) : ℝ) := by
      push_cast
      linarith
    have h1 : (0 : ℝ) < ((-k : ℤ) : ℝ) := by
      rw [← hτk]
      linarith [hτ.1]
    have h2 : ((-k : ℤ) : ℝ) < 1 := by
      rw [← hτk]
      linarith [hτ.2]
    have h1' : (0 : ℤ) < -k := by exact_mod_cast h1
    have h2' : -k < (1 : ℤ) := by exact_mod_cast h2
    omega
  obtain ⟨ρ, hρ, hsub⟩ := exists_pos_cube_subset
    ((hK₀c.isClosed.isOpen_compl.preimage hΨ).mem_nhds h0)
  refine ⟨ρ, hρ, fun q hq i τ s hs heq => ?_⟩
  by_contra hcon
  have hq' : π (tubeMap b i₀ q) ∉ K₀ := hsub q hq
  apply hq'
  rw [← heq]
  have hper : π (frameBand b ε θ i (τ, s)) = f₀ i (Int.fract τ, s) := by
    have := apply_add_int_of_periodic (hfam.2.1 i) ⌊τ⌋ (Int.fract τ) s
    rw [Int.fract_add_floor] at this
    exact this
  rw [hper]
  refine mem_iUnion.2 ⟨i, (Int.fract τ, s), ⟨?_, abs_le.1 hs⟩, rfl⟩
  by_cases hi : i = i₀
  · have hr2 : r ≤ |τ - round τ| := not_lt.1 fun h => hcon ⟨hi, h⟩
    rw [abs_sub_round_eq_min] at hr2
    simp only [hT, hi, if_true]
    exact ⟨hr2.trans (min_le_left _ _), by linarith [hr2.trans (min_le_right _ _)]⟩
  · simp only [hT, hi, if_false]
    exact ⟨Int.fract_nonneg τ, (Int.fract_lt_one τ).le⟩

/-- **Turning one band.**  Along the cores of germs of bands modulo the subgroup of an
orientation-preserving cover of an oriented three-manifold, let the frame bands be turned by an
angle system which vanishes on the `i₀`-th core.  Then for every integer `m` there are an angle
system with the same angles on the other cores and the advance `m` on the `i₀`-th core, and a
width at which both systems give families of bands, such that the class of the new framed link
in the Kauffman bracket skein module is `(-A³)^m` times the class of the old one. -/
theorem IsLatticeCover.exists_mk_frameBand_update (hπ : IsLatticeCover I π Γ)
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (R : Type*) [CommRing R] (A : Rˣ) (hb : IsBandGermMod Γ b) {θ : Fin n → ℝ → ℝ}
    {k : Fin n → ℤ} (hθ : IsAngleSystem θ k) (i₀ : Fin n) (hθ₀ : θ i₀ = 0) (m : ℤ) :
    ∃ (θ' : Fin n → ℝ → ℝ) (w : ℝ) (h : IsBandFamilyMod Γ (frameBand b w θ))
      (h' : IsBandFamilyMod Γ (frameBand b w θ')), 0 < w ∧
      IsAngleSystem θ' (Function.update k i₀ m) ∧
      SkeinModule.mk o R A (hπ.link h') =
        (((-(A ^ 3)) ^ m : Rˣ) : R) • SkeinModule.mk o R A (hπ.link h) := by
  classical
  obtain ⟨ρ₂, hρ₂, hdet, hinjΓ⟩ := hπ.exists_pos_tubeMap (hb.1 i₀) (hb.2.2.1 i₀)
  obtain ⟨ε₀, hε₀, hfam₀⟩ := hπ.exists_pos_forall_isBandFamilyMod_frameBand hb hθ
  have hr₁ : 0 < min ρ₂ (1 / 4) := lt_min hρ₂ (by norm_num)
  obtain ⟨ρ₃, hρ₃, havoid⟩ := hπ.exists_pos_tubeMap_avoid hb (hfam₀ ε₀ hε₀ le_rfl) i₀ hr₁
  set ρ : ℝ := min (min ρ₂ ρ₃) (1 / 4) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hρ₂ hρ₃) (by norm_num)
  have hρ2 : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ ρ₃ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
  set l : ℝ := ρ / 4 with hldef
  have hl : 0 < l := by positivity
  have hl4 : l ≤ 1 / 4 := by
    rw [hldef]
    linarith
  have hl3 : 3 * l < 1 / 2 := by
    rw [hldef]
    linarith
  have hlρ : 4 * l ≤ ρ := by
    rw [hldef]
    linarith
  set θ' : Fin n → ℝ → ℝ := Function.update θ i₀ fun τ => m * (2 * Real.pi * twistStair l τ)
    with hθ'def
  have hθ'₀ : θ' i₀ = fun τ => m * (2 * Real.pi * twistStair l τ) := Function.update_self _ _ _
  have hθ'ne : ∀ i, i ≠ i₀ → θ' i = θ i := fun i hi => Function.update_of_ne hi _ _
  have hθ' : IsAngleSystem θ' (Function.update k i₀ m) := by
    refine ⟨fun i => ?_, fun i τ => ?_⟩
    · by_cases hi : i = i₀
      · rw [hi, hθ'₀]
        exact contDiff_const.mul (contDiff_const.mul (contDiff_twistStair hl hl4))
      · rw [hθ'ne i hi]
        exact hθ.1 i
    · by_cases hi : i = i₀
      · rw [hi, hθ'₀, Function.update_self]
        simp only [twistStair_add_one]
        ring
      · rw [hθ'ne i hi, Function.update_of_ne hi]
        exact hθ.2 i τ
  obtain ⟨ε₁, hε₁, hfam₁⟩ := hπ.exists_pos_forall_isBandFamilyMod_frameBand hb hθ'
  set w : ℝ := min (min ε₀ ε₁) (ρ / 16) with hwdef
  have hw : 0 < w := lt_min (lt_min hε₀ hε₁) (by positivity)
  have hw0 : w ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hw1 : w ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hwρ : 16 * w ≤ ρ := by
    have := min_le_right (min ε₀ ε₁) (ρ / 16)
    linarith
  have h : IsBandFamilyMod Γ (frameBand b w θ) := hfam₀ w hw hw0
  have h' : IsBandFamilyMod Γ (frameBand b w θ') := hfam₁ w hw hw1
  refine ⟨θ', w, h, h', hw, hθ', ?_⟩
  have hφ : IsOrientedBall o fun p => π (tubeChart b i₀ l w p) :=
    hπ.isOrientedBall_tubeChart ho (hb.1 i₀) (hb.2.2.1 i₀) hl hw (hlρ.trans hρ2)
      (hwρ.trans hρ2) hdet hinjΓ
  set φ : EuclideanSpace ℝ (Fin 3) → M := fun p => π (tubeChart b i₀ l w p) with hφdef
  set f : Fin n → ℝ × ℝ → M := fun i p => π (frameBand b w θ i p) with hfdef
  set f' : Fin n → ℝ × ℝ → M := fun i p => π (frameBand b w θ' i p) with hf'def
  have hf : IsBandFamily I f := hπ.isBandFamily h
  set Θ : ℝ → ℝ := fun t => m * twistAngle t with hΘdef
  have hΘ : ContDiff ℝ ∞ Θ := contDiff_const.mul StripSurgery.contDiff_twistAngle
  have hΘ0 : ∀ t, t ≤ -2 → Θ t = 0 := fun t ht => by
    simp only [hΘdef]
    rw [StripSurgery.twistAngle_of_le (by linarith), mul_zero]
  have hΘ1 : ∀ t, 2 ≤ t → Θ t = m * (2 * Real.pi) := fun t ht => by
    simp only [hΘdef]
    rw [StripSurgery.twistAngle_of_ge (by linarith)]
  have hflat : ∀ t s (j : ℤ), |t| ≤ 3 → |s| ≤ 1 →
      f i₀ (l * t + j, s) = φ (flatStrip (t, s)) := by
    intro t s j ht hs
    have := hπ.frameBand_window hb w hθ i₀ l (Θ := fun _ => 0) ht hs (by rw [hθ₀]; rfl) j
    rw [StripSurgery.angleStrip_zero] at this
    exact this
  have hturn : ∀ t s (j : ℤ), |t| ≤ 3 → |s| ≤ 1 →
      f' i₀ (l * t + j, s) = φ (StripSurgery.angleStrip Θ (t, s)) := by
    intro t s j ht hs
    refine hπ.frameBand_window hb w hθ' i₀ l ht hs ?_ j
    have hlt : |l * t| < 1 / 2 := by
      rw [abs_mul, abs_of_pos hl]
      nlinarith
    have := two_pi_mul_twistStair_window hl hlt 0
    simp only [Int.cast_zero, zero_add, zero_mul] at this
    rw [hθ'₀]
    simp only [hΘdef, this]
  have hout : ∀ τ s, 3 < |(τ - round τ) / l| → f' i₀ (τ, s) = f i₀ (τ, s) := by
    intro τ s hτ
    obtain ⟨j, hj⟩ := twistStair_of_one_le
      (le_of_lt (lt_of_le_of_lt (by norm_num) hτ) : 1 ≤ |(τ - round τ) / l|)
    have e : (m : ℝ) * (2 * Real.pi * j) = 0 + ((m * j : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    simp only [hfdef, hf'def, frameBand, frameField, hθ'₀, hθ₀, hj]
    rw [e, Knot.normalRot_add_int_mul]
    rfl
  have hne : ∀ i, i ≠ i₀ → f' i = f i := by
    intro i hi
    funext p
    simp only [hfdef, hf'def, frameBand, frameField, hθ'ne i hi]
  have hinter : bandSet f ∩ φ '' standardBall =
      φ '' (flatStrip '' stripDomain ∩ standardBall) := by
    apply Subset.antisymm
    · rintro x ⟨⟨i, τ, s, hs, rfl⟩, p, hp, hpx⟩
      have hq : ∀ j, |tubeScale l w p j| ≤ ρ :=
        abs_tubeScale_le_of_mem_standardBall hl hw hlρ hwρ hp
      have hpx' : π (frameBand b ε₀ θ i (τ, w / ε₀ * s)) =
          π (tubeMap b i₀ (tubeScale l w p)) := by
        have e1 : frameBand b ε₀ θ i (τ, w / ε₀ * s) = frameBand b w θ i (τ, s) := by
          simp only [frameBand]
          congr 2
          field_simp
        rw [e1, ← tubeChart_of_mem_standardBall b i₀ l w hp]
        exact hpx.symm
      have hs' : |w / ε₀ * s| ≤ 1 := by
        rw [abs_mul, abs_of_pos (div_pos hw hε₀)]
        have : w / ε₀ ≤ 1 := (div_le_one hε₀).2 hw0
        nlinarith [abs_nonneg s, div_pos hw hε₀]
      obtain ⟨hi, hτ⟩ := havoid _ (fun j => (hq j).trans hρ3) i τ _ hs' hpx'
      rw [hi] at hpx
      have hx : f i₀ (τ, s) = π (tubeMap b i₀ !₂[τ - round τ, w * s, 0]) := by
        have e2 := hπ.frameBand_add_int hb w hθ i₀ (τ - round τ) (round τ) s
        rw [sub_add_cancel] at e2
        simp only [hfdef]
        rw [e2, frameBand_eq_tubeMap, hθ₀]
        simp
      have hq' : ∀ j, |(!₂[τ - round τ, w * s, 0] : EuclideanSpace ℝ (Fin 3)) j| ≤ ρ₂ := by
        intro j
        fin_cases j
        · simpa using (hτ.le.trans (min_le_left _ _))
        · have : |w * s| ≤ ρ₂ := by
            rw [abs_mul, abs_of_pos hw]
            nlinarith [abs_nonneg s]
          simpa using this
        · simpa using hρ₂.le
      have heq : (!₂[τ - round τ, w * s, 0] : EuclideanSpace ℝ (Fin 3)) = tubeScale l w p := by
        refine hinjΓ _ _ hq' (fun j => (hq j).trans hρ2) ?_
        rw [← hπ.2.2.2, ← hx, ← tubeChart_of_mem_standardBall b i₀ l w hp]
        exact hpx.symm
      rw [tubeScale_apply] at heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) heq
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) heq
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
      have hp1 : p 1 = s / 4 := by
        have : w * (4 * p 1 - s) = 0 := by linarith
        rcases mul_eq_zero.1 this with hw' | hw'
        · exact absurd hw' hw.ne'
        · linarith
      have hp2 : p 2 = 0 := by
        rcases mul_eq_zero.1 h2.symm with hw' | hw'
        · exact absurd hw' (by positivity)
        · exact hw'
      refine ⟨p, ⟨⟨(p 0, s), hs, ?_⟩, hp⟩, by rw [hpx, hi]⟩
      ext j
      fin_cases j
      · simp [flatStrip]
      · simp [flatStrip, hp1]
      · simp [flatStrip, hp2]
    · rintro x ⟨p, ⟨⟨⟨t, s⟩, hs, rfl⟩, hp⟩, rfl⟩
      have ht : |t| ≤ 3 := by simpa [flatStrip] using hp 0
      exact ⟨⟨i₀, l * t + (0 : ℤ), s, hs, hflat t s 0 ht hs⟩, _, hp, rfl⟩
  have hcross : IsCrossStrip f φ flatStrip := by
    refine ⟨i₀, 0, l, 1, hl.ne', by simp, fun t ht s hs => ?_⟩
    have := hflat t s 0 (abs_le.2 ht) (abs_le.2 hs)
    simpa using this
  obtain ⟨b'', i₁, t₀, c, e, hwide, hset⟩ := StripSurgery.exists_isWide hf hφ hcross hinter
  have e1 : hπ.link h = StripSurgery.surgeryLink hwide
      (StripSurgery.isStripOn_flat fun j : Fin 0 => j.elim0) := by
    apply FramedLink.ext
    rw [StripSurgery.coe_surgeryLink_flat, hset, hπ.coe_link, ← bandSet_comp]
  have e2 : hπ.link h' = StripSurgery.surgeryLink hwide
      (StripSurgery.isStripOn_angleStrip hΘ hΘ0 hΘ1 fun j : Fin 0 => j.elim0) := by
    apply FramedLink.ext
    rw [StripSurgery.coe_surgeryLink, hset, hπ.coe_link, ← bandSet_comp, StripSurgery.stripSet,
      iUnion_of_empty, union_empty]
    exact bandSet_eq_of_window hl hl3 hf.2.2.2.1 hflat hturn hout hne hinter.subset
  rw [e1, e2]
  exact StripSurgery.mk_surgeryLink_angleStrip hwide R A _ hΘ hΘ0 hΘ1

end Step

section Count

variable [IsManifold I ∞ M] [T2Space M]

/-! ### Counting the turns of all components -/

/-- Replacing the angle of one component of an angle system by zero gives an angle system
without advance on this component. -/
theorem IsAngleSystem.update_zero {n : ℕ} {θ : Fin n → ℝ → ℝ} {k : Fin n → ℤ}
    (h : IsAngleSystem θ k) (a : Fin n) :
    IsAngleSystem (Function.update θ a 0) (Function.update k a 0) := by
  refine ⟨fun i => ?_, fun i τ => ?_⟩
  · by_cases hi : i = a
    · subst hi
      rw [Function.update_self]
      exact contDiff_const
    · rw [Function.update_of_ne hi]
      exact h.1 i
  · by_cases hi : i = a
    · subst hi
      simp
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      exact h.2 i τ

/-- **The class of a frame band.**  In the Kauffman bracket skein module of the quotient, the
class of a frame band turned by an angle system is a power of `-A³` times the class of the frame
band without turning: each component is untwisted in turn. -/
theorem IsLatticeCover.exists_zpow_smul_mk_frameBand_eq {π : EuclideanSpace ℝ (Fin 3) → M}
    {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))} (hπ : IsLatticeCover I π Γ)
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandGermMod Γ b) {θ : Fin n → ℝ → ℝ} {k : Fin n → ℤ} (hθ : IsAngleSystem θ k) :
    ∃ e : ℤ, ∀ {w w₀ : ℝ}, 0 < w → 0 < w₀ → ∀ (h : IsBandFamilyMod Γ (frameBand b w θ))
      (h₀ : IsBandFamilyMod Γ (frameBand b w₀ (0 : Fin n → ℝ → ℝ))),
      SkeinModule.mk o R A (hπ.link h) =
        (((-(A ^ 3)) ^ e : Rˣ) : R) • SkeinModule.mk o R A (hπ.link h₀) := by
  -- induction on a set of components outside which the angles vanish
  have key : ∀ s : Finset (Fin n), ∀ (θ : Fin n → ℝ → ℝ) (k : Fin n → ℤ), IsAngleSystem θ k →
      (∀ i, i ∉ s → θ i = 0) →
      ∃ e : ℤ, ∀ {w w₀ : ℝ}, 0 < w → 0 < w₀ → ∀ (h : IsBandFamilyMod Γ (frameBand b w θ))
        (h₀ : IsBandFamilyMod Γ (frameBand b w₀ (0 : Fin n → ℝ → ℝ))),
        SkeinModule.mk o R A (hπ.link h) =
          (((-(A ^ 3)) ^ e : Rˣ) : R) • SkeinModule.mk o R A (hπ.link h₀) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro θ k hθ hzero
      have e0 : θ = 0 := funext fun i => hzero i (Finset.notMem_empty i)
      subst e0
      refine ⟨0, fun {w w₀} hw hw₀ h h₀ => ?_⟩
      rw [zpow_zero, Units.val_one, one_smul]
      exact SkeinModule.mk_eq_of_isotopic o R A
        (hπ.isotopic_frameBand hb hθ hθ hw hw₀ h h₀)
    | insert a s _ ih =>
      intro θ k hθ hzero
      have hθ' := hθ.update_zero a
      obtain ⟨e', he'⟩ := ih (Function.update θ a 0) (Function.update k a 0) hθ' (by
        intro i hi
        by_cases hia : i = a
        · subst hia
          rw [Function.update_self]
        · rw [Function.update_of_ne hia]
          exact hzero i (by simp [hia, hi]))
      obtain ⟨θ₁, w₁, h₁, h₁', hw₁, hθ₁, hmk⟩ := hπ.exists_mk_frameBand_update ho R A hb hθ' a
        (Function.update_self a 0 θ) (k a)
      have hk : Function.update (Function.update k a 0) a (k a) = k := by
        rw [Function.update_idem, Function.update_eq_self]
      rw [hk] at hθ₁
      refine ⟨k a + e', fun {w w₀} hw hw₀ h h₀ => ?_⟩
      rw [SkeinModule.mk_eq_of_isotopic o R A (hπ.isotopic_frameBand hb hθ hθ₁ hw hw₁ h h₁'),
        hmk, he' hw₁ hw₀ h₁ h₀, smul_smul, zpow_add, Units.val_mul]
  exact key Finset.univ θ k hθ fun i hi => absurd (Finset.mem_univ i) hi

/-- **Two framings of the same cores.**  Let `π : ℝ³ → M` be an orientation-preserving cover
with fibres the cosets of a subgroup, and let `b`, `b'` be two families of bands modulo the
subgroup with the same cores.  Then in the Kauffman bracket skein module of `M` the class of
the framed link swept out by `b'` is a power of `-A³` times the class of the framed link swept
out by `b`. -/
theorem IsLatticeCover.exists_zpow_smul_mk_eq_of_core_eq {π : EuclideanSpace ℝ (Fin 3) → M}
    {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))} (hπ : IsLatticeCover I π Γ)
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    {b b' : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamilyMod Γ b)
    (hb' : IsBandFamilyMod Γ b') (hcore : ∀ i s, b' i (s, 0) = b i (s, 0)) :
    ∃ k : ℤ, SkeinModule.mk o R A (hπ.link hb') =
      (((-(A ^ 3)) ^ k : Rˣ) : R) • SkeinModule.mk o R A (hπ.link hb) := by
  obtain ⟨θ, k, hθ, hpos⟩ := hπ.exists_isAngleSystem_inner_pos hb hb' hcore
  have hg := hb.isBandGermMod
  obtain ⟨e, he⟩ := hπ.exists_zpow_smul_mk_frameBand_eq ho R A hg hθ
  obtain ⟨ε, hε, hband⟩ := hπ.exists_pos_forall_isBandFamilyMod_frameBand hg hθ
  obtain ⟨ε₀, hε₀, hband₀⟩ := hπ.exists_pos_forall_isBandFamilyMod_frameBand hg
    (isAngleSystem_zero (n := n))
  have h := hband ε hε le_rfl
  have h₀ := hband₀ ε₀ hε₀ le_rfl
  refine ⟨e, ?_⟩
  rw [SkeinModule.mk_eq_of_isotopic o R A
      (hπ.isotopic_link_frameBand_of_inner_pos hb hb' hcore hθ hε h hpos),
    he hε hε₀ h h₀,
    SkeinModule.mk_eq_of_isotopic o R A (hπ.isotopic_link_frameBand_zero hb hε₀ h₀)]

end Count

end Skein
