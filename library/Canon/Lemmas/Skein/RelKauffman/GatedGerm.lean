/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.Cut
import Canon.Lemmas.Skein.RelKauffman.Outer
import Canon.Lemmas.Skein.BandProfile

/-!
# Thinner gated families and families of germs

A gated family of bands may be made thinner away from its windows without changing the isotopy
class of its cut.  A smooth family of germs along moving cores, which are the given gated family
on the windows and the collar pieces, becomes a smooth family of gated families once the bands
are thin enough away from the windows; so an isotopy of the cuts is checked on the cores.

## Main results

* `Skein.RelKauffmanCylinder.IsGated.profile`: thinner bands are gated.
* `Skein.RelKauffmanCylinder.IsGated.cutClass_profile`: with the same class of the cut.
* `Skein.RelKauffmanCylinder.IsGated.exists_profile_of_germ_family`: families of germs.
* `Skein.RelKauffmanCylinder.IsGated.exists_cutClass_eq_of_germ_family`: the isotopy class along
  a family of germs.

## Auxiliary results

* `Skein.IsBandFamily.comp_widthProfile`: bands made thinner by a profile.
* `Skein.RelKauffmanCylinder.IsOuterStrips.core_injective`,
  `Skein.RelKauffmanCylinder.IsGated.extWindow_unique`: the extended windows of one band are
  pairwise disjoint intervals of the parameter circle.
* `Skein.RelKauffmanCylinder.IsGated.exists_windowFunction`: functions of the strip parameter
  as smooth functions of period `1` on the bands.
* `Skein.RelKauffmanCylinder.IsGated.exists_pos_forall_isBandFamily_germ`: the bands along the
  germs with the thickness of the windows are embedded.
* `Skein.RelKauffmanCylinder.exists_pos_forall_mem_arena`: the thin part stays in the arena.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

section Profile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Bands made thinner by a smooth positive width profile: if the maps `b i` parametrise pairwise
disjoint embedded annuli and the `π i` are smooth functions of period `1` with values in
`(0, 1]`, then so do the maps `(s, t) ↦ b i (s, π i s * t)`. -/
theorem IsBandFamily.comp_widthProfile {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {π : Fin n → ℝ → ℝ} (hπ : ∀ i, ContDiff ℝ ∞ (π i)) (hper : ∀ i s, π i (s + 1) = π i s)
    (hpos : ∀ i s, 0 < π i s) (hle : ∀ i s, π i s ≤ 1) :
    IsBandFamily I fun i (p : ℝ × ℝ) => b i (p.1, π i p.1 * p.2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have habs : ∀ i s t, |t| ≤ 1 → |π i s * t| ≤ 1 := fun i s t ht => by
    rw [abs_mul, abs_of_pos (hpos i s)]
    exact mul_le_one₀ (hle i s) (abs_nonneg t) ht
  have hperZ : ∀ i (k : ℤ) s, π i (s + k) = π i s := fun i k s => by
    have h : Function.Periodic (π i) 1 := hper i
    simpa using h.int_mul k s
  refine ⟨fun i => (h1 i).comp (contDiff_widthProfile (hπ i)).contMDiff, fun i s t => ?_,
    fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_,
    fun i s t ht => h5 i s _ (habs i s t ht)⟩
  · show b i (s + 1, π i (s + 1) * t) = b i (s, π i s * t)
    rw [hper i s]
    exact h2 i s _
  · exact injective_mfderiv_comp_widthProfile (h1 i) (hπ i) (s, t) (hpos i s).ne'
      (h3 i s _ (habs i s t ht))
  · obtain ⟨rfl, htt, k, rfl⟩ := h4 i j s _ s' _ (habs i s t ht) (habs j s' t' ht') heq
    rw [hperZ i k s] at htt
    exact ⟨rfl, mul_left_cancel₀ (hpos i s).ne' htt, k, rfl⟩

end Profile

namespace RelKauffmanCylinder

open KauffmanSphere (E3)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-! ### The bump of a window -/

/-- The standard bump of a window, in the strip parameter: equal to `1` on `[-1/32, 33/32]`,
which contains the window `[0, 1]`, and to `0` outside `[-1/16, 17/16]`. -/
def gateBump (x : ℝ) : ℝ :=
  Real.smoothTransition (32 * x + 2) * Real.smoothTransition (32 * (1 - x) + 2)

/-- The bump of a window is smooth. -/
theorem contDiff_gateBump : ContDiff ℝ ∞ gateBump := by
  unfold gateBump
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The bump of a window is nonnegative. -/
theorem gateBump_nonneg (x : ℝ) : 0 ≤ gateBump x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The bump of a window is at most `1`. -/
theorem gateBump_le_one (x : ℝ) : gateBump x ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The bump of a window is `1` on the window. -/
theorem gateBump_eq_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : gateBump x = 1 := by
  unfold gateBump
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- The bump of a window vanishes outside the window and its collar pieces. -/
theorem gateBump_eq_zero {x : ℝ} (h : x ≤ -(1 / 16) ∨ 17 / 16 ≤ x) : gateBump x = 0 := by
  unfold gateBump
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 32 * (1 - x) + 2) (by linarith), mul_zero]

/-! ### Thinner gated families -/

/-- **Thinner bands are gated.**  The bands of a gated family, made thinner by a smooth
positive profile which is `1` on the windows, form a gated family with the same window data.

The new bands are sub-bands: `(s, t) ↦ (s, π i s * t)` is an injective
immersion of the strip into itself. -/
theorem IsGated.profile {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k}
    {tW cW eW : Fin n → ℝ} (hg : IsGated σ Ψ iW tW cW eW) {π : Fin k → ℝ → ℝ}
    (hπ : ∀ i, ContDiff ℝ ∞ (π i)) (hper : ∀ i s, π i (s + 1) = π i s)
    (hpos : ∀ i s, 0 < π i s) (hle : ∀ i s, π i s ≤ 1)
    (hwin : ∀ l x, 0 ≤ x → x ≤ 1 → π (iW l) (tW l + cW l * x) = 1) :
    IsGated σ (fun i (p : ℝ × ℝ) => Ψ i (p.1, π i p.1 * p.2)) iW tW cW eW := by
  have habs : ∀ i s t, |t| ≤ 1 → |π i s * t| ≤ 1 := fun i s t ht => by
    rw [abs_mul, abs_of_pos (hpos i s)]
    exact mul_le_one₀ (hle i s) (abs_nonneg t) ht
  refine ⟨hg.band.comp_widthProfile hπ hper hpos hle, hg.sign, fun l x t hx0 hx1 ht => ?_,
    fun l x hx => ?_, fun l x hx => ?_, fun i s t ht hs => ?_, fun i s hs => ?_⟩
  · show Ψ (iW l) (tW l + cW l * x, π (iW l) (tW l + cW l * x) * (eW l * t)) = σ l (x, t)
    rw [hwin l x hx0 hx1, one_mul]
    exact hg.window l x t hx0 hx1 ht
  · obtain ⟨π₀, hπ₀, hπ₀1, h⟩ := hg.collar l x hx
    set p : ℝ := π (iW l) (tW l + cW l * x) with hp
    have hp0 : 0 < p := hpos _ _
    have hp1 : p ≤ 1 := hle _ _
    refine ⟨π₀ * p, mul_pos hπ₀ hp0, mul_le_one₀ hπ₀1 hp0.le hp1, fun t ht => ?_⟩
    show Ψ (iW l) (tW l + cW l * x, p * (eW l * t)) = σ l (x, π₀ * p * t)
    have := h (p * t) (habs _ _ t ht)
    rw [show p * (eW l * t) = eW l * (p * t) by ring, this, mul_assoc]
  · show vertProj (Ψ (iW l) (tW l + cW l * x, π (iW l) (tW l + cW l * x) * 0)) = _
    rw [mul_zero]
    exact hg.transit l x hx
  · exact hg.inner i s _ (habs i s t ht) hs
  · show Ψ i (s, π i s * 0) 0 ^ 2 + Ψ i (s, π i s * 0) 1 ^ 2 < (5 / 8) ^ 2
    rw [mul_zero]
    exact hg.core i s hs

/-- **Thinner bands have the same class.**  The cut of a gated family and the cut of the family
made thinner by a profile have the same isotopy class. -/
theorem IsGated.cutClass_profile (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {π : Fin k → ℝ → ℝ}
    (hπ : ∀ i, ContDiff ℝ ∞ (π i)) (hper : ∀ i s, π i (s + 1) = π i s)
    (hpos : ∀ i s, 0 < π i s) (hle : ∀ i s, π i s ≤ 1)
    (hwin : ∀ l x, 0 ≤ x → x ≤ 1 → π (iW l) (tW l + cW l * x) = 1) :
    hg.cutClass hσ = (hg.profile hπ hper hpos hle hwin).cutClass hσ := by
  -- the profiles `1 - u + u * π` join the constant profile `1` to `π`
  set Φ : ℝ → Fin k → ℝ × ℝ → E3 := fun u i p => Ψ i (p.1, (1 - u + u * π i p.1) * p.2)
    with hΦdef
  have hΨ : ∀ i, ContDiff ℝ ∞ (Ψ i) := (isBandFamily_iff_fderiv.1 hg.band).1
  have hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Φ q.1 i q.2 := fun i => by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => π i q.2.1 :=
      (hπ i).comp (contDiff_fst.comp contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        (q.2.1, (1 - q.1 + q.1 * π i q.2.1) * q.2.2) := by fun_prop
    exact (hΨ i).comp h2
  have hgu : ∀ u ∈ Icc (0 : ℝ) 1, IsGated σ (Φ u) iW tW cW eW := fun u hu =>
    hg.profile (π := fun i s => 1 - u + u * π i s)
      (fun i => (contDiff_const.sub contDiff_const).add (contDiff_const.mul (hπ i)))
      (fun i s => by rw [hper])
      (fun i s => by
        nlinarith [hpos i s, mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 (hle i s))])
      (fun i s => by nlinarith [mul_nonneg hu.1 (sub_nonneg.2 (hle i s))])
      (fun l x hx0 hx1 => by rw [hwin l x hx0 hx1]; ring)
  have h0 : Φ 0 = Ψ := by
    funext i p
    simp [hΦdef]
  have h1 : Φ 1 = fun i (p : ℝ × ℝ) => Ψ i (p.1, π i p.1 * p.2) := by
    funext i p
    simp [hΦdef]
  have key := cutClass_eq_of_isGated_family hσ hΦ hgu
  have e0 : hg.cutClass hσ = (hgu 0 ⟨le_rfl, zero_le_one⟩).cutClass hσ :=
    hg.cutClass_congr hσ _ (by rw [h0])
  have e1 : (hgu 1 ⟨zero_le_one, le_rfl⟩).cutClass hσ =
      (hg.profile hπ hper hpos hle hwin).cutClass hσ :=
    IsGated.cutClass_congr hσ _ _ (by rw [h1])
  exact e0.trans (key.trans e1)


/-! ### The windows of one band are pairwise disjoint -/


/-- A point of the core of an outer strip, continued along its collars down to the radius `5/8`,
lies outside the cylinder or on the ray of one of the two framed points of the strip, at a
radius between `5/8` and `1` which determines the parameter. -/
theorem IsOuterStrips.core_cases (hσ : IsOuterStrips θ w σ) (l : Fin n) {x : ℝ}
    (hx : -(1 / 8) ≤ x) (hx1 : x ≤ 9 / 8) :
    (1 / 4 < x ∧ x < 3 / 4 ∧ 1 < σ l (x, 0) 0 ^ 2 + σ l (x, 0) 1 ^ 2) ∨
      ∃ (i : Fin (2 * n)) (r : ℝ), 5 / 8 ≤ r ∧ r ≤ 1 ∧
        σ l (x, 0) 0 = r * Real.cos (θ i) ∧ σ l (x, 0) 1 = r * Real.sin (θ i) ∧
        ((i = gateA l ∧ r = 3 / 4 + x) ∨ (i = gateB l ∧ r = 7 / 4 - x)) := by
  rcases le_or_gt x (1 / 4) with h1 | h1
  · refine Or.inr ⟨gateA l, 3 / 4 + x, by linarith, by linarith, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
    · rw [hσ.start l x 0 h1, collar_apply_zero, mul_zero, add_zero]
    · rw [hσ.start l x 0 h1, collar_apply_one, mul_zero, add_zero]
  · rcases lt_or_ge x (3 / 4) with h2 | h2
    · exact Or.inl ⟨h1, h2, hσ.outside l x 0 h1 h2 (by simp)⟩
    · refine Or.inr ⟨gateB l, 7 / 4 - x, by linarith, by linarith, ?_, ?_, Or.inr ⟨rfl, rfl⟩⟩
      · rw [hσ.finish l x 0 h2, collar_apply_zero, neg_zero, mul_zero, add_zero]
      · rw [hσ.finish l x 0 h2, collar_apply_one, neg_zero, mul_zero, add_zero]

/-- The cores of the outer strips, continued along their collars down to the radius `5/8`, have
embedded and pairwise disjoint vertical projections. -/
theorem IsOuterStrips.core_injective (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    {l l' : Fin n} {x x' : ℝ} (hx : -(1 / 8) ≤ x) (hx1 : x ≤ 9 / 8) (hx' : -(1 / 8) ≤ x')
    (hx1' : x' ≤ 9 / 8) (h : vertProj (σ l (x, 0)) = vertProj (σ l' (x', 0))) :
    l = l' ∧ x = x' := by
  have h0 : σ l (x, 0) 0 = σ l' (x', 0) 0 := by
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) h
    simpa [vertProj] using this
  have h1 : σ l (x, 0) 1 = σ l' (x', 0) 1 := by
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h
    simpa [vertProj] using this
  have hsq : ∀ (r φ : ℝ), (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := fun r φ => by
    have := Real.sin_sq_add_cos_sq φ
    nlinarith
  rcases hσ.core_cases l hx hx1 with ⟨ha, hb, hout⟩ | ⟨i, r, hr, hr1, hc, hs, hi⟩
  · rcases hσ.core_cases l' hx' hx1' with ⟨ha', hb', -⟩ | ⟨i', r', hr', hr1', hc', hs', -⟩
    · have hpt : σ l (x, 0) = σ l' (x', 0) := by
        ext j
        fin_cases j
        · exact h0
        · exact h1
        · exact (hσ.planar l x 0).trans (hσ.planar l' x' 0).symm
      obtain ⟨hl, hxx, -⟩ := hσ.inj l l' x x' 0 0 (by linarith) (by linarith) (by linarith)
        (by linarith) (by simp) (by simp) hpt
      exact ⟨hl, hxx⟩
    · exfalso
      rw [h0, h1, hc', hs', hsq] at hout
      nlinarith
  · rcases hσ.core_cases l' hx' hx1' with ⟨-, -, hout'⟩ | ⟨i', r', hr', hr1', hc', hs', hi'⟩
    · exfalso
      rw [← h0, ← h1, hc, hs, hsq] at hout'
      nlinarith
    · have hφ : |θ i - θ i'| < 2 * Real.pi := by
        have h2 := hθ.wrap i i'
        have h3 := hθ.wrap i' i
        have h4 := hθ.pos
        rw [abs_lt]
        constructor <;> linarith
      obtain ⟨hrr, hθθ⟩ := polar_inj (by linarith) (by linarith) hφ
        (hc.symm.trans (h0.trans hc')) (hs.symm.trans (h1.trans hs'))
      have hii : i = i' := by
        have h4 := hθ.pos
        rcases lt_trichotomy i i' with hlt | heq | hgt
        · have := hθ.gap i i' hlt
          linarith
        · exact heq
        · have := hθ.gap i' i hgt
          linarith
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hi' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hv := congrArg Fin.val hii
        simp only [gateA] at hv
        exact ⟨Fin.ext (by omega), by linarith⟩
      · have hv := congrArg Fin.val hii
        simp only [gateA, gateB] at hv
        omega
      · have hv := congrArg Fin.val hii
        simp only [gateA, gateB] at hv
        omega
      · have hv := congrArg Fin.val hii
        simp only [gateB] at hv
        exact ⟨Fin.ext (by omega), by linarith⟩


/-- The parameters of a band which lie, modulo `1`, in the closed pieces `[a, b]` of its windows
form a closed set. -/
theorem isClosed_setOf_inWindow {k : ℕ} (iW : Fin n → Fin k) (tW cW : Fin n → ℝ) (a b : ℝ)
    (i : Fin k) : IsClosed {s | InWindow iW tW cW a b i s} := by
  have h : {s | InWindow iW tW cW a b i s} = ⋃ l ∈ {l | iW l = i},
      (fun s : ℝ => (s : AddCircle (1 : ℝ))) ⁻¹'
        ((fun x : ℝ => ((tW l + cW l * x : ℝ) : AddCircle (1 : ℝ))) '' Icc a b) := by
    ext s
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, mem_image, mem_Icc, exists_prop]
    constructor
    · rintro ⟨l, m, x, hl, hxa, hxb, rfl⟩
      refine ⟨l, hl, x, ⟨hxa, hxb⟩, ?_⟩
      have hm : ((m : ℝ) : AddCircle (1 : ℝ)) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, by simp⟩
      have e : ((tW l + cW l * x + (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
          ((tW l + cW l * x : ℝ) : AddCircle (1 : ℝ)) := by
        rw [AddCircle.coe_add, hm, add_zero]
      exact e.symm
    · rintro ⟨l, hl, x, ⟨hxa, hxb⟩, h⟩
      have h' : ((s - (tW l + cW l * x) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_sub, h, sub_self]
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h'
      refine ⟨l, m, x, hl, hxa, hxb, ?_⟩
      rw [zsmul_eq_mul, mul_one] at hm
      linarith
  rw [h]
  exact (Set.toFinite _).isClosed_biUnion fun l _ =>
    ((isCompact_Icc.image (by fun_prop)).isClosed).preimage (AddCircle.continuous_mk' _)


/-- Along the windows, the collar pieces and the transit pieces the cores of a gated family run
over the cores of the strips and of their collars. -/
theorem IsGated.vertProj_core {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k}
    {tW cW eW : Fin n → ℝ} (hg : IsGated σ Ψ iW tW cW eW) (l : Fin n) {x : ℝ}
    (hx : -(1 / 8) ≤ x) (hx1 : x ≤ 9 / 8) :
    vertProj (Ψ (iW l) (tW l + cW l * x, 0)) = vertProj (σ l (x, 0)) := by
  rcases lt_or_ge x (-(1 / 16)) with h1 | h1
  · exact hg.transit l x (Or.inl ⟨hx, h1.le⟩)
  rcases lt_or_ge x 0 with h2 | h2
  · obtain ⟨π, -, -, h⟩ := hg.collar l x (Or.inl ⟨h1, h2.le⟩)
    have := h 0 (by simp)
    rw [mul_zero, mul_zero] at this
    rw [this]
  rcases le_or_gt x 1 with h3 | h3
  · have := hg.window l x 0 h2 h3 (by simp)
    rw [mul_zero] at this
    rw [this]
  rcases le_or_gt x (17 / 16) with h4 | h4
  · obtain ⟨π, -, -, h⟩ := hg.collar l x (Or.inr ⟨h3.le, h4⟩)
    have := h 0 (by simp)
    rw [mul_zero, mul_zero] at this
    rw [this]
  · exact hg.transit l x (Or.inr ⟨h4.le, hx1⟩)

/-- The extended windows of one band of a gated family are pairwise disjoint intervals of the
parameter circle, each shorter than the period: a parameter of the band determines the window
and the strip parameter in `[-1/8, 9/8]`, if any. -/
theorem IsGated.extWindow_unique (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {l l' : Fin n} {x x' : ℝ} {m m' : ℤ} (hl : iW l = iW l')
    (hx : -(1 / 8) ≤ x) (hx1 : x ≤ 9 / 8) (hx' : -(1 / 8) ≤ x') (hx1' : x' ≤ 9 / 8)
    (h : tW l + cW l * x + m = tW l' + cW l' * x' + m') : l = l' ∧ x = x' := by
  have hper := hg.band.2.1
  have e1 : Ψ (iW l) (tW l + cW l * x, 0) = Ψ (iW l') (tW l' + cW l' * x', 0) := by
    rw [← apply_add_int_of_periodic (hper (iW l)) m, h, hl,
      apply_add_int_of_periodic (hper (iW l')) m']
  exact hσ.core_injective hθ hx hx1 hx' hx1' ((hg.vertProj_core l hx hx1).symm.trans
    ((congrArg vertProj e1).trans (hg.vertProj_core l' hx' hx1')))

/-- **Functions of the strip parameter on the bands of a gated family.**  A smooth function `g`
of the strip parameter which vanishes outside `(-1/16, 17/16)` is a smooth function of period
`1` on every band: equal to `g` along the extended windows of the band and to `0` elsewhere. -/
theorem IsGated.exists_windowFunction (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {g : ℝ → ℝ} (hgs : ContDiff ℝ ∞ g)
    (hg0 : ∀ x, x ≤ -(1 / 16) ∨ 17 / 16 ≤ x → g x = 0) :
    ∃ μ : Fin k → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (μ i)) ∧ (∀ i s, μ i (s + 1) = μ i s) ∧
      (∀ l x, -(1 / 8) ≤ x → x ≤ 9 / 8 → μ (iW l) (tW l + cW l * x) = g x) ∧
      ∀ i s, ¬ InWindow iW tW cW (-(1 / 16)) (17 / 16) i s → μ i s = 0 := by
  classical
  have hc : ∀ l, cW l ≠ 0 := fun l => left_ne_zero_of_mul (hg.sign l).1.ne'
  set μ : Fin k → ℝ → ℝ := fun i s =>
    if h : InWindow iW tW cW (-(1 / 8)) (9 / 8) i s then g h.choose_spec.choose_spec.choose
    else 0 with hμ
  -- the values along the extended windows
  have hev : ∀ (l : Fin n) (m : ℤ) (x : ℝ), -(1 / 8) ≤ x → x ≤ 9 / 8 →
      μ (iW l) (tW l + cW l * x + m) = g x := by
    intro l m x hx hx1
    have hW : InWindow iW tW cW (-(1 / 8)) (9 / 8) (iW l) (tW l + cW l * x + m) :=
      ⟨l, m, x, rfl, hx, hx1, rfl⟩
    obtain ⟨hl', ha, hb, hs⟩ := hW.choose_spec.choose_spec.choose_spec
    have hxx := (hg.extWindow_unique hθ hσ hl'.symm hx hx1 ha hb hs).2
    simp only [hμ, dif_pos hW]
    rw [← hxx]
  have hvan : ∀ i s, ¬ InWindow iW tW cW (-(1 / 16)) (17 / 16) i s → μ i s = 0 := by
    intro i s h
    by_cases hW : InWindow iW tW cW (-(1 / 8)) (9 / 8) i s
    · obtain ⟨l, m, x, rfl, hx, hx1, rfl⟩ := hW
      rw [hev l m x hx hx1]
      apply hg0
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      exact h ⟨l, m, x, rfl, hcon.1.le, hcon.2.le, rfl⟩
    · simp only [hμ, dif_neg hW]
  refine ⟨μ, fun i => ?_, fun i s => ?_, fun l x hx hx1 => ?_, hvan⟩
  · rw [contDiff_iff_contDiffAt]
    intro s₀
    by_cases hW : InWindow iW tW cW (-(1 / 16)) (17 / 16) i s₀
    · obtain ⟨l, m, x₀, rfl, hx, hx1, rfl⟩ := hW
      have hev' : μ (iW l) =ᶠ[nhds (tW l + cW l * x₀ + m)]
          fun s => g ((s - tW l - m) / cW l) := by
        have hcont : ContinuousAt (fun s : ℝ => (s - tW l - m) / cW l)
            (tW l + cW l * x₀ + m) := by fun_prop
        have hval : (tW l + cW l * x₀ + m - tW l - m) / cW l = x₀ := by
          field_simp [hc l]
          ring
        have hmem : ∀ᶠ s in nhds (tW l + cW l * x₀ + m),
            (s - tW l - m) / cW l ∈ Ioo (-(1 / 8) : ℝ) (9 / 8) :=
          hcont.eventually (by
            simp only [hval]
            exact Ioo_mem_nhds (by linarith) (by linarith))
        filter_upwards [hmem] with s hs
        have e : s = tW l + cW l * ((s - tW l - m) / cW l) + m := by
          field_simp [hc l]
          ring
        conv_lhs => rw [e]
        exact hev l m _ hs.1.le hs.2.le
      have hsm : ContDiff ℝ ∞ fun s : ℝ => g ((s - tW l - m) / cW l) :=
        hgs.comp (by fun_prop)
      exact hsm.contDiffAt.congr_of_eventuallyEq hev'
    · have hcl : IsClosed {s | InWindow iW tW cW (-(1 / 16)) (17 / 16) i s} :=
        isClosed_setOf_inWindow iW tW cW _ _ i
      have h0 : μ i =ᶠ[nhds s₀] fun _ => 0 := by
        filter_upwards [hcl.isOpen_compl.mem_nhds hW] with s hs
        exact hvan i s hs
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · by_cases hW : InWindow iW tW cW (-(1 / 8)) (9 / 8) i s
    · obtain ⟨l, m, x, rfl, hx, hx1, rfl⟩ := hW
      have e : tW l + cW l * x + m + 1 = tW l + cW l * x + ((m + 1 : ℤ) : ℝ) := by
        push_cast
        ring
      rw [e, hev l (m + 1) x hx hx1, hev l m x hx hx1]
    · have hW' : ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) i (s + 1) :=
        fun ⟨l, m, x, hl, hx, hx1, hs⟩ => hW ⟨l, m - 1, x, hl, hx, hx1, by
          push_cast
          linarith⟩
      simp only [hμ, dif_neg hW, dif_neg hW']
  · have := hev l 0 x hx hx1
    simpa using this

/-! ### The thick part and the thin part along a family of germs -/

/-- The two horizontal coordinates of points with the same vertical projection. -/
private theorem apply_eq_of_vertProj_eq {p q : E3} (h : vertProj p = vertProj q) :
    p 0 = q 0 ∧ p 1 = q 1 := by
  constructor
  · have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) h
    simpa [vertProj] using this
  · have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h
    simpa [vertProj] using this

/-- The strips and their collar pieces lie at the radii at least `11/16`. -/
theorem IsOuterStrips.sq_radius_ge (hσ : IsOuterStrips θ w σ) (l : Fin n) {x t : ℝ}
    (hx : -(1 / 16) ≤ x) (hx1 : x ≤ 17 / 16) (ht : |t| ≤ 1) :
    (11 / 16) ^ 2 ≤ σ l (x, t) 0 ^ 2 + σ l (x, t) 1 ^ 2 := by
  rcases le_or_gt x (1 / 4) with h1 | h1
  · rw [hσ.start l x t h1, collar_sq_add_sq]
    nlinarith
  · rcases lt_or_ge x (3 / 4) with h2 | h2
    · have := hσ.outside l x t h1 h2 ht
      linarith
    · rw [hσ.finish l x t h2, collar_sq_add_sq]
      nlinarith

/-- The cores of the transit pieces of the collars lie at the radii less than `11/16`. -/
theorem IsOuterStrips.sq_radius_lt (hσ : IsOuterStrips θ w σ) (l : Fin n) {x : ℝ}
    (hx : (-(1 / 8) ≤ x ∧ x < -(1 / 16)) ∨ (17 / 16 < x ∧ x ≤ 9 / 8)) :
    σ l (x, 0) 0 ^ 2 + σ l (x, 0) 1 ^ 2 < (11 / 16) ^ 2 := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hσ.start l x 0 (by linarith), collar_sq_add_sq]
    nlinarith
  · rw [hσ.finish l x 0 (by linarith), collar_sq_add_sq]
    nlinarith

/-- The windows and the collar pieces of a gated family lie at the radii at least `11/16`. -/
theorem IsGated.sq_radius_ge (hσ : IsOuterStrips θ w σ) {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3}
    {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ} (hg : IsGated σ Ψ iW tW cW eW) {i : Fin k}
    {s a : ℝ} (hs : InWindow iW tW cW (-(1 / 16)) (17 / 16) i s) (ha : |a| ≤ 1) :
    (11 / 16) ^ 2 ≤ Ψ i (s, a) 0 ^ 2 + Ψ i (s, a) 1 ^ 2 := by
  obtain ⟨l, m, x, rfl, hx, hx1, rfl⟩ := hs
  rw [apply_add_int_of_periodic (hg.band.2.1 (iW l)) m]
  have he : eW l * eW l = 1 := by
    rw [← abs_mul_abs_self, (hg.sign l).2, one_mul]
  have hea : |eW l * a| ≤ 1 := by
    rw [abs_mul, (hg.sign l).2, one_mul]
    exact ha
  have key : Ψ (iW l) (tW l + cW l * x, a) = Ψ (iW l) (tW l + cW l * x, eW l * (eW l * a)) := by
    rw [← mul_assoc, he, one_mul]
  rw [key]
  have hcol : ∀ π : ℝ, 0 < π → π ≤ 1 → |π * (eW l * a)| ≤ 1 := fun π hπ hπ1 => by
    rw [abs_mul, abs_of_pos hπ]
    exact mul_le_one₀ hπ1 (abs_nonneg _) hea
  rcases lt_or_ge x 0 with h0 | h0
  · obtain ⟨π, hπ, hπ1, h⟩ := hg.collar l x (Or.inl ⟨hx, h0.le⟩)
    rw [h _ hea]
    exact hσ.sq_radius_ge l hx hx1 (hcol π hπ hπ1)
  · rcases le_or_gt x 1 with h1 | h1
    · rw [hg.window l x _ h0 h1 hea]
      exact hσ.sq_radius_ge l hx hx1 hea
    · obtain ⟨π, hπ, hπ1, h⟩ := hg.collar l x (Or.inr ⟨h1.le, hx1⟩)
      rw [h _ hea]
      exact hσ.sq_radius_ge l hx hx1 (hcol π hπ hπ1)

/-- A family of germs which is a gated family on its windows and collar pieces is that family
at all the parameters which lie there modulo `1`. -/
theorem IsGated.germ_apply_of_inWindow {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k}
    {tW cW eW : Fin n → ℝ} (hg : IsGated σ Ψ iW tW cW eW) {Φ : ℝ → Fin k → ℝ × ℝ → E3}
    (hper : ∀ u i s a, Φ u i (s + 1, a) = Φ u i (s, a))
    (hwin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x a, -(1 / 16) ≤ x → x ≤ 17 / 16 → |a| ≤ 1 →
      Φ u (iW l) (tW l + cW l * x, a) = Ψ (iW l) (tW l + cW l * x, a))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {i : Fin k} {s a : ℝ}
    (hs : InWindow iW tW cW (-(1 / 16)) (17 / 16) i s) (ha : |a| ≤ 1) :
    Φ u i (s, a) = Ψ i (s, a) := by
  obtain ⟨l, m, x, rfl, hx, hx1, rfl⟩ := hs
  rw [apply_add_int_of_periodic (hper u (iW l)) m,
    apply_add_int_of_periodic (hg.band.2.1 (iW l)) m]
  exact hwin u hu l x a hx hx1 ha

/-- The cores of a family of germs outside the windows and the collar pieces lie at the radii
less than `11/16`. -/
theorem IsOuterStrips.germ_sq_radius_lt (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {iW : Fin n → Fin k} {tW cW : Fin n → ℝ} {Φ : ℝ → Fin k → ℝ × ℝ → E3}
    (hper : ∀ u i s a, Φ u i (s + 1, a) = Φ u i (s, a))
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x,
      (-(1 / 8) ≤ x ∧ x ≤ -(1 / 16)) ∨ (17 / 16 ≤ x ∧ x ≤ 9 / 8) →
      vertProj (Φ u (iW l) (tW l + cW l * x, 0)) = vertProj (σ l (x, 0)))
    (hcore : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) i s →
      Φ u i (s, 0) 0 ^ 2 + Φ u i (s, 0) 1 ^ 2 < (5 / 8) ^ 2)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {i : Fin k} {s : ℝ}
    (hs : ¬ InWindow iW tW cW (-(1 / 16)) (17 / 16) i s) :
    Φ u i (s, 0) 0 ^ 2 + Φ u i (s, 0) 1 ^ 2 < (11 / 16) ^ 2 := by
  by_cases hW : InWindow iW tW cW (-(1 / 8)) (9 / 8) i s
  · obtain ⟨l, m, x, rfl, hx, hx1, rfl⟩ := hW
    have hx' : (-(1 / 8) ≤ x ∧ x < -(1 / 16)) ∨ (17 / 16 < x ∧ x ≤ 9 / 8) := by
      by_contra hcon
      rw [not_or, not_and, not_and, not_lt, not_le] at hcon
      exact hs ⟨l, m, x, rfl, hcon.1 hx,
        by_contra fun h => absurd hx1 (not_le.2 (hcon.2 (not_le.1 h))), rfl⟩
    rw [apply_add_int_of_periodic (hper u (iW l)) m]
    obtain ⟨e0, e1⟩ := apply_eq_of_vertProj_eq (htr u hu l x (hx'.imp
      (fun h => ⟨h.1, h.2.le⟩) (fun h => ⟨h.1.le, h.2⟩)))
    rw [e0, e1]
    exact hσ.sq_radius_lt l hx'
  · have := hcore u hu i s hW
    linarith

/-- The strip parameter of a point of the closed interval between the images of `a` and `b`
under an affine map of nonzero slope lies between `a` and `b`. -/
private theorem div_mem_Icc_of_mem_uIcc {c t s a b : ℝ} (hc : c ≠ 0) (hab : a ≤ b)
    (h : s ∈ uIcc (t + c * a) (t + c * b)) : (s - t) / c ∈ Icc a b := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · rw [uIcc_of_ge (by nlinarith)] at h
    exact ⟨(le_div_iff_of_neg hneg).2 (by linarith [h.2]),
      (div_le_iff_of_neg hneg).2 (by linarith [h.1])⟩
  · rw [uIcc_of_le (by nlinarith)] at h
    exact ⟨(le_div_iff₀ hpos).2 (by linarith [h.1]), (div_le_iff₀ hpos).2 (by linarith [h.2])⟩

/-- **The bands along a family of germs with the thickness of the windows.**  In the situation
of `Skein.RelKauffmanCylinder.IsGated.exists_profile_of_germ_family`, let `μ` be a continuous
thickness of period `1` with values in `[0, 1]` which vanishes outside the windows and the
collar pieces.  Then there is `ε > 0` such that the bands along the germs with any smooth
positive profile `π ≤ μ + ε` of period `1` are pairwise disjoint embedded annuli. -/
theorem IsGated.exists_pos_forall_isBandFamily_germ (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {Φ : ℝ → Fin k → ℝ × ℝ → E3}
    (hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Φ q.1 i q.2)
    (hper : ∀ u i s a, Φ u i (s + 1, a) = Φ u i (s, a))
    (hwin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x a, -(1 / 16) ≤ x → x ≤ 17 / 16 → |a| ≤ 1 →
      Φ u (iW l) (tW l + cW l * x, a) = Ψ (iW l) (tW l + cW l * x, a))
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, Function.Injective (fderiv ℝ (Φ u i) (s, 0)))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s s', Φ u i (s, 0) = Φ u j (s', 0) →
      i = j ∧ ∃ m : ℤ, s' = s + m)
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x,
      (-(1 / 8) ≤ x ∧ x ≤ -(1 / 16)) ∨ (17 / 16 ≤ x ∧ x ≤ 9 / 8) →
      vertProj (Φ u (iW l) (tW l + cW l * x, 0)) = vertProj (σ l (x, 0)))
    (hcore : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) i s →
      Φ u i (s, 0) 0 ^ 2 + Φ u i (s, 0) 1 ^ 2 < (5 / 8) ^ 2)
    {μ : Fin k → ℝ → ℝ} (hμc : ∀ i, Continuous (μ i)) (hμper : ∀ i s, μ i (s + 1) = μ i s)
    (hμ01 : ∀ i s, 0 ≤ μ i s ∧ μ i s ≤ 1)
    (hμ0 : ∀ i s, ¬ InWindow iW tW cW (-(1 / 16)) (17 / 16) i s → μ i s = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ π : Fin k → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (π i)) →
      (∀ i s, π i (s + 1) = π i s) → (∀ i s, 0 < π i s) → (∀ i s, π i s ≤ μ i s + ε) →
      IsBandFamily 𝓘(ℝ, E3) fun i (p : ℝ × ℝ) => Φ u i (p.1, π i p.1 * p.2) := by
  have hc : ∀ l, cW l ≠ 0 := fun l => left_ne_zero_of_mul (hg.sign l).1.ne'
  obtain ⟨hΨ, -, hΨimm, hΨinj⟩ := isBandFamily_iff_fderiv.1 hg.band
  have hΦu : ∀ u i, ContDiff ℝ ∞ (Φ u i) := fun u i =>
    (hΦ i).comp (contDiff_const.prodMk contDiff_id)
  -- outside the windows and the collar pieces the thick part is the core
  have hzero : ∀ i s a, ¬ InWindow iW tW cW (-(1 / 16)) (17 / 16) i s → |a| ≤ μ i s → a = 0 :=
    fun i s a hs ha => by
      rw [hμ0 i s hs] at ha
      exact abs_nonpos_iff.1 ha
  have hone : ∀ i s a, |a| ≤ μ i s → |a| ≤ 1 := fun i s a ha => ha.trans (hμ01 i s).2
  refine exists_pos_forall_isBandFamily_profile (fun i => (hΦ i).contMDiff) hper hμc
    (fun i s => (hμ01 i s).1) hμper (fun u hu i s a ha => ?_)
    (fun u hu i j s a s' a' ha ha' heq => ?_)
    (fun u hu i s a _ => BoundarylessManifold.isInteriorPoint)
  · rw [mfderiv_eq_fderiv]
    by_cases hW : InWindow iW tW cW (-(1 / 16)) (17 / 16) i s
    · -- the germ is the gated family on a rectangle about the point
      have ha1 := hone i s a ha
      obtain ⟨l, m, x, rfl, hx, hx1, rfl⟩ := hW
      set S : Set (ℝ × ℝ) := uIcc (tW l + m + cW l * (-(1 / 16)))
        (tW l + m + cW l * (17 / 16)) ×ˢ Icc (-1 : ℝ) 1
      have hne : tW l + m + cW l * (-(1 / 16)) ≠ tW l + m + cW l * (17 / 16) := fun h =>
        hc l (by linarith)
      have hSu : UniqueDiffOn ℝ S :=
        (uniqueDiffOn_Icc (min_lt_max.2 hne)).prod (uniqueDiffOn_Icc (by norm_num))
      have hagree : ∀ y ∈ S, Φ u (iW l) y = Ψ (iW l) y := by
        rintro ⟨s', a'⟩ ⟨hs', ha'⟩
        have hx' := div_mem_Icc_of_mem_uIcc (hc l) (by norm_num) hs'
        refine hg.germ_apply_of_inWindow hper hwin hu
          ⟨l, m, (s' - (tW l + m)) / cW l, rfl, hx'.1, hx'.2, ?_⟩ (abs_le.2 ha')
        field_simp [hc l]
        ring
      have hmem : (tW l + cW l * x + m, a) ∈ S := by
        refine ⟨?_, abs_le.1 ha1⟩
        rw [show tW l + cW l * x + m = tW l + m + cW l * x by ring]
        rcases lt_or_gt_of_ne (hc l) with hneg | hpos
        · rw [uIcc_of_ge (by nlinarith)]
          constructor <;> nlinarith
        · rw [uIcc_of_le (by nlinarith)]
          constructor <;> nlinarith
      have e : fderiv ℝ (Φ u (iW l)) (tW l + cW l * x + m, a) =
          fderiv ℝ (Ψ (iW l)) (tW l + cW l * x + m, a) := by
        rw [← (((hΦu u (iW l)).differentiable (by simp)).differentiableAt).fderivWithin
            (hSu _ hmem),
          ← (((hΨ (iW l)).differentiable (by simp)).differentiableAt).fderivWithin (hSu _ hmem)]
        exact fderivWithin_congr (fun y hy => hagree y hy) (hagree _ hmem)
      rw [e]
      exact hΨimm (iW l) _ a ha1
    · rw [hzero i s a hW ha]
      exact himm u hu i s
  · by_cases hW : InWindow iW tW cW (-(1 / 16)) (17 / 16) i s
    · by_cases hW' : InWindow iW tW cW (-(1 / 16)) (17 / 16) j s'
      · rw [hg.germ_apply_of_inWindow hper hwin hu hW (hone i s a ha),
          hg.germ_apply_of_inWindow hper hwin hu hW' (hone j s' a' ha')] at heq
        exact hΨinj i j s a s' a' (hone i s a ha) (hone j s' a' ha') heq
      · exfalso
        have h1 := hg.sq_radius_ge hσ hW (hone i s a ha)
        have h2 := hσ.germ_sq_radius_lt hper htr hcore hu hW'
        rw [← hg.germ_apply_of_inWindow hper hwin hu hW (hone i s a ha), heq,
          hzero j s' a' hW' ha'] at h1
        linarith
    · by_cases hW' : InWindow iW tW cW (-(1 / 16)) (17 / 16) j s'
      · exfalso
        have h1 := hg.sq_radius_ge hσ hW' (hone j s' a' ha')
        have h2 := hσ.germ_sq_radius_lt hper htr hcore hu hW
        rw [← hg.germ_apply_of_inWindow hper hwin hu hW' (hone j s' a' ha'), ← heq,
          hzero i s a hW ha] at h1
        linarith
      · have h0 := hzero i s a hW ha
        have h0' := hzero j s' a' hW' ha'
        rw [h0, h0'] at heq
        obtain ⟨hij, hm⟩ := hinj u hu i j s s' heq
        exact ⟨hij, h0.trans h0'.symm, hm⟩

/-- The arena is open. -/
theorem isOpen_arena : IsOpen arena := by
  have h0 : Continuous fun p : E3 => p 0 ^ 2 + p 1 ^ 2 := by fun_prop
  have h2 : Continuous fun p : E3 => |p 2 - 1 / 2| := by fun_prop
  exact (isOpen_lt h0 continuous_const).inter (isOpen_lt h2 continuous_const)

/-- **The thin part of the bands along a family of germs stays in the arena.**  Let `Φ u` be a
jointly continuous family of maps of the strip of period `1` and `μ` a continuous thickness of
period `1`, such that for every `u` in `[0, 1]` the core points at which `μ` vanishes lie in the
arena.  Then so do the points of a uniform neighbourhood `|a| < δ` of these core points. -/
theorem exists_pos_forall_mem_arena {k : ℕ} {Φ : ℝ → Fin k → ℝ × ℝ → E3}
    (hΦ : ∀ i, Continuous fun q : ℝ × ℝ × ℝ => Φ q.1 i q.2)
    (hper : ∀ u i s a, Φ u i (s + 1, a) = Φ u i (s, a)) {μ : Fin k → ℝ → ℝ}
    (hμc : ∀ i, Continuous (μ i)) (hμper : ∀ i s, μ i (s + 1) = μ i s)
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, μ i s = 0 → Φ u i (s, 0) ∈ arena) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s a, μ i s = 0 → |a| < δ →
      Φ u i (s, a) ∈ arena := by
  have hK : ∀ i, IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ∩ {s | μ i s = 0})) := fun i =>
    isCompact_Icc.prod (isCompact_Icc.inter_right (isClosed_eq (hμc i) continuous_const))
  have hev : ∀ i, ∀ᶠ a in nhds (0 : ℝ),
      ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ∩ {s | μ i s = 0}), Φ y.1 i (y.2, a) ∈ arena := by
    intro i
    refine (hK i).eventually_forall_of_forall_eventually fun y hy => ?_
    have hm : Continuous fun z : ℝ × ℝ × ℝ => ((z.2.1, z.2.2, z.1) : ℝ × ℝ × ℝ) := by
      fun_prop
    have hc : Continuous fun z : ℝ × ℝ × ℝ => Φ z.2.1 i (z.2.2, z.1) := (hΦ i).comp hm
    exact hc.continuousAt.eventually (isOpen_arena.mem_nhds (h0 y.1 hy.1 i y.2 hy.2.2))
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 hev)
  refine ⟨δ, hδ, fun u hu i s a hs ha => ?_⟩
  have hZ : ∀ (m : ℤ) (s : ℝ), μ i (s + m) = μ i s := fun m s => by
    have h : Function.Periodic (μ i) 1 := hμper i
    simpa using h.int_mul m s
  have hfr : μ i (Int.fract s) = 0 := by
    rw [← hZ ⌊s⌋, Int.fract_add_floor]
    exact hs
  have := H (by rwa [Real.dist_eq, sub_zero]) i (u, Int.fract s)
    ⟨hu, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, hfr⟩
  rw [← Int.fract_add_floor s, apply_add_int_of_periodic (hper u i)]
  exact this

/-! ### Families of germs -/

/-- **Families of germs give families of gated families.**  Let `Ψ` be gated and let `Φ u`
be a jointly smooth family of maps of the strip, of period `1`, such that for every `u` in
`[0, 1]`:

* on the windows and the collar pieces `Φ u` is `Ψ`;
* the cores `s ↦ Φ u i (s, 0)` are embedded and pairwise disjoint, and `Φ u i` is an immersion
  at the points of the cores;
* the cores have the transit pieces of a gated family, lie in the arena outside the windows and
  over the disc of radius `5/8` outside the extended windows.

Then for all small `w > 0` there is a profile `π`, equal to `1` on the windows, to
`w + (1 - w) * gateBump x` on the collar and transit pieces, and to `w` elsewhere, such that
the bands `(s, t) ↦ Φ u i (s, π i s * t)` are gated, with the same window data, for every `u`
in `[0, 1]`.

Route: `Skein.exists_pos_forall_isBandFamily_profile` with the thickness
`μ = gateBump` of the strip parameter on the extended windows and `0` elsewhere (the extended
windows of one band are pairwise disjoint intervals of the parameter circle: their cores have
different projections); the thick part is the part of the strips and collar pieces of `Ψ`, at
radius at least `11/16`, and the cores elsewhere are at smaller radius; the bands stay in the
arena by compactness. -/
theorem IsGated.exists_profile_of_germ_family (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {Φ : ℝ → Fin k → ℝ × ℝ → E3}
    (hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Φ q.1 i q.2)
    (hper : ∀ u i s a, Φ u i (s + 1, a) = Φ u i (s, a))
    (hwin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x a, -(1 / 16) ≤ x → x ≤ 17 / 16 → |a| ≤ 1 →
      Φ u (iW l) (tW l + cW l * x, a) = Ψ (iW l) (tW l + cW l * x, a))
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, Function.Injective (fderiv ℝ (Φ u i) (s, 0)))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s s', Φ u i (s, 0) = Φ u j (s', 0) →
      i = j ∧ ∃ m : ℤ, s' = s + m)
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x,
      (-(1 / 8) ≤ x ∧ x ≤ -(1 / 16)) ∨ (17 / 16 ≤ x ∧ x ≤ 9 / 8) →
      vertProj (Φ u (iW l) (tW l + cW l * x, 0)) = vertProj (σ l (x, 0)))
    (harena : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW 0 1 i s → Φ u i (s, 0) ∈ arena)
    (hcore : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) i s →
      Φ u i (s, 0) 0 ^ 2 + Φ u i (s, 0) 1 ^ 2 < (5 / 8) ^ 2) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w' : ℝ, 0 < w' → w' ≤ w₀ → ∃ π : Fin k → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (π i)) ∧ (∀ i s, π i (s + 1) = π i s) ∧
      (∀ i s, w' ≤ π i s ∧ π i s ≤ 1) ∧
      (∀ l x, -(1 / 8) ≤ x → x ≤ 9 / 8 →
        π (iW l) (tW l + cW l * x) = w' + (1 - w') * gateBump x) ∧
      (∀ i s, ¬ InWindow iW tW cW (-(1 / 16)) (17 / 16) i s → π i s = w') ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        IsGated σ (fun i (p : ℝ × ℝ) => Φ u i (p.1, π i p.1 * p.2)) iW tW cW eW := by
  obtain ⟨μ, hμs, hμper, hμe, hμ0⟩ := hg.exists_windowFunction hθ hσ contDiff_gateBump
    (fun x hx => gateBump_eq_zero hx)
  have hZ : ∀ i (m : ℤ) (s : ℝ), μ i (s + m) = μ i s := fun i m s => by
    have h : Function.Periodic (μ i) 1 := hμper i
    simpa using h.int_mul m s
  have hμW : ∀ (l : Fin n) (m : ℤ) (x : ℝ), -(1 / 8) ≤ x → x ≤ 9 / 8 →
      μ (iW l) (tW l + cW l * x + m) = gateBump x := fun l m x hx hx1 => by
    rw [hZ, hμe l x hx hx1]
  have hμ01 : ∀ i s, 0 ≤ μ i s ∧ μ i s ≤ 1 := by
    intro i s
    by_cases hW : InWindow iW tW cW (-(1 / 16)) (17 / 16) i s
    · obtain ⟨l, m, x, rfl, hx, hx1, rfl⟩ := hW
      rw [hμW l m x (by linarith) (by linarith)]
      exact ⟨gateBump_nonneg x, gateBump_le_one x⟩
    · rw [hμ0 i s hW]
      exact ⟨le_rfl, zero_le_one⟩
  have hμ1 : ∀ i s, InWindow iW tW cW 0 1 i s → μ i s = 1 := by
    rintro i s ⟨l, m, x, rfl, hx, hx1, rfl⟩
    rw [hμW l m x (by linarith) (by linarith), gateBump_eq_one hx hx1]
  have hμc : ∀ i, Continuous (μ i) := fun i => (hμs i).continuous
  -- the bands are embedded: tubular neighbourhoods with the thickness `μ`
  obtain ⟨ε, hε, hband⟩ := hg.exists_pos_forall_isBandFamily_germ hσ hΦ hper hwin himm hinj htr
    hcore hμc hμper hμ01 hμ0
  -- the thin part of the bands stays in the arena
  obtain ⟨δ, hδ, hAR⟩ := exists_pos_forall_mem_arena (fun i => (hΦ i).continuous) hper hμc hμper
    (fun u hu i s hs => harena u hu i s fun hW => by
      rw [hμ1 i s hW] at hs
      exact one_ne_zero hs)
  refine ⟨min (min ε (δ / 2)) 1, lt_min (lt_min hε (half_pos hδ)) one_pos,
    fun w' hw' hw'le => ?_⟩
  have hw'ε : w' ≤ ε := hw'le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hw'δ : w' < δ :=
    (hw'le.trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hδ)
  have hw'1 : w' ≤ 1 := hw'le.trans (min_le_right _ _)
  set π : Fin k → ℝ → ℝ := fun i s => w' + (1 - w') * μ i s with hπ
  have hπs : ∀ i, ContDiff ℝ ∞ (π i) := fun i =>
    contDiff_const.add (contDiff_const.mul (hμs i))
  have hπper : ∀ i s, π i (s + 1) = π i s := fun i s => by
    simp only [hπ, hμper]
  have hπb : ∀ i s, w' ≤ π i s ∧ π i s ≤ 1 := fun i s => by
    have h1 := mul_nonneg (sub_nonneg.2 hw'1) (hμ01 i s).1
    have h2 := mul_nonneg (sub_nonneg.2 hw'1) (sub_nonneg.2 (hμ01 i s).2)
    simp only [hπ]
    constructor <;> nlinarith
  have hπpos : ∀ i s, 0 < π i s := fun i s => hw'.trans_le (hπb i s).1
  have hπabs : ∀ i s t, |t| ≤ 1 → |π i s * t| ≤ 1 := fun i s t ht => by
    rw [abs_mul, abs_of_pos (hπpos i s)]
    exact mul_le_one₀ (hπb i s).2 (abs_nonneg t) ht
  have hπW : ∀ l x, -(1 / 8) ≤ x → x ≤ 9 / 8 →
      π (iW l) (tW l + cW l * x) = w' + (1 - w') * gateBump x := fun l x hx hx1 => by
    simp only [hπ, hμe l x hx hx1]
  have hπ0 : ∀ i s, ¬ InWindow iW tW cW (-(1 / 16)) (17 / 16) i s → π i s = w' :=
    fun i s hs => by
      simp only [hπ, hμ0 i s hs, mul_zero, add_zero]
  have heabs : ∀ l t, |t| ≤ 1 → |eW l * t| ≤ 1 := fun l t ht => by
    rw [abs_mul, (hg.sign l).2, one_mul]
    exact ht
  refine ⟨π, hπs, hπper, hπb, hπW, hπ0, fun u hu => ?_⟩
  refine ⟨hband u hu π hπs hπper hπpos fun i s => ?_, hg.sign, fun l x t hx0 hx1 ht => ?_,
    fun l x hx => ?_, fun l x hx => ?_, fun i s t ht hs => ?_, fun i s hs => ?_⟩
  · have h1 := mul_nonneg hw'.le (hμ01 i s).1
    simp only [hπ]
    nlinarith
  · show Φ u (iW l) (tW l + cW l * x, π (iW l) (tW l + cW l * x) * (eW l * t)) = σ l (x, t)
    rw [hπW l x (by linarith) (by linarith), gateBump_eq_one hx0 hx1, mul_one,
      add_sub_cancel, one_mul,
      hwin u hu l x _ (by linarith) (by linarith) (heabs l t ht)]
    exact hg.window l x t hx0 hx1 ht
  · obtain ⟨π₀, hπ₀, hπ₀1, h⟩ := hg.collar l x hx
    have hxr : -(1 / 16) ≤ x ∧ x ≤ 17 / 16 := by
      rcases hx with hx | hx <;> constructor <;> linarith
    set p : ℝ := π (iW l) (tW l + cW l * x) with hp
    have hp0 : 0 < p := hπpos _ _
    have hp1 : p ≤ 1 := (hπb _ _).2
    refine ⟨π₀ * p, mul_pos hπ₀ hp0, mul_le_one₀ hπ₀1 hp0.le hp1, fun t ht => ?_⟩
    show Φ u (iW l) (tW l + cW l * x, p * (eW l * t)) = σ l (x, π₀ * p * t)
    have hpt : |p * t| ≤ 1 := hπabs _ _ t ht
    rw [show p * (eW l * t) = eW l * (p * t) by ring,
      hwin u hu l x _ hxr.1 hxr.2 (heabs l _ hpt), h (p * t) hpt, mul_assoc]
  · show vertProj (Φ u (iW l) (tW l + cW l * x, π (iW l) (tW l + cW l * x) * 0)) = _
    rw [mul_zero]
    exact htr u hu l x hx
  · show Φ u i (s, π i s * t) ∈ arena
    by_cases hW : InWindow iW tW cW (-(1 / 16)) (17 / 16) i s
    · rw [hg.germ_apply_of_inWindow hper hwin hu hW (hπabs i s t ht)]
      exact hg.inner i s _ (hπabs i s t ht) hs
    · rw [hπ0 i s hW]
      refine hAR u hu i s _ (hμ0 i s hW) ?_
      calc |w' * t| = w' * |t| := by rw [abs_mul, abs_of_pos hw']
        _ ≤ w' := mul_le_of_le_one_right hw'.le ht
        _ < δ := hw'δ
  · show Φ u i (s, π i s * 0) 0 ^ 2 + Φ u i (s, π i s * 0) 1 ^ 2 < (5 / 8) ^ 2
    rw [mul_zero]
    exact hcore u hu i s hs

/-- **The isotopy class along a family of germs.**  In the situation of
`Skein.RelKauffmanCylinder.IsGated.exists_profile_of_germ_family`, if the family of germs begins
at `Ψ`, then for all small `w'` the thin bands along the germs `Φ 1`, with the profile of that
theorem, are gated and their cut has the isotopy class of the cut of `Ψ`. -/
theorem IsGated.exists_cutClass_eq_of_germ_family (hθ : IsStdAngles θ w)
    (hσ : IsOuterStrips θ w σ) {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k}
    {tW cW eW : Fin n → ℝ} (hg : IsGated σ Ψ iW tW cW eW) {Φ : ℝ → Fin k → ℝ × ℝ → E3}
    (hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Φ q.1 i q.2)
    (hper : ∀ u i s a, Φ u i (s + 1, a) = Φ u i (s, a))
    (hwin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x a, -(1 / 16) ≤ x → x ≤ 17 / 16 → |a| ≤ 1 →
      Φ u (iW l) (tW l + cW l * x, a) = Ψ (iW l) (tW l + cW l * x, a))
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, Function.Injective (fderiv ℝ (Φ u i) (s, 0)))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s s', Φ u i (s, 0) = Φ u j (s', 0) →
      i = j ∧ ∃ m : ℤ, s' = s + m)
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x,
      (-(1 / 8) ≤ x ∧ x ≤ -(1 / 16)) ∨ (17 / 16 ≤ x ∧ x ≤ 9 / 8) →
      vertProj (Φ u (iW l) (tW l + cW l * x, 0)) = vertProj (σ l (x, 0)))
    (harena : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW 0 1 i s → Φ u i (s, 0) ∈ arena)
    (hcore : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) i s →
      Φ u i (s, 0) 0 ^ 2 + Φ u i (s, 0) 1 ^ 2 < (5 / 8) ^ 2)
    (h0 : ∀ i s a, |a| ≤ 1 → Φ 0 i (s, a) = Ψ i (s, a)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w' : ℝ, 0 < w' → w' ≤ w₀ → ∃ π : Fin k → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (π i)) ∧ (∀ i s, π i (s + 1) = π i s) ∧
      (∀ i s, w' ≤ π i s ∧ π i s ≤ 1) ∧
      (∀ l x, -(1 / 8) ≤ x → x ≤ 9 / 8 →
        π (iW l) (tW l + cW l * x) = w' + (1 - w') * gateBump x) ∧
      (∀ i s, ¬ InWindow iW tW cW (-(1 / 16)) (17 / 16) i s → π i s = w') ∧
      ∃ hg₁ : IsGated σ (fun i (p : ℝ × ℝ) => Φ 1 i (p.1, π i p.1 * p.2)) iW tW cW eW,
        hg.cutClass hσ = hg₁.cutClass hσ := by
  obtain ⟨w₀, hw₀, H⟩ := hg.exists_profile_of_germ_family hθ hσ hΦ hper hwin himm hinj htr
    harena hcore
  refine ⟨w₀, hw₀, fun w' hw' hw'le => ?_⟩
  obtain ⟨π, hπs, hπper, hπb, hπW, hπ0, hgu⟩ := H w' hw' hw'le
  refine ⟨π, hπs, hπper, hπb, hπW, hπ0, hgu 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
  have hπpos : ∀ i s, 0 < π i s := fun i s => hw'.trans_le (hπb i s).1
  have hπabs : ∀ i s t, |t| ≤ 1 → |π i s * t| ≤ 1 := fun i s t ht => by
    rw [abs_mul, abs_of_pos (hπpos i s)]
    exact mul_le_one₀ (hπb i s).2 (abs_nonneg t) ht
  have hπ1 : ∀ l x, 0 ≤ x → x ≤ 1 → π (iW l) (tW l + cW l * x) = 1 := fun l x hx hx1 => by
    rw [hπW l x (by linarith) (by linarith), gateBump_eq_one hx hx1]
    ring
  -- the thin bands along the germs form a smooth family of gated families
  have hfam : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Φ q.1 i (q.2.1, π i q.2.1 * q.2.2) :=
    fun i => by
      have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => π i q.2.1 :=
        (hπs i).comp (contDiff_fst.comp contDiff_snd)
      have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
          ((q.1, q.2.1, π i q.2.1 * q.2.2) : ℝ × ℝ × ℝ) := by fun_prop
      exact (hΦ i).comp h2
  have key := cutClass_eq_of_isGated_family hσ
    (Φ := fun u i (p : ℝ × ℝ) => Φ u i (p.1, π i p.1 * p.2)) hfam hgu
  -- at `u = 0` they are the bands of `Ψ` made thinner by the profile
  have e0 : (hg.profile hπs hπper hπpos (fun i s => (hπb i s).2) hπ1).cutClass hσ =
      (hgu 0 ⟨le_rfl, zero_le_one⟩).cutClass hσ := by
    refine IsGated.cutClass_congr hσ _ _ ?_
    congr 1
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, h0 i s _ (hπabs i s t ht)⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, (h0 i s _ (hπabs i s t ht)).symm⟩
  exact (hg.cutClass_profile hσ hπs hπper hπpos (fun i s => (hπb i s).2) hπ1).trans
    (e0.trans key)

end RelKauffmanCylinder

end Skein
