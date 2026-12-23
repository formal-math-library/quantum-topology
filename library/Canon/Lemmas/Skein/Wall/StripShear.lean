/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.PeriodicBump
import Canon.Lemmas.Skein.Wall.ReparamParam
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The shear of a strip

A band of a boundary tangle may be read in other parameters: the lengthwise variable `s` is
replaced by `D (s, t)`, a function of both variables of the strip which increases with `s`.  The
band sweeps out the same set, and its ends do not move when `D` fixes the two ends of the strip.
This file proves this for all bands at once, and then shifts the lengthwise variable of one band
near a parameter `s₀` by a prescribed small function `g` of the transverse variable:
`D (s, t) = s + P s * g t` for a window function `P` of period `1`.  The transversal at `s₀` of
the new parametrisation is the curve `t ↦ b (s₀ + g t, t)` of the old one.

## Main results

* `Skein.IsBandFamily.shear`, `Skein.IsTangleParam.shear`: a family of bands, respectively a
  parametrisation of a boundary tangle, read in sheared parameters.
* `Skein.KRel.exists_periodic_window`: window functions of period `1` and of width `δ` whose
  derivatives are bounded by a constant over `δ`.
* `Skein.KRel.exists_stripShear`: the shear of one band near a parameter.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### Shears of the plane -/

/-- The derivative along the first variable of a differentiable function of the plane is the
value of its differential at the first basis vector. -/
theorem deriv_comp_prodMk_left {D : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hD : DifferentiableAt ℝ D p) :
    deriv (fun s => D (s, p.2)) p.1 = fderiv ℝ D p (1, 0) := by
  have h1 : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h2 : HasFDerivAt D (fderiv ℝ D p) ((fun s : ℝ => (s, p.2)) p.1) := hD.hasFDerivAt
  exact (h2.comp_hasDerivAt p.1 h1).deriv

/-- The shear `q ↦ (D q, q.2)` of the plane has an injective differential at the points where
`D` increases along the first variable. -/
theorem injective_fderiv_shear {D : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hD : DifferentiableAt ℝ D p)
    (hpos : 0 < deriv (fun s => D (s, p.2)) p.1) :
    Injective (fderiv ℝ (fun q : ℝ × ℝ => (D q, q.2)) p) := by
  have hΦ : HasFDerivAt (fun q : ℝ × ℝ => (D q, q.2))
      ((fderiv ℝ D p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hD.hasFDerivAt.prodMk hasFDerivAt_snd
  rw [hΦ.fderiv]
  rw [deriv_comp_prodMk_left hD] at hpos
  intro x y hxy
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hxy
  have e1' : fderiv ℝ D p x = fderiv ℝ D p y := e1
  have e2' : x.2 = y.2 := e2
  have h3 : x - y = (x.1 - y.1) • ((1 : ℝ), (0 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp
    · simp [e2']
  have h4 : (x.1 - y.1) * fderiv ℝ D p (1, 0) = 0 := by
    have h5 := congrArg (fderiv ℝ D p) h3
    rw [map_sub, map_smul, e1', sub_self, smul_eq_mul] at h5
    exact h5.symm
  rcases mul_eq_zero.1 h4 with h | h
  · exact Prod.ext (sub_eq_zero.1 h) e2'
  · exact absurd h hpos.ne'

/-- A number between `δ` and `1 - δ` is at distance at least `δ` from every integer. -/
theorem le_abs_sub_intCast {δ x : ℝ} (h1 : δ ≤ x) (h2 : x ≤ 1 - δ) (z : ℤ) : δ ≤ |x - z| := by
  rcases le_or_gt z 0 with h | h
  · have hz : (z : ℝ) ≤ 0 := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  · have hz : (1 : ℝ) ≤ z := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)

/-! ### Bands in sheared parameters -/

section Sets

variable {N : Type*} {n m : ℕ}

/-- Annuli read in sheared parameters sweep out the same set, when the shears move by `1` as the
lengthwise variable moves by `1`. -/
theorem bandSet_shear (b : Fin n → ℝ × ℝ → N) {D : Fin n → ℝ × ℝ → ℝ}
    (hD : ∀ i, Continuous (D i)) (hper : ∀ i s t, D i (s + 1, t) = D i (s, t) + 1) :
    bandSet (fun i (p : ℝ × ℝ) => b i (D i p, p.2)) = bandSet b := by
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, D i (s, t), t, ht, rfl⟩
  · rintro ⟨i, u, t, ht, rfl⟩
    obtain ⟨s, rfl⟩ := surjective_of_apply_add_one (f := fun s => D i (s, t)) (ε := 1)
      ((hD i).comp (continuous_id.prodMk continuous_const)) (Or.inl rfl)
      (fun s => by simpa using hper i s t) u
    exact ⟨i, s, t, ht, rfl⟩

/-- Rectangles read in sheared parameters sweep out the same set, when the shears map the
rectangle into itself and fix its two ends. -/
theorem arcBandSet_shear (d : Fin m → ℝ × ℝ → N) {D : Fin m → ℝ × ℝ → ℝ}
    (hD : ∀ j, Continuous (D j))
    (hmem : ∀ j, ∀ p ∈ bandRect, ((D j p, p.2) : ℝ × ℝ) ∈ bandRect)
    (h0 : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, D j (0, t) = 0)
    (h1 : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, D j (1, t) = 1) :
    arcBandSet (fun j (p : ℝ × ℝ) => d j (D j p, p.2)) = arcBandSet d := by
  ext x
  simp only [arcBandSet, mem_iUnion]
  constructor
  · rintro ⟨j, p, hp, rfl⟩
    exact ⟨j, _, hmem j p hp, rfl⟩
  · rintro ⟨j, p, hp, rfl⟩
    have hcont : ContinuousOn (fun s => D j (s, p.2)) (Icc 0 1) :=
      ((hD j).comp (continuous_id.prodMk continuous_const)).continuousOn
    have hp1 : p.1 ∈ Icc (D j (0, p.2)) (D j (1, p.2)) := by
      rw [h0 j p.2 hp.2, h1 j p.2 hp.2]
      exact hp.1
    obtain ⟨s, hs, hsp⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont hp1
    have hsp' : D j (s, p.2) = p.1 := hsp
    refine ⟨j, (s, p.2), ⟨hs, hp.2⟩, ?_⟩
    show d j (D j (s, p.2), p.2) = d j p
    rw [hsp']

end Sets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- **A family of bands in sheared parameters.**  A family of bands whose lengthwise variables
are replaced by smooth functions of both variables of the strips, which move by `1` as the
lengthwise variable moves by `1` and increase with it on the strips, is a family of bands. -/
theorem _root_.Skein.IsBandFamily.shear {J : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily J b) {D : Fin n → ℝ × ℝ → ℝ} (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (hper : ∀ i s t, D i (s + 1, t) = D i (s, t) + 1)
    (hpos : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s, 0 < deriv (fun s' => D i (s', t)) s) :
    IsBandFamily J fun i (p : ℝ × ℝ) => b i (D i p, p.2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (D i p, p.2) := fun i =>
    (hD i).prodMk contDiff_snd
  refine ⟨fun i => (h1 i).comp (hΦ i).contMDiff, fun i s t => ?_, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' heq => ?_, fun i s t ht => h5 i _ t ht⟩
  · show b i (D i (s + 1, t), t) = b i (D i (s, t), t)
    rw [hper i s t, h2 i]
  · have hΦm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun p : ℝ × ℝ => (D i p, p.2)) (s, t) :=
      (hΦ i).contMDiff.mdifferentiableAt (by simp)
    have hbm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J (b i) (D i (s, t), t) :=
      (h1 i).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (s, t) hbm hΦm
    change Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (b i ∘ fun p : ℝ × ℝ => (D i p, p.2)) (s, t))
    rw [hcomp, mfderiv_eq_fderiv]
    exact (h3 i _ t ht).comp (injective_fderiv_shear ((hD i).differentiable (by simp) _)
      (hpos i t (abs_le.1 ht) s))
  · obtain ⟨rfl, rfl, k, hk⟩ := h4 i j _ t _ t' ht ht' heq
    have hmono : StrictMono fun s' => D i (s', t) :=
      strictMono_of_deriv_pos (hpos i t (abs_le.1 ht))
    have hk' := apply_add_intCast_of_apply_add_one (f := fun s' => D i (s', t)) (ε := 1)
      (fun s => by simpa using hper i s t) k s
    refine ⟨rfl, rfl, k, hmono.injective ?_⟩
    show D i (s', t) = D i (s + k, t)
    rw [hk]
    simpa using hk'.symm

variable {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- **A tangle param in sheared parameters.**  Let the lengthwise variables of the bands of a
parametrisation of a boundary tangle be replaced by smooth functions of both variables of the
strips which increase with the lengthwise variable on the strips, move by `1` as it moves by `1`
for the closed bands, and fix the two ends for the bands with ends.  The result is a
parametrisation of the same boundary tangle, with the same ends. -/
theorem _root_.Skein.IsTangleParam.shear {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hp : IsTangleParam I X c a) {Dc : Fin n → ℝ × ℝ → ℝ}
    {Da : Fin m → ℝ × ℝ → ℝ} (hDc : ∀ i, ContDiff ℝ ∞ (Dc i))
    (hper : ∀ i s t, Dc i (s + 1, t) = Dc i (s, t) + 1)
    (hcpos : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s, 0 < deriv (fun s' => Dc i (s', t)) s)
    (hDa : ∀ j, ContDiff ℝ ∞ (Da j)) (h0 : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, Da j (0, t) = 0)
    (h1 : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, Da j (1, t) = 1)
    (hapos : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s, 0 < deriv (fun s' => Da j (s', t)) s) :
    IsTangleParam I X (fun i p => c i (Dc i p, p.2)) (fun j p => a j (Da j p, p.2)) ∧
      bandSystemSet (fun i (p : ℝ × ℝ) => c i (Dc i p, p.2))
        (fun j (p : ℝ × ℝ) => a j (Da j p, p.2)) = bandSystemSet c a ∧
      ∀ {L : Type*} (σ : Fin m → Bool → L),
        bandEnds (fun j (p : ℝ × ℝ) => a j (Da j p, p.2)) σ = bandEnds a σ := by
  obtain ⟨⟨hc, hsm, hder, hinj, hbd, hdisj⟩, hends, hmono, hheight⟩ := hp
  -- the shears of the rectangles
  have hamono : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, StrictMono fun s => Da j (s, t) := fun j t ht =>
    strictMono_of_deriv_pos (hapos j t ht)
  have hmem : ∀ j, ∀ p ∈ bandRect, ((Da j p, p.2) : ℝ × ℝ) ∈ bandRect := by
    intro j p hp
    have e0 : Da j (0, p.2) ≤ Da j (p.1, p.2) := (hamono j p.2 hp.2).monotone hp.1.1
    have e1 : Da j (p.1, p.2) ≤ Da j (1, p.2) := (hamono j p.2 hp.2).monotone hp.1.2
    rw [h0 j p.2 hp.2] at e0
    rw [h1 j p.2 hp.2] at e1
    exact ⟨⟨e0, e1⟩, hp.2⟩
  have hΦ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (Da j p, p.2) := fun j =>
    (hDa j).prodMk contDiff_snd
  have hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      a j (Da j (t, s), s) = a j (t, s) := by
    rintro j t (rfl | rfl) s hs
    · rw [h0 j s hs]
    · rw [h1 j s hs]
  -- the sets
  have hcset : bandSet (fun i (p : ℝ × ℝ) => c i (Dc i p, p.2)) = bandSet c :=
    bandSet_shear c (fun i => (hDc i).continuous) hper
  have haset : arcBandSet (fun j (p : ℝ × ℝ) => a j (Da j p, p.2)) = arcBandSet a :=
    arcBandSet_shear a (fun j => (hDa j).continuous) hmem h0 h1
  have hset : bandSystemSet (fun i (p : ℝ × ℝ) => c i (Dc i p, p.2))
      (fun j (p : ℝ × ℝ) => a j (Da j p, p.2)) = bandSystemSet c a := by
    unfold bandSystemSet
    rw [hcset, haset]
  refine ⟨⟨⟨hc.shear hDc hper hcpos, fun j => ?_, fun j p hp => ?_,
    fun j j' p hp p' hp' e => ?_, fun j p hp => ?_, ?_⟩, fun j t ht s hs => ?_,
    fun j t ht => ?_, ?_⟩, hset, fun {L} σ => ?_⟩
  · exact (hsm j).comp (hΦ j).contMDiff.contMDiffOn (hmem j)
  · -- the chain rule
    have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (Da j q, q.2)) p :=
      (hΦ j).contMDiff.mdifferentiableAt (by simp)
    have hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect
        (Da j p, p.2) :=
      (hsm j).mdifferentiableOn (by simp) _ (hmem j p hp)
    have hu := TangleStack.uniqueMDiffOn_bandRect p hp
    change Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
      (a j ∘ fun q : ℝ × ℝ => (Da j q, q.2)) bandRect p)
    rw [mfderivWithin_comp p hg hA.mdifferentiableWithinAt (hmem j) hu,
      mfderivWithin_eq_mfderiv hu hA, mfderiv_eq_fderiv]
    exact (hder j _ (hmem j p hp)).comp (injective_fderiv_shear
      ((hDa j).differentiable (by simp) p) (hapos j p.2 hp.2 p.1))
  · obtain ⟨rfl, hpp⟩ := hinj j j' _ (hmem j p hp) _ (hmem j' p' hp') e
    obtain ⟨s, t⟩ := p
    obtain ⟨s', t'⟩ := p'
    obtain ⟨e1, rfl⟩ := Prod.mk.inj hpp
    have e2 : s = s' := (hamono j t hp.2).injective e1
    rw [e2]
    exact ⟨rfl, rfl⟩
  · rw [hbd j _ (hmem j p hp)]
    show Da j p = 0 ∨ Da j p = 1 ↔ p.1 = 0 ∨ p.1 = 1
    have hi := (hamono j p.2 hp.2).injective
    have e0 := h0 j p.2 hp.2
    have e1 := h1 j p.2 hp.2
    constructor
    · rintro (h | h)
      · exact Or.inl (hi (h.trans e0.symm))
      · exact Or.inr (hi (h.trans e1.symm))
    · rintro (h | h)
      · left
        have h' : Da j (p.1, p.2) = 0 := by rw [h]; exact e0
        exact h'
      · right
        have h' : Da j (p.1, p.2) = 1 := by rw [h]; exact e1
        exact h'
  · rw [hcset, haset]
    exact hdisj
  · have e1 := hend j t ht s hs
    have e0 := hend j t ht 0 ⟨by norm_num, by norm_num⟩
    show (a j (Da j (t, s), s)).1 ∈ X ∧ (a j (Da j (t, s), s)).1 = (a j (Da j (t, 0), 0)).1
    rw [e1, e0]
    exact hends j t ht s hs
  · refine (hmono j t ht).congr fun s hs => ?_
    show (a j (t, s)).2 = (a j (Da j (t, s), s)).2
    rw [hend j t ht s hs]
  · rw [hset]
    exact hheight
  · funext l
    ext x
    constructor
    · rintro ⟨j, s, hs, h⟩
      have h' : (σ j false = l ∧ a j (Da j (0, s), s) = x) ∨
          (σ j true = l ∧ a j (Da j (1, s), s) = x) := h
      rw [hend j 0 (by simp) s hs, hend j 1 (by simp) s hs] at h'
      exact ⟨j, s, hs, h'⟩
    · rintro ⟨j, s, hs, h⟩
      have h' : (σ j false = l ∧ a j (Da j (0, s), s) = x) ∨
          (σ j true = l ∧ a j (Da j (1, s), s) = x) := by
        rw [hend j 0 (by simp) s hs, hend j 1 (by simp) s hs]
        exact h
      exact ⟨j, s, hs, h'⟩

/-! ### Window functions of period `1` -/

/-- **Window functions.**  There is a constant `M > 0` such that for every `s₀` and every
`0 < δ < 1 / 2` there is a smooth function of period `1` which is `1` at distance at most
`δ / 2` from `s₀`, vanishes with its derivative at the points at distance at least `δ` from all
the points `s₀ + z`, `z` an integer, and whose derivative is bounded by `M / δ`. -/
theorem exists_periodic_window : ∃ M : ℝ, 0 < M ∧ ∀ (s₀ : ℝ) {δ : ℝ}, 0 < δ → δ < 1 / 2 →
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ (∀ s, P (s + 1) = P s) ∧
      (∀ s, |s - s₀| ≤ δ / 2 → P s = 1) ∧ (∀ s, (∀ z : ℤ, δ ≤ |s - s₀ - z|) → P s = 0) ∧
      (∀ s, |deriv P s| ≤ M / δ) ∧ ∀ s, (∀ z : ℤ, δ ≤ |s - s₀ - z|) → deriv P s = 0 := by
  -- the profile
  let ζ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hζ : ContDiff ℝ ∞ ζ := ζ.contDiff
  have hζ1 : ∀ y : ℝ, |y| ≤ 1 / 2 → ζ y = 1 := fun y hy =>
    ζ.one_of_mem_closedBall (Metric.mem_closedBall.2 (by rw [Real.dist_eq, sub_zero]; exact hy))
  have hζ0 : ∀ y : ℝ, 3 / 4 ≤ |y| → ζ y = 0 := fun y hy =>
    ζ.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hy)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y, ‖deriv ζ y‖ ≤ M :=
    (hζ.continuous_deriv (by simp)).bounded_above_of_compact_support ζ.hasCompactSupport.deriv
  have hM' : ∀ y, |deriv ζ y| ≤ max M 1 := fun y =>
    ((Real.norm_eq_abs _).symm.le.trans (hM y)).trans (le_max_left _ _)
  refine ⟨max M 1, lt_max_of_lt_right one_pos, fun s₀ δ hδ hδ2 => ?_⟩
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨b, hb, hbper, hbw, hb0⟩ := PeriodicBump.exists_contDiff_periodic_bump hζ
    (r := 3 / 4) (by norm_num) hζ0 (2 * Real.pi * s₀) (l := 2 * Real.pi * δ) (by positivity)
    (by nlinarith [Real.pi_pos])
  -- the window function and its values in the windows
  have hwin : ∀ (z : ℤ) (s : ℝ), |s - s₀ - z| ≤ δ →
      b (2 * Real.pi * s) = ζ ((s - s₀ - z) / δ) := by
    intro z s hs
    have e1 : 2 * Real.pi * s =
        2 * Real.pi * s₀ + 2 * Real.pi * (s - s₀ - z) + z * (2 * Real.pi) := by ring
    have e2 : |2 * Real.pi * (s - s₀ - z)| ≤ 2 * Real.pi * δ := by
      rw [abs_mul, abs_of_pos hπ]
      exact mul_le_mul_of_nonneg_left hs hπ.le
    rw [e1, hbper.int_mul z, hbw _ e2, mul_div_mul_left _ _ hπ.ne']
  have hP0 : ∀ s, (∀ z : ℤ, δ ≤ |s - s₀ - z|) → b (2 * Real.pi * s) = 0 := by
    intro s hs
    refine hb0 _ fun z => ?_
    have e1 : 2 * Real.pi * s - 2 * Real.pi * s₀ - z * (2 * Real.pi) =
        2 * Real.pi * (s - s₀ - z) := by ring
    rw [e1, abs_mul, abs_of_pos hπ]
    exact mul_le_mul_of_nonneg_left (hs z) hπ.le
  have hcases : ∀ s, (∃ z : ℤ, |s - s₀ - z| < δ) ∨ ∀ z : ℤ, δ ≤ |s - s₀ - z| := by
    intro s
    by_cases h : ∃ z : ℤ, |s - s₀ - z| < δ
    · exact Or.inl h
    · exact Or.inr fun z => not_lt.1 fun hz => h ⟨z, hz⟩
  have hnonneg : ∀ s, 0 ≤ b (2 * Real.pi * s) := by
    intro s
    rcases hcases s with ⟨z, hz⟩ | h
    · rw [hwin z s hz.le]
      exact ζ.nonneg
    · rw [hP0 s h]
  have hderiv0 : ∀ s, (∀ z : ℤ, δ ≤ |s - s₀ - z|) →
      deriv (fun s => b (2 * Real.pi * s)) s = 0 := by
    intro s h
    have hmin : IsLocalMin (fun s => b (2 * Real.pi * s)) s :=
      Filter.Eventually.of_forall fun s' => by
        show b (2 * Real.pi * s) ≤ b (2 * Real.pi * s')
        rw [hP0 s h]
        exact hnonneg s'
    exact hmin.deriv_eq_zero
  refine ⟨fun s => b (2 * Real.pi * s), hb.comp (contDiff_const.mul contDiff_id), fun s => ?_,
    fun s hs => ?_, hP0, fun s => ?_, hderiv0⟩
  · show b (2 * Real.pi * (s + 1)) = b (2 * Real.pi * s)
    rw [show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring]
    exact hbper _
  · have e1 : |s - s₀ - ((0 : ℤ) : ℝ)| ≤ δ := by
      rw [Int.cast_zero, sub_zero]
      linarith
    show b (2 * Real.pi * s) = 1
    rw [hwin 0 s e1, Int.cast_zero, sub_zero]
    refine hζ1 _ ?_
    rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
    linarith
  · rcases hcases s with ⟨z, hz⟩ | h
    · have hev : (fun s => b (2 * Real.pi * s)) =ᶠ[𝓝 s] fun s' => ζ ((s' - s₀ - z) / δ) := by
        have hopen : IsOpen {s' : ℝ | |s' - s₀ - z| < δ} :=
          isOpen_lt (by fun_prop) continuous_const
        filter_upwards [hopen.mem_nhds hz] with s' hs'
        exact hwin z s' (le_of_lt hs')
      have hd : HasDerivAt (fun s' : ℝ => ζ ((s' - s₀ - z) / δ))
          (deriv ζ ((s - s₀ - z) / δ) * (1 / δ)) s := by
        have h1 : HasDerivAt (fun s' : ℝ => (s' - s₀ - z) / δ) (1 / δ) s :=
          (((hasDerivAt_id' s).sub_const s₀).sub_const (z : ℝ)).div_const δ
        exact ((hζ.differentiable (by simp) _).hasDerivAt).comp s h1
      rw [hev.deriv_eq, hd.deriv, abs_mul, abs_of_pos (one_div_pos.2 hδ), mul_one_div]
      exact div_le_div_of_nonneg_right (hM' _) hδ.le
    · rw [hderiv0 s h, abs_zero]
      exact div_nonneg (le_max_of_le_right zero_le_one) hδ.le

/-! ### The shear of one band -/

/-- **Shear of a strip.**  There is a constant `κ > 0` such that, in a parametrisation of a
boundary tangle, the lengthwise variable of one band may be shifted near the parameter `s₀` by
a smooth function `g` of the transverse variable with `|g| < κ δ` on `[-1, 1]`: there is a
parametrisation of the same tangle, with the same ends, which is `(s, t) ↦ b (D (s, t), t)` on
this band, where `D (s, t) = s + g t` for `|s - s₀| ≤ δ / 2`, `D (s, t) = s` outside the window
`|s - s₀| < δ` (modulo `1`), `D` maps the window into itself and is smooth and strictly
increasing in `s`; the other bands are not changed. -/
theorem exists_stripShear : ∃ κ : ℝ, 0 < κ ∧ ∀ {X : Set S} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (_ : IsTangleParam I X c a)
    (k : Fin n ⊕ Fin m) {s₀ δ : ℝ} (_ : 0 < δ) (_ : δ < 1 / 2)
    (_ : Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k)) {g : ℝ → ℝ}
    (_ : ContDiff ℝ ∞ g) (_ : ∀ t ∈ Icc (-1 : ℝ) 1, |g t| < κ * δ),
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ) (D : ℝ × ℝ → ℝ),
      IsTangleParam I X c' a' ∧ bandSystemSet c' a' = bandSystemSet c a ∧
      (∀ σ : Fin m → Bool → ℤˣ, bandEnds a' σ = bandEnds a σ) ∧
      (∀ k' : Fin n ⊕ Fin m, k' ≠ k → Sum.elim c' a' k' = Sum.elim c a k') ∧
      (∀ s, ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c' a' k (s, t) = Sum.elim c a k (D (s, t), t)) ∧
      (∀ s, ∀ t ∈ Icc (-1 : ℝ) 1, |s - s₀| ≤ δ / 2 → D (s, t) = s + g t) ∧
      (∀ s, ∀ t ∈ Icc (-1 : ℝ) 1, (∀ z : ℤ, δ ≤ |s - s₀ - z|) → D (s, t) = s) ∧
      (∀ s, ∀ t ∈ Icc (-1 : ℝ) 1, |s - s₀| < δ → |D (s, t) - s₀| < δ) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ContDiff ℝ ∞ (fun s => D (s, t)) ∧
        ∀ s, 0 < deriv (fun s' => D (s', t)) s := by
  obtain ⟨M, hM0, hwin⟩ := exists_periodic_window
  refine ⟨1 / M, one_div_pos.2 hM0, ?_⟩
  intro X n m c a hp k s₀ δ hδ hδ2 hIcc g hg hgκ
  obtain ⟨P, hP, hPper, hP1, hP0, hP', -⟩ := hwin s₀ hδ hδ2
  -- the ends of a band with ends are outside the windows
  have harc : ∀ j : Fin m, Sum.inr j = k → ∀ z : ℤ, δ ≤ |0 - s₀ - z| ∧ δ ≤ |1 - s₀ - z| := by
    rintro j rfl z
    rw [coreDom_inr, interior_Icc] at hIcc
    have e0 : 0 < s₀ - δ := (hIcc (left_mem_Icc.2 (by linarith))).1
    have e1 : s₀ + δ < 1 := (hIcc (right_mem_Icc.2 (by linarith))).2
    constructor
    · have h := le_abs_sub_intCast (δ := δ) (x := 1 - s₀) (by linarith) (by linarith) (z + 1)
      rwa [show 1 - s₀ - ((z + 1 : ℤ) : ℝ) = 0 - s₀ - z by push_cast; ring] at h
    · exact le_abs_sub_intCast (by linarith) (by linarith) z
  -- the shear
  let D : ℝ × ℝ → ℝ := fun p => p.1 + P p.1 * g p.2
  have hD : ContDiff ℝ ∞ D :=
    contDiff_fst.add ((hP.comp contDiff_fst).mul (hg.comp contDiff_snd))
  have hDper : ∀ s t, D (s + 1, t) = D (s, t) + 1 := fun s t => by
    show s + 1 + P (s + 1) * g t = s + P s * g t + 1
    rw [hPper s]
    ring
  have hDpos : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s, 0 < deriv (fun s' => D (s', t)) s := by
    intro t ht s
    have hd : HasDerivAt (fun s' => D (s', t)) (1 + deriv P s * g t) s :=
      (hasDerivAt_id' s).add (((hP.differentiable (by simp) s).hasDerivAt).mul_const (g t))
    rw [hd.deriv]
    have h1 : |deriv P s * g t| < 1 := by
      rw [abs_mul]
      calc |deriv P s| * |g t| ≤ M / δ * |g t| :=
            mul_le_mul_of_nonneg_right (hP' s) (abs_nonneg _)
        _ < M / δ * (1 / M * δ) := mul_lt_mul_of_pos_left (hgκ t ht) (div_pos hM0 hδ)
        _ = 1 := by field_simp
    linarith [(abs_lt.1 h1).1]
  have hDmono : ∀ t ∈ Icc (-1 : ℝ) 1, StrictMono fun s => D (s, t) := fun t ht =>
    strictMono_of_deriv_pos (hDpos t ht)
  have hDout : ∀ s t, (∀ z : ℤ, δ ≤ |s - s₀ - z|) → D (s, t) = s := fun s t hs => by
    show s + P s * g t = s
    rw [hP0 s hs]
    ring
  have hDin : ∀ s t, |s - s₀| ≤ δ / 2 → D (s, t) = s + g t := fun s t hs => by
    show s + P s * g t = s + g t
    rw [hP1 s hs]
    ring
  have hDwin : ∀ s, ∀ t ∈ Icc (-1 : ℝ) 1, |s - s₀| < δ → |D (s, t) - s₀| < δ := by
    intro s t ht hs
    obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
    have e1 : D (s₀ - δ, t) = s₀ - δ := hDout _ t fun z => by
      have h := le_abs_sub_intCast (δ := δ) (x := 1 - δ) (by linarith) le_rfl (z + 1)
      rwa [show 1 - δ - ((z + 1 : ℤ) : ℝ) = s₀ - δ - s₀ - z by push_cast; ring] at h
    have e2 : D (s₀ + δ, t) = s₀ + δ := hDout _ t fun z => by
      have h := le_abs_sub_intCast (δ := δ) (x := δ) le_rfl (by linarith) z
      rwa [show δ - (z : ℝ) = s₀ + δ - s₀ - z by ring] at h
    have e3 : D (s₀ - δ, t) < D (s, t) := hDmono t ht (by linarith)
    have e4 : D (s, t) < D (s₀ + δ, t) := hDmono t ht (by linarith)
    rw [e1] at e3
    rw [e2] at e4
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  -- the shears of all bands: the identity except for the band `k`
  have hfst : ∀ (t : ℝ) (s : ℝ), 0 < deriv (fun s' : ℝ => (Prod.fst (s', t) : ℝ)) s :=
    fun t s => by simp
  let Dc : Fin n → ℝ × ℝ → ℝ := fun i => if Sum.inl i = k then D else Prod.fst
  let Da : Fin m → ℝ × ℝ → ℝ := fun j => if Sum.inr j = k then D else Prod.fst
  have hDc : ∀ i, Dc i = D ∨ Dc i = Prod.fst := fun i => by
    by_cases h : Sum.inl i = k
    · exact Or.inl (if_pos h)
    · exact Or.inr (if_neg h)
  have hDa : ∀ j, (Sum.inr j = k ∧ Da j = D) ∨ Da j = Prod.fst := fun j => by
    by_cases h : Sum.inr j = k
    · exact Or.inl ⟨h, if_pos h⟩
    · exact Or.inr (if_neg h)
  obtain ⟨hparam, hset, hends⟩ := hp.shear (Dc := Dc) (Da := Da)
    (fun i => by rcases hDc i with h | h <;> rw [h] <;> first | exact hD | exact contDiff_fst)
    (fun i s t => by
      rcases hDc i with h | h <;> rw [h]
      exact hDper s t)
    (fun i t ht s => by
      rcases hDc i with h | h <;> rw [h]
      · exact hDpos t ht s
      · exact hfst t s)
    (fun j => by
      rcases hDa j with ⟨-, h⟩ | h <;> rw [h] <;> first | exact hD | exact contDiff_fst)
    (fun j t _ => by
      rcases hDa j with ⟨hk, h⟩ | h <;> rw [h]
      exact hDout 0 t fun z => (harc j hk z).1)
    (fun j t _ => by
      rcases hDa j with ⟨hk, h⟩ | h <;> rw [h]
      exact hDout 1 t fun z => (harc j hk z).2)
    (fun j t ht s => by
      rcases hDa j with ⟨-, h⟩ | h <;> rw [h]
      · exact hDpos t ht s
      · exact hfst t s)
  refine ⟨fun i p => c i (Dc i p, p.2), fun j p => a j (Da j p, p.2), D, hparam, hset,
    fun σ => hends σ, ?_, ?_, fun s t _ => hDin s t, fun s t _ => hDout s t, hDwin,
    fun t ht => ⟨hD.comp (contDiff_id.prodMk contDiff_const), hDpos t ht⟩⟩
  · rintro (i | j) hk
    · have h : Dc i = Prod.fst := if_neg hk
      funext p
      show c i (Dc i p, p.2) = c i p
      rw [h]
    · have h : Da j = Prod.fst := if_neg hk
      funext p
      show a j (Da j p, p.2) = a j p
      rw [h]
  · have key : ∀ k' : Fin n ⊕ Fin m, k' = k → ∀ s t : ℝ,
        Sum.elim (fun i (p : ℝ × ℝ) => c i (Dc i p, p.2))
          (fun j (p : ℝ × ℝ) => a j (Da j p, p.2)) k' (s, t) =
        Sum.elim c a k' (D (s, t), t) := by
      rintro (i | j) hk s t
      · have h : Dc i = D := if_pos hk
        show c i (Dc i (s, t), t) = c i (D (s, t), t)
        rw [h]
      · have h : Da j = D := if_pos hk
        show a j (Da j (s, t), t) = a j (D (s, t), t)
        rw [h]
    exact fun s t _ => key k rfl s t

end Skein.KRel
