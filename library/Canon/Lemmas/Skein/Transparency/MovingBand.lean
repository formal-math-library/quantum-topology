/-
A band moving among fixed bands: hits, transversality and changes of the time.
-/
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.Transparency.GermThread

/-!
# A band moving among fixed bands

Among the bands `b i` the band of index `i₀` moves, as `F u` at the time `u ∈ [0, 1]`.  Its core
may hit the fixed cores, finitely often and transversally.  This file records these data
(`Skein.IsBandMove`), shows that between hits the bands are band germs, and that the data
pass to a piece of the time interval.

## Main results

* `Skein.IsBandMove.isBandGerm_update`: at a time without a hit the bands are band germs.
* `Skein.IsBandMove.germThread_eq_of_card_eq_zero`: without hits the threading along the germs is constant.
* `Skein.IsBandMove.restrict`: the move on a piece of the time interval.
-/

open Set Function Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {R : Type*} [CommRing R] {n : ℕ}

/-- The moving core, as a map of the time and the parameter of the core. -/
def coreMap (F : ℝ → ℝ × ℝ → M) (q : ℝ × ℝ) : M :=
  F q.1 (q.2, 0)

omit [IsManifold I ∞ M] [T2Space M] in
/-- The moving core of a smooth family is smooth. -/
theorem contMDiff_coreMap {F : ℝ → ℝ × ℝ → M}
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 p.2) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (coreMap F) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, ((q.2, 0) : ℝ × ℝ)) := by fun_prop
  exact hF.comp (contMDiff_iff_contDiff.2 h)

/-- The moving core hits the core `c` transversally at the time and parameter `q`, the parameter
of `c` being `r`: the two differentials together span the tangent space. -/
def IsTransverseHit (I : ModelWithCorners ℝ E H) (F : ℝ → ℝ × ℝ → M) (c : ℝ × ℝ → M)
    (q : ℝ × ℝ) (r : ℝ) : Prop :=
  ∀ v : E, ∃ (a : ℝ × ℝ) (d : ℝ),
    (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (coreMap F) q a) +
      (show E from mfderiv 𝓘(ℝ, ℝ) I (fun x : ℝ => c (x, 0)) r d) = v

/-- The band `i₀` of the family `b` moves as `F u`, `u ∈ [0, 1]`: each `F u` is the germ of a
band, at both ends all the bands are band germs, the moving core hits the fixed cores only those
of indices satisfying `Q`, transversally, and `S` is the set of the hits, one parameter in
`[0, 1)` for each. -/
structure IsBandMove (I : ModelWithCorners ℝ E H) (b : Fin n → ℝ × ℝ → M) (i₀ : Fin n)
    (F : ℝ → ℝ × ℝ → M) (Q : Fin n → Prop) (S : Finset (ℝ × ℝ)) : Prop where
  /-- The motion is smooth. -/
  smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 p.2
  /-- The moving band has period `1`. -/
  periodic : ∀ u s t, F u (s + 1, t) = F u (s, t)
  /-- The moving band is the germ of a band at every time. -/
  germ : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I fun _ : Fin 1 => F u
  /-- The bands at the start. -/
  start : IsBandGerm I (update b i₀ (F 0))
  /-- The bands at the end. -/
  stop : IsBandGerm I (update b i₀ (F 1))
  /-- The set of the hits. -/
  mem_iff : ∀ p : ℝ × ℝ, p ∈ S ↔ p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Ico (0 : ℝ) 1 ∧
    ∃ i, i ≠ i₀ ∧ ∃ r, coreMap F p = b i (r, 0)
  /-- Only allowed cores are hit. -/
  allowed : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s i r, i ≠ i₀ → coreMap F (u, s) = b i (r, 0) → Q i
  /-- The hits are transversal. -/
  transverse : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico (0 : ℝ) 1, ∀ i r, i ≠ i₀ →
    coreMap F (u, s) = b i (r, 0) → IsTransverseHit I F (b i) (u, s) r

variable {b : Fin n → ℝ × ℝ → M} {i₀ : Fin n} {F : ℝ → ℝ × ℝ → M} {Q : Fin n → Prop}
  {S : Finset (ℝ × ℝ)}

omit [IsManifold I ∞ M] [T2Space M] in
/-- At a time without a hit the moving band and the fixed bands are band germs. -/
theorem IsBandMove.isBandGerm_update (h : IsBandMove I b i₀ F Q S) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hnot : ∀ p ∈ S, p.1 ≠ u) : IsBandGerm I (update b i₀ (F u)) := by
  have hfix : ∀ {i : Fin n}, i ≠ i₀ → ∀ v : ℝ × ℝ → M, update b i₀ v i = b i :=
    fun hi v => update_of_ne hi v b
  have hno : ∀ s i r, i ≠ i₀ → F u (s, 0) ≠ b i (r, 0) := by
    intro s i r hi heq
    refine hnot (u, Int.fract s) ((h.mem_iff _).2 ⟨hu, ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩,
      i, hi, r, ?_⟩) rfl
    show F u (Int.fract s, 0) = b i (r, 0)
    have e := apply_add_int_of_periodic (h.periodic u) ⌊s⌋ (Int.fract s) 0
    rw [Int.fract_add_floor] at e
    rw [← e, heq]
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s => ?_, fun i j s s' heq => ?_, fun i s => ?_⟩
  · rcases eq_or_ne i i₀ with rfl | hi
    · rw [update_self]
      exact (h.germ u hu).1 0
    · rw [hfix hi]
      simpa [hfix hi] using h.start.1 i
  · rcases eq_or_ne i i₀ with rfl | hi
    · rw [update_self]
      exact h.periodic u s t
    · rw [hfix hi]
      simpa [hfix hi] using h.start.2.1 i s t
  · rcases eq_or_ne i i₀ with rfl | hi
    · rw [update_self]
      exact (h.germ u hu).2.2.1 0 s
    · rw [hfix hi]
      have := h.start.2.2.1 i s
      rwa [hfix hi] at this
  · rcases eq_or_ne i i₀ with rfl | hi
    · rcases eq_or_ne j i with rfl | hj
      · rw [update_self] at heq
        exact ⟨rfl, ((h.germ u hu).2.2.2.1 0 0 s s' heq).2⟩
      · rw [update_self, hfix hj] at heq
        exact absurd heq (hno s j s' hj)
    · rcases eq_or_ne j i₀ with rfl | hj
      · rw [update_self, hfix hi] at heq
        exact absurd heq.symm (hno s' i s hi)
      · rw [hfix hi, hfix hj] at heq
        exact h.start.2.2.2.1 i j s s' (by rw [hfix hi, hfix hj]; exact heq)
  · rcases eq_or_ne i i₀ with rfl | hi
    · rw [update_self]
      exact (h.germ u hu).2.2.2.2 0 s
    · rw [hfix hi]
      simpa [hfix hi] using h.start.2.2.2.2 i s

omit [IsManifold I ∞ M] [T2Space M] in
/-- No hit happens at the two ends of the time interval. -/
theorem IsBandMove.fst_mem_Ioo (h : IsBandMove I b i₀ F Q S) {p : ℝ × ℝ} (hp : p ∈ S) :
    p.1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hu, -, i, hi, r, heq⟩ := (h.mem_iff p).1 hp
  have key : ∀ v, p.1 = v → ¬ IsBandGerm I (update b i₀ (F v)) := by
    intro v hv hg
    have := hg.2.2.2.1 i₀ i p.2 r (by
      rw [update_self, update_of_ne hi, ← hv]
      exact heq)
    exact hi this.1.symm
  refine ⟨hu.1.lt_of_ne fun e => key 0 e.symm h.start, hu.2.lt_of_ne fun e => key 1 e h.stop⟩

/-- Without hits the threading along the germs is the same at the two ends. -/
theorem IsBandMove.germThread_eq_of_card_eq_zero (h : IsBandMove I b i₀ F Q S) (hS : S.card = 0)
    (o : Manifold.Orientation I M) (A : Rˣ) (P : Fin n → R[X]) :
    germThread o A P (update b i₀ (F 0)) = germThread o A P (update b i₀ (F 1)) := by
  rw [Finset.card_eq_zero] at hS
  refine germThread_eq_of_family o A (Φ := fun u => update b i₀ (F u)) (fun i => ?_)
    (fun u hu => h.isBandGerm_update hu (by simp [hS])) P
  rcases eq_or_ne i i₀ with rfl | hi
  · simpa using h.smooth
  · have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i) := by simpa [update_of_ne hi] using h.start.1 i
    have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p : ℝ × ℝ × ℝ => p.2) :=
      contMDiff_iff_contDiff.2 contDiff_snd
    simp only [update_of_ne hi]
    exact hb.comp hsnd

omit [IsManifold I ∞ M] [T2Space M] in
/-- Transversality is kept by a change of time and parameter with surjective differential. -/
theorem IsTransverseHit.comp {G : ℝ → ℝ × ℝ → M} {c : ℝ × ℝ → M} {Ψ : ℝ × ℝ → ℝ × ℝ}
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 p.2) {q : ℝ × ℝ} {r : ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hΨ : HasFDerivAt Ψ L q) (hL : Surjective L)
    (hG : coreMap G = coreMap F ∘ Ψ) (h : IsTransverseHit I F c (Ψ q) r) :
    IsTransverseHit I G c q r := by
  intro v
  obtain ⟨a, d, had⟩ := h v
  obtain ⟨a', rfl⟩ := hL a
  refine ⟨a', d, ?_⟩
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (coreMap F) (Ψ q) :=
    (contMDiff_coreMap hF).mdifferentiableAt (by simp)
  have e := mfderiv_comp q hd hΨ.differentiableAt.mdifferentiableAt
  rw [← hG, mfderiv_eq_fderiv, hΨ.fderiv] at e
  rw [e]
  exact had

omit [IsManifold I ∞ M] [T2Space M] in
/-- **A piece of a move.**  On a piece `[a, c]` of the time interval, with no hit at its ends, the
move run through linearly is a move, and its hits correspond to the hits in the piece. -/
theorem IsBandMove.restrict (h : IsBandMove I b i₀ F Q S) {a c : ℝ} (hac : a < c) (ha : 0 ≤ a)
    (hc : c ≤ 1) (hna : ∀ p ∈ S, p.1 ≠ a) (hnc : ∀ p ∈ S, p.1 ≠ c) :
    IsBandMove I b i₀ (fun u => F (a + (c - a) * u)) Q
      ((S.filter fun p => p.1 ∈ Icc a c).image fun p => ((p.1 - a) / (c - a), p.2)) := by
  have hpos : 0 < c - a := sub_pos.2 hac
  have hmaps : ∀ u ∈ Icc (0 : ℝ) 1, a + (c - a) * u ∈ Icc a c := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have h01 : ∀ u ∈ Icc a c, u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨ha.trans hu.1, hu.2.trans hc⟩
  refine ⟨?_, fun u => h.periodic _, fun u hu => h.germ _ (h01 _ (hmaps u hu)), ?_, ?_,
    fun p => ?_, fun u hu s i r hi heq => h.allowed _ (h01 _ (hmaps u hu)) s i r hi heq,
    fun u hu s hs i r hi heq => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (a + (c - a) * p.1, p.2) := by fun_prop
    exact h.smooth.comp (contMDiff_iff_contDiff.2 h1)
  · simpa using h.isBandGerm_update (h01 a ⟨le_rfl, hac.le⟩) hna
  · simpa using h.isBandGerm_update (h01 c ⟨hac.le, le_rfl⟩) hnc
  · simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨q, ⟨hq, hqI⟩, rfl⟩
      obtain ⟨-, hs, i, hi, r, heq⟩ := (h.mem_iff q).1 hq
      have e : a + (c - a) * ((q.1 - a) / (c - a)) = q.1 := by
        rw [mul_div_cancel₀ _ hpos.ne']
        ring
      refine ⟨⟨div_nonneg (sub_nonneg.2 hqI.1) hpos.le, ?_⟩, hs, i, hi, r, ?_⟩
      · rw [div_le_one hpos]
        linarith [hqI.2]
      · simpa [coreMap, e] using heq
    · rintro ⟨hu, hs, i, hi, r, heq⟩
      refine ⟨(a + (c - a) * p.1, p.2),
        ⟨(h.mem_iff _).2 ⟨h01 _ (hmaps p.1 hu), hs, i, hi, r, heq⟩, hmaps p.1 hu⟩, ?_⟩
      exact Prod.ext (by simp [hpos.ne']) rfl
  · have hd : HasFDerivAt (fun q : ℝ × ℝ => (a + (c - a) * q.1, q.2))
        (((c - a) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (u, s) :=
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := (u, s))).const_mul (c - a)).const_add a).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (u, s)))
    refine IsTransverseHit.comp h.smooth hd (fun v => ⟨(v.1 / (c - a), v.2), ?_⟩) rfl
      (h.transverse _ (h01 _ (hmaps u hu)) s hs i r hi heq)
    simp [mul_div_cancel₀ _ hpos.ne']

end Skein
