/-
Tapered narrowings of relative framed links and the isotopies between them.
-/
import Canon.Lemmas.Skein.Relative.IsoDiff
import Canon.Lemmas.Skein.Relative.Narrow

/-!
# Tapered narrowings of relative framed links

A parametrisation `(b, a)` of a relative framed link is *narrowed* by a width `c` for the closed
bands and a width function `w` for the rectangles: the closed bands become
`(s, t) ↦ b i (s, c * t)` and the rectangles `(s, t) ↦ a j (s, w s * t)`.  The pair `(c, w)` is a
*taper* (`Skein.IsTaper`) when `0 < c ≤ 1` and `w` is smooth with values in `(0, 1]` on `[0, 1]`
and equal to `1` at both ends, so that the narrowed rectangles still end on the whole framed
points.  The narrowed link `Skein.narrowSet c w b a` lies in the given one and contains its
cores `Skein.relCoreSet b a`.

This file collects what is needed to move narrowed links in the complement of a closed set `K`:

* a one-parameter family of parametrisations, run through by a smooth change of the time and
  narrowed by tapers depending smoothly on the time, is an isotopy of bands of `N \ K` as soon
  as all its links miss `K` (`Skein.relBandIsotopic_narrowSet_family`), in particular when only
  the widths change (`Skein.IsRelLinkParam.relBandIsotopic_narrowSet`) or only the time
  (`Skein.relBandIsotopic_narrowSet_of_time`);
* if the cores of a family of parametrisations miss `K` for all times of a compact set, one
  taper narrows all of them off `K` (`Skein.exists_isTaper_forall_disjoint`).
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

open KRel

variable {W : Type*}

/-- The subset swept out by the narrowed bands of a parametrisation: closed bands of width `c`
and rectangles of width `w s` at the parameter `s`. -/
def narrowSet {n m : ℕ} (c : ℝ) (w : ℝ → ℝ) (b : Fin n → ℝ × ℝ → W)
    (a : Fin m → ℝ × ℝ → W) : Set W :=
  bandSet (thinBand c b) ∪ arcSet (narrowArc (fun _ => w) a)

/-- A *taper*: a width `c` in `(0, 1]` for the closed bands and a smooth width function `w` for
the rectangles, with values in `(0, 1]` on `[0, 1]` and equal to `1` at `0` and at `1`. -/
structure IsTaper (c : ℝ) (w : ℝ → ℝ) : Prop where
  /-- The width of the closed bands is positive. -/
  pos : 0 < c
  /-- The width of the closed bands is at most `1`. -/
  le_one : c ≤ 1
  /-- The width function of the rectangles is smooth. -/
  contDiff : ContDiff ℝ ∞ w
  /-- The width function is positive on `[0, 1]`. -/
  width_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < w s
  /-- The width function is at most `1` on `[0, 1]`. -/
  width_le_one : ∀ s ∈ Icc (0 : ℝ) 1, w s ≤ 1
  /-- The width function is `1` at `0`. -/
  width_zero : w 0 = 1
  /-- The width function is `1` at `1`. -/
  width_one : w 1 = 1

/-- The trivial taper: all widths `1`. -/
theorem isTaper_one : IsTaper 1 fun _ => 1 :=
  ⟨one_pos, le_rfl, contDiff_const, fun _ _ => one_pos, fun _ _ => le_rfl, rfl, rfl⟩

/-- The product of two tapers is a taper. -/
theorem IsTaper.mul {c c' : ℝ} {w w' : ℝ → ℝ} (h : IsTaper c w) (h' : IsTaper c' w') :
    IsTaper (c * c') fun s => w s * w' s :=
  ⟨mul_pos h.pos h'.pos, mul_le_one₀ h.le_one h'.pos.le h'.le_one, h.contDiff.mul h'.contDiff,
    fun s hs => mul_pos (h.width_pos s hs) (h'.width_pos s hs),
    fun s hs => mul_le_one₀ (h.width_le_one s hs) (h'.width_pos s hs).le (h'.width_le_one s hs),
    by simp [h.width_zero, h'.width_zero], by simp [h.width_one, h'.width_one]⟩

/-- A convex combination of two tapers is a taper. -/
theorem IsTaper.convex {c c' : ℝ} {w w' : ℝ → ℝ} (h : IsTaper c w) (h' : IsTaper c' w') {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    IsTaper ((1 - x) * c + x * c') fun s => (1 - x) * w s + x * w' s := by
  have h1 : 0 ≤ 1 - x := sub_nonneg.2 hx.2
  have key : ∀ y y' : ℝ, 0 < y → y ≤ 1 → 0 < y' → y' ≤ 1 →
      0 < (1 - x) * y + x * y' ∧ (1 - x) * y + x * y' ≤ 1 := by
    intro y y' hy hy1 hy' hy1'
    constructor
    · rcases hx.1.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using hy
      · have := mul_pos h0 hy'
        have := mul_nonneg h1 hy.le
        linarith
    · have := mul_le_mul_of_nonneg_left hy1 h1
      have := mul_le_mul_of_nonneg_left hy1' hx.1
      linarith
  refine ⟨(key c c' h.pos h.le_one h'.pos h'.le_one).1,
    (key c c' h.pos h.le_one h'.pos h'.le_one).2,
    (contDiff_const.mul h.contDiff).add (contDiff_const.mul h'.contDiff),
    fun s hs => (key _ _ (h.width_pos s hs) (h.width_le_one s hs) (h'.width_pos s hs)
      (h'.width_le_one s hs)).1,
    fun s hs => (key _ _ (h.width_pos s hs) (h.width_le_one s hs) (h'.width_pos s hs)
      (h'.width_le_one s hs)).2, ?_, ?_⟩
  · simp only [h.width_zero, h'.width_zero]
    ring
  · simp only [h.width_one, h'.width_one]
    ring

section Sets

variable {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {c : ℝ} {w : ℝ → ℝ}

/-- The trivial taper changes nothing. -/
theorem narrowSet_one : narrowSet 1 (fun _ => 1) b a = bandSet b ∪ arcSet a := by
  rw [narrowSet, thinBand_one, narrowArc_one]

/-- The points of a narrowed link: the points of the closed bands at distance at most `c` from
the core, and the points of the rectangles at distance at most `w s` from the core. -/
theorem mem_narrowSet_iff (h : IsTaper c w) {x : W} :
    x ∈ narrowSet c w b a ↔ (∃ i s t, |t| ≤ c ∧ b i (s, t) = x) ∨
      ∃ j s t, 0 ≤ s ∧ s ≤ 1 ∧ |t| ≤ w s ∧ a j (s, t) = x := by
  constructor
  · rintro (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
    · refine Or.inl ⟨i, s, c * t, ?_, (thinBand_apply c b i s t).symm⟩
      rw [abs_mul, abs_of_pos h.pos]
      exact mul_le_of_le_one_right h.pos.le ht
    · refine Or.inr ⟨j, s, w s * t, hs0, hs1, ?_, rfl⟩
      rw [abs_mul, abs_of_pos (h.width_pos s ⟨hs0, hs1⟩)]
      exact mul_le_of_le_one_right (h.width_pos s ⟨hs0, hs1⟩).le ht
  · rintro (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
    · refine Or.inl ⟨i, s, t / c, ?_, ?_⟩
      · rw [abs_div, abs_of_pos h.pos]
        exact (div_le_one h.pos).2 ht
      · rw [thinBand_apply, mul_div_cancel₀ _ h.pos.ne']
    · have hw := h.width_pos s ⟨hs0, hs1⟩
      refine Or.inr ⟨j, s, t / w s, hs0, hs1, ?_, ?_⟩
      · rw [abs_div, abs_of_pos hw]
        exact (div_le_one hw).2 ht
      · rw [narrowArc_apply, mul_div_cancel₀ _ hw.ne']

/-- A narrower taper gives a smaller set. -/
theorem narrowSet_subset_narrowSet {c' : ℝ} {w' : ℝ → ℝ} (h : IsTaper c w) (h' : IsTaper c' w')
    (hc : c ≤ c') (hw : ∀ s ∈ Icc (0 : ℝ) 1, w s ≤ w' s) :
    narrowSet c w b a ⊆ narrowSet c' w' b a := by
  intro x hx
  rw [mem_narrowSet_iff h] at hx
  rw [mem_narrowSet_iff h']
  rcases hx with ⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩
  · exact Or.inl ⟨i, s, t, ht.trans hc, rfl⟩
  · exact Or.inr ⟨j, s, t, hs0, hs1, ht.trans (hw s ⟨hs0, hs1⟩), rfl⟩

/-- A narrowed link lies in the given one. -/
theorem narrowSet_subset (h : IsTaper c w) : narrowSet c w b a ⊆ bandSet b ∪ arcSet a := by
  rw [← narrowSet_one]
  exact narrowSet_subset_narrowSet h isTaper_one h.le_one h.width_le_one

/-- The cores lie in every narrowed link. -/
theorem relCoreSet_subset_narrowSet (h : IsTaper c w) : relCoreSet b a ⊆ narrowSet c w b a := by
  intro x hx
  rw [mem_narrowSet_iff h]
  rcases hx with ⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩
  · exact Or.inl ⟨i, s, 0, by simpa using h.pos.le, rfl⟩
  · exact Or.inr ⟨j, s, 0, hs0, hs1, by simpa using (h.width_pos s ⟨hs0, hs1⟩).le, rfl⟩

/-- Narrowing keeps the centre lines. -/
theorem relCoreSet_narrow :
    relCoreSet (thinBand c b) (narrowArc (fun _ => w) a) = relCoreSet b a := by
  simp [relCoreSet, thinBand_apply, narrowArc_apply]

/-- A convex combination of two tapers narrows into the union of the two narrowed links. -/
theorem narrowSet_convex_subset {c' : ℝ} {w' : ℝ → ℝ} (h : IsTaper c w) (h' : IsTaper c' w')
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    narrowSet ((1 - x) * c + x * c') (fun s => (1 - x) * w s + x * w' s) b a ⊆
      narrowSet c w b a ∪ narrowSet c' w' b a := by
  have h1 : 0 ≤ 1 - x := sub_nonneg.2 hx.2
  have key : ∀ y y' : ℝ, (1 - x) * y + x * y' ≤ y ∨ (1 - x) * y + x * y' ≤ y' := by
    intro y y'
    rcases le_total y y' with hyy | hyy
    · right
      have := mul_le_mul_of_nonneg_left hyy h1
      linarith
    · left
      have := mul_le_mul_of_nonneg_left hyy hx.1
      linarith
  intro p hp
  rw [mem_narrowSet_iff (h.convex h' hx)] at hp
  rw [mem_union, mem_narrowSet_iff h, mem_narrowSet_iff h']
  rcases hp with ⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩
  · rcases key c c' with hk | hk
    · exact Or.inl (Or.inl ⟨i, s, t, ht.trans hk, rfl⟩)
    · exact Or.inr (Or.inl ⟨i, s, t, ht.trans hk, rfl⟩)
  · rcases key (w s) (w' s) with hk | hk
    · exact Or.inl (Or.inr ⟨j, s, t, hs0, hs1, ht.trans hk, rfl⟩)
    · exact Or.inr (Or.inr ⟨j, s, t, hs0, hs1, ht.trans hk, rfl⟩)

end Sets

section Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}

/-- The bands of a relative framed link narrowed by a taper are the bands of a relative framed
link. -/
theorem IsRelLinkParam.narrow_of_isTaper {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) {c : ℝ} {w : ℝ → ℝ} (ht : IsTaper c w) :
    IsRelLinkParam I N ξ (thinBand c b) (narrowArc (fun _ => w) a) :=
  h.narrow ht.pos ht.le_one (fun _ => ht.contDiff) (fun _ => ht.width_pos)
    (fun _ => ht.width_le_one) fun _ => ⟨ht.width_zero, ht.width_one⟩

omit [T2Space W] [IsManifold I ∞ W] in
/-- The closed bands of a smooth family, narrowed by widths that depend smoothly on the time. -/
theorem contMDiff_thinBand {b : ℝ → Fin n → ℝ × ℝ → W}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2) {τ C : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hC : ContDiff ℝ ∞ C) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => thinBand (C q.1) (b (τ q.1)) i q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((τ q.1, (q.2.1, C q.1 * q.2.2)) : ℝ × ℝ × ℝ) :=
    (hτ.comp contDiff_fst).prodMk (contDiff_snd.fst.prodMk
      ((hC.comp contDiff_fst).mul contDiff_snd.snd))
  have h2 : (fun q : ℝ × ℝ × ℝ => thinBand (C q.1) (b (τ q.1)) i q.2) =
      (fun q : ℝ × ℝ × ℝ => b q.1 i q.2) ∘
        fun q : ℝ × ℝ × ℝ => ((τ q.1, (q.2.1, C q.1 * q.2.2)) : ℝ × ℝ × ℝ) := by
    funext q
    simp [thinBand, widthAffine]
  rw [h2]
  exact (hb i).comp h1.contMDiff

omit [T2Space W] [IsManifold I ∞ W] in
/-- The rectangles of a smooth family, narrowed by width functions that depend smoothly on the
time. -/
theorem contMDiffOn_narrowArc {a : ℝ → Fin m → ℝ × ℝ → W}
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1))) {τ : ℝ → ℝ} {Wd : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hW : ContDiff ℝ ∞ Wd) (hW1 : ∀ u, ∀ s ∈ Icc (0 : ℝ) 1, |Wd (u, s)| ≤ 1) (j : Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      (fun q : ℝ × ℝ × ℝ => narrowArc (fun _ s => Wd (q.1, s)) (a (τ q.1)) j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      ((τ q.1, (q.2.1, Wd (q.1, q.2.1) * q.2.2)) : ℝ × ℝ × ℝ) :=
    (hτ.comp contDiff_fst).prodMk (contDiff_snd.fst.prodMk
      ((hW.comp (contDiff_fst.prodMk contDiff_snd.fst)).mul contDiff_snd.snd))
  refine (ha j).comp h1.contMDiff.contMDiffOn ?_
  rintro ⟨u, s, t⟩ ⟨-, hs, ht⟩
  refine ⟨mem_univ _, hs, abs_le.1 ?_⟩
  rw [abs_mul]
  exact mul_le_one₀ (hW1 u s hs) (abs_nonneg _) (abs_le.2 ht)

/-- **Moving narrowed links.**  Let `(b u, a u)` be a smooth one-parameter family of
parametrisations, `τ` a smooth change of the time and `(C u, Wd (u, ·))` tapers depending
smoothly on `u`.  If for every `u` in `[0, 1]` the parametrisation of the time `τ u` is one of a
relative framed link of `N` and its narrowing by the taper of `u` misses the closed set `K`,
then the narrowed links of `u = 0` and of `u = 1` are joined by an isotopy of bands of
`N \ K`. -/
theorem relBandIsotopic_narrowSet_family {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    {τ C : ℝ → ℝ} {Wd : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hC : ContDiff ℝ ∞ C)
    (hW : ContDiff ℝ ∞ Wd)
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParam I N ξ (b (τ u)) (a (τ u)))
    (ht : ∀ u ∈ Icc (0 : ℝ) 1, IsTaper (C u) fun s => Wd (u, s))
    (hW1 : ∀ u, ∀ s ∈ Icc (0 : ℝ) 1, |Wd (u, s)| ≤ 1) {K : Set W} (hK : IsClosed K)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1,
      Disjoint (narrowSet (C u) (fun s => Wd (u, s)) (b (τ u)) (a (τ u))) K) :
    Directed.RelBandIsotopic I (N \ K) ξ (narrowSet (C 0) (fun s => Wd (0, s)) (b (τ 0)) (a (τ 0)))
      (narrowSet (C 1) (fun s => Wd (1, s)) (b (τ 1)) (a (τ 1))) := by
  exact relBandIsotopic_diff_of_forall_disjoint hK
    (b := fun u => thinBand (C u) (b (τ u)))
    (a := fun u => narrowArc (fun _ s => Wd (u, s)) (a (τ u)))
    (contMDiff_thinBand hb hτ hC) (contMDiffOn_narrowArc ha hτ hW hW1)
    (fun u hu => (hp u hu).narrow_of_isTaper (ht u hu)) hd

/-- **Changing the widths.**  Two narrowings of one parametrisation of a relative framed link
of `N` which both miss the closed set `K` are joined by an isotopy of bands of `N \ K`: the
widths change linearly. -/
theorem IsRelLinkParam.relBandIsotopic_narrowSet {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a) {c c' : ℝ} {w w' : ℝ → ℝ}
    (ht : IsTaper c w) (ht' : IsTaper c' w') {K : Set W} (hK : IsClosed K)
    (hd : Disjoint (narrowSet c w b a) K) (hd' : Disjoint (narrowSet c' w' b a) K) :
    Directed.RelBandIsotopic I (N \ K) ξ (narrowSet c w b a) (narrowSet c' w' b a) := by
  set φ : ℝ → ℝ := Real.smoothTransition with hφ
  have hφsm : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff
  have hφI : ∀ u, φ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have key := relBandIsotopic_narrowSet_family (I := I) (N := N) (ξ := ξ)
    (b := fun _ => b) (a := fun _ => a)
    (fun i => (h.1.1 i).comp contDiff_snd.contMDiff)
    (fun j => (h.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
    (τ := id) (C := fun u => (1 - φ u) * c + φ u * c')
    (Wd := fun q => (1 - φ q.1) * w q.2 + φ q.1 * w' q.2) contDiff_id
    (((contDiff_const.sub hφsm).mul contDiff_const).add (hφsm.mul contDiff_const))
    (((contDiff_const.sub (hφsm.comp contDiff_fst)).mul (ht.contDiff.comp contDiff_snd)).add
      ((hφsm.comp contDiff_fst).mul (ht'.contDiff.comp contDiff_snd)))
    (fun _ _ => h) (fun u _ => ht.convex ht' (hφI u))
    (fun u s hs => by
      have h1 := ht.convex ht' (hφI u)
      rw [abs_of_pos (h1.width_pos s hs)]
      exact h1.width_le_one s hs) hK
    (fun u _ => (hd.union_left hd').mono_left (narrowSet_convex_subset ht ht' (hφI u)))
  have h0 : φ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have h1 : φ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  simpa [h0, h1] using key

/-- **Changing the time.**  If the parametrisations of a smooth family at the times between `t₀`
and `t₁` are those of relative framed links of `N` whose narrowings by one taper miss the closed
set `K`, the narrowed links of the times `t₀` and `t₁` are joined by an isotopy of bands of
`N \ K`. -/
theorem relBandIsotopic_narrowSet_of_time {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    {t₀ t₁ : ℝ} (hp : ∀ u ∈ uIcc t₀ t₁, IsRelLinkParam I N ξ (b u) (a u)) {c : ℝ} {w : ℝ → ℝ}
    (ht : IsTaper c w) {K : Set W} (hK : IsClosed K)
    (hd : ∀ u ∈ uIcc t₀ t₁, Disjoint (narrowSet c w (b u) (a u)) K) :
    Directed.RelBandIsotopic I (N \ K) ξ (narrowSet c w (b t₀) (a t₀))
      (narrowSet c w (b t₁) (a t₁)) := by
  set φ : ℝ → ℝ := Real.smoothTransition with hφ
  have hφsm : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff
  have hmem : ∀ u : ℝ, (1 - φ u) * t₀ + φ u * t₁ ∈ uIcc t₀ t₁ := fun u =>
    (convex_uIcc t₀ t₁) left_mem_uIcc right_mem_uIcc
      (sub_nonneg.2 (Real.smoothTransition.le_one u)) (Real.smoothTransition.nonneg u) (by ring)
  have key := relBandIsotopic_narrowSet_family (I := I) (N := N) (ξ := ξ) hb ha
    (τ := fun u => (1 - φ u) * t₀ + φ u * t₁) (C := fun _ => c) (Wd := fun q => w q.2)
    (((contDiff_const.sub hφsm).mul contDiff_const).add (hφsm.mul contDiff_const))
    contDiff_const (ht.contDiff.comp contDiff_snd)
    (fun u _ => hp _ (hmem u)) (fun _ _ => ht)
    (fun _ s hs => by
      rw [abs_of_pos (ht.width_pos s hs)]
      exact ht.width_le_one s hs) hK (fun u _ => hd _ (hmem u))
  have h0 : φ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have h1 : φ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  simpa [h0, h1] using key

end Families

section Compact

/-- A width function for rectangles which is `1` at the two ends and `ε` on `[s₀, 1 - s₀]`. -/
def taperFun (s₀ ε s : ℝ) : ℝ :=
  1 - (1 - ε) * (Real.smoothTransition (s / s₀) * Real.smoothTransition ((1 - s) / s₀))

/-- The width function `Skein.taperFun s₀ ε` is `ε` on `[s₀, 1 - s₀]`. -/
theorem taperFun_eq {s₀ ε s : ℝ} (hs₀ : 0 < s₀) (h1 : s₀ ≤ s) (h2 : s ≤ 1 - s₀) :
    taperFun s₀ ε s = ε := by
  have e1 : Real.smoothTransition (s / s₀) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hs₀).2 h1)
  have e2 : Real.smoothTransition ((1 - s) / s₀) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hs₀).2 (by linarith))
  rw [taperFun, e1, e2]
  ring

/-- The width `ε` with the width function `Skein.taperFun s₀ ε` is a taper. -/
theorem isTaper_taperFun {s₀ ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : IsTaper ε (taperFun s₀ ε) := by
  have hχ : ∀ s : ℝ, Real.smoothTransition (s / s₀) * Real.smoothTransition ((1 - s) / s₀) ∈
      Icc (0 : ℝ) 1 := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have h0 : Real.smoothTransition (0 : ℝ) = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  refine ⟨hε, hε1, ?_, fun s _ => ?_, fun s _ => ?_, ?_, ?_⟩
  · exact contDiff_const.sub (contDiff_const.mul
      ((Real.smoothTransition.contDiff.comp (contDiff_id.div_const s₀)).mul
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const s₀))))
  · have := mul_le_mul_of_nonneg_left (hχ s).2 (sub_nonneg.2 hε1)
    unfold taperFun
    linarith
  · have := mul_nonneg (sub_nonneg.2 hε1) (hχ s).1
    unfold taperFun
    linarith
  · simp [taperFun, h0]
  · simp [taperFun, h0]

/-- A point outside a closed set of real numbers has a positive distance from it. -/
private theorem exists_pos_forall_le_abs_sub {T : Set ℝ} (hT : IsClosed T) {x : ℝ} (hx : x ∉ T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ T, δ ≤ |y - x| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hT.isOpen_compl x hx
  refine ⟨δ, hδ, fun y hy => ?_⟩
  by_contra hlt
  exact hball (Metric.mem_ball.2 (by rw [Real.dist_eq]; exact not_le.1 hlt)) hy

variable [TopologicalSpace W] {n m : ℕ} {b : ℝ → Fin n → ℝ × ℝ → W}
  {a : ℝ → Fin m → ℝ × ℝ → W}

/-- **One taper for a compact set of times.**  Let `(b u, a u)` be a continuous one-parameter
family of maps of the strips and of the rectangles, `J` a compact set of times at which the
maps `b u i` have period `1`, and `K` a closed set which contains no point of the two ends of
the rectangles and no point of the cores at the times of `J`.  Then one taper narrows the bands
off `K` at all times of `J`. -/
theorem exists_isTaper_forall_disjoint
    (hb : ∀ i, Continuous fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContinuousOn (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    {J : Set ℝ} (hJ : IsCompact J) (hper : ∀ u ∈ J, ∀ i s t, b u i (s + 1, t) = b u i (s, t))
    {K : Set W} (hK : IsClosed K)
    (hend : ∀ u ∈ J, ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a u j (0, t) ∉ K ∧ a u j (1, t) ∉ K)
    (hcore : ∀ u ∈ J, Disjoint (relCoreSet (b u) (a u)) K) :
    ∃ (c : ℝ) (w : ℝ → ℝ), IsTaper c w ∧ ∀ u ∈ J, Disjoint (narrowSet c w (b u) (a u)) K := by
  set D : Set (ℝ × ℝ × ℝ) := J ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) with hD
  have hDc : IsCompact D := hJ.prod (isCompact_Icc.prod isCompact_Icc)
  have hDsub : D ⊆ univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun q hq => ⟨mem_univ _, hq.2⟩
  -- the parameters sent into `K`
  set Kb : Set (ℝ × ℝ × ℝ) := ⋃ i, D ∩ (fun q : ℝ × ℝ × ℝ => b q.1 i q.2) ⁻¹' K with hKb
  set Ka : Set (ℝ × ℝ × ℝ) := ⋃ j, D ∩ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2) ⁻¹' K with hKa
  have hKbc : IsCompact Kb := isCompact_iUnion fun i => hDc.inter_right (hK.preimage (hb i))
  have hKac : IsCompact Ka := isCompact_iUnion fun j =>
    hDc.of_isClosed_subset (((ha j).mono hDsub).preimage_isClosed_of_isClosed hDc.isClosed hK)
      inter_subset_left
  have hcs : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := continuous_snd.fst
  have hct : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := continuous_snd.snd
  -- the cores and the ends are not sent into `K`
  have h0b : (0 : ℝ) ∉ (fun q : ℝ × ℝ × ℝ => q.2.2) '' Kb := by
    rintro ⟨⟨u, s, t⟩, hq, ht⟩
    obtain ⟨i, hqD, hqK⟩ := mem_iUnion.1 hq
    have ht0 : t = 0 := ht
    subst ht0
    exact disjoint_left.1 (hcore u hqD.1) (Or.inl ⟨i, s, rfl⟩) hqK
  have h0a : (0 : ℝ) ∉ (fun q : ℝ × ℝ × ℝ => q.2.2) '' Ka := by
    rintro ⟨⟨u, s, t⟩, hq, ht⟩
    obtain ⟨j, hqD, hqK⟩ := mem_iUnion.1 hq
    have ht0 : t = 0 := ht
    subst ht0
    exact disjoint_left.1 (hcore u hqD.1) (Or.inr ⟨j, s, hqD.2.1.1, hqD.2.1.2, rfl⟩) hqK
  have hs0 : (0 : ℝ) ∉ (fun q : ℝ × ℝ × ℝ => q.2.1) '' Ka := by
    rintro ⟨⟨u, s, t⟩, hq, hs⟩
    obtain ⟨j, hqD, hqK⟩ := mem_iUnion.1 hq
    have hs' : s = 0 := hs
    subst hs'
    exact (hend u hqD.1 j t hqD.2.2).1 hqK
  have hs1 : (1 : ℝ) ∉ (fun q : ℝ × ℝ × ℝ => q.2.1) '' Ka := by
    rintro ⟨⟨u, s, t⟩, hq, hs⟩
    obtain ⟨j, hqD, hqK⟩ := mem_iUnion.1 hq
    have hs' : s = 1 := hs
    subst hs'
    exact (hend u hqD.1 j t hqD.2.2).2 hqK
  obtain ⟨δb, hδb, hδb'⟩ := exists_pos_forall_le_abs_sub (hKbc.image hct).isClosed h0b
  obtain ⟨δa, hδa, hδa'⟩ := exists_pos_forall_le_abs_sub (hKac.image hct).isClosed h0a
  obtain ⟨σ₀, hσ₀, hσ₀'⟩ := exists_pos_forall_le_abs_sub (hKac.image hcs).isClosed hs0
  obtain ⟨σ₁, hσ₁, hσ₁'⟩ := exists_pos_forall_le_abs_sub (hKac.image hcs).isClosed hs1
  -- the taper
  set ε : ℝ := min (min (δb / 2) (δa / 2)) 1 with hε
  set s₀ : ℝ := min σ₀ σ₁ with hs₀
  have hεpos : 0 < ε := lt_min (lt_min (half_pos hδb) (half_pos hδa)) one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεb : ε < δb :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδb)
  have hεa : ε < δa :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hδa)
  have hs₀pos : 0 < s₀ := lt_min hσ₀ hσ₁
  have htap : IsTaper ε (taperFun s₀ ε) := isTaper_taperFun hεpos hε1
  refine ⟨ε, taperFun s₀ ε, htap, fun u hu => disjoint_left.2 fun x hx hxK => ?_⟩
  rw [mem_narrowSet_iff htap] at hx
  rcases hx with ⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0', hs1', ht, rfl⟩
  · -- a point of a closed band
    have hfr : b u i (Int.fract s, t) = b u i (s, t) := by
      have h := apply_add_int_of_periodic (f := b u i) (hper u hu i) (-⌊s⌋) s t
      rw [← h, Int.fract]
      push_cast
      ring_nf
    have hq : ((u, Int.fract s, t) : ℝ × ℝ × ℝ) ∈ Kb :=
      mem_iUnion.2 ⟨i, ⟨hu, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
        abs_le.1 (ht.trans hε1)⟩, by
          change b u i (Int.fract s, t) ∈ K
          rwa [hfr]⟩
    have h1 := hδb' t ⟨_, hq, rfl⟩
    rw [sub_zero] at h1
    linarith
  · -- a point of a rectangle
    have hw1 : taperFun s₀ ε s ≤ 1 := htap.width_le_one s ⟨hs0', hs1'⟩
    have hq : ((u, s, t) : ℝ × ℝ × ℝ) ∈ Ka :=
      mem_iUnion.2 ⟨j, ⟨hu, ⟨hs0', hs1'⟩, abs_le.1 (ht.trans hw1)⟩, hxK⟩
    have h1 := hδa' t ⟨_, hq, rfl⟩
    have h2 := hσ₀' s ⟨_, hq, rfl⟩
    have h3 := hσ₁' s ⟨_, hq, rfl⟩
    rw [sub_zero] at h1
    rw [sub_zero, abs_of_nonneg hs0'] at h2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs1')] at h3
    have h4 : taperFun s₀ ε s = ε :=
      taperFun_eq hs₀pos ((min_le_left _ _).trans h2)
        (by linarith [min_le_right σ₀ σ₁])
    rw [h4] at ht
    linarith

end Compact

end Skein
