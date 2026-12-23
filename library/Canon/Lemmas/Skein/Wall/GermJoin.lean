/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Framing
import Canon.Lemmas.Skein.Wall.GermOfTangle

/-!
# Germs of tangles which agree near the cores

A germ of a tangle (`Skein.KRel.IsTangleGerm`) is a family of maps of strips, but only their
behaviour along the cores matters.  Two germs of tangles which agree on a neighbourhood of the
cores are framings of the same cores in the same class (`Skein.KRel.FramingHomotopic`): the
transversal variable of each is squeezed into the common neighbourhood, where the two agree.
This joins the families of germs which come from different constructions and agree at a junction
only near the cores.

## Main definitions

* `Skein.KRel.transSqueeze δ u`: a family of changes of the transversal variable, the identity
  for `|s| ≤ δ / 2` at all times `u`, the identity at the time `0`, with values in `[-δ, δ]` at
  the time `1`.
* `Skein.KRel.transReparam χ b`: the bands `b` with the transversal variable changed by `χ`.

## Main results

* `Skein.KRel.IsTangleGerm.congr_of_eqOn`: maps which agree with a germ of a tangle near the
  cores form a germ of a tangle.
* `Skein.KRel.IsTangleGerm.framingHomotopic_transReparam`: a germ of a tangle and the same germ
  with the transversal variable squeezed are framings in the same class.
* `Skein.KRel.IsTangleGerm.framingHomotopic_of_eqOn`: two germs of tangles which agree near the
  cores are framings in the same class.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ}

/-! ### A germ depends only on the maps near the cores -/

/-- **A germ of a tangle depends only on the maps near the cores.**  Maps `c' i`, `a' j` which
are smooth, periodic for the closed components, agree with a germ of a tangle `(c, a)` for
`|s| < δ`, and whose transversals of the arcs meet the boundary exactly at the two ends, where
they are vertical, form a germ of a tangle. -/
theorem IsTangleGerm.congr_of_eqOn {c c' : Fin n → ℝ × ℝ → S × ℝ}
    {a a' : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a) {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (c' i))
    (hper : ∀ i s t, c' i (s + 1, t) = c' i (s, t))
    (hcc : ∀ i s t, |t| < δ → c' i (s, t) = c i (s, t))
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (a' j) (Icc (0 : ℝ) 1 ×ˢ univ))
    (haa : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, |s| < δ → a' j (t, s) = a j (t, s))
    (hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s,
      (a' j (t, s) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ t = 0 ∨ t = 1))
    (hvert : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s, (a' j (t, s)).1 = (a' j (t, 0)).1) :
    IsTangleGerm I X c' a' := by
  have h0 : |(0 : ℝ)| < δ := by simpa using hδ
  have hcore : ∀ i s, c' i (s, 0) = c i (s, 0) := fun i s => hcc i s 0 h0
  have hcore' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a' j (t, 0) = a j (t, 0) := fun j t ht =>
    haa j t ht 0 h0
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hopen : IsOpen {p : ℝ × ℝ | |p.2| < δ} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  refine ⟨⟨hc, hper, fun i s => ?_, fun i j s s' e => ?_, fun i s => ?_⟩, ha, fun j t ht => ?_,
    fun j j' t ht t' ht' e => ?_, fun i s j t ht => ?_, hbd, fun j t ht s => ?_,
    fun j t ht => ?_, fun j j' t ht t' ht' hcomp hh => ?_⟩
  · have hev : c' i =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] c i := by
      filter_upwards [hopen.mem_nhds (show ((s, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | |p.2| < δ} from h0)]
        with p hp
      exact hcc i p.1 p.2 hp
    rw [hev.mfderiv_eq]
    exact hg.closed.2.2.1 i s
  · rw [hcore, hcore] at e
    exact hg.closed.2.2.2.1 i j s s' e
  · rw [hcore]
    exact hg.closed.2.2.2.2 i s
  · have hev : a' j =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ univ] ((t, 0) : ℝ × ℝ)] a j := by
      filter_upwards [inter_mem_nhdsWithin _
        (hopen.mem_nhds (show ((t, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | |p.2| < δ} from h0))] with p hp
      exact haa j p.1 hp.1.1 p.2 hp.2
    rw [hev.mfderivWithin_eq (hcore' j t ht)]
    exact hg.injective_mfderivWithin j t ht
  · rw [hcore' j t ht, hcore' j' t' ht'] at e
    exact hg.arc_injective j j' t ht t' ht' e
  · rw [hcore, hcore' j t ht]
    exact hg.closed_ne_arc i s j t ht
  · refine ⟨hvert j t ht s, ?_⟩
    rw [hcore' j t (hend t ht)]
    exact (hg.end_vertical j t ht 0).2
  · have hev : (fun s => (a' j (t, s)).2) =ᶠ[𝓝 0] fun s => (a j (t, s)).2 := by
      have hI : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hδ
      filter_upwards [hI] with s hs
      rw [haa j t (hend t ht) s (abs_lt.2 hs)]
    rw [hev.deriv_eq]
    exact hg.end_upward j t ht
  · rw [hcore' j t (hend t ht), hcore' j' t' (hend t' ht')] at hcomp hh
    exact hg.end_height j j' t ht t' ht' hcomp hh

/-! ### Squeezing the transversal variable -/

/-- A family of changes of the transversal variable: at the time `u` the point `s` goes to the
point dividing the segment from `s` to its clamp `δ * bandClamp (s / δ)` in the ratio `u`.  It
is the identity for `|s| ≤ δ / 2`, the identity at the time `0`, and at the time `1` its values
lie in `[-δ, δ]`. -/
def transSqueeze (δ u s : ℝ) : ℝ :=
  (1 - u) * s + u * (δ * bandClamp (s / δ))

/-- The squeeze is jointly smooth in the time and the transversal variable. -/
theorem contDiff_transSqueeze (δ : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => transSqueeze δ q.1 q.2 := by
  unfold transSqueeze
  exact ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
    (contDiff_fst.mul (contDiff_const.mul (contDiff_bandClamp.comp (contDiff_snd.div_const δ))))

/-- The squeeze is the identity near `0`, at all times. -/
theorem transSqueeze_of_abs_le {δ : ℝ} (hδ : 0 < δ) (u : ℝ) {s : ℝ} (hs : |s| ≤ δ / 2) :
    transSqueeze δ u s = s := by
  have h : |s / δ| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
    linarith
  unfold transSqueeze
  rw [bandClamp_of_abs_le h, mul_div_cancel₀ s hδ.ne']
  ring

/-- The squeeze fixes `0`. -/
theorem transSqueeze_zero_right {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : transSqueeze δ u 0 = 0 :=
  transSqueeze_of_abs_le hδ u (by rw [abs_zero]; positivity)

/-- At the time `0` the squeeze is the identity. -/
@[simp]
theorem transSqueeze_zero_left (δ s : ℝ) : transSqueeze δ 0 s = s := by
  simp [transSqueeze]

/-- At the time `1` the squeeze takes its values in `[-δ, δ]`. -/
theorem abs_transSqueeze_one_le {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : |transSqueeze δ 1 s| ≤ δ := by
  unfold transSqueeze
  rw [sub_self, zero_mul, zero_add, one_mul, abs_mul, abs_of_pos hδ]
  exact mul_le_of_le_one_right hδ.le (abs_bandClamp_le _)

/-- The bands `b i` with the transversal variable changed by the function `χ`. -/
def transReparam {M : Type*} {k : ℕ} (χ : ℝ → ℝ) (b : Fin k → ℝ × ℝ → M) (i : Fin k)
    (p : ℝ × ℝ) : M :=
  b i (p.1, χ p.2)

/-- The points of the bands with the transversal variable changed. -/
theorem transReparam_apply {M : Type*} {k : ℕ} (χ : ℝ → ℝ) (b : Fin k → ℝ × ℝ → M) (i : Fin k)
    (t s : ℝ) : transReparam χ b i (t, s) = b i (t, χ s) :=
  rfl

/-- **Squeezing the transversal variable.**  A germ of a tangle and the same germ with the
transversal variable squeezed into `[-δ, δ]` are framings of the same cores in the same class:
the squeeze is done gradually, and it never moves the points with `|s| ≤ δ / 2`. -/
theorem IsTangleGerm.framingHomotopic_transReparam {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a) {δ : ℝ} (hδ : 0 < δ) :
    FramingHomotopic I X c (transReparam (transSqueeze δ 1) c) a
      (transReparam (transSqueeze δ 1) a) := by
  have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.2.1, transSqueeze δ q.1 q.2.2) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_transSqueeze δ).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  have hφu : ∀ u : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, transSqueeze δ u p.2) := fun u =>
    contDiff_fst.prodMk ((contDiff_transSqueeze δ).comp (contDiff_const.prodMk contDiff_snd))
  have hhalf : 0 < δ / 2 := by positivity
  refine ⟨fun u => transReparam (transSqueeze δ u) c, fun u => transReparam (transSqueeze δ u) a,
    ⟨fun i => (hg.closed.1 i).comp hφ.contMDiff, fun j => ?_, fun u _ => ?_⟩, ?_, ?_, rfl, rfl,
    fun u _ => ?_⟩
  · exact (hg.contMDiffOn j).comp hφ.contMDiff.contMDiffOn fun q hq => ⟨hq.2.1, mem_univ _⟩
  · refine hg.congr_of_eqOn hhalf (fun i => (hg.closed.1 i).comp (hφu u).contMDiff)
      (fun i s t => hg.closed.2.1 i s _) (fun i s t ht => ?_)
      (fun j => (hg.contMDiffOn j).comp (hφu u).contMDiff.contMDiffOn
        fun p hp => ⟨hp.1, mem_univ _⟩)
      (fun j t _ s ht => ?_) (fun j t ht s => hg.mem_boundary_iff j t ht _)
      (fun j t ht s => ?_)
    · change c i (s, transSqueeze δ u t) = c i (s, t)
      rw [transSqueeze_of_abs_le hδ u ht.le]
    · change a j (t, transSqueeze δ u s) = a j (t, s)
      rw [transSqueeze_of_abs_le hδ u ht.le]
    · change (a j (t, transSqueeze δ u s)).1 = (a j (t, transSqueeze δ u 0)).1
      rw [transSqueeze_zero_right hδ]
      exact (hg.end_vertical j t ht _).1
  · funext i p
    simp [transReparam]
  · funext j p
    simp [transReparam]
  · rintro (i | j) s -
    · simp [transReparam, transSqueeze_zero_right hδ]
    · simp [transReparam, transSqueeze_zero_right hδ]

/-! ### Germs which agree near the cores -/

/-- Two germs of tangles with the same closed components whose arcs agree on the strip over
`[0, 1]` are framings in the same class: a germ of a tangle does not see the values of the arcs
off the strip. -/
theorem IsTangleGerm.framingHomotopic_of_eqOn_strip {c : Fin n → ℝ × ℝ → S × ℝ}
    {a a' : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a) (hg' : IsTangleGerm I X c a')
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, a' j (t, s) = a j (t, s)) :
    FramingHomotopic I X c c a a' := by
  refine ⟨fun _ => c, fun u => if u ≤ 0 then a else a',
    ⟨fun i => (hg.closed.1 i).comp contDiff_snd.contMDiff, fun j => ?_, fun u _ => ?_⟩, rfl,
    if_pos le_rfl, rfl, if_neg (by norm_num), fun u _ => ?_⟩
  · refine ((hg.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn
      fun _ hp => hp.2).congr fun q hq => ?_
    by_cases hu : q.1 ≤ 0
    · simp only [if_pos hu, comp_apply]
    · simp only [if_neg hu, comp_apply]
      exact ha j q.2.1 hq.2.1 q.2.2
  · by_cases hu : u ≤ 0
    · simp only [if_pos hu]
      exact hg
    · simp only [if_neg hu]
      exact hg'
  · rintro (i | j) s hs
    · rfl
    · by_cases hu : u ≤ 0
      · simp only [if_pos hu]
      · simp only [if_neg hu]
        exact ha j s hs 0

/-- **Germs which agree near the cores.**  Two germs of tangles which agree for `|s| ≤ δ`, the
closed components everywhere and the arcs on the strip over `[0, 1]`, are framings of the same
cores in the same class. -/
theorem IsTangleGerm.framingHomotopic_of_eqOn {c c' : Fin n → ℝ × ℝ → S × ℝ}
    {a a' : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a) (hg' : IsTangleGerm I X c' a')
    {δ : ℝ} (hδ : 0 < δ) (hc : ∀ i s t, |t| ≤ δ → c' i (s, t) = c i (s, t))
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, |s| ≤ δ → a' j (t, s) = a j (t, s)) :
    FramingHomotopic I X c c' a a' := by
  have h1 := hg.framingHomotopic_transReparam hδ
  have h2 := hg'.framingHomotopic_transReparam hδ
  have hcc : transReparam (transSqueeze δ 1) c' = transReparam (transSqueeze δ 1) c := by
    funext i p
    exact hc i p.1 _ (abs_transSqueeze_one_le hδ p.2)
  rw [hcc] at h2
  have h3 : FramingHomotopic I X (transReparam (transSqueeze δ 1) c)
      (transReparam (transSqueeze δ 1) c) (transReparam (transSqueeze δ 1) a)
      (transReparam (transSqueeze δ 1) a') :=
    h1.isTangleGerm_right.framingHomotopic_of_eqOn_strip h2.isTangleGerm_right
      fun j t ht s => ha j t ht _ (abs_transSqueeze_one_le hδ s)
  exact (h1.trans h3).trans h2.symm

end Skein.KRel
