/-
Isotopic links of closed tangles in one box are isotopic inside the box.
-/
import Canon.Lemmas.Tangle.ClosedLinkIsotopy
import Canon.Lemmas.Tangle.Box
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Convex.Basic

/-!
# Isotopies of links pushed into a box

An isotopy of the links of two closed tangles in one box is replaced by three isotopies inside
the box: the first link is contracted towards the centre, the isotopy is followed on a small
scale, and the second link is expanded.

* `QuiverSeries.exists_boxChain_of_isotopicB`: the three families of closed tangles.
-/

open Set
open scoped ContDiff Manifold

namespace QuiverSeries

variable {c : ℕ}

/-- A smooth family of closed tangles, of constant width and height, joining two given
tangles, components keeping their numbers. -/
abbrev BoxJoined (T T' : TangleB 0 c) : Prop :=
  ∃ G : ℝ → TangleB 0 c, TangleB.IsSmoothFamily G ∧ G 0 = T ∧ G 1 = T'

/-- The homothety with centre `o` and ratio `s`, applied to a link. -/
noncomputable abbrev scaleLink (o : ℝ × ℝ × ℝ) {s : ℝ} (hs : s ≠ 0)
    (L : Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) c) :
    Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) c :=
  Knot.Link.ofContDiff (fun j t => o + s • (L j t - o))
    (fun j => contDiff_const.add (((L.contDiff j).sub contDiff_const).const_smul s))
    (fun j t => by simp only [L.periodic j t])
    (fun j t => by
      have hd : HasDerivAt (fun u => o + s • (L j u - o)) (s • deriv (L j) t) t :=
        ((((L.contDiff j).differentiable (by simp)) t).hasDerivAt.sub_const o |>.const_smul s)
          |>.const_add o
      rw [hd.deriv]
      exact smul_ne_zero hs (L.deriv_ne_zero j t))
    (fun i j u t e => L.injective (sub_left_injective ((smul_right_injective _ hs)
      (add_left_cancel e))))

private theorem openBox_eq (w h : ℝ) :
    TangleB.openBox w h = Ioo 0 w ×ˢ (Ioo (-1 : ℝ) 1 ×ˢ Ioo 0 h) := by
  ext p
  simp only [TangleB.openBox, mem_ofPred_eq, mem_prod, mem_Ioo, and_assoc]

/-- An isotopy of links inside the box joins the closed tangles of its ends. -/
theorem boxJoined_ofLink {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    (F : ℝ → Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) c)
    (hF : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 j p.2)
    (hbox : ∀ u j t, F u j t ∈ TangleB.openBox w h) :
    BoxJoined (TangleB.ofLink w h hw hh (F 0) (hbox 0))
      (TangleB.ofLink w h hw hh (F 1) (hbox 1)) :=
  ⟨fun u => TangleB.ofLink w h hw hh (F u) (hbox u),
    ⟨fun _ => rfl, fun _ => rfl, fun i => i.elim0, fun j =>
      (hF j).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))⟩, rfl, rfl⟩

/-- **Isotopic links in one box.** If the links of two closed tangles in one box are isotopic,
then the tangles are joined by three smooth families of closed tangles in this box. -/
theorem exists_boxChain_of_isotopicB {T T' : TangleB 0 c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hiso : T.circleLink.IsotopicB T'.circleLink) :
    ∃ T₁ T₂ : TangleB 0 c, BoxJoined T T₁ ∧ BoxJoined T₁ T₂ ∧ BoxJoined T₂ T' := by
  obtain ⟨G, hG, hG0, hG1⟩ := hiso
  replace hG := fun j => Knot.Link.contMDiff_prod_iff_contDiff.1 (hG j)
  obtain ⟨w, hw', rfl⟩ : ∃ w, T'.width = w ∧ T.width = w := ⟨_, rfl, hw⟩
  obtain ⟨h, hh', rfl⟩ : ∃ h, T'.height = h ∧ T.height = h := ⟨_, rfl, hh⟩
  have hwp := T.width_pos
  have hhp := T.height_pos
  have hopen : IsOpen (TangleB.openBox T.width T.height) := by
    rw [openBox_eq]; exact isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hconv : Convex ℝ (TangleB.openBox T.width T.height) := by
    rw [openBox_eq]; exact (convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))
  obtain ⟨o, ho⟩ : ∃ o, o ∈ TangleB.openBox T.width T.height :=
    ⟨(T.width / 2, 0, T.height / 2), by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen o ho
  -- the clamped isotopy stays in a bounded set
  have hK : ∀ j, ∃ R, ∀ u t, ‖G (Real.smoothTransition u) j t - o‖ ≤ R := by
    intro j
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (1, 2 * Real.pi))
      ).exists_bound_of_continuousOn ((hG j).continuous.sub continuous_const).continuousOn
    refine ⟨R, fun u t => ?_⟩
    obtain ⟨t', ht', e⟩ := ((G (Real.smoothTransition u)).periodic j).exists_mem_Ico₀
      Real.two_pi_pos t
    rw [e]
    exact hR (_, t') ⟨⟨Real.smoothTransition.nonneg u, ht'.1⟩,
      ⟨Real.smoothTransition.le_one u, ht'.2.le⟩⟩
  choose R hR using hK
  obtain ⟨s, hs, hs1, hsR⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ j, s * R j < ε := by
    have hsum : ∀ j, R j ≤ ∑ i, |R i| := fun j => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |R i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))
    have h0 : (0 : ℝ) ≤ ∑ i, |R i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    refine ⟨min 1 (ε / (∑ i, |R i| + 1)), lt_min one_pos (by positivity), min_le_left _ _,
      fun j => ?_⟩
    have h1 := (le_div_iff₀ (by linarith : (0 : ℝ) < ∑ i, |R i| + 1)).1
      (min_le_right 1 (ε / (∑ i, |R i| + 1)))
    have h2 : 0 < min 1 (ε / (∑ i, |R i| + 1)) := lt_min one_pos (by positivity)
    nlinarith [hsum j]
  have hsmall : ∀ u j t, o + s • (G (Real.smoothTransition u) j t - o) ∈
      TangleB.openBox T.width T.height := fun u j t => hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hR j u t) hs.le) (hsR j))
  -- the ratio along the contraction
  have hρ : ∀ u, 0 < 1 - Real.smoothTransition u * (1 - s) := fun u => by
    nlinarith [Real.smoothTransition.le_one u, Real.smoothTransition.nonneg u]
  have hin : ∀ (S : TangleB 0 c), S.width = T.width → S.height = T.height → ∀ u j t,
      o + (1 - Real.smoothTransition u * (1 - s)) • (S.circleLink j t - o) ∈
        TangleB.openBox T.width T.height := fun S e1 e2 u j t => by
    refine hconv.add_smul_sub_mem ho ?_ ⟨(hρ u).le, ?_⟩
    · rw [← e1, ← e2, TangleB.circleLink_apply]
      exact S.circle_mem_openBox j _
    · nlinarith [Real.smoothTransition.le_one u, Real.smoothTransition.nonneg u]
  have hsm : ∀ (S : TangleB 0 c) j, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      o + (1 - Real.smoothTransition p.1 * (1 - s)) • (S.circleLink j p.2 - o) := fun S j =>
    contDiff_const.add ((contDiff_const.sub ((Real.smoothTransition.contDiff.comp
      contDiff_fst).mul contDiff_const)).smul
      (((S.circleLink.contDiff j).comp contDiff_snd).sub contDiff_const))
  -- contraction, the scaled isotopy, expansion
  let F₀ : ℝ → Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) c := fun u =>
    scaleLink o (hρ u).ne' T.circleLink
  let F₁ : ℝ → Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) c := fun u =>
    scaleLink o hs.ne' (G (Real.smoothTransition u))
  let F₂ : ℝ → Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) c := fun u =>
    scaleLink o (hρ (1 - u)).ne' T'.circleLink
  have hbox₂ : ∀ u j t, F₂ u j t ∈ TangleB.openBox T.width T.height := fun u =>
    hin T' hw' hh' (1 - u)
  have j0 := boxJoined_ofLink hwp hhp F₀ (hsm T) (hin T rfl rfl)
  have j1 := boxJoined_ofLink hwp hhp F₁ (fun j => contDiff_const.add
    ((((hG j).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      contDiff_snd)).sub contDiff_const).const_smul s)) hsmall
  have j2 := boxJoined_ofLink hwp hhp F₂
    (fun j => (hsm T' j).comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)) hbox₂
  have e0 : F₀ 0 = T.circleLink := Knot.Link.ext fun j t => by
    show o + (1 - Real.smoothTransition 0 * (1 - s)) • (T.circleLink j t - o) = _
    simp
  have e01 : F₀ 1 = F₁ 0 := Knot.Link.ext fun j t => by
    show o + (1 - Real.smoothTransition 1 * (1 - s)) • (T.circleLink j t - o) =
      o + s • (G (Real.smoothTransition 0) j t - o)
    simp [hG0]
  have e12 : F₁ 1 = F₂ 0 := Knot.Link.ext fun j t => by
    show o + s • (G (Real.smoothTransition 1) j t - o) =
      o + (1 - Real.smoothTransition (1 - 0) * (1 - s)) • (T'.circleLink j t - o)
    simp [hG1]
  have e2 : F₂ 1 = T'.circleLink := Knot.Link.ext fun j t => by
    show o + (1 - Real.smoothTransition (1 - 1) * (1 - s)) • (T'.circleLink j t - o) = _
    simp
  simp only [e01, e12] at j0 j1
  refine ⟨_, _, ?_, j1, ?_⟩
  · convert j0 using 2
    exact (TangleB.ext_of rfl rfl (fun i => i.elim0) fun j t => by
      show T.circle j t = F₀ 0 j (2 * Real.pi * t)
      rw [e0, TangleB.circleLink_apply]
      congr 1
      field_simp)
  · convert j2 using 2
    exact (TangleB.ext_of hw' hh' (fun i => i.elim0) fun j t => by
      show T'.circle j t = F₂ 1 j (2 * Real.pi * t)
      rw [e2, TangleB.circleLink_apply]
      congr 1
      field_simp)

end QuiverSeries
