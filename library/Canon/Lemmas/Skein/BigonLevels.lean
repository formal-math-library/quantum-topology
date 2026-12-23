/-
Isotopies of parallel arcs across the thickened strip.
-/
import Canon.Lemmas.Skein.BigonArcs
import Canon.Skein.TangleMonoid

/-!
# Isotopies of parallel arcs across the thickened strip

The stated tangle of parallel arcs across the thickened strip (`Skein.Bigon.levelTangle`) depends,
up to isotopy, only on the order of the levels of the arcs and on the orders of their heights on
the two edges of the strip; and a stack of two families of parallel arcs is again a family of
parallel arcs.

## Main results

* `Skein.Bigon.isSmoothBandDeformation_levelBand_of_contDiff`: parallel bands whose levels and
  heights depend smoothly on a parameter form a smooth deformation.
* `Skein.Bigon.isotopic_levelTangle`: parallel arcs with the same orders of levels, of left
  heights and of right heights are isotopic.
* `Skein.Bigon.isotopic_stack_levelTangle`: the stack of parallel arcs above lower parallel arcs
  is the family of all these arcs.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

variable {n : ℕ} {L : Type*}

/-- Parallel bands whose levels and heights on the two edges depend smoothly on a parameter form
a smooth deformation. -/
theorem isSmoothBandDeformation_levelBand_of_contDiff {y hl hr : ℝ → Fin n → ℝ}
    (hy : ∀ j, ContDiff ℝ ∞ fun u => y u j) (hhl : ∀ j, ContDiff ℝ ∞ fun u => hl u j)
    (hhr : ∀ j, ContDiff ℝ ∞ fun u => hr u j)
    (c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    IsSmoothBandDeformation (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (fun _ => c)
      (fun u => levelBand (y u) (hl u) (hr u)) := by
  refine ⟨fun i => i.elim0, fun j => ?_⟩
  have hproj : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 1) ∞
      (fun p : ℝ × ℝ × ℝ => projIcc (0 : ℝ) 1 zero_le_one p.2.1) (univ ×ˢ bandRect) :=
    contMDiffOn_projIcc.comp (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn
      fun p hp => hp.2.1
  have hlev : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ × ℝ => y p.1 j) :=
    ((hy j).comp contDiff_fst).contMDiff
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => hl p.1 j) := (hhl j).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => hr p.1 j) := (hhr j).comp contDiff_fst
  have hht : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × ℝ × ℝ => hl p.1 j + (hr p.1 j - hl p.1 j) * p.2.1 + 1 / 4 * p.2.2) := by
    refine ContDiff.contMDiff ?_
    fun_prop
  exact (hproj.prodMk hlev.contMDiffOn).prodMk hht.contMDiffOn

/-- A strict inequality between two pairs of reals persists along the segments joining them. -/
theorem convex_lt {a b a' b' u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h : a < b) (h' : a' < b') :
    (1 - u) * a + u * a' < (1 - u) * b + u * b' := by
  obtain ⟨h0, h1⟩ := hu
  rcases le_total u (1 / 2) with hu' | hu'
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h'.le), mul_pos (by linarith : (0 : ℝ) < 1 - u)
      (sub_pos.2 h)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h.le), mul_pos (by linarith : (0 : ℝ) < u)
      (sub_pos.2 h')]

/-- A gap of at least `1` between two pairs of reals persists along the segments joining them. -/
theorem convex_add_one_le {a b a' b' u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h : a + 1 ≤ b)
    (h' : a' + 1 ≤ b') : (1 - u) * a + u * a' + 1 ≤ (1 - u) * b + u * b' := by
  obtain ⟨h0, h1⟩ := hu
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h'), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]

/-- Heights at distance at least `1` from each other, in the same order as other such heights,
stay at distance at least `1` along the segments joining them to the others. -/
theorem one_le_abs_convex_sub {h h' : Fin n → ℝ} (hh : ∀ i j, i ≠ j → 1 ≤ |h i - h j|)
    (hh' : ∀ i j, i ≠ j → 1 ≤ |h' i - h' j|) (e : ∀ i j, h i < h j ↔ h' i < h' j) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (i j : Fin n) (hij : i ≠ j) :
    1 ≤ |((1 - u) * h i + u * h' i) - ((1 - u) * h j + u * h' j)| := by
  have key : ∀ i j : Fin n, i ≠ j → h i < h j →
      1 ≤ |((1 - u) * h i + u * h' i) - ((1 - u) * h j + u * h' j)| := by
    intro i j hij hlt
    have hlt' : h' i < h' j := (e i j).1 hlt
    have h1 : h i + 1 ≤ h j := by
      have := hh i j hij
      rw [abs_of_neg (sub_neg.2 hlt)] at this
      linarith
    have h1' : h' i + 1 ≤ h' j := by
      have := hh' i j hij
      rw [abs_of_neg (sub_neg.2 hlt')] at this
      linarith
    have := convex_add_one_le hu h1 h1'
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  rcases lt_trichotomy (h i) (h j) with hlt | heq | hgt
  · exact key i j hij hlt
  · have := hh i j hij
    rw [heq, sub_self, abs_zero] at this
    exact absurd this (by norm_num)
  · rw [abs_sub_comm]
    exact key j i (Ne.symm hij) hgt

/-- Parallel arcs whose levels, left heights and right heights are in the same order are
isotopic. -/
theorem isotopic_levelTangle {y hl hr y' hl' hr' : Fin n → ℝ}
    (hy : Function.Injective y) (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|)
    (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (hy' : Function.Injective y') (hL' : ∀ i j, i ≠ j → 1 ≤ |hl' i - hl' j|)
    (hR' : ∀ i j, i ≠ j → 1 ≤ |hr' i - hr' j|)
    (ey : ∀ i j, y i < y j ↔ y' i < y' j) (el : ∀ i j, hl i < hl j ↔ hl' i < hl' j)
    (er : ∀ i j, hr i < hr j ↔ hr' i < hr' j) (σ : Fin n → Bool → L) :
    (levelTangle y hl hr hy hL hR σ).IsotopicB (levelTangle y' hl' hr' hy' hL' hR' σ) := by
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1,
      Function.Injective fun j : Fin n => (1 - u) * y j + u * y' j := by
    intro u hu i j hij
    by_contra hne
    rcases lt_trichotomy (y i) (y j) with hlt | heq | hgt
    · exact (convex_lt hu hlt ((ey i j).1 hlt)).ne hij
    · exact hne (hy heq)
    · exact (convex_lt hu hgt ((ey j i).1 hgt)).ne' hij
  refine ⟨0, n, fun _ i => i.elim0,
    fun u => levelBand (fun j => (1 - u) * y j + u * y' j)
      (fun j => (1 - u) * hl j + u * hl' j) (fun j => (1 - u) * hr j + u * hr' j), σ,
    isSmoothBandDeformation_levelBand_of_contDiff (fun j => by fun_prop) (fun j => by fun_prop)
      (fun j => by fun_prop) _,
    fun u hu => isTangleParam_levelBand (hinj u hu) (one_le_abs_convex_sub hL hL' el hu)
      (one_le_abs_convex_sub hR hR' er hu) _, ?_, ?_⟩
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    rfl
  · simp only [sub_self, zero_mul, one_mul, zero_add]
    rfl

/-- The parallel bands of two families put side by side are the parallel bands of the appended
levels and heights. -/
theorem levelBand_append {k l : ℕ} (y₁ hl₁ hr₁ : Fin k → ℝ) (y₂ hl₂ hr₂ : Fin l → ℝ) :
    levelBand (Fin.append y₁ y₂) (Fin.append hl₁ hl₂) (Fin.append hr₁ hr₂) =
      Fin.append (levelBand y₁ hl₁ hr₁) (levelBand y₂ hl₂ hr₂) := by
  funext j
  induction j using Fin.addCases with
  | left i => simp only [levelBand, Fin.append_left]
  | right i => simp only [levelBand, Fin.append_right]

/-- Parallel bands lifted by a constant are the parallel bands with the heights raised by the
constant. -/
theorem comp_levelBand_add (y hl hr : Fin n → ℝ) (C : ℝ) :
    (fun j => Prod.map (id : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ) (fun h : ℝ => h + C) ∘
        levelBand y hl hr j) =
      levelBand y (fun j => hl j + C) (fun j => hr j + C) := by
  funext j p
  simp only [levelBand, verticalBand, Function.comp_apply, Prod.map_apply, id_eq]
  refine Prod.ext rfl ?_
  simp only
  ring

/-- The heights of the points of a band between the heights `a` and `b` are bounded by
`|a| + |b| + 1 / 4`. -/
theorem abs_le_of_abs_sub_le {a b x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (h : |t - (a + (b - a) * x)| ≤ 1 / 4) : |t| ≤ |a| + |b| + 1 / 4 := by
  obtain ⟨h0, h1⟩ := hx
  have hm : |a + (b - a) * x| ≤ |a| + |b| := by
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith [neg_abs_le a] : (0 : ℝ) ≤ a + |a|),
        mul_nonneg h0 (by linarith [neg_abs_le b] : (0 : ℝ) ≤ b + |b|),
        mul_nonneg h0 (abs_nonneg a), mul_nonneg (sub_nonneg.2 h1) (abs_nonneg b)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (le_abs_self a)),
        mul_nonneg h0 (sub_nonneg.2 (le_abs_self b)),
        mul_nonneg h0 (abs_nonneg a), mul_nonneg (sub_nonneg.2 h1) (abs_nonneg b)]
  have h2 : |t| ≤ |t - (a + (b - a) * x)| + |a + (b - a) * x| := by
    have := abs_add_le (t - (a + (b - a) * x)) (a + (b - a) * x)
    rwa [sub_add_cancel] at this
  linarith

/-- Heights of a family lying above those of a second family, each family with gaps at least
`1`: the appended heights have gaps at least `1`. -/
theorem one_le_abs_append_sub {k l : ℕ} {h₁ : Fin k → ℝ} {h₂ : Fin l → ℝ}
    (hh₁ : ∀ i j, i ≠ j → 1 ≤ |h₁ i - h₁ j|) (hh₂ : ∀ i j, i ≠ j → 1 ≤ |h₂ i - h₂ j|)
    (h : ∀ i j, h₂ j + 1 ≤ h₁ i) (i j : Fin (k + l)) (hij : i ≠ j) :
    1 ≤ |Fin.append h₁ h₂ i - Fin.append h₁ h₂ j| := by
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      exact hh₁ i j fun e => hij (by rw [e])
    | right j =>
      simp only [Fin.append_left, Fin.append_right]
      exact le_trans (by linarith [h i j]) (le_abs_self _)
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left, Fin.append_right]
      rw [abs_sub_comm]
      exact le_trans (by linarith [h j i]) (le_abs_self _)
    | right j =>
      simp only [Fin.append_right]
      exact hh₂ i j fun e => hij (by rw [e])

/-- Raising the heights of the upper of two families by a nonnegative constant does not change
the order of the appended heights. -/
theorem append_add_lt_iff {k l : ℕ} {h₁ : Fin k → ℝ} {h₂ : Fin l → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j, h₂ j + 1 ≤ h₁ i) (i j : Fin (k + l)) :
    Fin.append (fun i => h₁ i + C) h₂ i < Fin.append (fun i => h₁ i + C) h₂ j ↔
      Fin.append h₁ h₂ i < Fin.append h₁ h₂ j := by
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      exact add_lt_add_iff_right C
    | right j =>
      simp only [Fin.append_left, Fin.append_right]
      constructor <;> intro h' <;> linarith [h i j]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left, Fin.append_right]
      constructor <;> intro _ <;> linarith [h j i]
    | right j =>
      simp only [Fin.append_right]

/-- Parallel arcs stacked above parallel arcs: if every arc of the first family is higher
than every arc of the second family on both edges, the stack of the first above the second is
isotopic to the parallel arcs of the two families together. -/
theorem isotopic_stack_levelTangle {k l : ℕ} {y₁ hl₁ hr₁ : Fin k → ℝ} {y₂ hl₂ hr₂ : Fin l → ℝ}
    (hy₁ : Function.Injective y₁) (hL₁ : ∀ i j, i ≠ j → 1 ≤ |hl₁ i - hl₁ j|)
    (hR₁ : ∀ i j, i ≠ j → 1 ≤ |hr₁ i - hr₁ j|)
    (hy₂ : Function.Injective y₂) (hL₂ : ∀ i j, i ≠ j → 1 ≤ |hl₂ i - hl₂ j|)
    (hR₂ : ∀ i j, i ≠ j → 1 ≤ |hr₂ i - hr₂ j|)
    (hy : Function.Injective (Fin.append y₁ y₂))
    (hL : ∀ i j, i ≠ j → 1 ≤ |Fin.append hl₁ hl₂ i - Fin.append hl₁ hl₂ j|)
    (hR : ∀ i j, i ≠ j → 1 ≤ |Fin.append hr₁ hr₂ i - Fin.append hr₁ hr₂ j|)
    (hl : ∀ i j, hl₂ j + 1 ≤ hl₁ i) (hr : ∀ i j, hr₂ j + 1 ≤ hr₁ i)
    (σ₁ : Fin k → Bool → L) (σ₂ : Fin l → Bool → L) :
    (Quot.mk _ ((levelTangle y₁ hl₁ hr₁ hy₁ hL₁ hR₁ σ₁).stack
        (levelTangle y₂ hl₂ hr₂ hy₂ hL₂ hR₂ σ₂)) :
      StatedTangle.Class ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L) =
      Quot.mk _ (levelTangle (Fin.append y₁ y₂) (Fin.append hl₁ hl₂) (Fin.append hr₁ hr₂)
        hy hL hR (Fin.append σ₁ σ₂)) := by
  -- bounds for the heights of the two families
  set B₁ : ℝ := ∑ i, (|hl₁ i| + |hr₁ i|) with hB₁
  set B₂ : ℝ := ∑ j, (|hl₂ j| + |hr₂ j|) with hB₂
  have hB₁i : ∀ i, |hl₁ i| + |hr₁ i| ≤ B₁ := fun i =>
    Finset.single_le_sum (f := fun i => |hl₁ i| + |hr₁ i|) (fun i _ => by positivity)
      (Finset.mem_univ i)
  have hB₂j : ∀ j, |hl₂ j| + |hr₂ j| ≤ B₂ := fun j =>
    Finset.single_le_sum (f := fun j => |hl₂ j| + |hr₂ j|) (fun j _ => by positivity)
      (Finset.mem_univ j)
  have hB₁0 : 0 ≤ B₁ := Finset.sum_nonneg fun i _ => by positivity
  have hB₂0 : 0 ≤ B₂ := Finset.sum_nonneg fun j _ => by positivity
  set C : ℝ := B₁ + B₂ + 2 with hC
  have hC0 : 0 ≤ C := by linarith
  set c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ := fun i => i.elim0 with hc
  -- the two families of height changes
  set H₁ : ℝ → ℝ → ℝ := Height.mix Height.up (fun h => h + C) with hH₁
  set H₂ : ℝ → ℝ → ℝ := Height.mix Height.down id with hH₂
  have hadd : ContDiff ℝ ∞ (fun h : ℝ => h + C) := by fun_prop
  have hdadd : ∀ t : ℝ, 0 < deriv (fun h : ℝ => h + C) t := fun t => by
    simp
  have hcH₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ => H₁ q.1 q.2 :=
    Height.contDiff_mix Height.contDiff_up hadd
  have hcH₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ => H₂ q.1 q.2 :=
    Height.contDiff_mix Height.contDiff_down contDiff_id
  have hdH₁ : ∀ u t, 0 < deriv (H₁ u) t :=
    Height.deriv_mix_pos Height.differentiable_up (hadd.differentiable (by simp))
      Height.deriv_up_pos hdadd
  have hdH₂ : ∀ u t, 0 < deriv (H₂ u) t :=
    Height.deriv_mix_pos Height.differentiable_down differentiable_id
      Height.deriv_down_pos Height.deriv_id_pos
  have hsep : ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ p ∈ bandSystemSet c (levelBand y₁ hl₁ hr₁),
      ∀ q ∈ bandSystemSet c (levelBand y₂ hl₂ hr₂), H₁ u p.2 ≠ H₂ u q.2 := by
    intro u _ p hp q hq
    obtain ⟨i, -, hi⟩ := (mem_bandSystemSet_levelBand _ _ _ c p).1 hp
    obtain ⟨j, -, hj⟩ := (mem_bandSystemSet_levelBand _ _ _ c q).1 hq
    have hp2 : -B₁ - 1 / 4 ≤ p.2 := by
      have := (abs_le.1 (abs_le_of_abs_sub_le p.1.1.2 hi)).1
      linarith [hB₁i i]
    have hq2 : q.2 ≤ B₂ + 1 / 4 := by
      have := (abs_le.1 (abs_le_of_abs_sub_le q.1.1.2 hj)).2
      linarith [hB₂j j]
    have hlow : (1 - Real.smoothTransition u) * 0 + Real.smoothTransition u * (B₂ + 1)
        < H₁ u p.2 :=
      Height.lt_mix (h₀ := Height.up) (h₁ := fun h => h + C) (Height.up_pos _)
        (by show B₂ + 1 < p.2 + C; linarith) u
    have hupp : H₂ u q.2
        < (1 - Real.smoothTransition u) * 0 + Real.smoothTransition u * (B₂ + 1) :=
      Height.mix_lt (h₀ := Height.down) (h₁ := id) (Height.down_neg _)
        (by show q.2 < B₂ + 1; linarith) u
    exact (hupp.trans hlow).ne'
  have ht₁ := isTangleParam_levelBand hy₁ hL₁ hR₁ c
  have ht₂ := isTangleParam_levelBand hy₂ hL₂ hR₂ c
  obtain ⟨hs, ht⟩ := TangleStack.layers_deformation
    (X := ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
    (c₁ := fun _ => c) (a₁ := fun _ => levelBand y₁ hl₁ hr₁)
    (c₂ := fun _ => c) (a₂ := fun _ => levelBand y₂ hl₂ hr₂) (H₁ := H₁) (H₂ := H₂)
    (TangleStack.isSmoothBandDeformation_const ht₁.1) (fun _ _ => ht₁)
    (TangleStack.isSmoothBandDeformation_const ht₂.1) (fun _ _ => ht₂) hcH₁ hdH₁ hcH₂ hdH₂ hsep
  -- the intermediate family: the first arcs raised by `C`
  have hLC : ∀ i j, i ≠ j →
      1 ≤ |Fin.append (fun i => hl₁ i + C) hl₂ i - Fin.append (fun i => hl₁ i + C) hl₂ j| :=
    one_le_abs_append_sub (fun i j hij => by simpa using hL₁ i j hij) hL₂
      fun i j => by linarith [hl i j]
  have hRC : ∀ i j, i ≠ j →
      1 ≤ |Fin.append (fun i => hr₁ i + C) hr₂ i - Fin.append (fun i => hr₁ i + C) hr₂ j| :=
    one_le_abs_append_sub (fun i j hij => by simpa using hR₁ i j hij) hR₂
      fun i j => by linarith [hr i j]
  have h1 : ((levelTangle y₁ hl₁ hr₁ hy₁ hL₁ hR₁ σ₁).stack
      (levelTangle y₂ hl₂ hr₂ hy₂ hL₂ hR₂ σ₂)).IsotopicB
      (levelTangle (Fin.append y₁ y₂) (Fin.append (fun i => hl₁ i + C) hl₂)
        (Fin.append (fun i => hr₁ i + C) hr₂) hy hLC hRC (Fin.append σ₁ σ₂)) := by
    refine ⟨0 + 0, k + l, _, _, Fin.append σ₁ σ₂, hs, ht, ?_, ?_⟩
    · have e₁ : H₁ 0 = Height.up := funext (Height.mix_zero _ _)
      have e₂ : H₂ 0 = Height.down := funext (Height.mix_zero _ _)
      refine Prod.ext ?_ (funext fun l => ?_)
      · simp only [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp, e₁, e₂]
        rfl
      · simp only [TangleStack.bandEnds_append, TangleStack.bandEnds_comp, e₁, e₂]
        rfl
    · have e₁ : H₁ 1 = fun h : ℝ => h + C := funext (Height.mix_one _ _)
      have e₂ : H₂ 1 = id := funext (Height.mix_one _ _)
      have key : ∀ (c' : Fin (0 + 0) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
          (a' : Fin (k + l) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ),
          a' = levelBand (Fin.append y₁ y₂) (Fin.append (fun i => hl₁ i + C) hl₂)
            (Fin.append (fun i => hr₁ i + C) hr₂) →
          (levelTangle (Fin.append y₁ y₂) (Fin.append (fun i => hl₁ i + C) hl₂)
            (Fin.append (fun i => hr₁ i + C) hr₂) hy hLC hRC (Fin.append σ₁ σ₂)).1 =
            (bandSystemSet c' a', bandEnds a' (Fin.append σ₁ σ₂)) := by
        rintro c' a' rfl
        have hc' : c' = fun i => i.elim0 := funext fun i => i.elim0
        rw [hc']
        rfl
      refine key _ _ ?_
      simp only [e₁, e₂]
      rw [levelBand_append, comp_levelBand_add]
      congr 1
  have h2 := isotopic_levelTangle hy hLC hRC hy hL hR (fun _ _ => Iff.rfl)
    (append_add_lt_iff hC0 hl) (append_add_lt_iff hC0 hr) (Fin.append σ₁ σ₂)
  exact (Quot.sound h1).trans (Quot.sound h2)

end Bigon

end Skein
