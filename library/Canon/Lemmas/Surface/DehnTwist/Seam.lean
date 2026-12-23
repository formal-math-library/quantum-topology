/-
The seam lemma for a twist: a closed curve which meets the seam of a collar only in passing
from one side to the other, and the same curve with the seam inserted at the passages.
-/
import Canon.Lemmas.Surface.NormalCurve.ClosedStripHomotopy

/-!
# The seam lemma for a twist

Let `τ : ℝ × ℝ → S` be a band of a Hausdorff space `S`, of period `1` in its first variable,
with *seam* the curve `s ↦ τ (s, 0)`, and let `Ψ` be a self-map of `S` which is joined to the
identity by a family `K a`, `K 0 = Ψ`, `K 1 = id`, which is continuous away from the seam, is
the identity on the side `τ (ℝ × (0, 1])` of the seam and turns the side `τ (ℝ × [-1/3, 0))` by
the angle `ε a`, `ε = ±1`.  A twist of the collar `τ (ℝ × [-1, 0])` of the seam, or its
inverse, is such a map.

For a closed curve `Λ` the family `K a ∘ Λ` joins `Ψ ∘ Λ` to `Λ` as long as `Λ` stays off the
seam, and it breaks where `Λ` passes through the seam from one side to the other: the two ends
move apart along the seam, by the angle `ε a`.  Filling the gap with the arc of the seam between
them gives a homotopy from `Ψ ∘ Λ` to the curve `Λ` with one turn around the seam inserted at
every passage.

The statement is made on strips, so that the passages need not be enumerated: the line is cut
by a periodic sequence of times into intervals, on each of which the curve is either off the
seam, except possibly at its ends, where it arrives from one side of the seam at the base
point `τ (s₄, 0)`; or pauses at the base point, while the second curve runs along the seam.
The ends of the intervals carry *phases*: the phase of an end on the seam is `0` if the curve
arrives there from the side `τ (ℝ × (0, 1])` and `ε` if it arrives from the side
`τ (ℝ × [-1/3, 0))`, and along a pause the second curve runs along the seam from the phase of
its start to the phase of its end.

## Main statements

* `Surface.loopHomotopic_of_seam`: the seam lemma.
-/

open Set Filter Topology

noncomputable section

namespace Surface

variable {S : Type*}

/-- The seam of a band of period `1` is the image of one period. -/
theorem range_seam_eq_image {τ : ℝ × ℝ → S} (hτper : ∀ s t, τ (s + 1, t) = τ (s, t)) :
    (range fun s => τ (s, 0)) = (fun s => τ (s, 0)) '' Icc 0 1 := by
  have hper : Function.Periodic (fun s => τ (s, 0)) 1 := fun s => hτper s 0
  have h := hper.image_Icc zero_lt_one 0
  rw [zero_add] at h
  exact h.symm

variable [TopologicalSpace S]

/-- The seam of a band of period `1` of a Hausdorff space is closed. -/
theorem isClosed_range_seam [T2Space S] {τ : ℝ × ℝ → S} (hτ : Continuous τ)
    (hτper : ∀ s t, τ (s + 1, t) = τ (s, t)) : IsClosed (range fun s => τ (s, 0)) := by
  rw [range_seam_eq_image hτper]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

/-- A map which agrees near a point, on a set, with a map that is continuous within the set at
the point is continuous within the set at the point. -/
theorem continuousWithinAt_of_eqOn_inter {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {G g : X → Y} {s O : Set X} {x : X} (hO : O ∈ 𝓝 x) (hx : x ∈ s)
    (hg : ContinuousWithinAt g (s ∩ O) x) (heq : ∀ p ∈ s ∩ O, G p = g p) :
    ContinuousWithinAt G s x :=
  ((continuousWithinAt_inter hO).1 hg).congr_of_eventuallyEq
    (eventually_nhdsWithin_iff.2 (mem_of_superset hO fun p hpO hps => heq p ⟨hps, hpO⟩))
    (heq x ⟨hx, mem_of_mem_nhds hO⟩)

/-- **The seam lemma.**  Let `τ` be a band of period `1` of a Hausdorff space, with the seam
`s ↦ τ (s, 0)`, and let `K a` be a family of maps from `K 0 = Ψ` to `K 1 = id` which is
continuous away from the seam, is the identity on the side `τ (ℝ × (0, 1])` and the rotation
by `ε a` on the side `τ (ℝ × [-1/3, 0))`, where `ε = ±1`; let `rot` be the rotation of the band.
Let the line be cut by the times `u j`, with `M` of them in each period, and let `Λ` be a closed
curve such that on every interval `[u j, u (j + 1)]`

* either `Λ` is off the seam strictly inside the interval, the curve `δ` agrees with `Λ` on
  it, and at each end of the interval which lies on the seam the curve `Λ` is at the base
  point `τ (s₄, 0)` and arrives there from the side `τ (ℝ × (0, 1])`, the phase `c` of the end
  being `0`, or from the side `τ (ℝ × [-1/3, 0))`, the phase of the end being `ε`;
* or `Λ` stays at the base point, and `δ` runs along the seam, `δ s = τ (s₄ + w j s, 0)`, for
  a continuous function `w j` from the phase of the start of the interval to the phase of its
  end.

Then `Ψ ∘ Λ` is freely homotopic to `δ`. -/
theorem loopHomotopic_of_seam [T2Space S] {τ : ℝ × ℝ → S} {K rot : ℝ × S → S} {Ψ : S → S}
    {ε s₄ : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hτ : Continuous τ) (hτper : ∀ s t, τ (s + 1, t) = τ (s, t))
    (hK0 : ∀ x, K (0, x) = Ψ x) (hK1 : ∀ x, K (1, x) = x)
    (hKc : ContinuousOn K (univ ×ˢ (range fun s => τ (s, 0))ᶜ))
    (hKout : ∀ a s t, 0 < t → t ≤ 1 → K (a, τ (s, t)) = τ (s, t))
    (hKin : ∀ a s t, -(1 / 3 : ℝ) ≤ t → t < 0 → K (a, τ (s, t)) = τ (s + ε * a, t))
    (hΨ : ∀ s, Ψ (τ (s, 0)) = τ (s, 0))
    (hrot : ContinuousOn rot (univ ×ˢ (τ '' (univ ×ˢ Icc (-1) 1))))
    (hrotτ : ∀ a s t, |t| ≤ 1 → rot (a, τ (s, t)) = τ (s + a, t))
    {M : ℕ} (hM : 0 < M) {u : ℤ → ℝ} (hu : StrictMono u) (huadd : ∀ j, u (j + M) = u j + 1)
    {Λ δ : ℝ → S} (hΛ : Continuous Λ) (hΛper : Function.Periodic Λ 1)
    {c : ℤ → ℝ} (hc : ∀ j, c (j + M) = c j) {w : ℤ → ℝ → ℝ}
    (hw : ∀ j s, w (j + M) (s + 1) = w j s)
    (hstrip : ∀ j,
      ((∀ s ∈ Ioo (u j) (u (j + 1)), Λ s ∉ range fun s => τ (s, 0)) ∧
        (∀ s ∈ Icc (u j) (u (j + 1)), δ s = Λ s) ∧
        (Λ (u j) ∈ (range fun s => τ (s, 0)) → Λ (u j) = τ (s₄, 0) ∧
          ((c j = 0 ∧ ∀ᶠ s in 𝓝[>] (u j), Λ s ∈ τ '' (univ ×ˢ Ioc 0 1)) ∨
           (c j = ε ∧ ∀ᶠ s in 𝓝[>] (u j), Λ s ∈ τ '' (univ ×ˢ Ico (-(1 / 3)) 0)))) ∧
        (Λ (u (j + 1)) ∈ (range fun s => τ (s, 0)) → Λ (u (j + 1)) = τ (s₄, 0) ∧
          ((c (j + 1) = 0 ∧ ∀ᶠ s in 𝓝[<] (u (j + 1)), Λ s ∈ τ '' (univ ×ˢ Ioc 0 1)) ∨
           (c (j + 1) = ε ∧
              ∀ᶠ s in 𝓝[<] (u (j + 1)), Λ s ∈ τ '' (univ ×ˢ Ico (-(1 / 3)) 0))))) ∨
      ((∀ s ∈ Icc (u j) (u (j + 1)), Λ s = τ (s₄, 0)) ∧
        ContinuousOn (w j) (Icc (u j) (u (j + 1))) ∧ w j (u j) = c j ∧
        w j (u (j + 1)) = c (j + 1) ∧
        ∀ s ∈ Icc (u j) (u (j + 1)), δ s = τ (s₄ + w j s, 0))) :
    LoopHomotopic (fun s => Ψ (Λ s)) δ := by
  classical
  set seam : Set S := range fun s => τ (s, 0) with hseam
  have hcl : IsClosed seam := isClosed_range_seam hτ hτper
  have hlt : ∀ j, u j < u (j + 1) := fun j => hu (lt_add_one j)
  have hper : Function.Periodic (fun s => τ (s, 0)) 1 := fun s => hτper s 0
  have hmemseam : τ (s₄, 0) ∈ seam := ⟨s₄, rfl⟩
  -- the points of the seam at the phases `0` and `ε`
  have hph : ∀ p : ℝ, (p = 0 ∨ p = ε) → τ (s₄ + p, 0) = τ (s₄, 0) := by
    rintro p (rfl | rfl)
    · rw [add_zero]
    · rcases hε with rfl | rfl
      · exact hper s₄
      · have h1 := hper (s₄ + -1)
        simp only at h1
        rw [← h1]
        congr 2
        ring
  -- the two kinds of strips
  set kind : ℤ → Prop := fun j => ∀ s ∈ Icc (u j) (u (j + 1)), Λ s = τ (s₄, 0) with hkind
  have hmid : ∀ j, (u j + u (j + 1)) / 2 ∈ Ioo (u j) (u (j + 1)) := fun j =>
    ⟨by linarith [hlt j], by linarith [hlt j]⟩
  have hA : ∀ j, ¬ kind j →
      (∀ s ∈ Ioo (u j) (u (j + 1)), Λ s ∉ seam) ∧
      (∀ s ∈ Icc (u j) (u (j + 1)), δ s = Λ s) ∧
      (Λ (u j) ∈ seam → Λ (u j) = τ (s₄, 0) ∧
        ((c j = 0 ∧ ∀ᶠ s in 𝓝[>] (u j), Λ s ∈ τ '' (univ ×ˢ Ioc 0 1)) ∨
         (c j = ε ∧ ∀ᶠ s in 𝓝[>] (u j), Λ s ∈ τ '' (univ ×ˢ Ico (-(1 / 3)) 0)))) ∧
      (Λ (u (j + 1)) ∈ seam → Λ (u (j + 1)) = τ (s₄, 0) ∧
        ((c (j + 1) = 0 ∧ ∀ᶠ s in 𝓝[<] (u (j + 1)), Λ s ∈ τ '' (univ ×ˢ Ioc 0 1)) ∨
         (c (j + 1) = ε ∧
            ∀ᶠ s in 𝓝[<] (u (j + 1)), Λ s ∈ τ '' (univ ×ˢ Ico (-(1 / 3)) 0)))) := by
    intro j hk
    rcases hstrip j with h | h
    · exact h
    · exact absurd h.1 hk
  have hB : ∀ j, kind j →
      ContinuousOn (w j) (Icc (u j) (u (j + 1))) ∧ w j (u j) = c j ∧
        w j (u (j + 1)) = c (j + 1) ∧ ∀ s ∈ Icc (u j) (u (j + 1)), δ s = τ (s₄ + w j s, 0) := by
    intro j hk
    rcases hstrip j with h | h
    · exact absurd (hk _ ⟨(hmid j).1.le, (hmid j).2.le⟩ ▸ hmemseam) (h.1 _ (hmid j))
    · exact h.2
  -- a point of a strip on the seam is the base point
  have hbase : ∀ j, ∀ s ∈ Icc (u j) (u (j + 1)), Λ s ∈ seam → Λ s = τ (s₄, 0) := by
    intro j s hs hsm
    by_cases hk : kind j
    · exact hk s hs
    · obtain ⟨hoff, -, hL, hR⟩ := hA j hk
      rcases eq_or_lt_of_le hs.1 with h1 | h1
      · rw [← h1] at hsm ⊢
        exact (hL hsm).1
      · rcases eq_or_lt_of_le hs.2 with h2 | h2
        · rw [h2] at hsm ⊢
          exact (hR hsm).1
        · exact absurd hsm (hoff s ⟨h1, h2⟩)
  -- the homotopy on the strips
  set G : ℤ → ℝ × ℝ → S := fun j p =>
    if Λ p.2 ∈ seam then
      τ (s₄ + p.1 * (if kind j then w j p.2 else if p.2 = u j then c j else c (j + 1)), 0)
    else K (p.1, Λ p.2) with hG
  have hGc : ∀ j, ContinuousOn (G j) (univ ×ˢ Icc (u j) (u (j + 1))) := by
    intro j
    by_cases hk : kind j
    · -- a pause
      obtain ⟨hwc, -, -, -⟩ := hB j hk
      have h1 : ContinuousOn (fun p : ℝ × ℝ => τ (s₄ + p.1 * w j p.2, 0))
          (univ ×ˢ Icc (u j) (u (j + 1))) := by
        refine hτ.comp_continuousOn ((continuousOn_const.add
          (continuous_fst.continuousOn.mul
            (hwc.comp continuous_snd.continuousOn fun p hp => hp.2))).prodMk continuousOn_const)
      refine h1.congr fun p hp => ?_
      simp only [hG]
      rw [if_pos (by rw [hk p.2 hp.2]; exact hmemseam), if_pos hk]
    · -- a strip off the seam
      obtain ⟨hoff, -, hL, hR⟩ := hA j hk
      rintro ⟨a₀, s₀⟩ ⟨-, hs₀⟩
      by_cases hs : Λ s₀ ∈ seam
      · have hends : s₀ = u j ∨ s₀ = u (j + 1) := by
          by_contra hne
          rw [not_or] at hne
          exact hoff s₀ ⟨lt_of_le_of_ne hs₀.1 (Ne.symm hne.1), lt_of_le_of_ne hs₀.2 hne.2⟩ hs
        rcases hends with rfl | rfl
        · -- the left end of the strip
          obtain ⟨hval, hflag⟩ := hL hs
          rcases hflag with ⟨hc0, hev⟩ | ⟨hcε, hev⟩
          · obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
            refine continuousWithinAt_of_eqOn_inter (g := fun p => Λ p.2)
              (O := univ ×ˢ Iio (min η (u (j + 1))))
              (prod_mem_nhds univ_mem (Iio_mem_nhds (lt_min hη (hlt j)))) ⟨mem_univ _, hs₀⟩
              (hΛ.comp continuous_snd).continuousWithinAt ?_
            rintro ⟨a, s⟩ ⟨⟨-, hs1⟩, -, hs2⟩
            simp only [hG]
            rcases eq_or_lt_of_le hs1.1 with h1 | h1
            · subst h1
              rw [if_pos hs, if_neg hk, if_pos rfl, hc0, mul_zero, add_zero, hval]
            · have h2 : s < u (j + 1) := lt_of_lt_of_le hs2 (min_le_right _ _)
              rw [if_neg (hoff s ⟨h1, h2⟩)]
              obtain ⟨⟨s', t'⟩, ⟨-, ht'⟩, he⟩ := hsub ⟨h1, lt_of_lt_of_le hs2 (min_le_left _ _)⟩
              rw [← he]
              exact hKout a s' t' ht'.1 ht'.2
          · obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
            refine continuousWithinAt_of_eqOn_inter (g := fun p => rot (ε * p.1, Λ p.2))
              (O := univ ×ˢ Iio (min η (u (j + 1))))
              (prod_mem_nhds univ_mem (Iio_mem_nhds (lt_min hη (hlt j)))) ⟨mem_univ _, hs₀⟩
              ?_ ?_
            · refine (hrot.comp (((continuous_const.mul continuous_fst).prodMk
                (hΛ.comp continuous_snd)).continuousOn) ?_).continuousWithinAt
                ⟨⟨mem_univ _, hs₀⟩, mem_univ _, lt_min hη (hlt j)⟩
              rintro ⟨a, s⟩ ⟨⟨-, hs1⟩, -, hs2⟩
              refine ⟨mem_univ _, ?_⟩
              rcases eq_or_lt_of_le hs1.1 with h1 | h1
              · subst h1
                change Λ (u j) ∈ _
                rw [hval]
                exact ⟨(s₄, 0), ⟨mem_univ _, by norm_num, by norm_num⟩, rfl⟩
              · obtain ⟨⟨s', t'⟩, ⟨-, ht'⟩, he⟩ :=
                  hsub ⟨h1, lt_of_lt_of_le hs2 (min_le_left _ _)⟩
                exact ⟨(s', t'), ⟨mem_univ _, by linarith [ht'.1], by linarith [ht'.2]⟩, he⟩
            · rintro ⟨a, s⟩ ⟨⟨-, hs1⟩, -, hs2⟩
              simp only [hG]
              rcases eq_or_lt_of_le hs1.1 with h1 | h1
              · subst h1
                rw [if_pos hs, if_neg hk, if_pos rfl, hcε, hval,
                  hrotτ _ _ _ (by norm_num), mul_comm]
              · have h2 : s < u (j + 1) := lt_of_lt_of_le hs2 (min_le_right _ _)
                rw [if_neg (hoff s ⟨h1, h2⟩)]
                obtain ⟨⟨s', t'⟩, ⟨-, ht'⟩, he⟩ :=
                  hsub ⟨h1, lt_of_lt_of_le hs2 (min_le_left _ _)⟩
                rw [← he, hKin a s' t' ht'.1 ht'.2,
                  hrotτ _ _ _ (abs_le.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)]
        · -- the right end of the strip
          have hne : u (j + 1) ≠ u j := (hlt j).ne'
          obtain ⟨hval, hflag⟩ := hR hs
          rcases hflag with ⟨hc0, hev⟩ | ⟨hcε, hev⟩
          · obtain ⟨η, hη, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
            refine continuousWithinAt_of_eqOn_inter (g := fun p => Λ p.2)
              (O := univ ×ˢ Ioi (max η (u j)))
              (prod_mem_nhds univ_mem (Ioi_mem_nhds (max_lt hη (hlt j)))) ⟨mem_univ _, hs₀⟩
              (hΛ.comp continuous_snd).continuousWithinAt ?_
            rintro ⟨a, s⟩ ⟨⟨-, hs1⟩, -, hs2⟩
            simp only [hG]
            rcases eq_or_lt_of_le hs1.2 with h1 | h1
            · subst h1
              rw [if_pos hs, if_neg hk, if_neg hne, hc0, mul_zero, add_zero, hval]
            · have h2 : u j < s := lt_of_le_of_lt (le_max_right _ _) hs2
              rw [if_neg (hoff s ⟨h2, h1⟩)]
              obtain ⟨⟨s', t'⟩, ⟨-, ht'⟩, he⟩ := hsub ⟨lt_of_le_of_lt (le_max_left _ _) hs2, h1⟩
              rw [← he]
              exact hKout a s' t' ht'.1 ht'.2
          · obtain ⟨η, hη, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
            refine continuousWithinAt_of_eqOn_inter (g := fun p => rot (ε * p.1, Λ p.2))
              (O := univ ×ˢ Ioi (max η (u j)))
              (prod_mem_nhds univ_mem (Ioi_mem_nhds (max_lt hη (hlt j)))) ⟨mem_univ _, hs₀⟩
              ?_ ?_
            · refine (hrot.comp (((continuous_const.mul continuous_fst).prodMk
                (hΛ.comp continuous_snd)).continuousOn) ?_).continuousWithinAt
                ⟨⟨mem_univ _, hs₀⟩, mem_univ _, max_lt hη (hlt j)⟩
              rintro ⟨a, s⟩ ⟨⟨-, hs1⟩, -, hs2⟩
              refine ⟨mem_univ _, ?_⟩
              rcases eq_or_lt_of_le hs1.2 with h1 | h1
              · subst h1
                change Λ (u (j + 1)) ∈ _
                rw [hval]
                exact ⟨(s₄, 0), ⟨mem_univ _, by norm_num, by norm_num⟩, rfl⟩
              · obtain ⟨⟨s', t'⟩, ⟨-, ht'⟩, he⟩ :=
                  hsub ⟨lt_of_le_of_lt (le_max_left _ _) hs2, h1⟩
                exact ⟨(s', t'), ⟨mem_univ _, by linarith [ht'.1], by linarith [ht'.2]⟩, he⟩
            · rintro ⟨a, s⟩ ⟨⟨-, hs1⟩, -, hs2⟩
              simp only [hG]
              rcases eq_or_lt_of_le hs1.2 with h1 | h1
              · subst h1
                rw [if_pos hs, if_neg hk, if_neg hne, hcε, hval,
                  hrotτ _ _ _ (by norm_num), mul_comm]
              · have h2 : u j < s := lt_of_le_of_lt (le_max_right _ _) hs2
                rw [if_neg (hoff s ⟨h2, h1⟩)]
                obtain ⟨⟨s', t'⟩, ⟨-, ht'⟩, he⟩ :=
                  hsub ⟨lt_of_le_of_lt (le_max_left _ _) hs2, h1⟩
                rw [← he, hKin a s' t' ht'.1 ht'.2,
                  hrotτ _ _ _ (abs_le.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)]
      · -- a point off the seam
        have hO : (univ : Set ℝ) ×ˢ (Λ ⁻¹' seamᶜ) ∈ 𝓝 (a₀, s₀) :=
          prod_mem_nhds univ_mem ((hcl.isOpen_compl.preimage hΛ).mem_nhds hs)
        refine continuousWithinAt_of_eqOn_inter (g := fun p => K (p.1, Λ p.2)) hO
          ⟨mem_univ _, hs₀⟩ ?_ ?_
        · have h1 : ContinuousAt K (a₀, Λ s₀) :=
            hKc.continuousAt ((isOpen_univ.prod hcl.isOpen_compl).mem_nhds ⟨mem_univ _, hs⟩)
          exact (ContinuousAt.comp (f := fun p : ℝ × ℝ => (p.1, Λ p.2)) h1
            (continuous_fst.prodMk (hΛ.comp continuous_snd)).continuousAt).continuousWithinAt
        · rintro ⟨a, s⟩ ⟨-, -, hs2⟩
          simp only [hG]
          rw [if_neg hs2]
  -- the strips fit together
  have hglue : ∀ j a, G j (a, u (j + 1)) = G (j + 1) (a, u (j + 1)) := by
    intro j a
    simp only [hG]
    by_cases hs : Λ (u (j + 1)) ∈ seam
    · rw [if_pos hs, if_pos hs]
      have h1 : (if kind j then w j (u (j + 1)) else
          if u (j + 1) = u j then c j else c (j + 1)) = c (j + 1) := by
        by_cases hk : kind j
        · rw [if_pos hk, (hB j hk).2.2.1]
        · rw [if_neg hk, if_neg (hlt j).ne']
      rw [h1]
      by_cases hk : kind (j + 1)
      · rw [if_pos hk, (hB (j + 1) hk).2.1]
      · rw [if_neg hk, if_pos trivial]
    · rw [if_neg hs, if_neg hs]
  obtain ⟨H, hH, hHG⟩ := exists_continuous_of_strips (U := ℝ) hM hu huadd G hGc hglue
  have hIcc : ∀ s : ℝ, ∃ j, s ∈ Icc (u j) (u (j + 1)) := fun s => by
    obtain ⟨j, hj, -⟩ := existsUnique_mem_Ico_of_add hM hu huadd s
    exact ⟨j, hj.1, hj.2.le⟩
  refine ⟨H, hH, fun s => ?_, fun s => ?_, fun a s => ?_⟩
  · obtain ⟨j, hj⟩ := hIcc s
    rw [hHG j 0 s hj]
    simp only [hG]
    by_cases hs : Λ s ∈ seam
    · rw [if_pos hs, zero_mul, add_zero, hbase j s hj hs, hΨ]
    · rw [if_neg hs, hK0]
  · obtain ⟨j, hj⟩ := hIcc s
    rw [hHG j 1 s hj]
    simp only [hG]
    by_cases hs : Λ s ∈ seam
    · rw [if_pos hs, one_mul]
      by_cases hk : kind j
      · rw [if_pos hk, (hB j hk).2.2.2 s hj]
      · obtain ⟨hoff, hδ, hL, hR⟩ := hA j hk
        rw [if_neg hk, hδ s hj, hbase j s hj hs]
        by_cases h1 : s = u j
        · rw [if_pos h1]
          rw [h1] at hs
          exact hph _ ((hL hs).2.imp And.left And.left)
        · rw [if_neg h1]
          have h2 : s = u (j + 1) := by
            by_contra hne
            exact hoff s ⟨lt_of_le_of_ne hj.1 (Ne.symm h1), lt_of_le_of_ne hj.2 hne⟩ hs
          rw [h2] at hs
          exact hph _ ((hR hs).2.imp And.left And.left)
    · rw [if_neg hs, hK1]
      have hk : ¬ kind j := fun hk => hs (hk s hj ▸ hmemseam)
      exact ((hA j hk).2.1 s hj).symm
  · obtain ⟨j, hj⟩ := hIcc s
    have e1 : u (j + M) = u j + 1 := huadd j
    have e2 : u (j + M + 1) = u (j + 1) + 1 := by
      rw [show j + (M : ℤ) + 1 = j + 1 + M by ring, huadd]
    have hj' : s + 1 ∈ Icc (u (j + M)) (u (j + M + 1)) := by
      rw [e1, e2]
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    rw [hHG (j + M) a (s + 1) hj', hHG j a s hj]
    simp only [hG]
    have hkk : kind (j + M) ↔ kind j := by
      simp only [hkind]
      rw [e1, e2]
      constructor
      · intro h s' hs'
        have := h (s' + 1) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        rwa [hΛper s'] at this
      · intro h s' hs'
        have := h (s' - 1) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        rwa [← hΛper (s' - 1), sub_add_cancel] at this
    have e3 : (s + 1 = u (j + M)) ↔ s = u j := by
      rw [e1]
      exact add_left_inj 1
    have e4 : c (j + M + 1) = c (j + 1) := by
      rw [show j + (M : ℤ) + 1 = j + 1 + M by ring, hc]
    rw [hΛper s]
    simp only [hkk, e3, hw, hc, e4]

end Surface
