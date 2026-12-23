/-
Deepening a coned relative link of the cylinder: the isotopy to its shell.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Homothety
import Canon.Lemmas.Skein.BandFamilyMap

/-!
# Deepening a coned link

A relative link of the cylinder `Skein.RelKauffmanCylinder.cyl` whose rectangles are cones over
the framed points near their ends can be made smaller by a homothety about the centre of the
cylinder, its rectangles being continued by the cones over the framed points out to the lateral
surface.  The result is the shell of the link for the motion of the framed points that does not
move, and it is isotopic to the link relative to the framed points: the ratio of the homothety
runs from `1` to `ρ`.

## Main definitions

* `Skein.RelKauffmanCylinder.coneExt`: a rectangle continued beyond its two ends by the cones
  over them.

## Main statements

* `Skein.RelKauffmanCylinder.exists_coneExt_eq_homothety`: near every point of the strip the
  continued rectangle of a coned rectangle is a homothetic image of the rectangle itself,
  reparametrised affinely; hence it is smooth (`contDiffOn_coneExt`) and an immersion
  (`injective_fderivWithin_coneExt`).
* `Skein.RelKauffmanCylinder.coneExt_injective`: the continued rectangles of a relative link are
  injective and pairwise disjoint.
* `Skein.RelKauffmanCylinder.isRelLinkParam_deepen`: for a ratio in `(0, 1]` the deepened
  annuli and rectangles parametrise a relative link.
* `Skein.RelKauffmanCylinder.deepen_eq_shell`: they sweep out the link made smaller together
  with the cones over the framed points.
* `Skein.RelKauffmanCylinder.relIsotopic_shellSet_const`: a coned link is isotopic, relative to
  the framed points, to its shell for the motion that does not move.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ### A rectangle continued beyond its ends by its cones -/

/-- The rectangle `a` continued beyond its two ends by the cones over them: for `s ≤ 0` the
point at the negative depth `s` over the end `s = 0`, for `s ≥ 1` the point at the negative
depth `1 - s` over the end `s = 1`. -/
def coneExt (a : ℝ × ℝ → E3) (q : ℝ × ℝ) : E3 :=
  if q.1 ≤ 0 then coneArc (a (0, q.2)) q.1
  else if 1 ≤ q.1 then coneArc (a (1, q.2)) (1 - q.1) else a q

/-- The continued rectangle before the end `s = 0`. -/
theorem coneExt_of_nonpos (a : ℝ × ℝ → E3) {s : ℝ} (hs : s ≤ 0) (t : ℝ) :
    coneExt a (s, t) = homothety (1 - s) (a (0, t)) := by
  simp [coneExt, hs, coneArc_eq_homothety]

/-- The continued rectangle after the end `s = 1`. -/
theorem coneExt_of_one_le (a : ℝ × ℝ → E3) {s : ℝ} (hs : 1 ≤ s) (t : ℝ) :
    coneExt a (s, t) = homothety s (a (1, t)) := by
  have h1 : ¬ s ≤ 0 := by linarith
  simp [coneExt, hs, h1, coneArc_eq_homothety]

/-- The continued rectangle on the rectangle itself. -/
theorem coneExt_of_mem (a : ℝ × ℝ → E3) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (t : ℝ) :
    coneExt a (s, t) = a (s, t) := by
  rcases h0.lt_or_eq with h | rfl
  · rcases h1.lt_or_eq with h' | rfl
    · have h2 : ¬ s ≤ 0 := by linarith
      have h3 : ¬ 1 ≤ s := by linarith
      simp [coneExt, h2, h3]
    · rw [coneExt_of_one_le a le_rfl, homothety_one]
  · rw [coneExt_of_nonpos a le_rfl, sub_zero, homothety_one]

section Coned

variable {a : ℝ × ℝ → E3} {ε : ℝ}

/-- The continued rectangle of a coned rectangle is the cone over the end `s = 0` up to the
depth `ε`. -/
theorem coneExt_of_le (hε : ε ≤ 1 / 3)
    (hc : ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
      a (s, t) = coneArc (a (0, t)) s ∧ a (1 - s, t) = coneArc (a (1, t)) s)
    {s : ℝ} (hs : s ≤ ε) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    coneExt a (s, t) = homothety (1 - s) (a (0, t)) := by
  rcases le_or_gt s 0 with h | h
  · exact coneExt_of_nonpos a h t
  · rw [coneExt_of_mem a h.le (by linarith), (hc s ⟨h.le, hs⟩ t ht).1, coneArc_eq_homothety]

/-- The continued rectangle of a coned rectangle is the cone over the end `s = 1` from the
depth `ε` on. -/
theorem coneExt_of_ge (hε : ε ≤ 1 / 3)
    (hc : ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
      a (s, t) = coneArc (a (0, t)) s ∧ a (1 - s, t) = coneArc (a (1, t)) s)
    {s : ℝ} (hs : 1 - ε ≤ s) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    coneExt a (s, t) = homothety s (a (1, t)) := by
  rcases le_or_gt 1 s with h | h
  · exact coneExt_of_one_le a h t
  · have h2 := (hc (1 - s) ⟨by linarith, by linarith⟩ t ht).2
    rw [sub_sub_cancel, coneArc_eq_homothety, sub_sub_cancel] at h2
    rw [coneExt_of_mem a (by linarith) h.le, h2]

/-- **Local model.**  Near every point of the strip `ℝ × [-1, 1]` the continued rectangle of a
coned rectangle is a homothetic image of the rectangle itself, reparametrised affinely in its
first variable. -/
theorem exists_coneExt_eq_homothety (hε0 : 0 < ε) (hε : ε ≤ 1 / 3)
    (hc : ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
      a (s, t) = coneArc (a (0, t)) s ∧ a (1 - s, t) = coneArc (a (1, t)) s)
    (q : ℝ × ℝ) :
    ∃ c d e : ℝ, 0 < c ∧ 0 < d ∧ ∀ᶠ p in 𝓝 q, 0 < e + d * p.1 ∧ e + d * p.1 < 1 ∧
      (p.2 ∈ Icc (-1 : ℝ) 1 → coneExt a p = homothety c (a (e + d * p.1, p.2))) := by
  have hfst : Continuous fun p : ℝ × ℝ => p.1 := continuous_fst
  rcases le_or_gt q.1 0 with h0 | h0
  · -- before the end `s = 0`
    have hc0 : 0 < (1 - q.1) / (1 - ε / 2) := div_pos (by linarith) (by linarith)
    set c := (1 - q.1) / (1 - ε / 2) with hcdef
    have hne1 : 1 - q.1 ≠ 0 := by linarith
    have hne2 : 1 - ε / 2 ≠ 0 := by linarith
    have hq : (fun p : ℝ × ℝ => 1 - 1 / c + 1 / c * p.1) q = ε / 2 := by
      show 1 - 1 / c + 1 / c * q.1 = ε / 2
      rw [hcdef]
      field_simp
      ring
    have hk : Continuous fun p : ℝ × ℝ => 1 - 1 / c + 1 / c * p.1 := by fun_prop
    have e1 : ∀ᶠ p in 𝓝 q, 0 < 1 - 1 / c + 1 / c * p.1 :=
      hk.continuousAt.eventually (lt_mem_nhds (by rw [hq]; linarith))
    have e2 : ∀ᶠ p in 𝓝 q, 1 - 1 / c + 1 / c * p.1 < ε :=
      hk.continuousAt.eventually (gt_mem_nhds (by rw [hq]; linarith))
    have e3 : ∀ᶠ p in 𝓝 q, p.1 < ε := hfst.continuousAt.eventually (gt_mem_nhds (by linarith))
    refine ⟨c, 1 / c, 1 - 1 / c, hc0, by positivity, ?_⟩
    filter_upwards [e1, e2, e3] with p h1 h2 h3
    refine ⟨h1, by linarith, fun hp => ?_⟩
    have h4 : coneExt a p = homothety (1 - p.1) (a (0, p.2)) := coneExt_of_le hε hc h3.le hp
    rw [h4, (hc _ ⟨h1.le, h2.le⟩ p.2 hp).1, coneArc_eq_homothety, homothety_homothety]
    congr 1
    field_simp
    ring
  · rcases lt_or_ge q.1 1 with h1 | h1
    · -- inside the rectangle
      refine ⟨1, 1, 0, one_pos, one_pos, ?_⟩
      have e1 : ∀ᶠ p in 𝓝 q, 0 < p.1 := hfst.continuousAt.eventually (lt_mem_nhds h0)
      have e2 : ∀ᶠ p in 𝓝 q, p.1 < 1 := hfst.continuousAt.eventually (gt_mem_nhds h1)
      filter_upwards [e1, e2] with p h2 h3
      refine ⟨by linarith, by linarith, fun _ => ?_⟩
      rw [homothety_one, zero_add, one_mul]
      exact coneExt_of_mem a h2.le h3.le p.2
    · -- after the end `s = 1`
      have hc0 : 0 < q.1 / (1 - ε / 2) := div_pos (by linarith) (by linarith)
      set c := q.1 / (1 - ε / 2) with hcdef
      have hne1 : q.1 ≠ 0 := by linarith
      have hne2 : 1 - ε / 2 ≠ 0 := by linarith
      have hq : (fun p : ℝ × ℝ => 0 + 1 / c * p.1) q = 1 - ε / 2 := by
        show 0 + 1 / c * q.1 = 1 - ε / 2
        rw [hcdef]
        field_simp
        ring
      have hk : Continuous fun p : ℝ × ℝ => 0 + 1 / c * p.1 := by fun_prop
      have e1 : ∀ᶠ p in 𝓝 q, 1 - ε < 0 + 1 / c * p.1 :=
        hk.continuousAt.eventually (lt_mem_nhds (by rw [hq]; linarith))
      have e2 : ∀ᶠ p in 𝓝 q, 0 + 1 / c * p.1 < 1 :=
        hk.continuousAt.eventually (gt_mem_nhds (by rw [hq]; linarith))
      have e3 : ∀ᶠ p in 𝓝 q, 1 - ε < p.1 := hfst.continuousAt.eventually (lt_mem_nhds (by linarith))
      refine ⟨c, 1 / c, 0, hc0, by positivity, ?_⟩
      filter_upwards [e1, e2, e3] with p h2 h3 h4
      refine ⟨by linarith, h3, fun hp => ?_⟩
      have h5 : coneExt a p = homothety p.1 (a (1, p.2)) := coneExt_of_ge hε hc h4.le hp
      have h6 := (hc (1 - (0 + 1 / c * p.1)) ⟨by linarith, by linarith⟩ p.2 hp).2
      rw [sub_sub_cancel, coneArc_eq_homothety, sub_sub_cancel] at h6
      rw [h5, h6, homothety_homothety]
      congr 1
      field_simp
      ring

/-- The continued rectangle of a smooth coned rectangle is smooth on the strip
`ℝ × [-1, 1]`. -/
theorem contDiffOn_coneExt (hε0 : 0 < ε) (hε : ε ≤ 1 / 3)
    (hc : ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
      a (s, t) = coneArc (a (0, t)) s ∧ a (1 - s, t) = coneArc (a (1, t)) s)
    (ha : ContDiffOn ℝ ∞ a (Icc 0 1 ×ˢ Icc (-1) 1)) :
    ContDiffOn ℝ ∞ (coneExt a) (univ ×ˢ Icc (-1 : ℝ) 1) := by
  intro q hq
  obtain ⟨c, d, e, -, -, hev⟩ := exists_coneExt_eq_homothety hε0 hε hc q
  obtain ⟨V, hVsub, hVopen, hqV⟩ := eventually_nhds_iff.1 hev
  have hmaps : MapsTo (fun p : ℝ × ℝ => (e + d * p.1, p.2))
      (((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) ∩ V) (Icc 0 1 ×ˢ Icc (-1) 1) := fun p hp =>
    ⟨⟨(hVsub p hp.2).1.le, (hVsub p hp.2).2.1.le⟩, hp.1.2⟩
  have hκ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (e + d * p.1, p.2)) := by fun_prop
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => homothety c (a (e + d * p.1, p.2)))
      (((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) ∩ V) :=
    (contDiff_homothety c).comp_contDiffOn (ha.comp hκ.contDiffOn hmaps)
  have h2 : ContDiffWithinAt ℝ ∞ (coneExt a) (((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) ∩ V) q :=
    (h1 q ⟨hq, hqV⟩).congr (fun p hp => (hVsub p hp.2).2.2 hp.1.2) ((hVsub q hqV).2.2 hq.2)
  exact h2.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (hVopen.mem_nhds hqV))

/-- The strip `ℝ × [-1, 1]` has unique derivatives. -/
theorem uniqueDiffOn_strip : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))

/-- The rectangle `[0, 1] × [-1, 1]` has unique derivatives. -/
theorem uniqueDiffOn_rect : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
  (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))

/-- The continued rectangle of an immersed coned rectangle is an immersion of the strip
`ℝ × [-1, 1]`. -/
theorem injective_fderivWithin_coneExt (hε0 : 0 < ε) (hε : ε ≤ 1 / 3)
    (hc : ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
      a (s, t) = coneArc (a (0, t)) s ∧ a (1 - s, t) = coneArc (a (1, t)) s)
    (ha : ContDiffOn ℝ ∞ a (Icc 0 1 ×ˢ Icc (-1) 1))
    (himm : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Function.Injective (fderivWithin ℝ a (Icc 0 1 ×ˢ Icc (-1) 1) p))
    {q : ℝ × ℝ} (hq : q ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (fderivWithin ℝ (coneExt a) (univ ×ˢ Icc (-1 : ℝ) 1) q) := by
  obtain ⟨c, d, e, hc0, hd0, hev⟩ := exists_coneExt_eq_homothety hε0 hε hc q
  obtain ⟨V, hVsub, hVopen, hqV⟩ := eventually_nhds_iff.1 hev
  have hq' : (e + d * q.1, q.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨(hVsub q hqV).1.le, (hVsub q hqV).2.1.le⟩, hq.2⟩
  have hA := ((ha.differentiableOn (by simp)) _ hq').hasFDerivWithinAt
  have hκ : HasFDerivAt (fun p : ℝ × ℝ => (e + d * p.1, p.2))
      ((d • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => e + d * p.1) (d • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_mul d).const_add e
    exact h1.prodMk hasFDerivAt_snd
  have hmaps : MapsTo (fun p : ℝ × ℝ => (e + d * p.1, p.2))
      (((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) ∩ V) (Icc 0 1 ×ˢ Icc (-1) 1) := fun p hp =>
    ⟨⟨(hVsub p hp.2).1.le, (hVsub p hp.2).2.1.le⟩, hp.1.2⟩
  have h1 := hA.comp q hκ.hasFDerivWithinAt hmaps
  have h2 : HasFDerivWithinAt (fun p : ℝ × ℝ => homothety c (a (e + d * p.1, p.2)))
      (c • (fderivWithin ℝ a (Icc 0 1 ×ˢ Icc (-1) 1) (e + d * q.1, q.2)).comp
        ((d • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)))
      (((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) ∩ V) q :=
    ((h1.sub_const ctr).const_smul c).const_add ctr
  have h3 := h2.congr (f₁ := coneExt a) (fun p hp => (hVsub p hp.2).2.2 hp.1.2)
    ((hVsub q hqV).2.2 hq.2)
  have h4 := h3.mono_of_mem_nhdsWithin (s := (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1)
    (inter_mem_nhdsWithin _ (hVopen.mem_nhds hqV))
  rw [h4.fderivWithin (uniqueDiffOn_strip q hq)]
  intro v w hvw
  have h5 : fderivWithin ℝ a (Icc 0 1 ×ˢ Icc (-1) 1) (e + d * q.1, q.2) (d * v.1, v.2) =
      fderivWithin ℝ a (Icc 0 1 ×ˢ Icc (-1) 1) (e + d * q.1, q.2) (d * w.1, w.2) := by
    have h6 : c • fderivWithin ℝ a (Icc 0 1 ×ˢ Icc (-1) 1) (e + d * q.1, q.2) (d * v.1, v.2) =
        c • fderivWithin ℝ a (Icc 0 1 ×ˢ Icc (-1) 1) (e + d * q.1, q.2) (d * w.1, w.2) := by
      simpa using hvw
    exact smul_right_injective _ hc0.ne' h6
  have h7 := himm _ hq' h5
  exact Prod.ext (mul_left_cancel₀ hd0.ne' (Prod.ext_iff.1 h7).1) (Prod.ext_iff.1 h7).2

end Coned

/-- The three kinds of points of a continued rectangle. -/
theorem coneExt_cases (a : ℝ × ℝ → E3) (s t : ℝ) :
    (0 ≤ s ∧ s ≤ 1 ∧ coneExt a (s, t) = a (s, t)) ∨
      (s < 0 ∧ coneExt a (s, t) = homothety (1 - s) (a (0, t))) ∨
      (1 < s ∧ coneExt a (s, t) = homothety s (a (1, t))) := by
  rcases lt_or_ge s 0 with h | h
  · exact Or.inr (Or.inl ⟨h, coneExt_of_nonpos a h.le t⟩)
  · rcases le_or_gt s 1 with h1 | h1
    · exact Or.inl ⟨h, h1, coneExt_of_mem a h h1 t⟩
    · exact Or.inr (Or.inr ⟨h1, coneExt_of_one_le a h1.le t⟩)

/-- Two points at distance `1` from the axis with the same image under homotheties of ratios
greater than `1` are equal, and so are the ratios. -/
theorem eq_of_homothety_eq_homothety {c c' : ℝ} (hc : 1 < c) (hc' : 1 < c') {x y : E3}
    (hx : x 0 ^ 2 + x 1 ^ 2 = 1) (hy : y 0 ^ 2 + y 1 ^ 2 = 1)
    (h : homothety c x = homothety c' y) : c = c' ∧ x = y := by
  have h1 : c ^ 2 = c' ^ 2 := by
    have h2 := homothety_radius c x
    rw [h, homothety_radius, hx, hy] at h2
    linarith
  have h3 : c = c' := by nlinarith
  subst h3
  exact ⟨rfl, homothety_injective (by linarith) h⟩

section Family

variable {m : ℕ} {a : Fin m → ℝ × ℝ → E3}

/-- The continued rectangles of pairwise disjoint embedded rectangles of the cylinder whose ends
lie at distance `1` from the axis are embedded and pairwise disjoint. -/
theorem coneExt_injective
    (hinj : ∀ j j', ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      a j p = a j' p' → j = j' ∧ p = p')
    (hcyl : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j p ∈ cyl)
    (hrad : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) 0 ^ 2 + a j (0, t) 1 ^ 2 = 1 ∧
      a j (1, t) 0 ^ 2 + a j (1, t) 1 ^ 2 = 1)
    {j j' : Fin m} {s t s' t' : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (h : coneExt (a j) (s, t) = coneExt (a j') (s', t')) : j = j' ∧ s = s' ∧ t = t' := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases coneExt_cases (a j) s t with ⟨h0, h1, e⟩ | ⟨h0, e⟩ | ⟨h0, e⟩ <;>
    rcases coneExt_cases (a j') s' t' with ⟨h0', h1', e'⟩ | ⟨h0', e'⟩ | ⟨h0', e'⟩ <;>
    rw [e, e'] at h
  · obtain ⟨hj, hpp⟩ := hinj j j' _ ⟨⟨h0, h1⟩, ht⟩ _ ⟨⟨h0', h1'⟩, ht'⟩ h
    exact ⟨hj, (Prod.ext_iff.1 hpp).1, (Prod.ext_iff.1 hpp).2⟩
  · exact absurd (h ▸ hcyl j _ ⟨⟨h0, h1⟩, ht⟩)
      (homothety_notMem_cyl (by linarith) (hrad j' t' ht').1)
  · exact absurd (h ▸ hcyl j _ ⟨⟨h0, h1⟩, ht⟩)
      (homothety_notMem_cyl h0' (hrad j' t' ht').2)
  · exact absurd (h.symm ▸ hcyl j' _ ⟨⟨h0', h1'⟩, ht'⟩)
      (homothety_notMem_cyl (by linarith) (hrad j t ht).1)
  · obtain ⟨hcc, hxy⟩ := eq_of_homothety_eq_homothety (by linarith) (by linarith)
      (hrad j t ht).1 (hrad j' t' ht').1 h
    obtain ⟨hj, hpp⟩ := hinj j j' _ ⟨z0, ht⟩ _ ⟨z0, ht'⟩ hxy
    exact ⟨hj, by linarith, (Prod.ext_iff.1 hpp).2⟩
  · obtain ⟨hcc, hxy⟩ := eq_of_homothety_eq_homothety (by linarith) h0'
      (hrad j t ht).1 (hrad j' t' ht').2 h
    obtain ⟨hj, hpp⟩ := hinj j j' _ ⟨z0, ht⟩ _ ⟨z1, ht'⟩ hxy
    exact absurd (Prod.ext_iff.1 hpp).1 (by norm_num)
  · exact absurd (h.symm ▸ hcyl j' _ ⟨⟨h0', h1'⟩, ht'⟩)
      (homothety_notMem_cyl h0 (hrad j t ht).2)
  · obtain ⟨hcc, hxy⟩ := eq_of_homothety_eq_homothety h0 (by linarith)
      (hrad j t ht).2 (hrad j' t' ht').1 h
    obtain ⟨hj, hpp⟩ := hinj j j' _ ⟨z1, ht⟩ _ ⟨z0, ht'⟩ hxy
    exact absurd (Prod.ext_iff.1 hpp).1 (by norm_num)
  · obtain ⟨hcc, hxy⟩ := eq_of_homothety_eq_homothety h0 h0'
      (hrad j t ht).2 (hrad j' t' ht').2 h
    obtain ⟨hj, hpp⟩ := hinj j j' _ ⟨z1, ht⟩ _ ⟨z1, ht'⟩ hxy
    exact ⟨hj, hcc, (Prod.ext_iff.1 hpp).2⟩

end Family

/-! ### The deepened link -/

/-- **The deepened parametrisation.**  Let `b`, `a` parametrise a relative link of the cylinder
whose framed points lie on the lateral surface and whose rectangles are coned.  For a ratio `r`
in `(0, 1]`, the annuli made smaller by the homothety of ratio `r`, and the rectangles continued
beyond their ends by their cones up to the depth `1 / r - 1`, made smaller by the same homothety
and reparametrised affinely over `[0, 1]`, parametrise a relative link again. -/
theorem isRelLinkParam_deepen {k n m : ℕ} {ξ : Fin k → ℝ → E3} {b : Fin n → ℝ × ℝ → E3}
    {a : Fin m → ℝ × ℝ → E3} (hp : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 3) (hcone : IsConed ε a) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IsRelLinkParam 𝓘(ℝ, E3) cyl ξ (fun i p => homothety r (b i p))
      (fun j p => homothety r (coneExt (a j) (1 - 1 / r + p.1 * (2 / r - 1), p.2))) := by
  obtain ⟨hb, hbN, hsm, himm, hainj, hba, haN, hends, hall⟩ := hp
  have hι : 1 ≤ 1 / r := by
    rw [le_div_iff₀ hr0]
    linarith
  have hslope : 0 < 2 / r - 1 := by
    have h2 : 2 / r = 2 * (1 / r) := by ring
    linarith
  have hsm' : ∀ j, ContDiffOn ℝ ∞ (a j) (Icc 0 1 ×ˢ Icc (-1) 1) := fun j =>
    contMDiffOn_iff_contDiffOn.1 (hsm j)
  have himm' : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Function.Injective (fderivWithin ℝ (a j) (Icc 0 1 ×ˢ Icc (-1) 1) p) := by
    intro j p hp
    have h := himm j p hp
    rwa [mfderivWithin_eq_fderivWithin] at h
  have hrad : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) 0 ^ 2 + a j (0, t) 1 ^ 2 = 1 ∧
      a j (1, t) 0 ^ 2 + a j (1, t) 1 ^ 2 = 1 := by
    intro j t ht
    obtain ⟨i, i', he⟩ := hends j
    rw [(he t ht).1, (he t ht).2]
    exact ⟨hside i (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, hside i' t ht⟩
  have hcyl : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j p ∈ cyl := fun j p hp =>
    (haN j p hp).1
  -- the values at the two ends
  have hend0 : ∀ j t, homothety r (coneExt (a j) (1 - 1 / r + (0 : ℝ) * (2 / r - 1), t)) =
      a j (0, t) := by
    intro j t
    rw [zero_mul, add_zero, coneExt_of_nonpos (a j) (by linarith), homothety_homothety]
    have h1 : r * (1 - (1 - 1 / r)) = 1 := by
      field_simp
      ring
    rw [h1, homothety_one]
  have hend1 : ∀ j t, homothety r (coneExt (a j) (1 - 1 / r + (1 : ℝ) * (2 / r - 1), t)) =
      a j (1, t) := by
    intro j t
    have h0 : 1 - 1 / r + (1 : ℝ) * (2 / r - 1) = 1 / r := by ring
    rw [h0, coneExt_of_one_le (a j) hι, homothety_homothety]
    have h1 : r * (1 / r) = 1 := by field_simp
    rw [h1, homothety_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the annuli
    refine hb.comp_of_injOn (contDiff_homothety r).contMDiff
      (homothety_injective hr0.ne').injOn (fun x _ => ?_)
      (fun x _ => BoundarylessManifold.isInteriorPoint)
    rw [mfderiv_eq_fderiv, (hasFDerivAt_homothety r x).fderiv]
    exact fun v w h => smul_right_injective E3 hr0.ne' h
  · exact fun i s t ht => homothety_mem_interior_cyl_of_mem_interior hr0 hr1 (hbN i s t ht)
  · -- smoothness of the rectangles
    intro j
    rw [contMDiffOn_iff_contDiffOn]
    have hτ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (1 - 1 / r + p.1 * (2 / r - 1), p.2)) := by
      fun_prop
    exact (contDiff_homothety r).comp_contDiffOn
      ((contDiffOn_coneExt hε0 hε (hcone j) (hsm' j)).comp hτ.contDiffOn
        fun p hp => ⟨mem_univ _, hp.2⟩)
  · -- the rectangles are immersed
    intro j p hp
    rw [mfderivWithin_eq_fderivWithin]
    have hq : (1 - 1 / r + p.1 * (2 / r - 1), p.2) ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨mem_univ _, hp.2⟩
    have hD := (((contDiffOn_coneExt hε0 hε (hcone j) (hsm' j)).differentiableOn
      (by simp)) _ hq).hasFDerivWithinAt
    have hτ : HasFDerivAt (fun p : ℝ × ℝ => (1 - 1 / r + p.1 * (2 / r - 1), p.2))
        (((2 / r - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
        p := by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => 1 - 1 / r + p.1 * (2 / r - 1))
          ((2 / r - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul_const (2 / r - 1)).const_add (1 - 1 / r)
      exact h1.prodMk hasFDerivAt_snd
    have hmaps : MapsTo (fun p : ℝ × ℝ => (1 - 1 / r + p.1 * (2 / r - 1), p.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
      fun p' hp' => ⟨mem_univ _, hp'.2⟩
    have h1 := hD.comp p hτ.hasFDerivWithinAt hmaps
    have h2 : HasFDerivWithinAt
        (fun p : ℝ × ℝ => homothety r (coneExt (a j) (1 - 1 / r + p.1 * (2 / r - 1), p.2)))
        (r • (fderivWithin ℝ (coneExt (a j)) (univ ×ˢ Icc (-1 : ℝ) 1)
          (1 - 1 / r + p.1 * (2 / r - 1), p.2)).comp
          (((2 / r - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
      ((h1.sub_const ctr).const_smul r).const_add ctr
    rw [h2.fderivWithin (uniqueDiffOn_rect p hp)]
    intro v w hvw
    have h5 : fderivWithin ℝ (coneExt (a j)) (univ ×ˢ Icc (-1 : ℝ) 1)
        (1 - 1 / r + p.1 * (2 / r - 1), p.2) ((2 / r - 1) * v.1, v.2) =
        fderivWithin ℝ (coneExt (a j)) (univ ×ˢ Icc (-1 : ℝ) 1)
        (1 - 1 / r + p.1 * (2 / r - 1), p.2) ((2 / r - 1) * w.1, w.2) := by
      have h6 : r • fderivWithin ℝ (coneExt (a j)) (univ ×ˢ Icc (-1 : ℝ) 1)
          (1 - 1 / r + p.1 * (2 / r - 1), p.2) ((2 / r - 1) * v.1, v.2) =
          r • fderivWithin ℝ (coneExt (a j)) (univ ×ˢ Icc (-1 : ℝ) 1)
          (1 - 1 / r + p.1 * (2 / r - 1), p.2) ((2 / r - 1) * w.1, w.2) := hvw
      exact smul_right_injective _ hr0.ne' h6
    have h7 := injective_fderivWithin_coneExt hε0 hε (hcone j) (hsm' j) (himm' j) hq h5
    exact Prod.ext (mul_left_cancel₀ hslope.ne' (Prod.ext_iff.1 h7).1) (Prod.ext_iff.1 h7).2
  · -- the rectangles are embedded and pairwise disjoint
    intro j j' p hp p' hp' h
    obtain ⟨hj, hs, ht⟩ := coneExt_injective hainj hcyl hrad hp.2 hp'.2
      (homothety_injective hr0.ne' h)
    have hs' : p.1 = p'.1 := by
      have h1 : (p.1 - p'.1) * (2 / r - 1) = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · linarith
      · exact absurd h2 hslope.ne'
    exact ⟨hj, Prod.ext hs' ht⟩
  · -- the annuli do not meet the rectangles
    intro i j s t ht p hp h
    have h1 := homothety_injective hr0.ne' h
    have hmem : b i (s, t) ∈ cyl := interior_subset (hbN i s t ht)
    rcases coneExt_cases (a j) (1 - 1 / r + p.1 * (2 / r - 1)) p.2 with
      ⟨h0, h0', e⟩ | ⟨h0, e⟩ | ⟨h0, e⟩
    · exact hba i j s t ht (1 - 1 / r + p.1 * (2 / r - 1), p.2) ⟨⟨h0, h0'⟩, hp.2⟩
        (h1.trans e)
    · rw [h1, e] at hmem
      exact homothety_notMem_cyl (by linarith) (hrad j p.2 hp.2).1 hmem
    · rw [h1, e] at hmem
      exact homothety_notMem_cyl h0 (hrad j p.2 hp.2).2 hmem
  · -- in the cylinder, and on its boundary exactly at the two ends
    intro j p hp
    beta_reduce
    obtain ⟨⟨hp0, hp1⟩, hpt⟩ := hp
    have hb0 := (haN j (0, p.2) ⟨⟨le_rfl, zero_le_one⟩, hpt⟩)
    have hb1 := (haN j (1, p.2) ⟨⟨zero_le_one, le_rfl⟩, hpt⟩)
    rcases hp0.eq_or_lt with h0 | h0
    · have e : homothety r (coneExt (a j) (1 - 1 / r + p.1 * (2 / r - 1), p.2)) =
          a j (0, p.2) := by rw [← h0]; exact hend0 j p.2
      exact e ▸ ⟨hb0.1, iff_of_true (hb0.2.2 (Or.inl rfl)) (Or.inl h0.symm)⟩
    rcases hp1.eq_or_lt with h1 | h1
    · have e : homothety r (coneExt (a j) (1 - 1 / r + p.1 * (2 / r - 1), p.2)) =
          a j (1, p.2) := by rw [h1]; exact hend1 j p.2
      exact e ▸ ⟨hb1.1, iff_of_true (hb1.2.2 (Or.inr rfl)) (Or.inr h1)⟩
    -- strictly between the ends the point is in the interior
    have hint : homothety r (coneExt (a j) (1 - 1 / r + p.1 * (2 / r - 1), p.2)) ∈
        interior cyl := by
      rcases coneExt_cases (a j) (1 - 1 / r + p.1 * (2 / r - 1)) p.2 with
        ⟨hs0, hs1, e⟩ | ⟨hs0, e⟩ | ⟨hs0, e⟩
      · rw [e]
        have hq : (1 - 1 / r + p.1 * (2 / r - 1), p.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
          ⟨⟨hs0, hs1⟩, hpt⟩
        rcases hr1.lt_or_eq with hr | hr
        · exact homothety_mem_interior_cyl hr0.le hr (hcyl j _ hq)
        · subst hr
          rw [homothety_one]
          have e2 : (1 - 1 / (1 : ℝ) + p.1 * (2 / 1 - 1), p.2) = p := by
            refine Prod.ext ?_ rfl
            show 1 - 1 / (1 : ℝ) + p.1 * (2 / 1 - 1) = p.1
            ring
          rw [e2]
          refine mem_interior_of_notMem_regionBoundary (hcyl j p ⟨⟨hp0, hp1⟩, hpt⟩) fun hbd => ?_
          rcases (haN j p ⟨⟨hp0, hp1⟩, hpt⟩).2.1 hbd with h | h
          · exact h0.ne' h
          · exact h1.ne h
      · rw [e, homothety_homothety]
        have hc : r * (1 - (1 - 1 / r + p.1 * (2 / r - 1))) = 1 - p.1 * (2 - r) := by
          field_simp
          ring
        rw [hc]
        have hpos : 0 < r * (1 - (1 - 1 / r + p.1 * (2 / r - 1))) :=
          mul_pos hr0 (by linarith)
        rw [hc] at hpos
        exact homothety_mem_interior_cyl hpos.le (by nlinarith) hb0.1
      · rw [e, homothety_homothety]
        have hc : r * (1 - 1 / r + p.1 * (2 / r - 1)) = 1 - (1 - p.1) * (2 - r) := by
          field_simp
          ring
        have hpos : 0 < r * (1 - 1 / r + p.1 * (2 / r - 1)) := mul_pos hr0 (by linarith)
        rw [hc] at hpos ⊢
        exact homothety_mem_interior_cyl hpos.le (by nlinarith) hb1.1
    refine ⟨interior_subset hint, ⟨fun hbd => ?_, fun h => ?_⟩⟩
    · exact absurd hbd (notMem_regionBoundary_of_mem_interior hint)
    · rcases h with h | h
      · exact absurd h h0.ne'
      · exact absurd h h1.ne
  · -- the ends are the framed points
    intro j
    obtain ⟨i, i', he⟩ := hends j
    exact ⟨i, i', fun t ht => ⟨(hend0 j t).trans (he t ht).1, (hend1 j t).trans (he t ht).2⟩⟩
  · intro i
    obtain ⟨j, hj⟩ := hall i
    exact ⟨j, hj.imp (fun h => (hend0 j 0).trans h) fun h => (hend1 j 0).trans h⟩

/-- The set swept out by a family of rectangles depends only on their values on the
rectangle `[0, 1] × [-1, 1]`. -/
theorem arcSet_eq_of_forall_eq {m : ℕ} {a a' : Fin m → ℝ × ℝ → E3}
    (h : ∀ j s t, 0 ≤ s → s ≤ 1 → |t| ≤ 1 → a j (s, t) = a' j (s, t)) :
    arcSet a = arcSet a' := by
  ext x
  constructor
  · rintro ⟨j, s, t, h0, h1, ht, rfl⟩
    exact ⟨j, s, t, h0, h1, ht, (h j s t h0 h1 ht).symm⟩
  · rintro ⟨j, s, t, h0, h1, ht, rfl⟩
    exact ⟨j, s, t, h0, h1, ht, h j s t h0 h1 ht⟩

/-- For the ratio `1` the deepened parametrisation sweeps out the link itself. -/
theorem deepen_one {n m : ℕ} (b : Fin n → ℝ × ℝ → E3) (a : Fin m → ℝ × ℝ → E3) :
    bandSet (fun i p => homothety 1 (b i p)) ∪
      arcSet (fun j p => homothety 1 (coneExt (a j) (1 - 1 / (1 : ℝ) + p.1 * (2 / 1 - 1), p.2))) =
      bandSet b ∪ arcSet a := by
  have h1 : (fun i p => homothety 1 (b i p)) = b := by
    funext i p
    exact homothety_one _
  have h2 : arcSet (fun j p => homothety 1
      (coneExt (a j) (1 - 1 / (1 : ℝ) + p.1 * (2 / 1 - 1), p.2))) = arcSet a := by
    refine arcSet_eq_of_forall_eq fun j s t h0 h1 _ => ?_
    have e : 1 - 1 / (1 : ℝ) + s * (2 / 1 - 1) = s := by ring
    show homothety 1 (coneExt (a j) (1 - 1 / (1 : ℝ) + s * (2 / 1 - 1), t)) = a j (s, t)
    rw [homothety_one, e, coneExt_of_mem (a j) h0 h1]
  rw [h1, h2]

/-- For a ratio `r` in `(0, 1]` the deepened parametrisation sweeps out the link made smaller
by the homothety of ratio `r` together with the cones over the framed points between the radii
`r` and `1`. -/
theorem deepen_eq_shell {k n m : ℕ} {ξ : Fin k → ℝ → E3} {b : Fin n → ℝ × ℝ → E3}
    {a : Fin m → ℝ × ℝ → E3} (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hp : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    bandSet (fun i p => homothety r (b i p)) ∪
      arcSet (fun j p => homothety r (coneExt (a j) (1 - 1 / r + p.1 * (2 / r - 1), p.2))) =
      homothety r '' (bandSet b ∪ arcSet a) ∪
        {p | ∃ i, ∃ r' ∈ Icc r 1, ∃ t ∈ Icc (-1 : ℝ) 1, p = homothety r' (ξ i t)} := by
  obtain ⟨-, -, -, -, -, -, -, hends, hall⟩ := hp
  have hι : 1 ≤ 1 / r := by
    rw [le_div_iff₀ hr0]
    linarith
  have h2r : 2 / r = 2 * (1 / r) := by ring
  have hslope : 0 < 2 / r - 1 := by linarith
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  ext x
  constructor
  · rintro (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, h0, h1, ht, rfl⟩)
    · exact Or.inl ⟨b i (s, t), Or.inl ⟨i, s, t, ht, rfl⟩, rfl⟩
    · have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
      obtain ⟨i, i', he⟩ := hends j
      beta_reduce
      rcases coneExt_cases (a j) (1 - 1 / r + s * (2 / r - 1)) t with
        ⟨hs0, hs1, e⟩ | ⟨hs0, e⟩ | ⟨hs0, e⟩
      · exact Or.inl ⟨a j (1 - 1 / r + s * (2 / r - 1), t),
          Or.inr ⟨j, _, t, hs0, hs1, ht, rfl⟩, by rw [e]⟩
      · refine Or.inr ⟨i, r * (1 - (1 - 1 / r + s * (2 / r - 1))), ⟨?_, ?_⟩, -t, hneg t ht', ?_⟩
        · nlinarith
        · have hc : r * (1 - (1 - 1 / r + s * (2 / r - 1))) = 1 - s * (2 - r) := by
            field_simp
            ring
          rw [hc]
          nlinarith
        · rw [e, homothety_homothety, (he t ht').1]
      · refine Or.inr ⟨i', r * (1 - 1 / r + s * (2 / r - 1)), ⟨?_, ?_⟩, t, ht', ?_⟩
        · nlinarith
        · have hc : r * (1 - 1 / r + s * (2 / r - 1)) = 1 - (1 - s) * (2 - r) := by
            field_simp
            ring
          rw [hc]
          nlinarith
        · rw [e, homothety_homothety, (he t ht').2]
  · rintro (⟨y, ⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, h0, h1, ht, rfl⟩, rfl⟩ |
      ⟨i, r', ⟨hr', hr'1⟩, t, ht, rfl⟩)
    · exact Or.inl ⟨i, s, t, ht, rfl⟩
    · -- a point of the small link
      refine Or.inr ⟨j, (s - (1 - 1 / r)) / (2 / r - 1), t, ?_, ?_, ht, ?_⟩
      · exact div_nonneg (by linarith) hslope.le
      · rw [div_le_one hslope]
        linarith
      · have e : 1 - 1 / r + (s - (1 - 1 / r)) / (2 / r - 1) * (2 / r - 1) = s := by
          rw [div_mul_cancel₀ _ hslope.ne']
          ring
        show homothety r (coneExt (a j)
          (1 - 1 / r + (s - (1 - 1 / r)) / (2 / r - 1) * (2 / r - 1), t)) = _
        rw [e, coneExt_of_mem (a j) h0 h1]
    · -- a point of the cone over a framed point
      obtain ⟨j, hj⟩ := hall i
      obtain ⟨i₁, i₂, he⟩ := hends j
      have h2mr : 0 < 2 - r := by linarith
      rcases hj with hj | hj
      · have hi : i₁ = i := by
          have h1 := (he 0 h00).1
          rw [hj] at h1
          exact (hξ.2.2.1 i i₁ 0 h00 (-0) (hneg 0 h00) h1).1.symm
        subst hi
        refine Or.inr ⟨j, (1 - r') / (2 - r), -t, ?_, ?_, ?_, ?_⟩
        · exact div_nonneg (by linarith) h2mr.le
        · rw [div_le_one h2mr]
          linarith
        · rw [abs_neg]
          exact abs_le.2 ht
        · have e : 1 - 1 / r + (1 - r') / (2 - r) * (2 / r - 1) = 1 - r' / r := by
            field_simp
            ring
          show homothety r (coneExt (a j) (1 - 1 / r + (1 - r') / (2 - r) * (2 / r - 1), -t)) = _
          have hle : 1 - r' / r ≤ 0 := by
            rw [sub_nonpos, le_div_iff₀ hr0]
            linarith
          rw [e, coneExt_of_nonpos (a j) hle, homothety_homothety, (he (-t) (hneg t ht)).1,
            neg_neg]
          congr 1
          field_simp
          ring
      · have hi : i₂ = i := by
          have h1 := (he 0 h00).2
          rw [hj] at h1
          exact (hξ.2.2.1 i i₂ 0 h00 0 h00 h1).1.symm
        subst hi
        refine Or.inr ⟨j, (r' - r + 1) / (2 - r), t, ?_, ?_, abs_le.2 ht, ?_⟩
        · exact div_nonneg (by linarith) h2mr.le
        · rw [div_le_one h2mr]
          linarith
        · have e : 1 - 1 / r + (r' - r + 1) / (2 - r) * (2 / r - 1) = r' / r := by
            field_simp
            ring
          show homothety r (coneExt (a j) (1 - 1 / r + (r' - r + 1) / (2 - r) * (2 / r - 1), t)) = _
          have hle : 1 ≤ r' / r := by
            rw [le_div_iff₀ hr0]
            linarith
          rw [e, coneExt_of_one_le (a j) hle, homothety_homothety, (he t ht).2]
          congr 1
          field_simp

/-- **Deepening.**  A coned link is isotopic to its shell for the motion that does not
move: the link made smaller by the homothety of ratio `ρ`, with the cones over the framed points
between the radii `ρ` and `1`.  (Family: the ratio from `1` to `ρ`; rectangle: the homothety of
the rectangle continued beyond its ends by its cones, an explicit formula.) -/
theorem relIsotopic_shellSet_const {k : ℕ} (ξ : Fin k → ℝ → E3)
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) {ε : ℝ} (hε : 0 < ε) {L : Set E3} (hL : IsConedLink ξ ε L) (g : ℝ → ℝ) :
    Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L (shellSet (fun _ => ξ) ρ g L) := by
  obtain ⟨n, m, b, a, hp, hcone, rfl⟩ := hL
  -- the depth may be taken at most `1 / 3`
  have hcone' : IsConed (min ε (1 / 3)) a := fun j s hs t ht =>
    hcone j s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ t ht
  have hε' : 0 < min ε (1 / 3) := lt_min hε (by norm_num)
  have hε3 : min ε (1 / 3) ≤ 1 / 3 := min_le_right _ _
  -- the ratio, from `1` at the time `0` to `ρ` at the time `1`
  have hr0 : ∀ u : ℝ, 0 < 1 - Real.smoothTransition u * (1 - ρ) := by
    intro u
    have h1 := Real.smoothTransition.nonneg u
    have h2 := Real.smoothTransition.le_one u
    nlinarith
  have hr1 : ∀ u : ℝ, 1 - Real.smoothTransition u * (1 - ρ) ≤ 1 := by
    intro u
    have h1 := Real.smoothTransition.nonneg u
    nlinarith
  have hrs : ContDiff ℝ ∞ fun u : ℝ => 1 - Real.smoothTransition u * (1 - ρ) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.mul contDiff_const)
  refine ⟨n, m, fun u i p => homothety (1 - Real.smoothTransition u * (1 - ρ)) (b i p),
    fun u j p => homothety (1 - Real.smoothTransition u * (1 - ρ))
      (coneExt (a j) (1 - 1 / (1 - Real.smoothTransition u * (1 - ρ)) +
        p.1 * (2 / (1 - Real.smoothTransition u * (1 - ρ)) - 1), p.2)),
    fun i => ?_, fun j => ?_,
    fun u _ => isRelLinkParam_deepen hp hside hε' hε3 hcone' (hr0 u) (hr1 u), ?_, ?_⟩
  · -- the annuli depend smoothly on the time
    rw [contMDiff_iff_contDiff]
    have hb : ContDiff ℝ ∞ (b i) := contMDiff_iff_contDiff.1 (hp.1.1 i)
    exact contDiff_const.add ((hrs.comp contDiff_fst).smul
      ((hb.comp contDiff_snd).sub contDiff_const))
  · -- the rectangles depend smoothly on the time
    rw [contMDiffOn_iff_contDiffOn]
    have ha := contDiffOn_coneExt hε' hε3 (hcone' j) (contMDiffOn_iff_contDiffOn.1 (hp.2.2.1 j))
    have hru : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => 1 - Real.smoothTransition q.1 * (1 - ρ) :=
      hrs.comp contDiff_fst
    have hτ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        (1 - 1 / (1 - Real.smoothTransition q.1 * (1 - ρ)) +
          q.2.1 * (2 / (1 - Real.smoothTransition q.1 * (1 - ρ)) - 1), q.2.2) := by
      have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
          1 / (1 - Real.smoothTransition q.1 * (1 - ρ)) :=
        contDiff_const.div hru fun q => (hr0 q.1).ne'
      have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
          2 / (1 - Real.smoothTransition q.1 * (1 - ρ)) :=
        contDiff_const.div hru fun q => (hr0 q.1).ne'
      exact ((contDiff_const.sub h1).add
        ((contDiff_fst.comp contDiff_snd).mul (h2.sub contDiff_const))).prodMk
        (contDiff_snd.comp contDiff_snd)
    have hmaps : MapsTo (fun q : ℝ × ℝ × ℝ =>
        (1 - 1 / (1 - Real.smoothTransition q.1 * (1 - ρ)) +
          q.2.1 * (2 / (1 - Real.smoothTransition q.1 * (1 - ρ)) - 1), q.2.2))
        ((univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
        ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := fun q hq => ⟨mem_univ _, hq.2.2⟩
    have h1 := ha.comp hτ.contDiffOn hmaps
    exact contDiffOn_const.add (hru.contDiffOn.smul (h1.sub contDiffOn_const))
  · -- at the time `0` the family is the link
    beta_reduce
    rw [Real.smoothTransition.zero, zero_mul, sub_zero]
    exact (deepen_one b a).symm
  · -- at the time `1` the family is the shell
    beta_reduce
    rw [Real.smoothTransition.one, one_mul, sub_sub_cancel]
    exact (deepen_eq_shell hξ hp hρ hρ1.le).symm

end RelKauffmanCylinder

end Skein
