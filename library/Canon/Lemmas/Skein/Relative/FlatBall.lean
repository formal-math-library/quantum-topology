/-
A long flat ball along a rectangle of a relative framed link.
-/
import Canon.Lemmas.Skein.Relative.AxisExtension
import Canon.Lemmas.Skein.Relative.BallSqueeze
import Canon.Lemmas.Skein.CoverTube
import Canon.Lemmas.Skein.StripTurn

/-!
# A long flat ball along a rectangle

Let `b`, `a` parametrise a relative framed link of a region `N` of an oriented three-manifold
`W`, and let `[t₀ - 3c, t₀ + 3c]` be a window strictly inside the parameter interval of the
rectangle `a j₀`.  This file constructs an injective oriented coordinate ball `φ` of `W`, with
the image of the standard ball in the interior of `N`, whose plane `z = 0` is a part of the
rectangle over the whole window, run through affinely, and which the link meets in this plane
only.

The ball is cut out of the extension `Ψ` of the rectangle along its core
(`Skein.IsRelLinkParam.exists_preservesAt_axis`).  Near the segment of the first axis over the
window the map `Ψ` preserves orientation, has its values in the interior of `N` and is
injective; and the part of the link which is not the rectangle near its core over the window is
a closed set which does not meet the image of the segment.  So a thin box around the segment is
carried by `Ψ` to a flat ball, and `φ` is `Ψ` after the affine map of the standard ball onto
such a box.

## Main results

* `Skein.exists_pos_axisBox_subset`: an open set of `ℝ³` containing a segment of the first axis
  contains a box around it.
* `Skein.IsRelLinkParam.exists_flatBall`: the long flat ball along a rectangle.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

/-- An open set of `ℝ³` which contains a segment of the first axis contains a box around it: the
points whose first coordinate is within `ρ` of the segment and whose other two coordinates have
absolute value at most `ρ`. -/
theorem exists_pos_axisBox_subset {G : Set (EuclideanSpace ℝ (Fin 3))} (hG : IsOpen G) {u v : ℝ}
    (huv : u ≤ v) (hL : ∀ s ∈ Icc u v, (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ G) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q : EuclideanSpace ℝ (Fin 3), u - ρ ≤ q 0 → q 0 ≤ v + ρ → |q 1| ≤ ρ →
      |q 2| ≤ ρ → q ∈ G := by
  have hLc : IsCompact ((fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) '' Icc u v) :=
    isCompact_Icc.image CoreTube.continuous_axis
  obtain ⟨δ, hδ, hsub⟩ := hLc.exists_thickening_subset_open hG (by
    rintro _ ⟨s, hs, rfl⟩
    exact hL s hs)
  refine ⟨δ / 2, by positivity, fun q h0 h0' h1 h2 => hsub ?_⟩
  -- the nearest point of the segment
  have hs : max u (min (q 0) v) ∈ Icc u v := ⟨le_max_left _ _, max_le huv (min_le_right _ _)⟩
  have e0 : |q 0 - max u (min (q 0) v)| ≤ δ / 2 := by
    have h3 : max u (min (q 0) v) ≤ q 0 + δ / 2 :=
      max_le (by linarith) (by linarith [min_le_left (q 0) v])
    have h4 : q 0 - δ / 2 ≤ min (q 0) v := le_min (by linarith) (by linarith)
    rw [abs_le]
    exact ⟨by linarith, by linarith [le_max_right u (min (q 0) v)]⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨_, mem_image_of_mem _ hs, ?_⟩
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hδ, Fin.sum_univ_three]
  simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, sub_zero, sq_abs]
  nlinarith [abs_le.1 e0, abs_le.1 h1, abs_le.1 h2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **A long flat ball along a rectangle.**  Let `b`, `a` parametrise a relative framed link
of a region of an oriented three-manifold, and let `[t₀ - 3c, t₀ + 3c]` be a window strictly
inside the parameter interval of the rectangle `a j₀`.  Then there are a width `ε > 0` and an
injective oriented coordinate ball `φ`, with the image of the standard ball in the interior of
the region, such that the plane `z = 0` of the standard ball is the part of width `12 ε` of the
rectangle over the window, run through affinely, `φ (t, y, 0) = a j₀ (t₀ + c t, 4 ε y)`, and the
link meets the image of the standard ball in the image of this plane only. -/
theorem IsRelLinkParam.exists_flatBall (o : Manifold.Orientation I W)
    (hE : Module.finrank ℝ E = 3) (h : IsRelLinkParam I N ξ b a) (j₀ : Fin m) {t₀ c : ℝ}
    (hc : 0 < c) (h0 : 0 < t₀ - 3 * c) (h1 : t₀ + 3 * c < 1) :
    ∃ (ε : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → W), 0 < ε ∧ 12 * ε ≤ 1 ∧ IsOrientedBall o φ ∧
      Function.Injective φ ∧ φ '' standardBall ⊆ interior N ∧
      (∀ t ∈ Icc (-3 : ℝ) 3, ∀ y ∈ Icc (-3 : ℝ) 3,
        φ !₂[t, y, 0] = a j₀ (t₀ + c * t, 4 * ε * y)) ∧
      ∀ x ∈ standardBall, φ x ∈ bandSet b ∪ arcSet a → x 2 = 0 := by
  obtain ⟨Ψ, η, hη, hΨ, hΨplane, hΨpres⟩ := h.exists_preservesAt_axis o hE j₀ h0 h1
  obtain ⟨hb, -, has, -, haemb, hba, haN, -, -⟩ := h
  have huv : t₀ - 3 * c ≤ t₀ + 3 * c := by linarith
  -- the segment of the first axis over the window is carried to the core of the rectangle
  have hax : ∀ s ∈ Icc (t₀ - 3 * c) (t₀ + 3 * c), Ψ !₂[s, 0, 0] = a j₀ (s, 0) := fun s hs =>
    hΨplane s 0 (by linarith [hs.1]) (by linarith [hs.2]) (by norm_num)
  have hsR : ∀ s ∈ Icc (t₀ - 3 * c) (t₀ + 3 * c),
      ((s, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun s hs =>
    ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by norm_num, by norm_num⟩
  -- an open set around the segment on which `Ψ` is injective
  obtain ⟨T, hTo, hLT, hTinj⟩ : ∃ T : Set (EuclideanSpace ℝ (Fin 3)), IsOpen T ∧
      (∀ s ∈ Icc (t₀ - 3 * c) (t₀ + 3 * c), (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ T) ∧
      InjOn Ψ T := by
    have hLinj : InjOn Ψ ((fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) ''
        Icc (t₀ - 3 * c) (t₀ + 3 * c)) := by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ heq
      rw [hax s hs, hax s' hs'] at heq
      have h2 := (haemb j₀ j₀ _ (hsR s hs) _ (hsR s' hs') heq).2
      rw [(Prod.mk.inj h2).1]
    obtain ⟨T, hTo, hLT, hTinj⟩ := hLinj.exists_isOpen_superset
      (isCompact_Icc.image CoreTube.continuous_axis) (fun x _ => hΨ.continuous.continuousAt) (by
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨B, hB, -⟩ := hΨpres s hs
        exact exists_nhds_injOn_of_injective_mfderiv hΨ fun v w hvw =>
          B.injective ((hB v).trans (hvw.trans (hB w).symm)))
    exact ⟨T, hTo, fun s hs => hLT (mem_image_of_mem _ hs), hTinj⟩
  -- near the segment `Ψ` preserves orientation and has its values in the interior of the region
  have hPo : IsOpen {q | (Manifold.Orientation.euclidean 3).PreservesAt o Ψ q} := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    exact hq.eventually (hΨ.contMDiffAt.of_le (by simp))
  have hNo : IsOpen (Ψ ⁻¹' interior N) := isOpen_interior.preimage hΨ.continuous
  have hLN : ∀ s ∈ Icc (t₀ - 3 * c) (t₀ + 3 * c), Ψ !₂[s, 0, 0] ∈ interior N := by
    intro s hs
    rw [hax s hs]
    obtain ⟨hN, hbd⟩ := haN j₀ _ (hsR s hs)
    by_contra hcon
    rcases hbd.1 (Or.inl ⟨subset_closure hN, hcon⟩) with h2 | h2
    · have h3 : s = 0 := h2
      linarith [hs.1]
    · have h3 : s = 1 := h2
      linarith [hs.2]
  obtain ⟨ρ₁, hρ₁, hbox₁⟩ := exists_pos_axisBox_subset ((hTo.inter hPo).inter hNo) huv
    fun s hs => ⟨⟨hLT s hs, hΨpres s hs⟩, hLN s hs⟩
  -- the part of the rectangle near its core over the window, which `Ψ` parametrises
  obtain ⟨r₀, hr₀, hr₀ρ, hr₀η, hr₀2⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ ρ₁ ∧ r₀ ≤ η ∧ r₀ ≤ 1 / 2 :=
    ⟨min ρ₁ (min η (1 / 2)), lt_min hρ₁ (lt_min hη (by norm_num)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨D, hDdef⟩ : ∃ D : Set (ℝ × ℝ), D =
      {q | t₀ - 3 * c - r₀ < q.1 ∧ q.1 < t₀ + 3 * c + r₀ ∧ |q.2| < r₀} := ⟨_, rfl⟩
  have hDo : IsOpen D := by
    rw [hDdef]
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const))
  have hDΨ : ∀ q ∈ D, Ψ !₂[q.1, q.2, 0] = a j₀ q ∧
      (!₂[q.1, q.2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ T := by
    intro q hq
    rw [hDdef] at hq
    obtain ⟨hq1, hq2, hq3⟩ := hq
    refine ⟨hΨplane q.1 q.2 (by linarith) (by linarith) (by linarith), ?_⟩
    exact (hbox₁ !₂[q.1, q.2, 0] (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith)).1.1
  -- the rest of the link is closed and does not meet the image of the segment
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : Set W, Λ = bandSet b ∪
      ⋃ j, a j '' ((Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) \ ({_q | j = j₀} ∩ D)) := ⟨_, rfl⟩
  have hΛc : IsClosed Λ := by
    have h2 : IsCompact (bandSet b) := by
      rw [bandSet_eq_iUnion]
      exact isCompact_iUnion fun i => hb.isCompact_band i
    have h3 : ∀ j, IsCompact
        (a j '' ((Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) \ ({_q | j = j₀} ∩ D))) := fun j =>
      ((isCompact_Icc.prod isCompact_Icc).diff (isOpen_const.inter hDo)).image_of_continuousOn
        ((has j).continuousOn.mono sdiff_subset)
    rw [hΛdef]
    exact (h2.union (isCompact_iUnion h3)).isClosed
  have hlink : ∀ x ∈ bandSet b ∪ arcSet a, x ∉ Λ → ∃ q ∈ D, a j₀ q = x := by
    rintro x (hx | ⟨j, s, t, hs0, hs1, ht, rfl⟩) hxΛ
    · exact absurd (by rw [hΛdef]; exact Or.inl hx) hxΛ
    · by_contra hcon
      apply hxΛ
      rw [hΛdef]
      refine Or.inr (mem_iUnion.2 ⟨j, (s, t), ⟨⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, ?_⟩, rfl⟩)
      rintro ⟨hj, hD⟩
      have hj' : j = j₀ := hj
      rw [hj'] at hcon
      exact hcon ⟨(s, t), hD, rfl⟩
  have hLΛ : ∀ s ∈ Icc (t₀ - 3 * c) (t₀ + 3 * c), Ψ !₂[s, 0, 0] ∉ Λ := by
    intro s hs
    rw [hax s hs, hΛdef]
    rintro (⟨i, s', t', ht', heq⟩ | hmem)
    · exact hba i j₀ s' t' ht' _ (hsR s hs) heq
    · obtain ⟨j, q, ⟨hqR, hqD⟩, heq⟩ := mem_iUnion.1 hmem
      obtain ⟨hj, hq⟩ := haemb j j₀ q hqR _ (hsR s hs) heq
      apply hqD
      refine ⟨hj, ?_⟩
      rw [hq, hDdef]
      exact ⟨by linarith [hs.1], by linarith [hs.2], by simpa using hr₀⟩
  obtain ⟨ρ₂, hρ₂, hbox₂⟩ := exists_pos_axisBox_subset
    (((hTo.inter hPo).inter hNo).inter (hΛc.isOpen_compl.preimage hΨ.continuous)) huv
    fun s hs => ⟨⟨⟨hLT s hs, hΨpres s hs⟩, hLN s hs⟩, hLΛ s hs⟩
  -- the affine map of the standard ball onto a box around the segment
  obtain ⟨ε, hε, hε24, hερ⟩ : ∃ ε : ℝ, 0 < ε ∧ 24 * ε ≤ 1 ∧ 12 * ε ≤ ρ₂ :=
    ⟨min (1 / 24) (ρ₂ / 12), lt_min (by norm_num) (by positivity),
      by linarith [min_le_left (1 / 24) (ρ₂ / 12)], by linarith [min_le_right (1 / 24) (ρ₂ / 12)]⟩
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      A = fun p => tubeScale c ε p + !₂[t₀, 0, 0] := ⟨_, rfl⟩
  have hA0 : ∀ p, A p 0 = t₀ + c * p 0 := fun p => by
    rw [hA]
    simp [tubeScale_apply]
    ring
  have hA1 : ∀ p, A p 1 = 4 * ε * p 1 := fun p => by
    rw [hA]
    simp [tubeScale_apply]
  have hA2 : ∀ p, A p 2 = 4 * ε * p 2 := fun p => by
    rw [hA]
    simp [tubeScale_apply]
  have hAs : ContDiff ℝ ∞ A := by
    rw [hA]
    exact (tubeScale c ε).contDiff.add contDiff_const
  have hAinj : Function.Injective A := by
    intro p p' hpp
    have e0 := hA0 p
    have e1 := hA1 p
    have e2 := hA2 p
    rw [hpp, hA0] at e0
    rw [hpp, hA1] at e1
    rw [hpp, hA2] at e2
    ext j
    fin_cases j
    · exact (mul_left_cancel₀ hc.ne' (add_left_cancel e0)).symm
    · exact (mul_left_cancel₀ (by positivity : (4 * ε : ℝ) ≠ 0) e1).symm
    · exact (mul_left_cancel₀ (by positivity : (4 * ε : ℝ) ≠ 0) e2).symm
  have hAo : ∀ p, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) A p := by
    intro p
    rw [hA]
    exact preservesAt_comp_tubeScale
      (F := fun q : EuclideanSpace ℝ (Fin 3) => q + !₂[t₀, 0, 0])
      (contDiff_id.add contDiff_const) hc hε
      (Manifold.Orientation.euclidean_preservesAt_iff_det_pos.1
        (CoreTube.preservesAt_add_const _ _))
  have hAbox : ∀ p ∈ standardBall, A p ∈ ((T ∩
      {q | (Manifold.Orientation.euclidean 3).PreservesAt o Ψ q}) ∩ Ψ ⁻¹' interior N) ∩
        Ψ ⁻¹' Λᶜ := by
    intro p hp
    have h3 := abs_le.1 (hp 0)
    have h4 := hp 1
    have h5 := hp 2
    refine hbox₂ (A p) ?_ ?_ ?_ ?_
    · rw [hA0]
      nlinarith
    · rw [hA0]
      nlinarith
    · rw [hA1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * ε)]
      nlinarith
    · rw [hA2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * ε)]
      nlinarith
  -- the ball
  obtain ⟨φ₀, hφ₀, hφ₀eq⟩ := exists_isOrientedBall_of_contMDiffOn o
    ((((hTo.inter hPo).inter hNo).inter (hΛc.isOpen_compl.preimage hΨ.continuous)).preimage
      hAs.continuous) hAbox (ψ := fun p => Ψ (A p)) (hΨ.comp hAs.contMDiff).contMDiffOn
    (fun p hp => Manifold.Orientation.PreservesAt.comp (f := A) (g := Ψ) hp.1.1.2 (hAo p)
      (hΨ.mdifferentiableAt (by simp)) (hAs.contMDiff.mdifferentiableAt (by simp)))
    (fun p hp p' hp' heq => hAinj (hTinj (hAbox p hp).1.1.1 (hAbox p' hp').1.1.1 heq))
  obtain ⟨φ, hφ, hφinj, hφeq, -⟩ := hφ₀.exists_injective_range_subset isOpen_interior (by
    rintro _ ⟨x, hx, rfl⟩
    rw [hφ₀eq x hx]
    exact (hAbox x hx).1.2)
  have hφΨ : ∀ x ∈ standardBall, φ x = Ψ (A x) := fun x hx => (hφeq x hx).trans (hφ₀eq x hx)
  refine ⟨ε, φ, hε, by linarith, hφ, hφinj, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hφΨ x hx]
    exact (hAbox x hx).1.2
  · intro t ht y hy
    have hmem : (!₂[t, y, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
      intro j
      fin_cases j
      · simpa using abs_le.2 ht
      · simpa using abs_le.2 hy
      · simp
    have hAp : A !₂[t, y, 0] = !₂[t₀ + c * t, 4 * ε * y, 0] := by
      ext j
      fin_cases j
      · simpa using hA0 !₂[t, y, 0]
      · simpa using hA1 !₂[t, y, 0]
      · simpa using hA2 !₂[t, y, 0]
    rw [hφΨ _ hmem, hAp]
    refine hΨplane _ _ (by nlinarith [ht.1]) (by nlinarith [ht.2]) ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * ε)]
    nlinarith [abs_le.2 hy]
  · intro x hx hxl
    rw [hφΨ x hx] at hxl
    obtain ⟨q, hqD, hq⟩ := hlink _ hxl (hAbox x hx).2
    obtain ⟨hq1, hq2⟩ := hDΨ q hqD
    have hAx : A x = !₂[q.1, q.2, 0] := hTinj (hAbox x hx).1.1.1 hq2 (hq.symm.trans hq1.symm)
    have h2 := hA2 x
    rw [hAx] at h2
    have h3 : 4 * ε * x 2 = 0 := by simpa using h2.symm
    exact (mul_eq_zero.1 h3).resolve_left (by positivity)

end Skein
