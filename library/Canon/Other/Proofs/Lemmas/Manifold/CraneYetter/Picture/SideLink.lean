import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.SideTubes

/-!
# The link of a row along the sides

Along its side a strand is first its leg, then on its arch and then the mirrored strand of the
other side. So it lies on the link of the row and is run there in the direction of the strand.

## Main results

* `Canon.CraneYetter.RowArcs.IsRowLink.sideStrand_mem`,
  `Canon.CraneYetter.RowArcs.IsRowLink.runsAlong_sideStrand`;
* `Canon.CraneYetter.RowArcs.IsRowLink.pieces_sideStrand`: the sides, the meridians and the arcs
  cover the link.
-/

open Set Real Topology Filter
open scoped ContDiff

noncomputable section

namespace Canon.CraneYetter

open ChainMail

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {σ : Type*} [DecidableEq σ] {L L' : List (σ × Bool)}

/-- Up to the arch a strand along its side is its leg. -/
theorem sideStrand_eq_rowStrand (hp : L.Perm L') (x : σ × Bool) (m : Fin 4) {s : ℝ}
    (hs : s ≤ archHeight L' - rowRadius L' x m) :
    sideStrand L L' x m s = rowStrand L L' x m s := by
  rw [sideStrand, sideCurve_eq_rowLeg hp x (by simpa using (abs_strandPlace_le_eighth m).1)
    (by simpa [rowRadius] using hs)]
  simp [rowStrand]

section Paired

variable (h : IsPairedRow L L')
include h

/-- Over the arch a strand along its side runs back along the mirrored strand of the other side. -/
theorem IsPairedRow.sideStrand_other (x : σ × Bool) (m : Fin 4) {s : ℝ}
    (h1 : stepStart L'.length < s) (h2 : s < 2 * archHeight L' - stepStart L'.length) :
    sideStrand L L' x m s = sideStrand L L' (x.1, !x.2) m.rev (2 * archHeight L' - s) := by
  simpa only [strandPoint_zero] using h.strandPoint_other (dir := fun _ => true) x m h1 h2 0

/-- On the first side of a pair the strand over the last step is on its arch. -/
theorem IsPairedRow.sideStrand_eq_rowArch (c : σ) (m : Fin 4) {s : ℝ}
    (hs : stepStart L'.length < s) :
    sideStrand L L' (c, true) m s =
      rowArch L' (c, true) m ((s - archHeight L') / rowRadius L' (c, true) m) := by
  rw [sideStrand, sideCurve, if_neg (by simpa using hs)]
  simp [rowArch, archStrand, rowRadius, archSign, h.even c]

end Paired

namespace RowArcs.IsRowLink

variable {dir : Fin 4 → Bool} {ι : Type*} {B : RowArcs L L' dir ι} {K : Link}

variable (hK : B.IsRowLink K) (h : IsPairedRow L L')
include hK h

/-- A strand along its side lies on the link and is run in its direction. -/
private theorem sideStrand_spec {x : σ × Bool} {m : Fin 4} {s : ℝ} (hs : s ∈ strandSpan L') :
    sideStrand L L' x m s ∈ K.image ∧ ∀ i u, K.curve i u = sideStrand L L' x m s →
      ∃ r : ℝ, 0 < dirSign (sideForward dir x m) * r ∧
        deriv (K.curve i) u = r • deriv (sideStrand L L' x m) s := by
  -- the claim passes from a curve to a change of its parameter
  have pull : ∀ {γ : ℝ → E} {I : Set ℝ} {d : Bool} {t a : ℝ}, K.RunsAlong γ I d →
      (∀ v, DifferentiableAt ℝ γ v) → γ '' I ⊆ K.image → t ∈ I →
      (∀ᶠ v in 𝓝 s, sideStrand L L' x m v = γ (t + a * (v - s))) →
      0 < dirSign (sideForward dir x m) * a * dirSign d →
      sideStrand L L' x m s ∈ K.image ∧ ∀ i u, K.curve i u = sideStrand L L' x m s →
        ∃ r : ℝ, 0 < dirSign (sideForward dir x m) * r ∧
          deriv (K.curve i) u = r • deriv (sideStrand L L' x m) s := by
    intro γ I d t a hrun hγ hsub ht hev ha
    have hval : sideStrand L L' x m s = γ t := by simpa using hev.self_of_nhds
    refine ⟨hval ▸ hsub ⟨t, ht, rfl⟩, fun i u e => ?_⟩
    obtain ⟨r, hr, hv⟩ := hrun i u t ht (e.trans hval)
    have hlin : HasDerivAt (fun v : ℝ => t + a * (v - s)) a s := by
      simpa using (((hasDerivAt_id s).sub_const s).const_mul a).const_add t
    have hd := ((hγ t).hasDerivAt.scomp_of_eq s hlin (by simp)).congr_of_eventuallyEq hev
    have ha0 : a ≠ 0 := fun h0 => by simp [h0] at ha
    refine ⟨r / a, ?_, by rw [hd.deriv, smul_smul, div_mul_cancel₀ _ ha0]; exact hv⟩
    have hr' : 0 < dirSign d * r := by
      cases d <;> simpa [dirSign] using hr
    have : dirSign (sideForward dir x m) * (r / a) =
        (dirSign (sideForward dir x m) * a * dirSign d) * (dirSign d * r) / a ^ 2 := by
      field_simp
      linear_combination -dirSign (sideForward dir x m) * r * dirSign_mul_self d
    rw [this]
    positivity
  have hH : archHeight L' = stepStart L'.length + 16 := rfl
  have h25 := twentyFive_le_stepStart L'.length
  obtain ⟨r0, r1⟩ := rowRadius_mem (L' := L') x m
  obtain ⟨s0, s1⟩ := hs
  have hleg : ∀ y n, rowStrand L L' y n '' rowInterval L' y n ⊆ K.image := fun y n => by
    rw [hK.image_eq]
    exact fun q hq => .inl (.inl (.inl (mem_iUnion.2 ⟨(y, n), hq⟩)))
  have harch : ∀ c n, rowArch L' (c, true) n '' Ioo (-(3 / 2)) (3 / 2) ⊆ K.image := fun c n => by
    rw [hK.image_eq]
    exact fun q hq => .inl (.inl (.inr (mem_iUnion.2 ⟨(c, n), hq⟩)))
  rcases lt_or_ge s (archHeight L' - rowRadius L' x m) with c0 | c0
  · refine pull (a := 1) (t := s) (hK.runsAlong_leg x m)
      ((contDiff_rowStrand x m).differentiable (by simp)) (hleg x m) ⟨s0, c0⟩ ?_
      (by simp [dirSign_mul_self])
    filter_upwards [eventually_lt_nhds c0] with v hv
    rw [sideStrand_eq_rowStrand h.perm x m hv.le]
    congr 1
    ring
  obtain ⟨o0, o1⟩ := rowRadius_mem (L' := L') (x.1, !x.2) m.rev
  have hro : rowRadius L' (x.1, !x.2) m.rev = rowRadius L' x m := by
    obtain ⟨c, b⟩ := x
    cases b
    · show rowRadius L' (c, true) m.rev = _
      conv_rhs => rw [← Fin.rev_rev m, h.rowRadius_rev]
    · exact h.rowRadius_rev c m
  rcases lt_or_ge (archHeight L' + rowRadius L' x m) s with c1 | c1
  · refine pull (a := -1) (t := 2 * archHeight L' - s) (hK.runsAlong_leg (x.1, !x.2) m.rev)
      ((contDiff_rowStrand _ _).differentiable (by simp)) (hleg _ _)
      ⟨by linarith, by rw [hro]; linarith⟩ ?_ ?_
    · filter_upwards [eventually_gt_nhds c1, eventually_lt_nhds s1] with v hv hv'
      rw [h.sideStrand_other x m (by linarith) hv',
        sideStrand_eq_rowStrand h.perm _ _ (by rw [hro]; linarith)]
      congr 1
      ring
    · rw [sideForward_other, dirSign_not]
      simpa using dirSign_ne_zero (sideForward dir x m)
  obtain ⟨c, b⟩ := x
  cases b
  · -- the false side is the arch run backwards
    have hb : ∀ᶠ v in 𝓝 s, stepStart L'.length < v ∧ v < 2 * archHeight L' - stepStart L'.length :=
      (eventually_gt_nhds (by linarith)).and (eventually_lt_nhds (by linarith))
    set r := rowRadius L' (c, true) m.rev with hr
    have hrr : rowRadius L' (c, false) m = r := by simpa using hro.symm
    refine pull (a := -r⁻¹) (t := (archHeight L' - s) / r) (hK.runsAlong_arch c m.rev)
      ((contDiff_rowArch _ _).differentiable (by simp)) (harch c _) ?_ ?_ ?_
    · rw [hrr] at c0 c1 r0
      constructor
      · rw [lt_div_iff₀ (by linarith)]; linarith
      · rw [div_lt_iff₀ (by linarith)]; linarith
    · filter_upwards [hb] with v hv
      rw [h.sideStrand_other (c, false) m hv.1 hv.2, Bool.not_false,
        h.sideStrand_eq_rowArch c m.rev (by linarith [hv.2])]
      congr 1
      rw [← hr]
      ring
    · have : 0 < r⁻¹ := inv_pos.2 (by rw [hrr] at r0; linarith)
      simp only [sideForward, Bool.false_eq_true, if_false, dirSign_not]
      nlinarith [dirSign_mul_self (dir m.rev)]
  · set r := rowRadius L' (c, true) m
    refine pull (a := r⁻¹) (t := (s - archHeight L') / r) (hK.runsAlong_arch c m)
      ((contDiff_rowArch _ _).differentiable (by simp)) (harch c _) ?_ ?_ ?_
    · constructor
      · rw [lt_div_iff₀ (by linarith)]; linarith
      · rw [div_lt_iff₀ (by linarith)]; linarith
    · filter_upwards [eventually_gt_nhds (show stepStart L'.length < s by linarith)] with v hv
      rw [h.sideStrand_eq_rowArch c m hv]
      congr 1
      ring
    · have : 0 < r⁻¹ := inv_pos.2 (by linarith)
      simp only [sideForward, if_true]
      nlinarith [dirSign_mul_self (dir m)]

/-- A strand along its side lies on the link. -/
theorem sideStrand_mem (x : σ × Bool) (m : Fin 4) :
    sideStrand L L' x m '' strandSpan L' ⊆ K.image :=
  image_subset_iff.2 fun _ hs => (sideStrand_spec hK h hs).1

/-- Along its side the link runs in the direction of the strand. -/
theorem runsAlong_sideStrand (x : σ × Bool) (m : Fin 4) :
    K.RunsAlong (sideStrand L L' x m) (strandSpan L') (sideForward dir x m) := fun i u s hs e => by
  obtain ⟨r, hr, hv⟩ := (sideStrand_spec hK h hs).2 i u e
  refine ⟨r, ?_, hv⟩
  cases hd : sideForward dir x m <;> simp [hd, dirSign] at hr ⊢ <;> linarith

/-- Sides, meridians and arcs cover the link. -/
theorem pieces_sideStrand {q : E} (hq : q ∈ K.image) :
    (∃ x m, ∃ s ∈ strandSpan L', q = sideStrand L L' x m s) ∨
      (∃ c θ, q = pairMeridian L' (L'.idxOf (c, true)) θ) ∨
      ∃ a, ∃ t ∈ Ioo (-1 : ℝ) 2, q = B.arc a t := by
  have hH : archHeight L' = stepStart L'.length + 16 := rfl
  have h25 := twentyFive_le_stepStart L'.length
  rcases hK.pieces hq with ⟨x, m, u, hu, rfl⟩ | ⟨c, m, t, ht, rfl⟩ | hm | ha
  · obtain ⟨r0, -⟩ := rowRadius_mem (L' := L') x m
    exact .inl ⟨x, m, u, ⟨hu.1, by linarith [hu.2]⟩,
      (sideStrand_eq_rowStrand h.perm x m hu.2.le).symm⟩
  · obtain ⟨r0, r1⟩ := rowRadius_mem (L' := L') ((c, true) : σ × Bool) m
    set r := rowRadius L' (c, true) m with hr
    have b0 : -13 < r * t := by nlinarith [ht.1]
    have b1 : r * t < 13 := by nlinarith [ht.2]
    refine .inl ⟨(c, true), m, archHeight L' + r * t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [h.sideStrand_eq_rowArch c m (by linarith), ← hr, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (by linarith)]
  exacts [.inr (.inl hm), .inr (.inr ha)]

end RowArcs.IsRowLink

end Canon.CraneYetter

end
