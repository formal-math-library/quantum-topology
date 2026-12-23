/-
The cores of the collar of a family of germs of tangles of the bigon are embedded and disjoint.
-/
import Canon.Lemmas.Skein.BigonCollarCoords
import Canon.Lemmas.Skein.BigonCollarChord
import Canon.Lemmas.Skein.BigonCollarNear

/-!
# The cores of the collar of a family of germs are embedded

The collar `Skein.Bigon.collarArc δ θ a` of an arc of a germ of a tangle of the bigon is, in
coordinates, the squeeze of the arc with its parameter changed, its two ends slid out
orthogonally to their walls (`Skein.Bigon.coords_collarArc`).  The squeeze is injective, so the
cores of the collar are embedded and pairwise disjoint as soon as the slid arcs are.

At most one end is slid at a point of the core, and where an end is slid the parameter of the
arc is within the width `δ` of that end.  So a point of the slid part of a core lies, up to its
shift along the normal of the wall, within a small distance of an end point; a second point of
the cores with the same image is within the same distance of that end point, hence on the same
arc at a parameter near the same end, since the end points are far from the rest of the tangle.
There the chord lemma applies (`Skein.Bigon.exists_pos_forall_chord_ne_zero`): the later point
is shifted outwards less than the earlier one, so the two points have the same parameter and
the same shift, and the change of parameter and the shift together determine the parameter of
the collar.  All the constants are uniform in the time of the family, by compactness.

## Main results

* `Skein.Bigon.exists_pos_forall_injective_collar`: for small widths the cores of the collar of
  the arcs of a family of germs are embedded and pairwise disjoint, and the closed cores do not
  meet them, at all times of the family and of the collar.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein.Bigon

/-! ### Points shifted along the normal of a wall -/

/-- The profile of the shift does not increase on the half-line of the parameters `t ≥ 0`. -/
private theorem collarShift_le_of_le {t t' : ℝ} (h0 : 0 ≤ t) (h : t ≤ t') :
    collarShift t' ≤ collarShift t := by
  rcases le_or_gt t' (1 / 4) with h4 | h4
  · exact strictAntiOn_collarShift.antitoneOn (mem_Iic.2 (h.trans h4)) (mem_Iic.2 h4) h
  · rw [collarShift_of_ge h4.le]; exact (collarShift_mem h0).1

/-- Up to the parameter `3/4` the collar before the squeeze is the arc, with its parameter
changed, shifted along the normal of the wall of its end `t = 0`. -/
private theorem collarPre_of_le (δ θ : ℝ) (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) {t : ℝ}
    (ht : t ≤ 3 / 4) :
    collarPre δ θ a (t, 0) = coords (a (collarParam δ θ t, 0)) -
      (Real.smoothTransition (2 * θ - 1) * collarShift t * (1 - 2 * (coords (a (0, 0))).1)) •
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  have h : collarShift (1 - t) = 0 := collarShift_of_ge (by linarith)
  simp only [collarPre, collarSlide, h, zero_mul, add_zero, coords, mul_assoc]

/-- From the parameter `1/4` on the collar before the squeeze is the arc, with its parameter
changed, shifted along the normal of the wall of its end `t = 1`. -/
private theorem collarPre_of_ge (δ θ : ℝ) (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) {t : ℝ}
    (ht : 1 / 4 ≤ t) :
    collarPre δ θ a (t, 0) = coords (a (collarParam δ θ t, 0)) -
      (Real.smoothTransition (2 * θ - 1) * collarShift (1 - t) *
        (1 - 2 * (coords (a (1, 0))).1)) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  have h : collarShift t = 0 := collarShift_of_ge ht
  simp only [collarPre, collarSlide, h, zero_mul, zero_add, coords, mul_assoc]

/-- Let `b` be a point at a distance `< η` from a point `E` of a wall, shifted outwards by
`s ≥ 0`, and `P` a point of the slab, shifted by `s' ≥ 0` outwards from a wall from which it
has a distance `< η` if `s' > 0`.  If the two shifted points are the same, then `P` has a
distance `< η` from `E`. -/
private theorem dist_lt_of_shift_eq {b P E : ℝ × ℝ × ℝ} {s s' w w' η : ℝ}
    (hw : w = 0 ∨ w = 1) (hw' : w' = 0 ∨ w' = 1) (hE : E.1 = w) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (hP : P.1 ∈ Icc (0 : ℝ) 1) (hb : dist b E < η) (hP' : 0 < s' → |P.1 - w'| < η)
    (heq : b - (s * (1 - 2 * w)) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) =
      P - (s' * (1 - 2 * w')) • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) :
    dist P E < η := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, hE, abs_lt] at hb
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hb
  have e1 : b.1 - s * (1 - 2 * w) = P.1 - s' * (1 - 2 * w') := by
    simpa using congrArg Prod.fst heq
  have e2 : b.2 = P.2 := by simpa using congrArg Prod.snd heq
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, hE, ← e2]
  refine ⟨?_, hb3⟩
  rcases hs'.lt_or_eq with hpos | hzero
  · have h1 := abs_lt.1 (hP' hpos)
    rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl <;> rw [abs_lt] <;> constructor <;>
      nlinarith [hP.1, hP.2, h1.1, h1.2]
  · rw [← hzero] at e1
    rcases hw with rfl | rfl <;> rw [abs_lt] <;> constructor <;>
      nlinarith [hP.1, hP.2]

/-- Two points of a curve near its end `t = 0`, the later one shifted outwards less than the
earlier one, are distinct unless they have the same parameter and the same shift. -/
private theorem eq_of_shift_eq_zero {γ : ℝ → ℝ × ℝ × ℝ} {ρ x₀ : ℝ} (hx₀ : x₀ = 0 ∨ x₀ = 1)
    (hch : ∀ τ ∈ Icc (0 : ℝ) ρ, ∀ τ' ∈ Icc (0 : ℝ) ρ, τ < τ' → ∀ c : ℝ, 0 ≤ c →
      γ τ' - γ τ ≠ (-(c * (1 - 2 * x₀)), 0, 0))
    {τ₁ τ₂ s₁ s₂ : ℝ} (h1 : τ₁ ∈ Icc (0 : ℝ) ρ) (h2 : τ₂ ∈ Icc (0 : ℝ) ρ) (hτ : τ₁ ≤ τ₂)
    (hs : s₂ ≤ s₁)
    (heq : γ τ₁ - (s₁ * (1 - 2 * x₀)) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) =
      γ τ₂ - (s₂ * (1 - 2 * x₀)) • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) :
    τ₁ = τ₂ ∧ s₁ = s₂ := by
  have e1 : (γ τ₁).1 - s₁ * (1 - 2 * x₀) = (γ τ₂).1 - s₂ * (1 - 2 * x₀) := by
    simpa using congrArg Prod.fst heq
  have e2 : (γ τ₁).2 = (γ τ₂).2 := by simpa using congrArg Prod.snd heq
  rcases hτ.lt_or_eq with hlt | heq'
  · exfalso
    refine hch τ₁ h1 τ₂ h2 hlt (s₁ - s₂) (sub_nonneg.2 hs) (Prod.ext ?_ ?_)
    · simp only [Prod.fst_sub]; linarith
    · simp only [Prod.snd_sub, e2, sub_self]; rfl
  · refine ⟨heq', ?_⟩
    rw [heq'] at e1
    have h3 : (s₁ - s₂) * (1 - 2 * x₀) = 0 := by linarith
    have h4 : (1 : ℝ) - 2 * x₀ ≠ 0 := by rcases hx₀ with rfl | rfl <;> norm_num
    linarith [(mul_eq_zero.1 h3).resolve_right h4]

/-- Two points of a curve near its end `t = 1`, the earlier one shifted outwards less than the
later one, are distinct unless they have the same parameter and the same shift. -/
private theorem eq_of_shift_eq_one {γ : ℝ → ℝ × ℝ × ℝ} {ρ x₁ : ℝ} (hx₁ : x₁ = 0 ∨ x₁ = 1)
    (hch : ∀ τ ∈ Icc (1 - ρ) 1, ∀ τ' ∈ Icc (1 - ρ) 1, τ < τ' → ∀ c : ℝ, 0 ≤ c →
      γ τ - γ τ' ≠ (-(c * (1 - 2 * x₁)), 0, 0))
    {τ₁ τ₂ s₁ s₂ : ℝ} (h1 : τ₁ ∈ Icc (1 - ρ) 1) (h2 : τ₂ ∈ Icc (1 - ρ) 1) (hτ : τ₁ ≤ τ₂)
    (hs : s₁ ≤ s₂)
    (heq : γ τ₁ - (s₁ * (1 - 2 * x₁)) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) =
      γ τ₂ - (s₂ * (1 - 2 * x₁)) • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) :
    τ₁ = τ₂ ∧ s₁ = s₂ := by
  have e1 : (γ τ₁).1 - s₁ * (1 - 2 * x₁) = (γ τ₂).1 - s₂ * (1 - 2 * x₁) := by
    simpa using congrArg Prod.fst heq
  have e2 : (γ τ₁).2 = (γ τ₂).2 := by simpa using congrArg Prod.snd heq
  rcases hτ.lt_or_eq with hlt | heq'
  · exfalso
    refine hch τ₁ h1 τ₂ h2 hlt (s₂ - s₁) (sub_nonneg.2 hs) (Prod.ext ?_ ?_)
    · simp only [Prod.fst_sub]; linarith
    · simp only [Prod.snd_sub, e2, sub_self]; rfl
  · refine ⟨heq', ?_⟩
    rw [heq'] at e1
    have h3 : (s₁ - s₂) * (1 - 2 * x₁) = 0 := by linarith
    have h4 : (1 : ℝ) - 2 * x₁ ≠ 0 := by rcases hx₁ with rfl | rfl <;> norm_num
    linarith [(mul_eq_zero.1 h3).resolve_right h4]

/-! ### The collar of a germ with uniform constants -/

/-- **The collar before the squeeze is embedded**, for arcs with constants: the ends lie on the
walls, the cores are embedded and pairwise disjoint, the parameters within `δ` of an end give
points within `ε / 2` of the end point, a point of a core within `ε` of an end point lies on
the same arc at a parameter within `ρ` of the end, and the chord lemma holds for the parameters
within `ρ` of the ends.  A point of the slab which is far from the end points and not on the
cores is not on the collar either. -/
private theorem collarPre_injective_of {m : ℕ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {δ θ ρ ε : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4)) (hθ : 1 / 2 < θ) (hδρ : δ < ρ) (hρ : ρ ≤ 1 / 2)
    (hwall : ∀ j, ∀ e ∈ ({0, 1} : Set ℝ),
      (coords (a j (e, 0))).1 = 0 ∨ (coords (a j (e, 0))).1 = 1)
    (hinj : ∀ j j', ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      a j (τ, 0) = a j' (τ', 0) → j = j' ∧ τ = τ')
    (hU1 : ∀ j, ∀ e ∈ ({0, 1} : Set ℝ), ∀ τ ∈ Icc (0 : ℝ) 1, |τ - e| ≤ δ →
      dist (coords (a j (τ, 0))) (coords (a j (e, 0))) < ε / 2)
    (hU2 : ∀ j j', ∀ e ∈ ({0, 1} : Set ℝ), ∀ τ' ∈ Icc (0 : ℝ) 1,
      dist (coords (a j' (τ', 0))) (coords (a j (e, 0))) < ε → j' = j ∧ |τ' - e| < ρ)
    (hch0 : ∀ j, ∀ τ ∈ Icc (0 : ℝ) ρ, ∀ τ' ∈ Icc (0 : ℝ) ρ, τ < τ' → ∀ c : ℝ, 0 ≤ c →
      coords (a j (τ', 0)) - coords (a j (τ, 0)) ≠
        (-(c * (1 - 2 * (coords (a j (0, 0))).1)), 0, 0))
    (hch1 : ∀ j, ∀ τ ∈ Icc (1 - ρ) 1, ∀ τ' ∈ Icc (1 - ρ) 1, τ < τ' → ∀ c : ℝ, 0 ≤ c →
      coords (a j (τ, 0)) - coords (a j (τ', 0)) ≠
        (-(c * (1 - 2 * (coords (a j (1, 0))).1)), 0, 0)) :
    (∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      collarPre δ θ (a j) (t, 0) = collarPre δ θ (a j') (t', 0) → j = j' ∧ t = t') ∧
    ∀ K : ℝ × ℝ × ℝ, K.1 ∈ Icc (0 : ℝ) 1 →
      (∀ j, ∀ e ∈ ({0, 1} : Set ℝ), ε ≤ dist K (coords (a j (e, 0)))) →
      (∀ j, ∀ τ ∈ Icc (0 : ℝ) 1, K ≠ coords (a j (τ, 0))) →
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, K ≠ collarPre δ θ (a j) (t, 0) := by
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ.2.trans (by norm_num)⟩
  have hδ' : δ ∈ Ioc (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans (by norm_num)⟩
  have hϑ : 0 < Real.smoothTransition (2 * θ - 1) :=
    Real.smoothTransition.pos_of_pos (by linarith)
  have h0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have h1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have hmono := monotone_collarParam hδI θ
  -- the first coordinate of a point near an end
  have hx1 : ∀ j, ∀ e ∈ ({0, 1} : Set ℝ), ∀ τ ∈ Icc (0 : ℝ) 1, |τ - e| ≤ δ →
      |(coords (a j (τ, 0))).1 - (coords (a j (e, 0))).1| < ε / 2 := fun j e he τ hτ h => by
    have h2 := hU1 j e he τ hτ h
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at h2
    exact h2.1
  -- the first point is shifted at its end `t = 0`
  have key0 : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, t < 1 / 4 →
      collarPre δ θ (a j) (t, 0) = collarPre δ θ (a j') (t', 0) → j = j' ∧ t = t' := by
    intro j j' t ht t' ht' ht4 heq
    have hτ := collarParam_mem hδI θ ht
    have hτ' := collarParam_mem hδI θ ht'
    have hτδ : collarParam δ θ t ≤ δ := collarParam_le_of_le hδI hθ.le ht.1 ht4.le
    have hs : 0 ≤ Real.smoothTransition (2 * θ - 1) * collarShift t :=
      mul_nonneg hϑ.le (collarShift_mem ht.1).1
    have hb : dist (coords (a j (collarParam δ θ t, 0))) (coords (a j (0, 0))) < ε / 2 :=
      hU1 j 0 h0 _ hτ (by rw [sub_zero, abs_of_nonneg hτ.1]; exact hτδ)
    have hε : 0 < ε := by linarith [dist_nonneg.trans_lt hb]
    rw [collarPre_of_le δ θ (a j) (by linarith : t ≤ 3 / 4)] at heq
    have hnear : dist (coords (a j' (collarParam δ θ t', 0))) (coords (a j (0, 0))) < ε / 2 := by
      rcases le_or_gt t' (3 / 4) with h34 | h34
      · rw [collarPre_of_le δ θ (a j') h34] at heq
        refine dist_lt_of_shift_eq (hwall j 0 h0) (hwall j' 0 h0) rfl hs
          (mul_nonneg hϑ.le (collarShift_mem ht'.1).1) (coords_fst_mem _) hb (fun hpos => ?_) heq
        have ht'4 : t' < 1 / 4 := by
          by_contra hcon
          rw [collarShift_of_ge (not_lt.1 hcon), mul_zero] at hpos
          exact lt_irrefl _ hpos
        exact hx1 j' 0 h0 _ hτ' (by
          rw [sub_zero, abs_of_nonneg hτ'.1]
          exact collarParam_le_of_le hδI hθ.le ht'.1 ht'4.le)
      · rw [collarPre_of_ge δ θ (a j') (by linarith : (1 : ℝ) / 4 ≤ t')] at heq
        refine dist_lt_of_shift_eq (hwall j 0 h0) (hwall j' 1 h1) rfl hs
          (mul_nonneg hϑ.le (collarShift_mem (by linarith [ht'.2])).1) (coords_fst_mem _) hb
          (fun _ => ?_) heq
        exact hx1 j' 1 h1 _ hτ' (by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hτ'.2])]
          linarith [le_collarParam_of_ge hδI hθ.le h34.le ht'.2])
    obtain ⟨hj, hτρ⟩ := hU2 j j' 0 h0 _ hτ' (hnear.trans (by linarith))
    rw [sub_zero, abs_lt] at hτρ
    subst hj
    have h34 : t' ≤ 3 / 4 := by
      by_contra hcon
      have h5 := le_collarParam_of_ge hδI hθ.le (not_le.1 hcon).le ht'.2
      linarith [hδ.2]
    rw [collarPre_of_le δ θ (a j') h34] at heq
    have hτ0 : collarParam δ θ t ∈ Icc (0 : ℝ) ρ := ⟨hτ.1, hτδ.trans hδρ.le⟩
    have hτ'0 : collarParam δ θ t' ∈ Icc (0 : ℝ) ρ := ⟨hτ'.1, hτρ.2.le⟩
    have hres : collarParam δ θ t = collarParam δ θ t' ∧
        Real.smoothTransition (2 * θ - 1) * collarShift t =
          Real.smoothTransition (2 * θ - 1) * collarShift t' := by
      rcases le_total t t' with hle | hle
      · exact eq_of_shift_eq_zero (γ := fun τ => coords (a j' (τ, 0))) (hwall j' 0 h0) (hch0 j')
          hτ0 hτ'0 (hmono hle)
          (mul_le_mul_of_nonneg_left (collarShift_le_of_le ht.1 hle) hϑ.le) heq
      · obtain ⟨e1, e2⟩ := eq_of_shift_eq_zero (γ := fun τ => coords (a j' (τ, 0)))
          (hwall j' 0 h0) (hch0 j') hτ'0 hτ0 (hmono hle)
          (mul_le_mul_of_nonneg_left (collarShift_le_of_le ht'.1 hle) hϑ.le) heq.symm
        exact ⟨e1.symm, e2.symm⟩
    refine ⟨rfl, ?_⟩
    rcases le_or_gt t' (1 / 4) with h4 | h4
    · exact eq_of_collarParam_eq_of_collarShift_eq hδ' θ ht4.le h4 hres.1 hres.2
    · exfalso
      have h5 := hres.2
      rw [collarShift_of_ge h4.le, mul_zero] at h5
      have hpos := mul_pos hϑ (collarShift_pos ht4)
      linarith
  -- the first point is shifted at its end `t = 1`
  have key1 : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, 3 / 4 < t →
      collarPre δ θ (a j) (t, 0) = collarPre δ θ (a j') (t', 0) → j = j' ∧ t = t' := by
    intro j j' t ht t' ht' ht4 heq
    have hτ := collarParam_mem hδI θ ht
    have hτ' := collarParam_mem hδI θ ht'
    have hτδ : 1 - δ ≤ collarParam δ θ t := le_collarParam_of_ge hδI hθ.le ht4.le ht.2
    have hs : 0 ≤ Real.smoothTransition (2 * θ - 1) * collarShift (1 - t) :=
      mul_nonneg hϑ.le (collarShift_mem (by linarith [ht.2])).1
    have hb : dist (coords (a j (collarParam δ θ t, 0))) (coords (a j (1, 0))) < ε / 2 :=
      hU1 j 1 h1 _ hτ (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hτ.2])]; linarith)
    have hε : 0 < ε := by linarith [dist_nonneg.trans_lt hb]
    rw [collarPre_of_ge δ θ (a j) (by linarith : (1 : ℝ) / 4 ≤ t)] at heq
    have hnear : dist (coords (a j' (collarParam δ θ t', 0))) (coords (a j (1, 0))) < ε / 2 := by
      rcases lt_or_ge t' (1 / 4) with h14 | h14
      · rw [collarPre_of_le δ θ (a j') (by linarith : t' ≤ 3 / 4)] at heq
        refine dist_lt_of_shift_eq (hwall j 1 h1) (hwall j' 0 h0) rfl hs
          (mul_nonneg hϑ.le (collarShift_mem ht'.1).1) (coords_fst_mem _) hb (fun _ => ?_) heq
        exact hx1 j' 0 h0 _ hτ' (by
          rw [sub_zero, abs_of_nonneg hτ'.1]
          exact collarParam_le_of_le hδI hθ.le ht'.1 h14.le)
      · rw [collarPre_of_ge δ θ (a j') h14] at heq
        refine dist_lt_of_shift_eq (hwall j 1 h1) (hwall j' 1 h1) rfl hs
          (mul_nonneg hϑ.le (collarShift_mem (by linarith [ht'.2])).1) (coords_fst_mem _) hb
          (fun hpos => ?_) heq
        have ht'4 : 3 / 4 < t' := by
          by_contra hcon
          rw [collarShift_of_ge (by linarith [not_lt.1 hcon] : (1 : ℝ) / 4 ≤ 1 - t'),
            mul_zero] at hpos
          exact lt_irrefl _ hpos
        exact hx1 j' 1 h1 _ hτ' (by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hτ'.2])]
          linarith [le_collarParam_of_ge hδI hθ.le ht'4.le ht'.2])
    obtain ⟨hj, hτρ⟩ := hU2 j j' 1 h1 _ hτ' (hnear.trans (by linarith))
    rw [abs_lt] at hτρ
    subst hj
    have h14 : 1 / 4 ≤ t' := by
      by_contra hcon
      have h5 := collarParam_le_of_le hδI hθ.le ht'.1 (not_le.1 hcon).le
      linarith [hδ.2]
    rw [collarPre_of_ge δ θ (a j') h14] at heq
    have hτ1 : collarParam δ θ t ∈ Icc (1 - ρ) 1 := ⟨by linarith, hτ.2⟩
    have hτ'1 : collarParam δ θ t' ∈ Icc (1 - ρ) 1 := ⟨by linarith [hτρ.1], hτ'.2⟩
    have hres : collarParam δ θ t = collarParam δ θ t' ∧
        Real.smoothTransition (2 * θ - 1) * collarShift (1 - t) =
          Real.smoothTransition (2 * θ - 1) * collarShift (1 - t') := by
      rcases le_total t t' with hle | hle
      · exact eq_of_shift_eq_one (γ := fun τ => coords (a j' (τ, 0))) (hwall j' 1 h1) (hch1 j')
          hτ1 hτ'1 (hmono hle) (mul_le_mul_of_nonneg_left
            (collarShift_le_of_le (by linarith [ht'.2]) (by linarith)) hϑ.le) heq
      · obtain ⟨e1, e2⟩ := eq_of_shift_eq_one (γ := fun τ => coords (a j' (τ, 0)))
          (hwall j' 1 h1) (hch1 j') hτ'1 hτ1 (hmono hle) (mul_le_mul_of_nonneg_left
            (collarShift_le_of_le (by linarith [ht.2]) (by linarith)) hϑ.le) heq.symm
        exact ⟨e1.symm, e2.symm⟩
    refine ⟨rfl, ?_⟩
    rcases le_or_gt (3 / 4) t' with h4 | h4
    · exact eq_of_collarParam_eq_of_collarShift_one_sub_eq hδ' θ ht4.le h4 hres.1 hres.2
    · exfalso
      have h5 := hres.2
      rw [collarShift_of_ge (by linarith : (1 : ℝ) / 4 ≤ 1 - t'), mul_zero] at h5
      have hpos := mul_pos hϑ (collarShift_pos (by linarith : 1 - t < 1 / 4))
      linarith
  refine ⟨fun j j' t ht t' ht' heq => ?_, fun K hK hKend hKne j t ht heq => ?_⟩
  · rcases lt_or_ge t (1 / 4) with h | h
    · exact key0 j j' t ht t' ht' h heq
    rcases lt_or_ge (3 / 4) t with h' | h'
    · exact key1 j j' t ht t' ht' h' heq
    rcases lt_or_ge t' (1 / 4) with g | g
    · obtain ⟨e1, e2⟩ := key0 j' j t' ht' t ht g heq.symm
      exact ⟨e1.symm, e2.symm⟩
    rcases lt_or_ge (3 / 4) t' with g' | g'
    · obtain ⟨e1, e2⟩ := key1 j' j t' ht' t ht g' heq.symm
      exact ⟨e1.symm, e2.symm⟩
    rw [collarPre_of_le δ θ (a j) h', collarPre_of_le δ θ (a j') g', collarShift_of_ge h,
      collarShift_of_ge g] at heq
    simp only [mul_zero, zero_mul, zero_smul, sub_zero] at heq
    obtain ⟨hj, hτ⟩ := hinj j j' _ (collarParam_mem hδI θ ht) _ (collarParam_mem hδI θ ht')
      (coords_injective heq)
    exact ⟨hj, (strictMonoOn_collarParam hδ' θ).injOn ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hτ⟩
  · have hτ := collarParam_mem hδI θ ht
    rcases lt_or_ge t (1 / 4) with h | h
    · rw [collarPre_of_le δ θ (a j) (by linarith : t ≤ 3 / 4)] at heq
      have hb : dist (coords (a j (collarParam δ θ t, 0))) (coords (a j (0, 0))) < ε / 2 :=
        hU1 j 0 h0 _ hτ (by
          rw [sub_zero, abs_of_nonneg hτ.1]
          exact collarParam_le_of_le hδI hθ.le ht.1 h.le)
      have hd : dist K (coords (a j (0, 0))) < ε / 2 :=
        dist_lt_of_shift_eq (w' := 0) (s' := 0) (hwall j 0 h0) (Or.inl rfl) rfl
          (mul_nonneg hϑ.le (collarShift_mem ht.1).1) le_rfl hK hb
          (fun hpos => absurd hpos (lt_irrefl _)) (by rw [← heq]; simp)
      linarith [hKend j 0 h0, dist_nonneg.trans_lt hb]
    rcases lt_or_ge (3 / 4) t with h' | h'
    · rw [collarPre_of_ge δ θ (a j) (by linarith : (1 : ℝ) / 4 ≤ t)] at heq
      have hb : dist (coords (a j (collarParam δ θ t, 0))) (coords (a j (1, 0))) < ε / 2 :=
        hU1 j 1 h1 _ hτ (by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hτ.2])]
          linarith [le_collarParam_of_ge hδI hθ.le h'.le ht.2])
      have hd : dist K (coords (a j (1, 0))) < ε / 2 :=
        dist_lt_of_shift_eq (w' := 0) (s' := 0) (hwall j 1 h1) (Or.inl rfl) rfl
          (mul_nonneg hϑ.le (collarShift_mem (t := 1 - t) (by linarith [ht.2])).1) le_rfl hK hb
          (fun hpos => absurd hpos (lt_irrefl _)) (by rw [← heq]; simp)
      linarith [hKend j 1 h1, dist_nonneg.trans_lt hb]
    · rw [collarPre_of_le δ θ (a j) h', collarShift_of_ge h] at heq
      simp only [mul_zero, zero_mul, zero_smul, sub_zero] at heq
      exact hKne j _ hτ heq

/-! ### The collar of a family of germs -/

variable {n m : ℕ}

/-- **The chord lemma for a family of germs**: one radius for the two ends of all the arcs, at
all times. -/
private theorem exists_pos_forall_chord {C : ℝ → Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ j,
      (∀ τ ∈ Icc (0 : ℝ) ρ, ∀ τ' ∈ Icc (0 : ℝ) ρ, τ < τ' → ∀ c : ℝ, 0 ≤ c →
        coords (A u j (τ', 0)) - coords (A u j (τ, 0)) ≠
          (-(c * (1 - 2 * (coords (A u j (0, 0))).1)), 0, 0)) ∧
      ∀ τ ∈ Icc (1 - ρ) 1, ∀ τ' ∈ Icc (1 - ρ) 1, τ < τ' → ∀ c : ℝ, 0 ≤ c →
        coords (A u j (τ, 0)) - coords (A u j (τ', 0)) ≠
          (-(c * (1 - 2 * (coords (A u j (1, 0))).1)), 0, 0) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have key : ∀ j, ∃ ρ : ℝ, 0 < ρ ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ τ ∈ Icc (0 : ℝ) ρ, ∀ τ' ∈ Icc (0 : ℝ) ρ, τ < τ' → ∀ c : ℝ, 0 ≤ c →
        coords (A u j (τ', 0)) - coords (A u j (τ, 0)) ≠
          (-(c * (1 - 2 * (coords (A u j (0, 0))).1)), 0, 0)) ∧
      ∀ τ ∈ Icc (1 - ρ) 1, ∀ τ' ∈ Icc (1 - ρ) 1, τ < τ' → ∀ c : ℝ, 0 ≤ c →
        coords (A u j (τ, 0)) - coords (A u j (τ', 0)) ≠
          (-(c * (1 - 2 * (coords (A u j (1, 0))).1)), 0, 0) := by
    intro j
    have hF : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => coords (A q.1 j q.2))
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := contDiffOn_coords_comp (h.contMDiffOn j)
    have hwall : ∀ e ∈ Icc (0 : ℝ) 1, e = 0 ∨ e = 1 → ∀ u ∈ Icc (0 : ℝ) 1,
        (coords (A u j (e, 0))).1 = 0 ∨ (coords (A u j (e, 0))).1 = 1 := fun e he he' u hu =>
      (mem_boundary_iff_coords_fst _).1 (((h.isTangleGerm hu).mem_boundary_iff j e he 0).2 he')
    have hne : ∀ e ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        dT (fun q : ℝ × ℝ × ℝ => coords (A q.1 j q.2)) u e ≠ 0 := by
      intro e he u hu hzero
      have hg := h.isTangleGerm hu
      have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
          (A u j) (Icc (0 : ℝ) 1 ×ˢ univ) (e, 0) :=
        (hg.contMDiffOn j _ ⟨he, mem_univ _⟩).mdifferentiableWithinAt (by simp)
      have h2 := (injective_mfderivWithin_iff_of_hasDerivWithinAt he hd
        (hasDerivWithinAt_dT hF u he) (hasDerivAt_dS hF u he)).1
        (hg.injective_mfderivWithin j e he) 1 0 (by rw [hzero]; simp)
      exact one_ne_zero h2.1
    obtain ⟨ρ₀, hρ₀, -, hch₀⟩ := exists_pos_forall_chord_ne_zero hF (fun q => coords_fst_mem _)
      (hwall 0 h0 (Or.inl rfl)) (hne 0 h0)
    obtain ⟨ρ₁, hρ₁, -, hch₁⟩ := exists_pos_forall_chord_ne_one hF (fun q => coords_fst_mem _)
      (hwall 1 h1 (Or.inr rfl)) (hne 1 h1)
    refine ⟨min ρ₀ ρ₁, lt_min hρ₀ hρ₁, fun u hu => ⟨fun τ hτ τ' hτ' => ?_, fun τ hτ τ' hτ' => ?_⟩⟩
    · exact hch₀ u hu τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩ τ'
        ⟨hτ'.1, hτ'.2.trans (min_le_left _ _)⟩
    · exact hch₁ u hu τ ⟨by linarith [hτ.1, min_le_right ρ₀ ρ₁], hτ.2⟩ τ'
        ⟨by linarith [hτ'.1, min_le_right ρ₀ ρ₁], hτ'.2⟩
  choose ρ hρ hch using key
  obtain ⟨ρ', hρ', hle⟩ := exists_pos_forall_le_of_finite hρ
  refine ⟨min ρ' (1 / 2), lt_min hρ' (by norm_num), min_le_right _ _, fun u hu j =>
    ⟨fun τ hτ τ' hτ' => ?_, fun τ hτ τ' hτ' => ?_⟩⟩
  · exact (hch j u hu).1 τ ⟨hτ.1, hτ.2.trans ((min_le_left _ _).trans (hle j))⟩ τ'
      ⟨hτ'.1, hτ'.2.trans ((min_le_left _ _).trans (hle j))⟩
  · exact (hch j u hu).2 τ ⟨by linarith [hτ.1, min_le_left ρ' (1 / 2), hle j], hτ.2⟩ τ'
      ⟨by linarith [hτ'.1, min_le_left ρ' (1 / 2), hle j], hτ'.2⟩

/-- **The cores of the collar of a family of germs are embedded.**  For small widths the cores
of the collar of the arcs of a family of germs of tangles of the bigon are embedded and pairwise
disjoint, and the cores of the collar of the closed components do not meet them, at all times
of the family and of the collar. -/
theorem exists_pos_forall_injective_collar {C : ℝ → Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ ∈ Ioc 0 δ₀, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        collarArc δ θ (A u j) (t, 0) = collarArc δ θ (A u j') (t', 0) → j = j' ∧ t = t') ∧
      ∀ i s j, ∀ t ∈ Icc (0 : ℝ) 1,
        collarClosed θ (C u i) (s, 0) ≠ collarArc δ θ (A u j) (t, 0) := by
  obtain ⟨ρ, hρ, hρ2, hch⟩ := exists_pos_forall_chord h
  obtain ⟨ε, hε, hU2⟩ := exists_pos_forall_eq_of_dist_end_lt h hρ
  obtain ⟨δ₁, hδ₁, hU1⟩ := exists_pos_forall_dist_end_lt h (half_pos hε)
  refine ⟨min (min δ₁ (ρ / 2)) (1 / 4), lt_min (lt_min hδ₁ (by linarith)) (by norm_num),
    (min_le_right _ _).trans (by norm_num), fun δ hδ θ hθ u hu => ?_⟩
  have hδ1 : δ ≤ δ₁ := hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδρ : δ < ρ :=
    lt_of_le_of_lt (hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))) (by linarith)
  have hδ4 : δ ≤ 1 / 4 := hδ.2.trans (min_le_right _ _)
  have hδ' : δ ∈ Ioc (0 : ℝ) 1 := ⟨hδ.1, hδ4.trans (by norm_num)⟩
  have hg := h.isTangleGerm hu
  have hϑ := Real.smoothTransition.nonneg (2 * θ - 1)
  -- the statement before the squeeze
  have hred : (∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      collarPre δ θ (A u j) (t, 0) = collarPre δ θ (A u j') (t', 0) → j = j' ∧ t = t') ∧
      ∀ i s j, ∀ t ∈ Icc (0 : ℝ) 1, coords (C u i (s, 0)) ≠ collarPre δ θ (A u j) (t, 0) := by
    rcases le_or_gt θ (1 / 2) with hθ2 | hθ2
    · -- the ends are not slid yet
      have hpre : ∀ j t, collarPre δ θ (A u j) (t, 0) = coords (A u j (collarParam δ θ t, 0)) := by
        intro j t
        simp [collarPre, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * θ - 1 ≤ 0)]
      have hmem : ∀ t ∈ Icc (0 : ℝ) 1, collarParam δ θ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
        collarParam_mem ⟨hδ'.1.le, hδ'.2⟩ θ ht
      refine ⟨fun j j' t ht t' ht' heq => ?_, fun i s j t ht heq => ?_⟩
      · rw [hpre, hpre] at heq
        obtain ⟨hj, hτ⟩ := hg.arc_injective j j' _ (hmem t ht) _ (hmem t' ht')
          (coords_injective heq)
        exact ⟨hj, (strictMono_collarParam_of_lt hδ' (by linarith)).injective hτ⟩
      · rw [hpre] at heq
        exact hg.closed_ne_arc i s j _ (hmem t ht) (coords_injective heq)
    · have hwall : ∀ j, ∀ e ∈ ({0, 1} : Set ℝ),
          (coords (A u j (e, 0))).1 = 0 ∨ (coords (A u j (e, 0))).1 = 1 := fun j e he =>
        (mem_boundary_iff_coords_fst _).1 ((hg.mem_boundary_iff j e
          (by rcases he with rfl | rfl <;> simp) 0).2 he)
      obtain ⟨hinj, hK⟩ := collarPre_injective_of (a := A u) (ε := ε) ⟨hδ.1, hδ4⟩ hθ2 hδρ hρ2
        hwall hg.arc_injective
        (fun j e he τ hτ hτe => hU1 u hu j e he τ hτ (hτe.trans hδ1))
        (hU2 u hu).1 (fun j => (hch u hu j).1) (fun j => (hch u hu j).2)
      refine ⟨hinj, fun i s j t ht => hK _ (coords_fst_mem _)
        (fun j e he => (hU2 u hu).2 i s j e he)
        (fun j τ hτ heq => hg.closed_ne_arc i s j τ hτ (coords_injective heq)) j t ht⟩
  refine ⟨fun j j' t ht t' ht' heq => hred.1 j j' t ht t' ht' (squeezeMap_injective hϑ ?_),
    fun i s j t ht heq => hred.2 i s j t ht (squeezeMap_injective hϑ ?_)⟩
  · rw [← coords_collarArc δ θ (A u j) ht 0, ← coords_collarArc δ θ (A u j') ht' 0, heq]
  · rw [← coords_collarClosed, ← coords_collarArc δ θ (A u j) ht 0, heq]

end Skein.Bigon
