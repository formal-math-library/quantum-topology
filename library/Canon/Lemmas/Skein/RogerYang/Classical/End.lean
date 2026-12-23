/-
The velocity of an arc of a generalized framed link at a puncture.
-/
import Canon.Skein.RogerYang.Link
import Canon.Lemmas.Skein.TangleStack

/-!
# The ends of the arcs of a generalized framed link

At an end of an arc the band is a vertical segment over a puncture and its differential is
injective, so the arc leaves the puncture with a nonzero horizontal velocity and the height
increases with nonzero speed across the band.  Hence every end has a direction at its puncture,
which moves continuously along an isotopy.

## Main statements

* `Skein.RogerYang.IsLinkParam.mfderivWithin_end_snd`: the framing vector at an end is vertical.
* `Skein.RogerYang.IsLinkParam.fst_mfderivWithin_end_ne_zero`: the velocity at an end is not
  vertical.
* `Skein.RogerYang.IsLinkParam.snd_mfderivWithin_end_pos`: the framing vector points upwards.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

/-- A point of an end is a point of the rectangle. -/
theorem end_mem_bandRect {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ((t, s) : ℝ × ℝ) ∈ bandRect := by
  rcases ht with rfl | rfl
  · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
  · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩

/-- Along an end the framing vector is the derivative of the segment of the end. -/
theorem IsLinkParam.mfderivWithin_end_apply (h : IsLinkParam V c a) (j : Fin m) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t, s) ((0, 1) : ℝ × ℝ) =
      mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun r : ℝ => a j (t, r))
        (Icc (-1 : ℝ) 1) s (1 : ℝ) := by
  obtain ⟨-, -, hs', -⟩ := h
  have hmaps : MapsTo (fun r : ℝ => ((t, r) : ℝ × ℝ)) (Icc (-1 : ℝ) 1) bandRect :=
    fun r hr => end_mem_bandRect ht hr
  have hι : HasFDerivAt (fun r : ℝ => ((t, r) : ℝ × ℝ))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) s :=
    (hasFDerivAt_const t s).prodMk (hasFDerivAt_id s)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) s :=
    (uniqueDiffOn_Icc (by norm_num) s hs).uniqueMDiffWithinAt
  have hcomp := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ))
    (I'' := (𝓡 2).prod 𝓘(ℝ, ℝ)) (g := a j) (f := fun r : ℝ => ((t, r) : ℝ × ℝ)) s
    ((hs' j).mdifferentiableOn (by simp) _ (end_mem_bandRect ht hs))
    (mdifferentiableWithinAt_iff_differentiableWithinAt.2
      hι.differentiableAt.differentiableWithinAt) hmaps hu
  rw [mfderivWithin_eq_fderivWithin,
    hι.hasFDerivWithinAt.fderivWithin hu.uniqueDiffWithinAt] at hcomp
  change mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun r : ℝ => a j (t, r)) _ s = _ at hcomp
  rw [hcomp]
  rfl

/-- **The framing at an end is vertical.** -/
theorem IsLinkParam.mfderivWithin_end_snd (h : IsLinkParam V c a) (j : Fin m) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t, s) ((0, 1) : ℝ × ℝ) :
      EuclideanSpace ℝ (Fin 2) × ℝ).1 = 0 := by
  rw [h.mfderivWithin_end_apply j ht hs]
  obtain ⟨-, -, hs', -, -, -, hvert, -, -⟩ := h
  have hmaps : MapsTo (fun r : ℝ => ((t, r) : ℝ × ℝ)) (Icc (-1 : ℝ) 1) bandRect :=
    fun r hr => end_mem_bandRect ht hr
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) s :=
    (uniqueDiffOn_Icc (by norm_num) s hs).uniqueMDiffWithinAt
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun r : ℝ => a j (t, r))
      (Icc (-1 : ℝ) 1) s :=
    ((hs' j).mdifferentiableOn (by simp) _ (end_mem_bandRect ht hs)).comp s
      (mdifferentiableWithinAt_iff_differentiableWithinAt.2
        ((differentiableWithinAt_const t).prodMk differentiableWithinAt_id)) hmaps
  have h1 := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 2).prod 𝓘(ℝ, ℝ)) (I'' := 𝓡 2)
    (g := Prod.fst) (f := fun r : ℝ => a j (t, r)) (u := univ) s mdifferentiableWithinAt_fst hd
    (mapsTo_univ _ _) hu
  have h2 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (Prod.fst ∘ fun r : ℝ => a j (t, r))
      (Icc (-1 : ℝ) 1) s = 0 := by
    refine (mfderivWithin_congr (f := fun _ : ℝ => (a j (t, 0)).1) (fun r hr => hvert j t ht r hr)
      (hvert j t ht s hs)).trans ?_
    exact mfderivWithin_const
  rw [h2, mfderivWithin_univ, mfderiv_fst] at h1
  exact (congrArg (fun L => L (1 : ℝ)) h1).symm

/-- **The velocity at an end is not vertical**: an arc leaves its puncture in a direction of the
surface. -/
theorem IsLinkParam.fst_mfderivWithin_end_ne_zero (h : IsLinkParam V c a) (j : Fin m) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t, s) ((1, 0) : ℝ × ℝ) :
      EuclideanSpace ℝ (Fin 2) × ℝ).1 ≠ 0 := by
  intro h1
  have h2 := h.mfderivWithin_end_snd j ht hs
  have hinj := h.2.2.2.1 j (t, s) (end_mem_bandRect ht hs)
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t, s)
  change Function.Injective D at hinj
  change (D (1, 0)).1 = 0 at h1
  change (D (0, 1)).1 = 0 at h2
  -- some nonzero combination of the two vectors vanishes, both being vertical
  obtain ⟨x, y, hxy, hv⟩ : ∃ x y : ℝ, (x, y) ≠ (0 : ℝ × ℝ) ∧
      x * (D (1, 0)).2 + y * (D (0, 1)).2 = 0 := by
    by_cases hA : (D (1, 0)).2 = 0
    · exact ⟨1, 0, by simp, by simp [hA]⟩
    · exact ⟨-(D (0, 1)).2, (D (1, 0)).2, fun e => hA (congrArg Prod.snd e), by ring⟩
  have e : D (x, y) = 0 := by
    have : ((x, y) : ℝ × ℝ) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    rw [this, map_add, map_smul, map_smul]
    exact Prod.ext (by simp [h1, h2]) (by simpa using hv)
  exact hxy (hinj (e.trans (map_zero D).symm))

/-- **The framing at an end points upwards.** -/
theorem IsLinkParam.snd_mfderivWithin_end_pos (h : IsLinkParam V c a) (j : Fin m) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    0 < (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t, s) ((0, 1) : ℝ × ℝ) :
      EuclideanSpace ℝ (Fin 2) × ℝ).2 := by
  have hne : (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t, s)
      ((0, 1) : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ).2 ≠ 0 := by
    intro h0
    have hinj := h.2.2.2.1 j (t, s) (end_mem_bandRect ht hs)
    have : ((0, 1) : ℝ × ℝ) = 0 :=
      hinj ((Prod.ext (h.mfderivWithin_end_snd j ht hs) h0).trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.snd this)
  refine lt_of_le_of_ne ?_ hne.symm
  rw [h.mfderivWithin_end_apply j ht hs]
  obtain ⟨-, -, hs', -, -, -, -, hmono, -⟩ := h
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) s :=
    (uniqueDiffOn_Icc (by norm_num) s hs).uniqueMDiffWithinAt
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun r : ℝ => a j (t, r))
      (Icc (-1 : ℝ) 1) s :=
    ((hs' j).mdifferentiableOn (by simp) _ (end_mem_bandRect ht hs)).comp s
      (mdifferentiableWithinAt_iff_differentiableWithinAt.2
        ((differentiableWithinAt_const t).prodMk differentiableWithinAt_id))
      fun r hr => end_mem_bandRect ht hr
  have h1 := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 2).prod 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
    (g := Prod.snd) (f := fun r : ℝ => a j (t, r)) (u := univ) s mdifferentiableWithinAt_snd hd
    (mapsTo_univ _ _) hu
  rw [mfderivWithin_univ, mfderiv_snd, mfderivWithin_eq_fderivWithin] at h1
  refine le_of_le_of_eq ((hmono j t ht).monotoneOn.derivWithin_nonneg (x := s)) ?_
  rw [← fderivWithin_derivWithin]
  exact congrArg (fun L => L (1 : ℝ)) h1

end Skein.RogerYang
