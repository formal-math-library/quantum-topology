/-
The longitudes of the full twist of two strands, as words in the meridians.
-/
import Canon.Tangle.Longitude
import Canon.Lemmas.Tangle.LongitudeWinding
import Canon.Lemmas.Tangle.TwoHelixBand
import Canon.Lemmas.Tangle.TwoHelixCurves
import Canon.Lemmas.FundamentalGroup.PathClassCancel

/-!
# The longitudes of the full twist

For the full twist `TangleB.twoHelix h hh (2 π)` of two strands, the loop of the parallel of the
`j`-th string that is the string moved towards the front by `1 / 8` is homotopic, in the
complement of both strings, to the loop that runs along the meridian of the `j`-th string and
then backwards along the product of both meridians
(`TangleB.homotopic_longitudeLoop_twoHelix`).  So the longitude of the `j`-th string is the word
`x_j (x_0 x_1)⁻¹`: the inverse `x_0⁻¹` of the other meridian for the string `1`, and its
conjugate `x_0 x_1⁻¹ x_0⁻¹` for the string `0`
(`TangleB.isZeroFramedLongitudeWord_mul_inv_twoHelix`).

The proof untwists: `TangleB.helixTwist` maps the complement of two vertical strands into the
complement of the twist and fixes the meridians.  The loop of the parallel comes from a loop
around the vertical strands, made of a curve that winds once around the `j`-th strand and of a
curve in the bottom face that turns once around both.  The first part is the meridian of the
strand, the second one the inverse of the rectangle around both strands; both are found from
winding numbers, between two rectangles.
-/

open Set unitInterval
open scoped Real

noncomputable section

namespace TangleB

variable {h : ℝ} {hh : 0 < h} {p : Fin 2 → ℝ}

/-- The end points of a string link whose strings are those of `TangleB.twoHelix`. -/
theorem IsStringLink.eq_of_twoHelix {a : ℝ} {ha : Real.sin a = 0}
    (hL : (twoHelix h hh a ha).IsStringLink p) (i : Fin 2) : p i = 1 / 2 + twoHelixRadius i := by
  have h0 := (hL.2 i).1
  rw [twoHelix_arc] at h0
  have := congrArg Prod.fst h0
  simpa using this.symm

/-- The gaps of the end points `1 / 4` and `3 / 4` are at most `1 / 8`. -/
theorem gap_le_of_twoHelix (hp : ∀ i, p i = 1 / 2 + twoHelixRadius i) (i : Fin 2) :
    gap p i ≤ 1 / 8 := by
  rcases twoHelixRadius_eq i with hr | hr
  · have := gap_le p i (x := 0) (Or.inl rfl)
    rw [hp i, hr] at this
    norm_num at this
    linarith
  · have := gap_le p i (x := 1) (Or.inr (Or.inl rfl))
    rw [hp i, hr] at this
    norm_num at this
    linarith

/-- With the angle zero, the horizontal position relative to a helix strand is the position
relative to a vertical line. -/
theorem helixPhase_zero (c r h : ℝ) (q : ℝ × ℝ × ℝ) :
    helixPhase c r h 0 q = planePhase (c + r) q := by
  simp [helixPhase, planePhase]
  ring

/-- The five segments of the rectangle in the top face around both vertical strands lie between
the box and the rectangle around the segment that joins the strands. -/
theorem rect_mem_rectAnnulus (hh : 0 < h) (hp : ∀ i, p i = 1 / 2 + twoHelixRadius i)
    (hg0 : 0 < gap p 0) (hg1 : 0 < gap p 1) :
    (∀ t : I, segPoint (1 / 2, -1, h) (p 0 - gap p 0, -1, h) t ∈
      rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h)) ∧
    (∀ t : I, segPoint (p 0 - gap p 0, -1, h) (p 0 - gap p 0, 1 / 2, h) t ∈
      rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h)) ∧
    (∀ t : I, segPoint (p 0 - gap p 0, 1 / 2, h) (p 1 + gap p 1, 1 / 2, h) t ∈
      rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h)) ∧
    (∀ t : I, segPoint (p 1 + gap p 1, 1 / 2, h) (p 1 + gap p 1, -1, h) t ∈
      rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h)) ∧
    ∀ t : I, segPoint (p 1 + gap p 1, -1, h) (1 / 2, -1, h) t ∈
      rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h) := by
  have hg80 := gap_le_of_twoHelix hp 0
  have hg81 := gap_le_of_twoHelix hp 1
  have hp0 : p 0 = 1 / 4 := by rw [hp 0]; simp [twoHelixRadius]; norm_num
  have hp1 : p 1 = 3 / 4 := by rw [hp 1]; simp [twoHelixRadius]; norm_num
  have hZ : Convex ℝ (Icc (0 : ℝ) h) := convex_Icc 0 h
  have hhh : h ∈ Icc (0 : ℝ) h := ⟨hh.le, le_refl _⟩
  have hO : |(1 : ℝ) / 2 - 1 / 2| ≤ 1 / 2 := by norm_num
  have hA : |p 0 - gap p 0 - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hG : |p 1 + gap p 1 - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have e1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have e2 : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · exact segPoint_mem_rectAnnulus hZ ⟨hO, e1, hhh⟩ ⟨hA, e1, hhh⟩
      (Or.inl ⟨by show (-1 : ℝ) < _; norm_num, by show (-1 : ℝ) < _; norm_num⟩) t
  · exact segPoint_mem_rectAnnulus hZ ⟨hA, e1, hhh⟩ ⟨hA, e2, hhh⟩
      (Or.inr (Or.inr (Or.inl ⟨by show p 0 - gap p 0 - 1 / 2 < _; linarith,
        by show p 0 - gap p 0 - 1 / 2 < _; linarith⟩))) t
  · exact segPoint_mem_rectAnnulus hZ ⟨hA, e2, hhh⟩ ⟨hG, e2, hhh⟩
      (Or.inr (Or.inl ⟨by show (1 : ℝ) / 16 < 1 / 2; norm_num,
        by show (1 : ℝ) / 16 < 1 / 2; norm_num⟩)) t
  · exact segPoint_mem_rectAnnulus hZ ⟨hG, e2, hhh⟩ ⟨hG, e1, hhh⟩
      (Or.inr (Or.inr (Or.inr ⟨by show _ < p 1 + gap p 1 - 1 / 2; linarith,
        by show _ < p 1 + gap p 1 - 1 / 2; linarith⟩))) t
  · exact segPoint_mem_rectAnnulus hZ ⟨hG, e1, hhh⟩ ⟨hO, e1, hhh⟩
      (Or.inl ⟨by show (-1 : ℝ) < _; norm_num, by show (-1 : ℝ) < _; norm_num⟩) t

/-- In the complement of two vertical strands, the loop that runs through the top face to the
point in front of a strand, down around the strand, straight up again and back is homotopic to
the meridian loop of the strand. -/
theorem homotopic_meridianLoop_of_wind
    (hV : (twoHelix h hh 0 Real.sin_zero).IsStringLink p) (j : Fin 2)
    {x y : (twoHelix h hh 0 Real.sin_zero).complement}
    (T : Path (twoHelix h hh 0 Real.sin_zero).basePoint x) (c : Path x y) (U : Path y x)
    (hT : ∀ t, (T t).1 = segPoint (1 / 2, -1, h) (p j, -(1 / 8), h) t)
    (hc : ∀ t : I, (c t).1 = windCurve h (2 * π) j t)
    (hU : ∀ t, (U t).1 = segPoint (p j, -(1 / 8), 0) (p j, -(1 / 8), h) t) :
    (T.trans (c.trans (U.trans T.symm))).Homotopic (hV.meridianLoop j) := by
  have hp := hV.eq_of_twoHelix
  have hg := gap_pos hV.point_injective hV.point_mem j
  have hg8 := gap_le_of_twoHelix hp j
  have hr := abs_le.1 (abs_twoHelixRadius j).le
  have hZ : Convex ℝ (Icc (0 : ℝ) h) := convex_Icc 0 h
  have hh0 : (0 : ℝ) ∈ Icc (0 : ℝ) h := ⟨le_refl _, hh.le⟩
  have hhh : h ∈ Icc (0 : ℝ) h := ⟨hh.le, le_refl _⟩
  have hS : rectAnnulus (p j) (gap p j / 2) (gap p j / 2) (1 / 4) 1 (Icc 0 h) ⊆
      (twoHelix h hh 0 Real.sin_zero).complement := by
    rw [hp j]
    exact rectAnnulus_strand_subset j (by linarith)
  have hTm : ∀ t, (T t).1 ∈ rectAnnulus (p j) (gap p j / 2) (gap p j / 2) (1 / 4) 1 (Icc 0 h) := by
    intro t
    rw [hT t]
    refine segPoint_mem_rectAnnulus hZ ⟨?_, ?_, hhh⟩ ⟨?_, ?_, hhh⟩ (Or.inl ⟨?_, ?_⟩) t
    · show |1 / 2 - p j| ≤ 1 / 4
      rw [hp j, abs_le]
      constructor <;> linarith [hr.1, hr.2]
    · show |(-1 : ℝ)| ≤ 1
      norm_num
    · show |p j - p j| ≤ 1 / 4
      rw [sub_self, abs_zero]
      norm_num
    · show |(-(1 / 8) : ℝ)| ≤ 1
      norm_num
    · show (-1 : ℝ) < -(gap p j / 2)
      linarith
    · show (-(1 / 8) : ℝ) < -(gap p j / 2)
      linarith
  have hcm : ∀ t, (c t).1 ∈ rectAnnulus (p j) (gap p j / 2) (gap p j / 2) (1 / 4) 1 (Icc 0 h) := by
    intro t
    rw [hc t, hp j]
    exact windCurve_mem hh _ j (by linarith) t.2
  have hUm : ∀ t, (U t).1 ∈ rectAnnulus (p j) (gap p j / 2) (gap p j / 2) (1 / 4) 1 (Icc 0 h) := by
    intro t
    rw [hU t]
    refine segPoint_mem_rectAnnulus hZ ⟨?_, ?_, hh0⟩ ⟨?_, ?_, hhh⟩ (Or.inl ⟨?_, ?_⟩) t
    · show |p j - p j| ≤ 1 / 4
      rw [sub_self, abs_zero]
      norm_num
    · show |(-(1 / 8) : ℝ)| ≤ 1
      norm_num
    · show |p j - p j| ≤ 1 / 4
      rw [sub_self, abs_zero]
      norm_num
    · show |(-(1 / 8) : ℝ)| ≤ 1
      norm_num
    · show (-(1 / 8) : ℝ) < -(gap p j / 2)
      linarith
    · show (-(1 / 8) : ℝ) < -(gap p j / 2)
      linarith
  have hmm : ∀ t, (hV.meridianLoop j t).1 ∈
      rectAnnulus (p j) (gap p j / 2) (gap p j / 2) (1 / 4) 1 (Icc 0 h) := by
    have hO : |(1 : ℝ) / 2 - p j| ≤ 1 / 4 := by
      rw [hp j, abs_le]
      constructor <;> linarith [hr.1, hr.2]
    have hA : |p j - gap p j - p j| ≤ 1 / 4 := by
      rw [abs_le]
      constructor <;> linarith
    have hB : |p j + gap p j - p j| ≤ 1 / 4 := by
      rw [abs_le]
      constructor <;> linarith
    have h1 : |(-1 : ℝ)| ≤ 1 := by norm_num
    have h2 : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
    unfold IsStringLink.meridianLoop
    exact trans_mem (s := Subtype.val ⁻¹'
        rectAnnulus (p j) (gap p j / 2) (gap p j / 2) (1 / 4) 1 (Icc 0 h))
      (fun t => segPoint_mem_rectAnnulus hZ ⟨hO, h1, hhh⟩ ⟨hA, h1, hhh⟩
        (Or.inl ⟨by show (-1 : ℝ) < _; linarith, by show (-1 : ℝ) < _; linarith⟩) t)
      (trans_mem
        (fun t => segPoint_mem_rectAnnulus hZ ⟨hA, h1, hhh⟩ ⟨hA, h2, hhh⟩
          (Or.inr (Or.inr (Or.inl ⟨by show p j - gap p j - p j < _; linarith,
            by show p j - gap p j - p j < _; linarith⟩))) t)
        (trans_mem
          (fun t => segPoint_mem_rectAnnulus hZ ⟨hA, h2, hhh⟩ ⟨hB, h2, hhh⟩
            (Or.inr (Or.inl ⟨by show gap p j / 2 < (1 / 2 : ℝ); linarith,
              by show gap p j / 2 < (1 / 2 : ℝ); linarith⟩)) t)
          (trans_mem
            (fun t => segPoint_mem_rectAnnulus hZ ⟨hB, h2, hhh⟩ ⟨hB, h1, hhh⟩
              (Or.inr (Or.inr (Or.inr ⟨by show _ < p j + gap p j - p j; linarith,
                by show _ < p j + gap p j - p j; linarith⟩))) t)
            (fun t => segPoint_mem_rectAnnulus hZ ⟨hB, h1, hhh⟩ ⟨hO, h1, hhh⟩
              (Or.inl ⟨by show (-1 : ℝ) < _; linarith, by show (-1 : ℝ) < _; linarith⟩) t))))
  refine homotopic_of_mem_rectAnnulus _ _ (p j) (by linarith) (by linarith) (by linarith)
    (by linarith) hZ hS ?_ hmm ?_
  · exact trans_mem (s := Subtype.val ⁻¹'
        rectAnnulus (p j) (gap p j / 2) (gap p j / 2) (1 / 4) 1 (Icc 0 h))
      hTm (trans_mem hcm (trans_mem hUm fun t => hTm _))
  · have h0 : ∀ q ∈ (twoHelix h hh 0 Real.sin_zero).complement, planePhase (p j) q ≠ 0 := by
      intro q hq
      have := helixPhase_ne_zero_of_mem_complement _ j
        (twoHelix_arc_eq h hh 0 Real.sin_zero j) hq
      rwa [helixPhase_zero, ← hp j] at this
    have hφ : Continuous fun q : (twoHelix h hh 0 Real.sin_zero).complement =>
        planePhase (p j) q := (continuous_planePhase _).comp continuous_subtype_val
    have h0' : ∀ q : (twoHelix h hh 0 Real.sin_zero).complement, planePhase (p j) q ≠ 0 :=
      fun q => h0 q q.2
    have hc' : Complex.pathLogChange
        (fun q : (twoHelix h hh 0 Real.sin_zero).complement => planePhase (p j) q) c =
        -(2 * π * Complex.I) := by
      have e : (fun t : I => planePhase (p j) (c t).1) =
          fun t : I => planePhase (1 / 2 + twoHelixRadius j) (windCurve h (2 * π) j t) := by
        funext t
        rw [hc t, hp j]
      show Complex.logChange (fun t : I => planePhase (p j) (c t).1) = _
      rw [e, logChange_windCurve]
      push_cast
      ring
    have hU' : Complex.pathLogChange
        (fun q : (twoHelix h hh 0 Real.sin_zero).complement => planePhase (p j) q) U = 0 := by
      have e : (fun t : I => planePhase (p j) (U t).1) = fun t : I =>
          planePhase (p j) (segPoint (p j, -(1 / 8), 0) (p j, -(1 / 8), h) t) := by
        funext t
        rw [hU t]
      show Complex.logChange (fun t : I => planePhase (p j) (U t).1) = _
      rw [e]
      exact logChange_planePhase_vertical _ (Or.inr (by norm_num))
    show Complex.pathLogChange
        (fun q : (twoHelix h hh 0 Real.sin_zero).complement => planePhase (p j) q)
        (T.trans (c.trans (U.trans T.symm))) =
      Complex.pathLogChange
        (fun q : (twoHelix h hh 0 Real.sin_zero).complement => planePhase (p j) q)
        (hV.meridianLoop j)
    rw [Complex.pathLogChange_trans hφ h0', Complex.pathLogChange_trans hφ h0',
      Complex.pathLogChange_trans hφ h0', Complex.pathLogChange_symm hφ h0', hc', hU',
      hV.logChange_meridianLoop (continuous_planePhase _) h0 j (fun _ _ => rfl) j, if_pos rfl]
    ring

/-- In the complement of two vertical strands, the product of the two meridians is the class of
the rectangle in the top face around both strands. -/
theorem mk_meridianLoop_trans_eq
    (hV : (twoHelix h hh 0 Real.sin_zero).IsStringLink p)
    (h₁ : ∀ t : I, segPoint (1 / 2, -1, h) (p 0 - gap p 0, -1, h) t ∈
      (twoHelix h hh 0 Real.sin_zero).complement)
    (h₂ : ∀ t : I, segPoint (p 0 - gap p 0, -1, h) (p 0 - gap p 0, 1 / 2, h) t ∈
      (twoHelix h hh 0 Real.sin_zero).complement)
    (h₃ : ∀ t : I, segPoint (p 0 - gap p 0, 1 / 2, h) (p 1 + gap p 1, 1 / 2, h) t ∈
      (twoHelix h hh 0 Real.sin_zero).complement)
    (h₄ : ∀ t : I, segPoint (p 1 + gap p 1, 1 / 2, h) (p 1 + gap p 1, -1, h) t ∈
      (twoHelix h hh 0 Real.sin_zero).complement)
    (h₅ : ∀ t : I, segPoint (p 1 + gap p 1, -1, h) (1 / 2, -1, h) t ∈
      (twoHelix h hh 0 Real.sin_zero).complement) :
    (Path.Homotopic.Quotient.mk (hV.meridianLoop 0)).trans
        (Path.Homotopic.Quotient.mk (hV.meridianLoop 1)) =
      Path.Homotopic.Quotient.mk ((segPath _ _ h₁).trans ((segPath _ _ h₂).trans
        ((segPath _ _ h₃).trans ((segPath _ _ h₄).trans (segPath _ _ h₅))))) := by
  have hp := hV.eq_of_twoHelix
  have hg0 := gap_pos hV.point_injective hV.point_mem 0
  have hg1 := gap_pos hV.point_injective hV.point_mem 1
  have hg80 := gap_le_of_twoHelix hp 0
  have hg81 := gap_le_of_twoHelix hp 1
  have hp0 : p 0 = 1 / 4 := by rw [hp 0]; simp [twoHelixRadius]; norm_num
  have hp1 : p 1 = 3 / 4 := by rw [hp 1]; simp [twoHelixRadius]; norm_num
  -- the convex sets: the back segment, and the rectangle between the two strands
  have hK₂ : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ (({1 / 2} : Set ℝ) ×ˢ ({h} : Set ℝ))) :=
    (convex_Icc 0 1).prod ((convex_singleton _).prod (convex_singleton _))
  have hK₂S : Icc (0 : ℝ) 1 ×ˢ (({1 / 2} : Set ℝ) ×ˢ ({h} : Set ℝ)) ⊆
      (twoHelix h hh 0 Real.sin_zero).complement := by
    rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    simp only [mem_singleton_iff] at hy hz
    subst hy hz
    exact mem_complement_twoHelix_zero ⟨hx, ⟨by norm_num, by norm_num⟩, hh.le, le_refl _⟩
      fun i hi h0 => by norm_num at h0
  have hK₁ : Convex ℝ (Icc (p 0 + gap p 0) (p 1 - gap p 1) ×ˢ
      (Icc (-1 : ℝ) (1 / 2) ×ˢ ({h} : Set ℝ))) :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_singleton _))
  have hK₁S : Icc (p 0 + gap p 0) (p 1 - gap p 1) ×ˢ (Icc (-1 : ℝ) (1 / 2) ×ˢ ({h} : Set ℝ)) ⊆
      (twoHelix h hh 0 Real.sin_zero).complement := by
    rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    simp only [mem_singleton_iff] at hz
    subst hz
    dsimp only at hx hy
    refine mem_complement_twoHelix_zero ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨hy.1, by linarith [hy.2]⟩, hh.le, le_refl _⟩ fun i hi h0 => ?_
    dsimp only at hi
    rcases twoHelixRadius_eq i with hr | hr <;> rw [hr] at hi <;> linarith [hx.1, hx.2]
  -- the corners
  have hB : ((p 0 - gap p 0, 1 / 2, h) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) 1 ×ˢ (({1 / 2} : Set ℝ) ×ˢ ({h} : Set ℝ)) :=
    ⟨⟨by show (0 : ℝ) ≤ p 0 - gap p 0; linarith, by show p 0 - gap p 0 ≤ 1; linarith⟩, rfl, rfl⟩
  have hC : ((p 0 + gap p 0, 1 / 2, h) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) 1 ×ˢ (({1 / 2} : Set ℝ) ×ˢ ({h} : Set ℝ)) :=
    ⟨⟨by show (0 : ℝ) ≤ p 0 + gap p 0; linarith, by show p 0 + gap p 0 ≤ 1; linarith⟩, rfl, rfl⟩
  have hF : ((p 1 - gap p 1, 1 / 2, h) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) 1 ×ˢ (({1 / 2} : Set ℝ) ×ˢ ({h} : Set ℝ)) :=
    ⟨⟨by show (0 : ℝ) ≤ p 1 - gap p 1; linarith, by show p 1 - gap p 1 ≤ 1; linarith⟩, rfl, rfl⟩
  have hG : ((p 1 + gap p 1, 1 / 2, h) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) 1 ×ˢ (({1 / 2} : Set ℝ) ×ˢ ({h} : Set ℝ)) :=
    ⟨⟨by show (0 : ℝ) ≤ p 1 + gap p 1; linarith, by show p 1 + gap p 1 ≤ 1; linarith⟩, rfl, rfl⟩
  have hC' : ((p 0 + gap p 0, 1 / 2, h) : ℝ × ℝ × ℝ) ∈
      Icc (p 0 + gap p 0) (p 1 - gap p 1) ×ˢ (Icc (-1 : ℝ) (1 / 2) ×ˢ ({h} : Set ℝ)) :=
    ⟨⟨le_refl _, by show p 0 + gap p 0 ≤ p 1 - gap p 1; linarith⟩,
      ⟨by show (-1 : ℝ) ≤ 1 / 2; norm_num, le_refl _⟩, rfl⟩
  have hD' : ((p 0 + gap p 0, -1, h) : ℝ × ℝ × ℝ) ∈
      Icc (p 0 + gap p 0) (p 1 - gap p 1) ×ˢ (Icc (-1 : ℝ) (1 / 2) ×ˢ ({h} : Set ℝ)) :=
    ⟨⟨le_refl _, by show p 0 + gap p 0 ≤ p 1 - gap p 1; linarith⟩,
      ⟨le_refl _, by show (-1 : ℝ) ≤ 1 / 2; norm_num⟩, rfl⟩
  have hO' : ((1 / 2, -1, h) : ℝ × ℝ × ℝ) ∈
      Icc (p 0 + gap p 0) (p 1 - gap p 1) ×ˢ (Icc (-1 : ℝ) (1 / 2) ×ˢ ({h} : Set ℝ)) :=
    ⟨⟨by show p 0 + gap p 0 ≤ 1 / 2; linarith, by show (1 : ℝ) / 2 ≤ p 1 - gap p 1; linarith⟩,
      ⟨le_refl _, by show (-1 : ℝ) ≤ 1 / 2; norm_num⟩, rfl⟩
  have hE' : ((p 1 - gap p 1, -1, h) : ℝ × ℝ × ℝ) ∈
      Icc (p 0 + gap p 0) (p 1 - gap p 1) ×ˢ (Icc (-1 : ℝ) (1 / 2) ×ˢ ({h} : Set ℝ)) :=
    ⟨⟨by show p 0 + gap p 0 ≤ p 1 - gap p 1; linarith, le_refl _⟩,
      ⟨le_refl _, by show (-1 : ℝ) ≤ 1 / 2; norm_num⟩, rfl⟩
  have hF' : ((p 1 - gap p 1, 1 / 2, h) : ℝ × ℝ × ℝ) ∈
      Icc (p 0 + gap p 0) (p 1 - gap p 1) ×ˢ (Icc (-1 : ℝ) (1 / 2) ×ˢ ({h} : Set ℝ)) :=
    ⟨⟨by show p 0 + gap p 0 ≤ p 1 - gap p 1; linarith, le_refl _⟩,
      ⟨by show (-1 : ℝ) ≤ 1 / 2; norm_num, le_refl _⟩, rfl⟩
  -- the segments
  have sBC := fun t : I => hK₂S (segPoint_mem_of_convex hK₂ hB hC t)
  have sCF := fun t : I => hK₂S (segPoint_mem_of_convex hK₂ hC hF t)
  have sFG := fun t : I => hK₂S (segPoint_mem_of_convex hK₂ hF hG t)
  have sCD := fun t : I => hK₁S (segPoint_mem_of_convex hK₁ hC' hD' t)
  have sDO := fun t : I => hK₁S (segPoint_mem_of_convex hK₁ hD' hO' t)
  have sOE := fun t : I => hK₁S (segPoint_mem_of_convex hK₁ hO' hE' t)
  have sEF := fun t : I => hK₁S (segPoint_mem_of_convex hK₁ hE' hF' t)
  have k2 : Path.Homotopic.Quotient.mk (segPath _ _ h₃) =
      (Path.Homotopic.Quotient.mk (segPath _ _ sBC)).trans
        ((Path.Homotopic.Quotient.mk (segPath _ _ sCF)).trans
          (Path.Homotopic.Quotient.mk (segPath _ _ sFG))) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq]
    exact homotopic_of_mem_convex hK₂ hK₂S _ _
      (fun t => segPoint_mem_of_convex hK₂ hB hG t)
      (trans_mem (s := Subtype.val ⁻¹' (Icc (0 : ℝ) 1 ×ˢ (({1 / 2} : Set ℝ) ×ˢ ({h} : Set ℝ))))
        (fun t => segPoint_mem_of_convex hK₂ hB hC t)
        (trans_mem (fun t => segPoint_mem_of_convex hK₂ hC hF t)
          (fun t => segPoint_mem_of_convex hK₂ hF hG t)))
  have k1 : Path.Homotopic.Quotient.mk (segPath _ _ sCF) =
      (Path.Homotopic.Quotient.mk (segPath _ _ sCD)).trans
        ((Path.Homotopic.Quotient.mk (segPath _ _ sDO)).trans
          ((Path.Homotopic.Quotient.mk (segPath _ _ sOE)).trans
            (Path.Homotopic.Quotient.mk (segPath _ _ sEF)))) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
    exact homotopic_of_mem_convex hK₁ hK₁S _ _
      (fun t => segPoint_mem_of_convex hK₁ hC' hF' t)
      (trans_mem (s := Subtype.val ⁻¹' (Icc (p 0 + gap p 0) (p 1 - gap p 1) ×ˢ
          (Icc (-1 : ℝ) (1 / 2) ×ˢ ({h} : Set ℝ))))
        (fun t => segPoint_mem_of_convex hK₁ hC' hD' t)
        (trans_mem (fun t => segPoint_mem_of_convex hK₁ hD' hO' t)
          (trans_mem (fun t => segPoint_mem_of_convex hK₁ hO' hE' t)
            (fun t => segPoint_mem_of_convex hK₁ hE' hF' t))))
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, k2, k1]
  unfold IsStringLink.meridianLoop TangleB.basePoint
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rfl

/-- In the complement of two vertical strands, the loop that runs through the top face to the
point in front of a strand, straight down, along the curve in the bottom face that turns once
around the axis, and up the front face is homotopic to the rectangle around both strands, run
through backwards. -/
theorem homotopic_symm_rect_of_spiral
    (hV : (twoHelix h hh 0 Real.sin_zero).IsStringLink p) (j : Fin 2)
    {x y z : (twoHelix h hh 0 Real.sin_zero).complement}
    (T : Path (twoHelix h hh 0 Real.sin_zero).basePoint x) (U : Path y x) (β : Path y z)
    (E : Path z (twoHelix h hh 0 Real.sin_zero).basePoint)
    (hT : ∀ t, (T t).1 = segPoint (1 / 2, -1, h) (p j, -(1 / 8), h) t)
    (hU : ∀ t, (U t).1 = segPoint (p j, -(1 / 8), 0) (p j, -(1 / 8), h) t)
    (hβ : ∀ t : I, (β t).1 = spiralCurve h (2 * π) j t)
    (hE : ∀ t, (E t).1 = segPoint (1 / 2, -1, 0) (1 / 2, -1, h) t)
    (h₁ : ∀ t : I, segPoint (1 / 2, -1, h) (p 0 - gap p 0, -1, h) t ∈
      (twoHelix h hh 0 Real.sin_zero).complement)
    (h₂ : ∀ t : I, segPoint (p 0 - gap p 0, -1, h) (p 0 - gap p 0, 1 / 2, h) t ∈
      (twoHelix h hh 0 Real.sin_zero).complement)
    (h₃ : ∀ t : I, segPoint (p 0 - gap p 0, 1 / 2, h) (p 1 + gap p 1, 1 / 2, h) t ∈
      (twoHelix h hh 0 Real.sin_zero).complement)
    (h₄ : ∀ t : I, segPoint (p 1 + gap p 1, 1 / 2, h) (p 1 + gap p 1, -1, h) t ∈
      (twoHelix h hh 0 Real.sin_zero).complement)
    (h₅ : ∀ t : I, segPoint (p 1 + gap p 1, -1, h) (1 / 2, -1, h) t ∈
      (twoHelix h hh 0 Real.sin_zero).complement) :
    (T.trans (U.symm.trans (β.trans E))).Homotopic
      ((segPath _ _ h₁).trans ((segPath _ _ h₂).trans ((segPath _ _ h₃).trans
        ((segPath _ _ h₄).trans (segPath _ _ h₅))))).symm := by
  have hp := hV.eq_of_twoHelix
  have hg0 := gap_pos hV.point_injective hV.point_mem 0
  have hg1 := gap_pos hV.point_injective hV.point_mem 1
  have hg80 := gap_le_of_twoHelix hp 0
  have hg81 := gap_le_of_twoHelix hp 1
  have hp0 : p 0 = 1 / 4 := by rw [hp 0]; simp [twoHelixRadius]; norm_num
  have hp1 : p 1 = 3 / 4 := by rw [hp 1]; simp [twoHelixRadius]; norm_num
  have hr := abs_le.1 (abs_twoHelixRadius j).le
  have hZ : Convex ℝ (Icc (0 : ℝ) h) := convex_Icc 0 h
  have hh0 : (0 : ℝ) ∈ Icc (0 : ℝ) h := ⟨le_refl _, hh.le⟩
  have hhh : h ∈ Icc (0 : ℝ) h := ⟨hh.le, le_refl _⟩
  -- the five paths of the left-hand side lie between the rectangles
  have hTm : ∀ t, (T t).1 ∈ rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h) := by
    intro t
    rw [hT t, hp j]
    exact segPoint_top_mem_rectAnnulus hh j t
  have hUm : ∀ t, (U t).1 ∈ rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h) := by
    intro t
    rw [hU t, hp j]
    exact segPoint_drop_mem_rectAnnulus hh j t
  have hβm : ∀ t, (β t).1 ∈ rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h) := by
    intro t
    rw [hβ t]
    exact spiralCurve_mem hh Real.sin_two_pi Real.cos_two_pi j t
  have hEm : ∀ t, (E t).1 ∈ rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h) := by
    intro t
    rw [hE t]
    exact segPoint_front_mem_rectAnnulus hh t
  -- the five segments of the rectangle lie between the rectangles
  obtain ⟨m₁, m₂, m₃, m₄, m₅⟩ := rect_mem_rectAnnulus hh hp hg0 hg1
  have hRm : ∀ t, (((segPath _ _ h₁).trans ((segPath _ _ h₂).trans ((segPath _ _ h₃).trans
      ((segPath _ _ h₄).trans (segPath _ _ h₅))))) t).1 ∈
        rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h) :=
    trans_mem (s := Subtype.val ⁻¹' rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h))
      m₁ (trans_mem m₂ (trans_mem m₃ (trans_mem m₄ m₅)))
  refine homotopic_of_mem_rectAnnulus _ _ (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hZ rectAnnulus_axis_subset ?_ (fun t => hRm _) ?_
  · exact trans_mem (s := Subtype.val ⁻¹' rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h))
      hTm (trans_mem (fun t => hUm _) (trans_mem hβm hEm))
  · have hf : Continuous fun q : (twoHelix h hh 0 Real.sin_zero).complement =>
        planePhase (1 / 2) q := (continuous_planePhase _).comp continuous_subtype_val
    have hne : ∀ q : (twoHelix h hh 0 Real.sin_zero).complement,
        q.1 ∈ rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h) →
          planePhase (1 / 2) q.1 ≠ 0 := fun q hq =>
      planePhase_ne_zero_of_mem_rectAnnulus (by norm_num) (by norm_num) hq
    have hT' : Complex.pathLogChange
        (fun q : (twoHelix h hh 0 Real.sin_zero).complement => planePhase (1 / 2) q) T =
        Complex.logChange (fun s : I => planePhase (1 / 2)
          (segPoint (1 / 2, -1, h) (1 / 2 + twoHelixRadius j, -(1 / 8), h) s)) := by
      show Complex.logChange (fun t : I => planePhase (1 / 2) (T t).1) = _
      congr 1
      funext t
      rw [hT t, hp j]
    have hU' : Complex.pathLogChange
        (fun q : (twoHelix h hh 0 Real.sin_zero).complement => planePhase (1 / 2) q) U = 0 := by
      have e : (fun t : I => planePhase (1 / 2) (U t).1) = fun t : I =>
          planePhase (1 / 2) (segPoint (p j, -(1 / 8), 0) (p j, -(1 / 8), h) t) := by
        funext t
        rw [hU t]
      show Complex.logChange (fun t : I => planePhase (1 / 2) (U t).1) = _
      rw [e]
      exact logChange_planePhase_vertical _ (Or.inr (by norm_num))
    have hE' : Complex.pathLogChange
        (fun q : (twoHelix h hh 0 Real.sin_zero).complement => planePhase (1 / 2) q) E = 0 := by
      have e : (fun t : I => planePhase (1 / 2) (E t).1) = fun t : I =>
          planePhase (1 / 2) (segPoint (1 / 2, -1, 0) (1 / 2, -1, h) t) := by
        funext t
        rw [hE t]
      show Complex.logChange (fun t : I => planePhase (1 / 2) (E t).1) = _
      rw [e]
      exact logChange_planePhase_vertical _ (Or.inr (by norm_num))
    have hβ' : Complex.pathLogChange
        (fun q : (twoHelix h hh 0 Real.sin_zero).complement => planePhase (1 / 2) q) β =
        ((2 * π : ℝ) : ℂ) * Complex.I + Complex.logChange (fun s : I => planePhase (1 / 2)
          (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s)) := by
      rw [← logChange_spiralCurve]
      show Complex.logChange (fun t : I => planePhase (1 / 2) (β t).1) = _
      congr 1
      funext t
      rw [hβ t]
    have hR' : Complex.pathLogChange
        (fun q : (twoHelix h hh 0 Real.sin_zero).complement => planePhase (1 / 2) q)
        ((segPath _ _ h₁).trans ((segPath _ _ h₂).trans ((segPath _ _ h₃).trans
          ((segPath _ _ h₄).trans (segPath _ _ h₅))))) = -(2 * π * Complex.I) := by
      rw [Complex.pathLogChange_trans_of_ne hf _ _ (fun t => hne _ (m₁ t))
          (fun t => hne _ (trans_mem (s := Subtype.val ⁻¹'
            rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h))
            m₂ (trans_mem m₃ (trans_mem m₄ m₅)) t)),
        Complex.pathLogChange_trans_of_ne hf _ _ (fun t => hne _ (m₂ t))
          (fun t => hne _ (trans_mem (s := Subtype.val ⁻¹'
            rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h))
            m₃ (trans_mem m₄ m₅) t)),
        Complex.pathLogChange_trans_of_ne hf _ _ (fun t => hne _ (m₃ t))
          (fun t => hne _ (trans_mem (s := Subtype.val ⁻¹'
            rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h)) m₄ m₅ t)),
        Complex.pathLogChange_trans_of_ne hf _ _ (fun t => hne _ (m₄ t))
          (fun t => hne _ (m₅ t))]
      exact rectLogChange_of_lt_of_lt (φ := planePhase (1 / 2)) (z := h) (o := 1 / 2)
        (fun _ _ => rfl) (by linarith) (by linarith)
    have hY : ∀ t, ((β.trans E) t).1 ∈ rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h) :=
      trans_mem (s := Subtype.val ⁻¹' rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h))
        hβm hEm
    have hX : ∀ t, ((U.symm.trans (β.trans E)) t).1 ∈
        rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h) :=
      trans_mem (s := Subtype.val ⁻¹' rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h))
        (fun t => hUm _) hY
    show Complex.pathLogChange
        (fun q : (twoHelix h hh 0 Real.sin_zero).complement => planePhase (1 / 2) q)
        (T.trans (U.symm.trans (β.trans E))) =
      Complex.pathLogChange
        (fun q : (twoHelix h hh 0 Real.sin_zero).complement => planePhase (1 / 2) q)
        ((segPath _ _ h₁).trans ((segPath _ _ h₂).trans ((segPath _ _ h₃).trans
          ((segPath _ _ h₄).trans (segPath _ _ h₅))))).symm
    rw [Complex.pathLogChange_symm_of_ne hf _ (fun t => hne _ (hRm t)), hR',
      Complex.pathLogChange_trans_of_ne hf _ _ (fun t => hne _ (hTm t))
        (fun t => hne _ (hX t)),
      Complex.pathLogChange_trans_of_ne hf U.symm (β.trans E) (fun t => hne _ (hUm _))
        (fun t => hne _ (hY t)),
      Complex.pathLogChange_trans_of_ne hf _ _ (fun t => hne _ (hβm t)) (fun t => hne _ (hEm t)),
      Complex.pathLogChange_symm_of_ne hf _ (fun t => hne _ (hUm t)), hT', hU', hE', hβ']
    have key := logChange_top_add_bottom h j
    push_cast
    linear_combination key

/-- In the complement of two vertical strands, the loop that runs through the top face to the
point in front of the `j`-th strand, down around this strand, through the bottom face along the
curve that turns once around the axis, and up the front face, is homotopic to the product of
the meridian of the strand and the inverse of the product of both meridians. -/
theorem homotopic_wind_spiral
    (hV : (twoHelix h hh 0 Real.sin_zero).IsStringLink p) (j : Fin 2)
    {x y z : (twoHelix h hh 0 Real.sin_zero).complement}
    (T : Path (twoHelix h hh 0 Real.sin_zero).basePoint x) (c : Path x y) (β : Path y z)
    (E : Path z (twoHelix h hh 0 Real.sin_zero).basePoint)
    (hT : ∀ t, (T t).1 = segPoint (1 / 2, -1, h) (p j, -(1 / 8), h) t)
    (hc : ∀ t : I, (c t).1 = windCurve h (2 * π) j t)
    (hβ : ∀ t : I, (β t).1 = spiralCurve h (2 * π) j t)
    (hE : ∀ t, (E t).1 = segPoint (1 / 2, -1, 0) (1 / 2, -1, h) t) :
    (T.trans (c.trans (β.trans E))).Homotopic
      ((hV.meridianLoop j).trans ((hV.meridianLoop 0).trans (hV.meridianLoop 1)).symm) := by
  have hp := hV.eq_of_twoHelix
  have hg0 := gap_pos hV.point_injective hV.point_mem 0
  have hg1 := gap_pos hV.point_injective hV.point_mem 1
  have hr := abs_le.1 (abs_twoHelixRadius j).le
  obtain ⟨m₁, m₂, m₃, m₄, m₅⟩ := rect_mem_rectAnnulus hh hp hg0 hg1
  -- the vertical segment in front of the strand
  have hUm : ∀ t : I, segPoint (p j, -(1 / 8), 0) (p j, -(1 / 8), h) t ∈
      (twoHelix h hh 0 Real.sin_zero).complement := fun t => by
    rw [hp j]
    exact rectAnnulus_axis_subset (segPoint_drop_mem_rectAnnulus hh j t)
  have hx : x = ⟨(p j, -(1 / 8), h), by simpa [segPoint] using hUm 1⟩ := by
    apply Subtype.ext
    have := hT 1
    rw [T.target] at this
    rw [this]
    simp [segPoint]
  have hy : y = ⟨(p j, -(1 / 8), 0), by simpa [segPoint] using hUm 0⟩ := by
    apply Subtype.ext
    have := hc 1
    rw [c.target] at this
    rw [this]
    simp [windCurve, hp j]
  subst hx hy
  have hA := homotopic_meridianLoop_of_wind hV j T c (segPath _ _ hUm) hT hc fun _ => rfl
  have hB := homotopic_symm_rect_of_spiral hV j T (segPath _ _ hUm) β E hT (fun _ => rfl) hβ hE
    (fun t => rectAnnulus_axis_subset (m₁ t)) (fun t => rectAnnulus_axis_subset (m₂ t))
    (fun t => rectAnnulus_axis_subset (m₃ t)) (fun t => rectAnnulus_axis_subset (m₄ t))
    (fun t => rectAnnulus_axis_subset (m₅ t))
  have hC := mk_meridianLoop_trans_eq hV
    (fun t => rectAnnulus_axis_subset (m₁ t)) (fun t => rectAnnulus_axis_subset (m₂ t))
    (fun t => rectAnnulus_axis_subset (m₃ t)) (fun t => rectAnnulus_axis_subset (m₄ t))
    (fun t => rectAnnulus_axis_subset (m₅ t))
  have eA := Path.Homotopic.Quotient.eq.2 hA
  have eB : Path.Homotopic.Quotient.mk
      (T.trans ((segPath _ _ hUm).symm.trans (β.trans E))) =
      ((Path.Homotopic.Quotient.mk (hV.meridianLoop 0)).trans
        (Path.Homotopic.Quotient.mk (hV.meridianLoop 1))).symm := by
    rw [hC]
    exact Path.Homotopic.Quotient.eq.2 hB
  rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans (hV.meridianLoop j),
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_trans (hV.meridianLoop 0),
    ← eA, ← eB]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans_trans,
    Path.Homotopic.Quotient.trans_symm_trans]

/-- The string of `TangleB.twoHelix` translated towards the front by `d < 1 / 2` is a parallel of
the string, when the strings make a whole number of turns. -/
theorem isParallel_twoHelix {a : ℝ} {ha : Real.sin a = 0} (hcos : Real.cos a = 1)
    (hL : (twoHelix h hh a ha).IsStringLink p) (j : Fin 2) {d : ℝ} (hd : 0 < d)
    (hd2 : d < 1 / 2) :
    (twoHelix h hh a ha).IsParallel p j d
      ⟨fun t : I => (1 / 2 + twoHelixRadius j * Real.cos (a * t),
        twoHelixRadius j * Real.sin (a * t) - d, h * (1 - t)), by fun_prop⟩ := by
  obtain ⟨K, h0, h1, hs, hc⟩ := exists_band_twoHelix h hh ha hcos j hd hd2
  have hp : 1 / 2 + twoHelixRadius j = p j := hL.add_eq_of_arc_eq (twoHelix_arc_eq h hh a ha j)
  refine ⟨hd, by linarith, K, h0, fun t => h1 t, fun s => ?_, hc⟩
  rw [← hp]
  exact hs s

/-- The loop of the parallel of a string of the full twist that is the string moved towards the
front by `1 / 8` is homotopic to the product of the meridian of the string and the inverse of
the product of both meridians. -/
theorem homotopic_longitudeLoop_twoHelix
    (hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink p) (j : Fin 2)
    {c : C(I, ℝ × ℝ × ℝ)} (hc : (twoHelix h hh (2 * π) Real.sin_two_pi).IsParallel p j (1 / 8) c)
    (hct : ∀ t : I, c t = (1 / 2 + twoHelixRadius j * Real.cos (2 * π * t),
      twoHelixRadius j * Real.sin (2 * π * t) - 1 / 8, h * (1 - t))) :
    (hL.longitudeLoop hc).Homotopic
      ((hL.meridianLoop j).trans ((hL.meridianLoop 0).trans (hL.meridianLoop 1)).symm) := by
  have hp := hL.eq_of_twoHelix
  have hV : (twoHelix h hh 0 Real.sin_zero).IsStringLink p :=
    ⟨rfl, fun i => ⟨by rw [twoHelix_arc, hp i]; simp, by rw [twoHelix_arc, hp i]; simp⟩⟩
  have hr2 : twoHelixRadius j ^ 2 = 1 / 16 := by
    rw [← sq_abs, abs_twoHelixRadius]
    norm_num
  -- the four paths between the vertical strands
  have hwm : ∀ t : I, windCurve h (2 * π) j t ∈ (twoHelix h hh 0 Real.sin_zero).complement :=
    fun t => rectAnnulus_strand_subset j (by norm_num : (0 : ℝ) < 1 / 16)
      (windCurve_mem hh _ j le_rfl t.2)
  have hsm : ∀ t : I, spiralCurve h (2 * π) j t ∈ (twoHelix h hh 0 Real.sin_zero).complement :=
    fun t => rectAnnulus_axis_subset (spiralCurve_mem hh Real.sin_two_pi Real.cos_two_pi j t)
  have hTm : ∀ t : I, segPoint (1 / 2, -1, h) (p j, -(1 / 8), h) t ∈
      (twoHelix h hh 0 Real.sin_zero).complement := fun t => by
    rw [hp j]
    exact rectAnnulus_axis_subset (segPoint_top_mem_rectAnnulus hh j t)
  have hEm : ∀ t : I, segPoint (1 / 2, -1, 0) (1 / 2, -1, h) t ∈
      (twoHelix h hh 0 Real.sin_zero).complement := fun t =>
    rectAnnulus_axis_subset (segPoint_front_mem_rectAnnulus hh t)
  have e₀ : windCurve h (2 * π) j ((0 : I) : ℝ) = (p j, -(1 / 8), h) := by
    simp [windCurve, hp j]
  have e₁ : windCurve h (2 * π) j ((1 : I) : ℝ) = spiralCurve h (2 * π) j ((0 : I) : ℝ) := by
    unfold spiralCurve
    rw [helixTwist_of_le_of_bottom h Real.sin_two_pi Real.cos_two_pi]
    · simp [windCurve, segPoint]
    · simp only [segPoint, Icc.coe_zero]
      nlinarith
    · simp [segPoint]
  have e₂ : spiralCurve h (2 * π) j ((1 : I) : ℝ) = (1 / 2, -1, 0) := by
    unfold spiralCurve
    rw [helixTwist_of_le]
    · simp [segPoint]
    · simp only [segPoint, Icc.coe_one]
      norm_num
  let T : Path (twoHelix h hh 0 Real.sin_zero).basePoint
      (⟨windCurve h (2 * π) j ((0 : I) : ℝ), hwm 0⟩ :
        (twoHelix h hh 0 Real.sin_zero).complement) :=
    (segPath (1 / 2, -1, h) (p j, -(1 / 8), h) hTm).cast rfl (Subtype.ext e₀)
  let c' : Path (⟨windCurve h (2 * π) j ((0 : I) : ℝ), hwm 0⟩ :
      (twoHelix h hh 0 Real.sin_zero).complement) ⟨windCurve h (2 * π) j ((1 : I) : ℝ), hwm 1⟩ :=
    { toFun := fun t => ⟨windCurve h (2 * π) j t, hwm t⟩
      continuous_toFun := Continuous.subtype_mk (by unfold windCurve; fun_prop) _
      source' := rfl
      target' := rfl }
  let β' : Path (⟨windCurve h (2 * π) j ((1 : I) : ℝ), hwm 1⟩ :
      (twoHelix h hh 0 Real.sin_zero).complement) ⟨spiralCurve h (2 * π) j ((1 : I) : ℝ), hsm 1⟩ :=
    { toFun := fun t => ⟨spiralCurve h (2 * π) j t, hsm t⟩
      continuous_toFun := Continuous.subtype_mk
        (by unfold spiralCurve segPoint; exact (continuous_helixTwist h _).comp (by fun_prop)) _
      source' := Subtype.ext e₁.symm
      target' := rfl }
  let E : Path (⟨spiralCurve h (2 * π) j ((1 : I) : ℝ), hsm 1⟩ :
      (twoHelix h hh 0 Real.sin_zero).complement) (twoHelix h hh 0 Real.sin_zero).basePoint :=
    (segPath (1 / 2, -1, 0) (1 / 2, -1, h) hEm).cast (Subtype.ext e₂) rfl
  have hγ := homotopic_wind_spiral hV j T c' β' E (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)
  have hm : ∀ i t, (hL.meridianLoop i t).1 = helixTwist h (2 * π) (hV.meridianLoop i t).1 := by
    intro i
    unfold IsStringLink.meridianLoop
    exact trans_val_eq (fun t => (helixTwist_segPoint_top hh.ne' _ rfl rfl t).symm)
      (trans_val_eq (fun t => (helixTwist_segPoint_top hh.ne' _ rfl rfl t).symm)
        (trans_val_eq (fun t => (helixTwist_segPoint_top hh.ne' _ rfl rfl t).symm)
          (trans_val_eq (fun t => (helixTwist_segPoint_top hh.ne' _ rfl rfl t).symm)
            (fun t => (helixTwist_segPoint_top hh.ne' _ rfl rfl t).symm))))
  refine homotopic_of_comp (continuous_helixTwist h (2 * π))
    (fun q hq => helixTwist_mem_complement hq) hγ ?_
    (trans_val_eq (hm j) fun t => trans_val_eq (hm 0) (hm 1) (σ t))
  unfold IsStringLink.longitudeLoop
  exact trans_val_eq (fun t => (helixTwist_segPoint_top hh.ne' _ rfl rfl t).symm)
    (trans_val_eq (fun t => (hct t).trans (helixTwist_windCurve hh.ne' (2 * π) j t).symm)
      (trans_val_eq
        (fun t => by
          show segPoint (p j, -(1 / 8), 0) (1 / 2, -1, 0) t =
            helixTwist h (2 * π) (spiralCurve h (2 * π) j t)
          rw [helixTwist_spiralCurve, hp j])
        (fun t => (helixTwist_segPoint_front h (2 * π) 0 h t).symm)))

namespace IsStringLink

variable {n : ℕ} {q : Fin n → ℝ} {L : TangleB n 0}

/-- The image under the meridians of the word `x_j (x_i x_l)⁻¹` is the class of the loop that
runs along the loop of `x_j` and then backwards along the loops of `x_l` and of `x_i`. -/
theorem meridianHom_of_mul_inv (hL : L.IsStringLink q) (j i l : Fin n) :
    hL.meridianHom (FreeGroup.of j * (FreeGroup.of i * FreeGroup.of l)⁻¹) =
      MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((hL.meridianLoop j).trans ((hL.meridianLoop i).trans (hL.meridianLoop l)).symm))) := by
  rw [map_mul, map_inv, map_mul]
  show FreeGroup.lift _ (FreeGroup.of j) *
    (FreeGroup.lift _ (FreeGroup.of i) * FreeGroup.lift _ (FreeGroup.of l))⁻¹ = _
  rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
    ← MulOpposite.op_mul, ← MulOpposite.op_inv, ← MulOpposite.op_mul]
  rfl

end IsStringLink

/-- The longitudes of the full twist: modulo every term of the lower central series, the word
`x_j (x_0 x_1)⁻¹` represents the zero-framed longitude of the `j`-th string. -/
theorem isZeroFramedLongitudeWord_mul_inv_twoHelix
    (hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink p) (k : ℕ) (j : Fin 2) :
    hL.IsZeroFramedLongitudeWord k j
      (FreeGroup.of j * (FreeGroup.of 0 * FreeGroup.of 1)⁻¹) := by
  refine ⟨?_, 1 / 8, _, isParallel_twoHelix Real.cos_two_pi hL j (by norm_num) (by norm_num), ?_⟩
  · rw [map_mul, map_inv, map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of]
    fin_cases j <;> simp
  · rw [hL.meridianHom_of_mul_inv,
      Path.Homotopic.Quotient.eq.2 (homotopic_longitudeLoop_twoHelix hL j _ fun _ => rfl),
      inv_mul_cancel]
    exact Subgroup.one_mem _

end TangleB
