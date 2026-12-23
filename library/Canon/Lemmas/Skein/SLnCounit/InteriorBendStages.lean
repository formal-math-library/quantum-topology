/-
The stages that carry the picture of a positive braid in the bent cube to lanes under turns.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.MovingPoints
import Canon.Lemmas.Skein.SLnCounit.InteriorBends
import Canon.RibbonGraph.EmptyBoundary

/-!
# Moving the braid down the horseshoe

The picture of a positive braid in the bent cube goes through a family of stages. In the first
half the twists are undone, the crossings are moved to the first coordinates in `[-2, -3/2]` and
the profile becomes the one of turns. In the second half the heights are forgotten on the left,
so that the first coordinate becomes the height in the cube below the turns. All stages are
diagrams between the same objects, of one value.

## Main definitions

* `Skein.SLnCounit.bentCurve`: a curve of the strip, in the cube.
* `Skein.SLnCounit.braidBendEdge`: a strand in a stage.

## Main results

* `Skein.SLnCounit.exists_bentStrands`: curves of the strip as a diagram in the cube.
* `Skein.SLnCounit.exists_bentStage`: the stages are diagrams.
* `Skein.SLnCounit.braidBendEdge_zero`: the first stage is the picture of the braid.
* `Skein.SLnCounit.presentedVal_bentStage`: the first and the last stage have one value.
-/

open CategoryTheory MonoidalCategory Set Real RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {n : ℕ}

/-! ### Strands in the bent cube -/

/-- The curve in the cube of a curve of the strip with heights, for a profile. -/
def bentCurve (P : BendProfile) (a : ℝ → ℝ) (q : ℝ → ℝ × ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  horseCoord P 0 (a s) (q s)

/-- The inverse of a horseshoe is smooth. -/
theorem contDiff_bendInv (P : BendProfile) : ContDiff ℝ ∞ (bendInv P) := by
  have hl := (levelPoint_spec P).1
  have hh := contDiff_cutHeight
  have hF := P.contDiff_drop
  unfold bendInv
  fun_prop

/-- The curve is smooth. -/
theorem contDiff_bentCurve (P : BendProfile) {a : ℝ → ℝ} {q : ℝ → ℝ × ℝ} (ha : ContDiff ℝ ∞ a)
    (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (bentCurve P a q) := by
  have := P.contDiff_side
  have := P.contDiff_drop
  unfold bentCurve horseCoord bend
  fun_prop

/-- **Curves of the strip from the places on the left to the places on the right** form a
diagram in the cube, framed towards the viewer: they are regular, meet nowhere with equal
heights, stay in the cube and are straight and level near their ends. -/
theorem exists_bentStrands {R : Type u} [CommRing R] (v : Rˣ) (P : BendProfile)
    (σ : Equiv.Perm (Fin n)) (a : Fin n → ℝ → ℝ) (q : Fin n → ℝ → ℝ × ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hq : ∀ i, ContDiff ℝ ∞ (q i))
    (hmem : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, a i s ∈ Icc (0 : ℝ) 1 ∧ |(q i s).2| ≤ 1 / 4)
    (hreg : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, deriv (q i) s ≠ 0)
    (hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      q i s = q j s' → a i s = a j s' → i = j ∧ s = s')
    (hin : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, |(q i s).1| < 5 / 2 + (q i s).2)
    (h0 : ∀ i, q i 0 = (-(5 / 2 + farPos n i), farPos n i) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), a i s = 0 ∧ (q i s).1 ≤ -1 ∧ (q i s).2 = farPos n i)
    (h1 : ∀ i, q i 1 = (5 / 2 + farPos n (σ i), farPos n (σ i)) ∧
      ∀ᶠ s in 𝓝 (1 : ℝ), a i s = 0 ∧ 1 ≤ (q i s).1 ∧ (q i s).2 = farPos n (σ i)) :
    ∃ E : Diagram (horseBoundary n v) (∅ : Boundary (VectorCat R n v)),
      E.shape = Shape.mk (strands n fun _ => true) ⟨fun _ => colour v, fun c => c.elim0⟩
        (fun i => bentCurve P (a i) (q i)) (fun _ _ => (1, 0, 0)) fun c => c.elim0 := by
  have hτ : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (bend P 0 (q i s)).2 ∈ Icc (-5 / 2 : ℝ) (1 / 4) ∧
      (s ∈ Ioo (0 : ℝ) 1 → -5 / 2 < (bend P 0 (q i s)).2) := fun i s hs => by
    obtain ⟨hs1, hs2⟩ := abs_le.1 (hmem i s hs).2
    have hF := P.drop_nonneg (q i s).1
    have hsimp : (bend P 0 (q i s)).2 = (q i s).2 - P.drop (q i s).1 := by simp [bend]
    have hlow : s ∈ Ioo (0 : ℝ) 1 → -5 / 2 < (bend P 0 (q i s)).2 := fun h => by
      have := (P.drop_le (q i s).1).trans_lt (max_lt (show 1 < 5 / 2 + (q i s).2 by linarith)
        (hin i s h))
      linarith
    refine ⟨⟨?_, by linarith⟩, hlow⟩
    rcases hs.1.eq_or_lt with rfl | h
    · obtain ⟨hf1, hf2⟩ := abs_le.1 (abs_farPos_le n i)
      rw [hsimp, (h0 i).1, (P.of_le_neg_one _ (by linarith)).2]
      linarith
    rcases hs.2.eq_or_lt with rfl | h'
    · obtain ⟨hf1, hf2⟩ := abs_le.1 (abs_farPos_le n (σ i))
      rw [hsimp, (h1 i).1, (P.of_one_le _ (by linarith)).2]
      linarith
    · exact (hlow ⟨h, h'⟩).le
  have hend : ∀ i e, ∀ᶠ s in 𝓝 (level e), (bentCurve P (a i) (q i) s).1 = 1 / 2 ∧
      (bentCurve P (a i) (q i) s).2.1 = horsePlace n e (if e then σ i else i) := fun i e => by
    cases e
    · filter_upwards [(h0 i).2] with s hs
      simp [bentCurve, horseCoord, bend, hs.1, hs.2.2, (P.of_le_neg_one _ hs.2.1).1, horsePlace]
      constructor <;> ring
    · filter_upwards [(h1 i).2] with s hs
      simp [bentCurve, horseCoord, bend, hs.1, hs.2.2, (P.of_one_le _ hs.2.1).1, horsePlace]
      constructor <;> ring
  have hlevel : ∀ i e, bentCurve P (a i) (q i) (level e) =
      (1 / 2, horsePlace n e (if e then σ i else i), 0) := fun i e => by
    obtain ⟨e1, e2⟩ := (hend i e).self_of_nhds
    refine Prod.ext e1 (Prod.ext e2 ?_)
    cases e
    · obtain ⟨hf1, hf2⟩ := abs_le.1 (abs_farPos_le n i)
      have hdrop := (P.of_le_neg_one (-(5 / 2 + farPos n i)) (by linarith)).2
      simp only [bentCurve, horseCoord, bend, level, Bool.false_eq_true, if_false, (h0 i).1, hdrop]
      ring
    · obtain ⟨hf1, hf2⟩ := abs_le.1 (abs_farPos_le n (σ i))
      have hdrop := (P.of_one_le (5 / 2 + farPos n (σ i)) (by linarith)).2
      simp only [bentCurve, horseCoord, bend, level, if_true, (h1 i).1, hdrop]
      ring
  refine ⟨{
    graph := strands n fun _ => true
    colouring := ⟨fun _ => colour v, fun c => c.elim0⟩
    strand := fun i => bentCurve P (a i) (q i)
    framing := fun _ _ => (1, 0, 0)
    plaque := fun c => c.elim0
    boundary_covered := fun top x hx => ?_
    plaque_upward := fun c => c.elim0
    strand_contDiff := fun i => contDiff_bentCurve P (ha i) (hq i)
    framing_contDiff := fun _ => contDiff_const
    plaque_contDiff := fun c => c.elim0
    framing_independent := fun (i : Fin n) s hs => ?_
    plaque_immersion := fun c => c.elim0
    annular_periodic := fun i h => by cases h
    strand_injective := fun (i j : Fin n) s s' hs hs' e => ?_
    plaque_injective := fun c => c.elim0
    strand_plaque := fun _ c => c.elim0
    legs_attached := fun c => c.elim0
    strand_mem_openCube := fun (i : Fin n) s hs hfree => ?_
    plaque_mem_openCube := fun c => c.elim0
    free_end := fun b _ => ?_ }, rfl⟩
  · cases top
    · rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨(i, false), strands_isFree _ _ _, (hlevel i false).trans (by simp [level])⟩
      · exact ⟨(σ.symm i, true), strands_isFree _ _ _,
          (hlevel (σ.symm i) true).trans (by simp [level])⟩
    · exact hx.elim
  · -- the horseshoe has a smooth inverse, so the curve is regular
    have hd : HasDerivAt (bentCurve P (a i) (q i)) (deriv (bentCurve P (a i) (q i)) s) s :=
      ((contDiff_bentCurve P (ha i) (hq i)).differentiable (by simp) s).hasDerivAt
    have hne : (deriv (bentCurve P (a i) (q i)) s).2 ≠ 0 := fun h => hreg i s hs <| by
      let G : ℝ × ℝ → ℝ × ℝ := fun p =>
        bendInv P (9 / 4 * (p.1 - 1 / 2), 3 * p.2 - 5 / 2)
      have hG : ContDiff ℝ ∞ G :=
        (contDiff_bendInv P).comp ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk
          ((contDiff_const.mul contDiff_snd).sub contDiff_const))
      have h2 : HasDerivAt (fun t => (bentCurve P (a i) (q i) t).2) 0 s := by
        have := (hasFDerivAt_snd (𝕜 := ℝ) (p := bentCurve P (a i) (q i) s)).comp_hasDerivAt s hd
        simpa [Function.comp_def, h] using this
      have h3 := (hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h2
      rw [map_zero] at h3
      refine (h3.congr_of_eventuallyEq ?_).deriv
      have hc : Continuous fun t => (bend P 0 (q i t)).2 := by
        have := P.contDiff_drop.continuous
        have := (hq i).continuous
        simp only [bend]
        fun_prop
      filter_upwards [hc.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (show (-13 / 5 : ℝ) < _ by linarith [(hτ i s hs).1.1])
          (show _ < (3 / 5 : ℝ) by linarith [(hτ i s hs).1.2]))] with t ht
      show q i t = G (bentCurve P (a i) (q i) t).2
      conv_lhs => rw [← bendInv_bend P (Ioo_subset_Icc_self ht)]
      simp only [G, bentCurve, horseCoord]
      congr 1
      exact Prod.ext (by ring) (by ring)
    rw [LinearIndependent.pair_iff]
    intro x y h
    have hx : x = 0 := by
      have := congrArg Prod.snd h
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero] at this
      rw [Prod.mk_zero_zero, smul_zero, add_zero] at this
      exact (smul_eq_zero.1 this).resolve_right hne
    subst hx
    exact ⟨rfl, by simpa using congrArg Prod.fst h⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨e2, e3⟩ := Prod.mk.inj e2
    have hb : bend P 0 (q i s) = bend P 0 (q j s') :=
      Prod.ext (by linarith) (by linarith)
    have hgt : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, -4 < (q k t).2 := fun k t ht => by
      linarith [(abs_le.1 (hmem k t ht).2).1]
    have hqe := (P.eq_of_bend_eq ⟨le_rfl, zero_le_one⟩ (Or.inl one_pos) (hgt i s hs)
      (hgt j s' hs') hb).2.1 one_pos
    obtain ⟨rfl, rfl⟩ := hinj i j s hs s' hs' hqe (by linarith)
    exact ⟨rfl, Or.inl rfl⟩
  · have hs0 : s ≠ 0 := by simpa [level] using hfree false (strands_isFree _ _ _)
    have hs1 : s ≠ 1 := by simpa [level] using hfree true (strands_isFree _ _ _)
    obtain ⟨⟨-, hτ2⟩, hτ3⟩ := hτ i s hs
    have hτ1 := hτ3 ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
    obtain ⟨ha0, ha1⟩ := (hmem i s hs).1
    obtain ⟨ht0, ht1⟩ := abs_le.1 (hmem i s hs).2
    obtain ⟨hσ0, hσ1⟩ := abs_le.1 (P.abs_side_le (q i s).1)
    have hβ : |(1 + (q i s).2 / 4) * P.side (q i s).1| ≤ 17 / 16 := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + (q i s).2 / 4)]
      exact (mul_le_of_le_one_right (by linarith) (P.abs_side_le _)).trans (by linarith)
    obtain ⟨hβ0, hβ1⟩ := abs_le.1 hβ
    simp only [bentCurve, horseCoord, openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
    simp only [bend] at hτ1 hτ2 ⊢
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · obtain ⟨i, e⟩ := b
    cases e
    · refine ⟨false, _, Or.inl ⟨i, rfl⟩, rfl, by simp [RibbonGraphB.upward, strands],
        by simpa [level] using hlevel i false, rfl, ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hend i false)] with s hs
      exact ⟨hs.1, by simpa using hs.2, rfl⟩
    · refine ⟨false, _, Or.inr ⟨σ i, rfl⟩, rfl, by simp [RibbonGraphB.upward, strands],
        by simpa [level] using hlevel i true, rfl, ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hend i true)] with s hs
      exact ⟨hs.1, by simpa using hs.2, rfl⟩

/-! ### The amounts and the steps -/

/-- The amount of undoing the twists, moving the crossings and changing the profile. -/
def moveAmount (u : ℝ) : ℝ :=
  smoothStep 0 (1 / 2) u

/-- The amount of forgetting the heights. -/
def forgetAmount (u : ℝ) : ℝ :=
  smoothStep (1 / 2) 1 u

/-- Where heights are forgotten: on the left, away from the top of the horseshoe. -/
def forgetStep (b : ℝ) : ℝ :=
  1 - smoothStep (-1 / 5) (-1 / 8) b

/-- The amount of moving lies between `0` and `1`. -/
theorem moveAmount_mem (u : ℝ) : moveAmount u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

/-- The amount of forgetting lies between `0` and `1`. -/
theorem forgetAmount_mem (u : ℝ) : forgetAmount u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

/-- Heights are forgotten only when all is moved. -/
theorem forgetAmount_eq_zero_or (u : ℝ) : forgetAmount u = 0 ∨ moveAmount u = 1 := by
  rcases le_total u (1 / 2) with h | h
  · exact Or.inl (smoothStep_of_le (by norm_num) h)
  · exact Or.inr (smoothStep_of_ge (by norm_num) h)

/-- At the start nothing is moved or forgotten. -/
theorem amounts_zero : moveAmount 0 = 0 ∧ forgetAmount 0 = 0 :=
  ⟨smoothStep_of_le (by norm_num) le_rfl, smoothStep_of_le (by norm_num) (by norm_num)⟩

/-- At the end all is moved and forgotten. -/
theorem amounts_one : moveAmount 1 = 1 ∧ forgetAmount 1 = 1 :=
  ⟨smoothStep_of_ge (by norm_num) (by norm_num), smoothStep_of_ge (by norm_num) le_rfl⟩

/-- Where the heights are forgotten completely. -/
theorem forgetStep_of_le {b : ℝ} (h : b ≤ -1 / 5) : forgetStep b = 1 := by
  simp [forgetStep, smoothStep_of_le (show (-1 / 5 : ℝ) < -1 / 8 by norm_num) h]

/-- Where the heights are kept. -/
theorem forgetStep_of_ge {b : ℝ} (h : -1 / 8 ≤ b) : forgetStep b = 0 := by
  simp [forgetStep, smoothStep_of_ge (show (-1 / 5 : ℝ) < -1 / 8 by norm_num) h]

/-- The step of forgetting lies between `0` and `1`. -/
theorem forgetStep_mem (b : ℝ) : forgetStep b ∈ Icc (0 : ℝ) 1 := by
  have h1 := smoothStep_nonneg (-1 / 5) (-1 / 8) b
  have h2 := smoothStep_le_one (-1 / 5) (-1 / 8) b
  constructor <;> simp only [forgetStep] <;> linarith

/-- The step of forgetting is smooth. -/
theorem contDiff_forgetStep : ContDiff ℝ ∞ forgetStep :=
  contDiff_const.sub (contDiff_smoothStep _ _)

/-- Heights that are small, or not forgotten, are forgotten slowly. -/
theorem forget_deriv_pos (u b : ℝ) {t : ℝ} (ht : forgetAmount u = 0 ∨ |t| ≤ farScale) :
    0 < 1 - forgetAmount u * (deriv forgetStep b * t) := by
  rcases ht with ht | ht
  · simp [ht]
  have hd : deriv forgetStep b = -deriv (smoothStep (-1 / 5) (-1 / 8)) b :=
    ((((contDiff_smoothStep _ _).differentiable (by simp) b).hasDerivAt).const_sub 1).deriv
  have h1 := stepBound_spec.2 (-1 / 5) (-1 / 8) b (by norm_num)
  have h2 : farScale * (stepBound + 1) = 1 / 100 := by
    have := stepBound_spec.1
    rw [farScale]
    field_simp
  have h3 : |deriv forgetStep b * t| ≤ 40 / 3 * stepBound * farScale := by
    rw [abs_mul, hd, abs_neg]
    exact mul_le_mul (h1.trans (le_of_eq (by ring))) ht (abs_nonneg _)
      (by linarith [stepBound_spec.1])
  have h4 : |forgetAmount u * (deriv forgetStep b * t)| ≤ |deriv forgetStep b * t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (abs_le.2 ⟨by linarith [(forgetAmount_mem u).1], (forgetAmount_mem u).2⟩)
  linarith [le_abs_self (forgetAmount u * (deriv forgetStep b * t)), farScale_mem.1]

/-! ### The stages -/

/-- The first coordinate in the picture of the crossings of the point with the first coordinate
`b`. -/
def crossTime (u b : ℝ) : ℝ :=
  (b + 7 / 4 * moveAmount u) / (1 - 3 / 4 * moveAmount u)

/-- The factor of the squashing in a stage. -/
def bentScale (n : ℕ) (u b : ℝ) : ℝ :=
  (1 - moveAmount u) * stretch n b + moveAmount u * farScale

/-- The second coordinate in the strip of a strand in a stage. -/
def bentHeight (σ : Equiv.Perm (Fin n)) (i : Fin n) (u b : ℝ) : ℝ :=
  bentScale n u b * (WebPicture.strandPos n i + (WebPicture.strandPos n (σ i) -
    WebPicture.strandPos n i) * smoothTransition ((crossTime u b + 1) / 2))

/-- The height of a strand in a stage. -/
def bentLift (i : Fin n) (u b : ℝ) : ℝ :=
  ((i : ℝ) + 1) / n * hill (crossTime u b)

/-- The point in the strip of a strand in a stage. -/
def bentPoint (σ : Equiv.Perm (Fin n)) (i : Fin n) (u b : ℝ) : ℝ × ℝ :=
  twistPlane (1 - moveAmount u)
    (b - forgetAmount u * (forgetStep b * bentHeight σ i u b), bentHeight σ i u b)

/-- The first coordinate of a strand at a parameter in a stage. -/
def bentTime (σ : Equiv.Perm (Fin n)) (i : Fin n) (u s : ℝ) : ℝ :=
  (1 - s) * -(5 / 2 + (1 - forgetAmount u) * farPos n i) + s * (5 / 2 + farPos n (σ i))

/-- The profile of a stage. -/
def bentProfile (u : ℝ) : BendProfile :=
  flatProfile.mix turnProfile (moveAmount u) (moveAmount_mem u)

/-- **A strand in a stage.** -/
def braidBendEdge (σ : Equiv.Perm (Fin n)) (i : Fin n) (u : ℝ) : ℝ → ℝ × ℝ × ℝ :=
  bentCurve (bentProfile u) (fun s => bentLift i u (bentTime σ i u s))
    fun s => bentPoint σ i u (bentTime σ i u s)

/-- **The first stage is the picture of the braid.** -/
theorem braidBendEdge_zero (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    braidBendEdge σ i 0 = braidEdge n σ i := by
  obtain ⟨h1, h2⟩ := amounts_zero
  funext s
  simp [braidBendEdge, bentCurve, braidEdge, bentProfile, BendProfile.mix, bentLift, bentPoint,
    bentHeight, bentScale, crossTime, bentTime, braidTime, braidLift, braidPoint, horseCoord,
    bend, h1, h2]

variable (σ : Equiv.Perm (Fin n)) (i : Fin n) (u : ℝ)

/-- The crossings are done beyond `-2` and `1`. -/
theorem crossTime_bounds (u b : ℝ) :
    (b ≤ -2 → crossTime u b ≤ -1) ∧ (1 ≤ b → 1 ≤ crossTime u b) := by
  obtain ⟨h0, h1⟩ := moveAmount_mem u
  have hw : (0 : ℝ) < 1 - 3 / 4 * moveAmount u := by linarith
  exact ⟨fun h => (div_le_iff₀ hw).2 (by linarith), fun h => (le_div_iff₀ hw).2 (by linarith)⟩

/-- Away from the vertices the squashing has the scale of the far places. -/
theorem stretch_of_one_le_abs {b : ℝ} (hb : 1 ≤ |b|) : stretch n b = farScale := by
  have h1 : 1 ≤ b * b := by nlinarith [abs_mul_abs_self b]
  have hw : ∀ w : ℝ, 1 / 4 ≤ w ^ 2 → window w = 0 := fun w hw =>
    sub_eq_zero.2 (smoothStep_of_ge (by norm_num) (by linarith)).symm
  have hb' : b ≤ -1 ∨ 1 ≤ b := (le_abs.1 hb).symm.imp (fun h => by linarith) id
  rw [stretch, hw (b - 1 / 2) (by rcases hb' with h | h <;> nlinarith),
    hw (-b - 1 / 2) (by rcases hb' with h | h <;> nlinarith)]
  ring

/-- The factor of a stage is positive, at most `1/4`, and small when all is moved. -/
theorem bentScale_mem (hn : 0 < n) (b : ℝ) : 0 < bentScale n u b ∧ bentScale n u b ≤ 1 / 4 ∧
    (forgetAmount u = 0 ∨ bentScale n u b = farScale) := by
  obtain ⟨h0, h1⟩ := moveAmount_mem u
  obtain ⟨hs0, hs1⟩ := stretch_mem n hn b
  obtain ⟨hf0, hf1⟩ := farScale_mem
  refine ⟨?_, ?_, (forgetAmount_eq_zero_or u).imp id fun h => by simp [bentScale, h]⟩
  · rw [bentScale]
    rcases h1.eq_or_lt with h | h
    · simp [h, hf0]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) hs0) (mul_nonneg h0 hf0.le)
  · rw [bentScale]
    nlinarith

/-- The places in a stage are small, and tiny when heights are forgotten. -/
theorem abs_bentHeight_le (b : ℝ) : |bentHeight σ i u b| ≤ 1 / 4 ∧
    (forgetAmount u = 0 ∨ |bentHeight σ i u b| ≤ farScale) := by
  obtain ⟨h0, h1, h2⟩ := bentScale_mem u i.pos b
  have hc : |WebPicture.strandPos n i + (WebPicture.strandPos n (σ i) -
      WebPicture.strandPos n i) * smoothTransition ((crossTime u b + 1) / 2)| ≤ 1 := by
    have hs0 := smoothTransition.nonneg ((crossTime u b + 1) / 2)
    have hs1 := smoothTransition.le_one ((crossTime u b + 1) / 2)
    obtain ⟨a0, a1⟩ := abs_le.1 (abs_strandPos_le_one i)
    obtain ⟨b0, b1⟩ := abs_le.1 (abs_strandPos_le_one (σ i))
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have h : |bentHeight σ i u b| ≤ bentScale n u b := by
    rw [bentHeight, abs_mul, abs_of_pos h0]
    exact mul_le_of_le_one_right h0.le hc
  exact ⟨h.trans h1, h2.imp id fun e => h.trans_eq e⟩

/-- The places beyond the crossings. -/
theorem bentHeight_far (b : ℝ) : (b ≤ -2 → bentHeight σ i u b = farPos n i) ∧
    (1 ≤ b → bentHeight σ i u b = farPos n (σ i)) := by
  have hscale : 1 ≤ |b| → bentScale n u b = farScale := fun h => by
    simp only [bentScale, stretch_of_one_le_abs h]
    ring
  obtain ⟨k1, k2⟩ := crossTime_bounds u b
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [bentHeight, hscale (le_abs.2 (Or.inr (by linarith))), smoothTransition.zero_of_nonpos
      (by linarith [k1 h]), farPos]
    ring
  · rw [bentHeight, hscale (le_abs.2 (Or.inl h)), smoothTransition.one_of_one_le
      (by linarith [k2 h]), farPos]
    ring

/-- The heights beyond the crossings vanish. -/
theorem bentLift_far {b : ℝ} (h : b ≤ -2 ∨ 1 ≤ b) : bentLift i u b = 0 := by
  have hh : hill (crossTime u b) = 0 := by
    refine smoothTransition.zero_of_nonpos ?_
    obtain ⟨k1, k2⟩ := crossTime_bounds u b
    rcases h with h | h
    · nlinarith [k1 h]
    · nlinarith [k2 h]
  rw [bentLift, hh, mul_zero]

/-- The twists either keep a point or move it inside small squares around the vertices. -/
theorem twistPlane_eq_or (s : ℝ) (p : ℝ × ℝ) : twistPlane s p = p ∨
    |(twistPlane s p).1| ≤ 3 / 4 ∧ |(twistPlane s p).2| ≤ 1 / 8 := by
  have hs : squashScale < 1 / 100 := scaleBelow_lt (by norm_num)
  by_cases h2 : squashScale ≤ (p.1 + 1 / 2) ^ 2 + p.2 ^ 2
  · by_cases h1 : squashScale ≤ (p.1 - 1 / 2) ^ 2 + p.2 ^ 2
    · exact Or.inl (twistPlane_of_ge s h1 h2)
    · have e : twistAt (-1 / 2) (s * (π / 2)) p = p :=
        twistAt_of_ge (by rwa [show p.1 - -1 / 2 = p.1 + 1 / 2 by ring])
      have hd := sq_dist_twistAt (1 / 2) (-(s * (π / 2))) p
      rw [twistPlane, e]
      right
      constructor <;> rw [abs_le] <;> constructor <;> nlinarith
  · have hd := sq_dist_twistAt (-1 / 2) (s * (π / 2)) p
    rw [show p.1 - -1 / 2 = p.1 + 1 / 2 by ring] at hd
    have hq1 : (twistAt (-1 / 2) (s * (π / 2)) p).1 ≤ -(2 / 5) := by nlinarith
    rw [twistPlane, twistAt_of_ge (c := 1 / 2) (by nlinarith)]
    right
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith

/-- The point of a stage on the far left. -/
theorem bentPoint_of_le {b : ℝ} (hb : b ≤ -2) :
    bentPoint σ i u b = (b - forgetAmount u * farPos n i, farPos n i) := by
  have hs : squashScale < 1 / 100 := scaleBelow_lt (by norm_num)
  obtain ⟨hf0, hf1⟩ := abs_le.1 (abs_farPos_le n i)
  obtain ⟨k0, k1⟩ := forgetAmount_mem u
  have hb' : b - forgetAmount u * farPos n i ≤ -(3 / 2) := by nlinarith
  rw [bentPoint, (bentHeight_far σ i u b).1 hb, forgetStep_of_le (by linarith), one_mul]
  exact twistPlane_of_ge _ (by nlinarith) (by nlinarith)

/-- The point of a stage on the far right. -/
theorem bentPoint_of_ge {b : ℝ} (hb : 1 ≤ b) :
    bentPoint σ i u b = (b, farPos n (σ i)) := by
  have hs : squashScale < 1 / 100 := scaleBelow_lt (by norm_num)
  rw [bentPoint, (bentHeight_far σ i u b).2 hb, forgetStep_of_ge (by linarith), zero_mul,
    mul_zero, sub_zero]
  exact twistPlane_of_ge _ (by nlinarith) (by nlinarith)

/-- The places in a stage are smooth. -/
theorem contDiff_bentHeight :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => bentHeight σ i z.1 z.2 := by
  have hm : ContDiff ℝ ∞ fun z : ℝ × ℝ => moveAmount z.1 :=
    (contDiff_smoothStep _ _).comp contDiff_fst
  have hst : ContDiff ℝ ∞ fun z : ℝ × ℝ => stretch n z.2 :=
    (contDiff_stretch n).comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun z : ℝ × ℝ => crossTime z.1 z.2 :=
    (contDiff_snd.add (contDiff_const.mul hm)).div (contDiff_const.sub (contDiff_const.mul hm))
      fun z => by have := (moveAmount_mem z.1).2; simp only [ne_eq]; linarith
  exact (((contDiff_const.sub hm).mul hst).add (hm.mul contDiff_const)).mul
    (contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp
      ((hc.add contDiff_const).div_const _))))

/-- The heights in a stage are smooth. -/
theorem contDiff_bentLift : ContDiff ℝ ∞ fun z : ℝ × ℝ => bentLift i z.1 z.2 := by
  have hm : ContDiff ℝ ∞ fun z : ℝ × ℝ => moveAmount z.1 :=
    (contDiff_smoothStep _ _).comp contDiff_fst
  have hc : ContDiff ℝ ∞ fun z : ℝ × ℝ => crossTime z.1 z.2 :=
    (contDiff_snd.add (contDiff_const.mul hm)).div (contDiff_const.sub (contDiff_const.mul hm))
      fun z => by have := (moveAmount_mem z.1).2; simp only [ne_eq]; linarith
  exact contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.sub (hc.mul hc)))

/-- The points in a stage are smooth. -/
theorem contDiff_bentPoint : ContDiff ℝ ∞ fun z : ℝ × ℝ => bentPoint σ i z.1 z.2 := by
  have hm : ContDiff ℝ ∞ fun z : ℝ × ℝ => moveAmount z.1 :=
    (contDiff_smoothStep _ _).comp contDiff_fst
  have hk : ContDiff ℝ ∞ fun z : ℝ × ℝ => forgetAmount z.1 :=
    (contDiff_smoothStep _ _).comp contDiff_fst
  have ht := contDiff_bentHeight σ i
  exact contDiff_twistPlane (contDiff_const.sub hm)
    ((contDiff_snd.sub (hk.mul ((contDiff_forgetStep.comp contDiff_snd).mul ht))).prodMk ht)

/-- The first coordinates of a stage are smooth. -/
theorem contDiff_bentTime : ContDiff ℝ ∞ fun z : ℝ × ℝ => bentTime σ i z.1 z.2 := by
  have hk : ContDiff ℝ ∞ fun z : ℝ × ℝ => forgetAmount z.1 :=
    (contDiff_smoothStep _ _).comp contDiff_fst
  exact ((contDiff_const.sub contDiff_snd).mul
    (contDiff_const.add ((contDiff_const.sub hk).mul contDiff_const)).neg).add
      (contDiff_snd.mul contDiff_const)

/-- The strands of the stages depend smoothly on the stage and the parameter. -/
theorem contDiff_braidBendEdge : ContDiff ℝ ∞ fun z : ℝ × ℝ => braidBendEdge σ i z.1 z.2 := by
  have hz : ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.1, bentTime σ i z.1 z.2) :=
    contDiff_fst.prodMk (contDiff_bentTime σ i)
  have hq := (contDiff_bentPoint σ i).comp hz
  have hm : ContDiff ℝ ∞ fun z : ℝ × ℝ => moveAmount z.1 :=
    (contDiff_smoothStep _ _).comp contDiff_fst
  have hmix : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      (1 - moveAmount z.1) * f (bentPoint σ i z.1 (bentTime σ i z.1 z.2)).1 +
        moveAmount z.1 * g (bentPoint σ i z.1 (bentTime σ i z.1 z.2)).1 := fun hf hg =>
    ((contDiff_const.sub hm).mul (hf.comp hq.fst)).add (hm.mul (hg.comp hq.fst))
  exact ((((contDiff_bentLift i).comp hz).add contDiff_const).div_const _).prodMk
    ((((contDiff_const.mul ((contDiff_const.add (hq.snd.div_const _)).mul
      (hmix flatProfile.contDiff_side turnProfile.contDiff_side))).add contDiff_const)).prodMk
    ((((contDiff_const.mul hq.snd).sub (hmix flatProfile.contDiff_drop turnProfile.contDiff_drop)
      ).add contDiff_const).div_const _))

/-- Forgetting keeps the order along a line with a small height. -/
theorem strictMono_forget {t : ℝ} (ht : forgetAmount u = 0 ∨ |t| ≤ farScale) :
    StrictMono fun b => b - forgetAmount u * (forgetStep b * t) :=
  strictMono_of_deriv_pos fun b => by
    have hd : HasDerivAt (fun b => b - forgetAmount u * (forgetStep b * t))
        (1 - forgetAmount u * (deriv forgetStep b * t)) b :=
      (hasDerivAt_id b).sub
        (((contDiff_forgetStep.differentiable (by simp) b).hasDerivAt.mul_const t).const_mul _)
    rw [hd.deriv]
    exact forget_deriv_pos u b ht

/-- The strands of a stage are separate. -/
theorem eq_of_bentPoint_eq {i j : Fin n} {b b' : ℝ}
    (hq : bentPoint σ i u b = bentPoint σ j u b') (ha : bentLift i u b = bentLift j u b') :
    i = j ∧ b = b' := by
  have h := congrArg (untwistPlane (1 - moveAmount u)) hq
  simp only [bentPoint, untwistPlane_twistPlane, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [← h2] at h1
  obtain rfl : b = b' := (strictMono_forget u (abs_bentHeight_le σ i u b).2).injective h1
  refine ⟨?_, rfl⟩
  have h3 := mul_left_cancel₀ (bentScale_mem u i.pos b).1.ne' h2
  by_cases hh : hill (crossTime u b) = 0
  · have hb : 1 ≤ crossTime u b * crossTime u b :=
      sub_nonpos.1 (smoothTransition.zero_iff_nonpos.1 hh)
    rcases le_total (crossTime u b) 0 with hn | hp
    · rw [smoothTransition.zero_of_nonpos (by nlinarith)] at h3
      exact strictMono_strandPos.injective (by linarith)
    · rw [smoothTransition.one_of_one_le (by nlinarith)] at h3
      exact σ.injective (strictMono_strandPos.injective (by linarith))
  · have e := mul_right_cancel₀ hh ha
    rw [div_left_inj' (Nat.cast_ne_zero.2 i.pos.ne'), add_left_inj, Nat.cast_inj] at e
    exact Fin.ext e

/-- The times of a stage increase, over `[-(5/2 + 1/100), 5/2 + 1/100]`. -/
theorem bentTime_facts : 4 < deriv (bentTime σ i u) 0 ∧
    (∀ s, bentTime σ i u s = bentTime σ i u 0 + deriv (bentTime σ i u) 0 * s) ∧
    bentTime σ i u 0 ≤ -(12 / 5) ∧ 12 / 5 ≤ bentTime σ i u 1 := by
  obtain ⟨a0, a1⟩ := abs_le.1 (abs_farPos_le n i)
  obtain ⟨b0, b1⟩ := abs_le.1 (abs_farPos_le n (σ i))
  obtain ⟨k0, k1⟩ := forgetAmount_mem u
  have hd : HasDerivAt (bentTime σ i u)
      (-1 * -(5 / 2 + (1 - forgetAmount u) * farPos n i) + 1 * (5 / 2 + farPos n (σ i))) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const _).add ((hasDerivAt_id (0 : ℝ)).mul_const _)
  rw [hd.deriv]
  refine ⟨by nlinarith, fun s => by simp only [bentTime]; ring, ?_, ?_⟩ <;>
    simp only [bentTime] <;> nlinarith

/-- The points of a stage have small second coordinates. -/
theorem abs_snd_bentPoint_le (b : ℝ) : |(bentPoint σ i u b).2| ≤ 1 / 4 := by
  have ht := (abs_bentHeight_le σ i u b).1
  rcases twistPlane_eq_or (1 - moveAmount u)
    (b - forgetAmount u * (forgetStep b * bentHeight σ i u b), bentHeight σ i u b) with h | h
  · rw [bentPoint, h]
    exact ht
  · exact h.2.trans (by norm_num)

/-- The curves of a stage are regular. -/
theorem deriv_bentPoint_ne_zero (b : ℝ) : deriv (fun b => bentPoint σ i u b) b ≠ 0 := fun h0 => by
  set f : ℝ → ℝ × ℝ := fun b =>
    (b - forgetAmount u * (forgetStep b * bentHeight σ i u b), bentHeight σ i u b) with hf
  have hl : ContDiff ℝ ∞ fun b : ℝ => (u, b) := contDiff_const.prodMk contDiff_id
  have hq : ContDiff ℝ ∞ fun b => bentPoint σ i u b := by
    have h := (contDiff_bentPoint σ i).comp hl
    exact h
  have hqd := ((hq.differentiable (by simp)) b).hasDerivAt
  rw [h0] at hqd
  have hU : ContDiff ℝ ∞ (untwistPlane (1 - moveAmount u)) :=
    contDiff_twistAt _ contDiff_const (contDiff_twistAt _ contDiff_const contDiff_id)
  have hfd := (hU.differentiable (by simp) (bentPoint σ i u b)).hasFDerivAt.comp_hasDerivAt b hqd
  rw [map_zero] at hfd
  have hfd' : HasDerivAt f 0 b := hfd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x =>
    (untwistPlane_twistPlane (1 - moveAmount u) (f x)).symm)
  have hf2 : HasDerivAt (fun b => bentHeight σ i u b) 0 b := by
    simpa [hf, Function.comp_def] using
      (hasFDerivAt_snd (𝕜 := ℝ) (p := f b)).comp_hasDerivAt b hfd'
  have hf1 : HasDerivAt (fun b => b - forgetAmount u * (forgetStep b * bentHeight σ i u b))
      (1 - forgetAmount u * (deriv forgetStep b * bentHeight σ i u b + forgetStep b * 0)) b :=
    (hasDerivAt_id b).sub
      (((contDiff_forgetStep.differentiable (by simp) b).hasDerivAt.mul hf2).const_mul _)
  have hf3 : HasDerivAt (fun b => b - forgetAmount u * (forgetStep b * bentHeight σ i u b))
      0 b := by
    simpa [hf, Function.comp_def] using
      (hasFDerivAt_fst (𝕜 := ℝ) (p := f b)).comp_hasDerivAt b hfd'
  have := hf1.unique hf3
  rw [mul_zero, add_zero] at this
  exact (forget_deriv_pos u b (abs_bentHeight_le σ i u b).2).ne' this

/-- The points of a stage between the ends are above the bottom of the cube. -/
theorem abs_fst_bentPoint_lt {b : ℝ} (hl : bentTime σ i u 0 < b) (hr : b < bentTime σ i u 1) :
    |(bentPoint σ i u b).1| < 5 / 2 + (bentPoint σ i u b).2 := by
  obtain ⟨k0, k1⟩ := forgetAmount_mem u
  obtain ⟨a0, a1⟩ := abs_le.1 (abs_farPos_le n i)
  rcases le_or_gt 1 b with hT | hT
  · rw [bentPoint_of_ge σ i u hT, abs_of_pos (by linarith : (0 : ℝ) < b)]
    simpa [bentTime] using hr
  rcases le_or_gt b (-2) with hT' | hT'
  · rw [bentPoint_of_le σ i u hT',
      abs_of_neg (by nlinarith : b - forgetAmount u * farPos n i < 0)]
    have : bentTime σ i u 0 = -(5 / 2 + (1 - forgetAmount u) * farPos n i) := by simp [bentTime]
    linarith
  rcases twistPlane_eq_or (1 - moveAmount u)
    (b - forgetAmount u * (forgetStep b * bentHeight σ i u b), bentHeight σ i u b) with h | h
  · rw [bentPoint, h]
    obtain ⟨c0, c1⟩ := forgetStep_mem b
    obtain ⟨t0, t1⟩ := abs_le.1 (abs_bentHeight_le σ i u b).1
    rcases (abs_bentHeight_le σ i u b).2 with hk | ht
    · simp only [hk, zero_mul, sub_zero]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · obtain ⟨t0', t1'⟩ := abs_le.1 (ht.trans farScale_mem.2)
      have hp : |forgetAmount u * (forgetStep b * bentHeight σ i u b)| ≤ 1 / 100 := by
        rw [abs_mul, abs_mul, abs_of_nonneg k0, abs_of_nonneg c0]
        exact (mul_le_of_le_one_left (mul_nonneg c0 (abs_nonneg _)) k1).trans
          ((mul_le_of_le_one_left (abs_nonneg _) c1).trans (ht.trans farScale_mem.2))
      obtain ⟨p0, p1⟩ := abs_le.1 hp
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  · rw [bentPoint]
    linarith [h.1, (abs_le.1 h.2).1]

variable {R : Type u} [CommRing R] (v : Rˣ)

/-- The data of a stage. -/
def braidBendShape : Shape (VectorCat R n v) :=
  Shape.mk (strands n fun _ => true) ⟨fun _ => colour v, fun c => c.elim0⟩
    (fun i => braidBendEdge σ i u) (fun _ _ => (1, 0, 0)) fun c => c.elim0

/-- **The stages are diagrams.** -/
theorem exists_bentStage : ∃ E : Diagram (horseBoundary n v) (∅ : Boundary (VectorCat R n v)),
    E.shape = braidBendShape σ u v := by
  have hl : ContDiff ℝ ∞ fun b : ℝ => (u, b) := contDiff_const.prodMk contDiff_id
  have hcq : ∀ i, ContDiff ℝ ∞ fun b => bentPoint σ i u b := fun i => by
    have h := (contDiff_bentPoint σ i).comp hl
    exact h
  have hct : ∀ i, ContDiff ℝ ∞ (bentTime σ i u) := fun i => by
    have h := (contDiff_bentTime σ i).comp hl
    exact h
  have hcl : ∀ i : Fin n, ContDiff ℝ ∞ fun b => bentLift i u b := fun i => by
    have h := (contDiff_bentLift i).comp hl
    exact h
  have hal : ∀ i, ContDiff ℝ ∞ fun s => bentLift i u (bentTime σ i u s) := fun i => by
    have h := (hcl i).comp (hct i)
    exact h
  have haq : ∀ i, ContDiff ℝ ∞ fun s => bentPoint σ i u (bentTime σ i u s) := fun i => by
    have h := (hcq i).comp (hct i)
    exact h
  simp only [braidBendShape, braidBendEdge]
  refine exists_bentStrands v (bentProfile u) σ (fun i s => bentLift i u (bentTime σ i u s))
    (fun i s => bentPoint σ i u (bentTime σ i u s)) hal haq
    (fun i s _ => ⟨?_, abs_snd_bentPoint_le σ i u _⟩) (fun i s _ h => ?_)
    (fun i j s _ s' _ hq ha => ?_) (fun i s hs => ?_) (fun i => ⟨?_, ?_⟩) fun i => ⟨?_, ?_⟩
  · have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
    have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    exact ⟨mul_nonneg (by positivity) (smoothTransition.nonneg _),
      mul_le_one₀ ((div_le_one hn).2 hi) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩
  · obtain ⟨hd, hT, -, -⟩ := bentTime_facts σ i u
    have hTd : HasDerivAt (bentTime σ i u) (deriv (bentTime σ i u) 0) s := by
      have h1 := ((hasDerivAt_id s).const_mul (deriv (bentTime σ i u) 0)).const_add
        (bentTime σ i u 0)
      rw [mul_one] at h1
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hT)
    have hqd := ((hcq i).differentiable (by simp) (bentTime σ i u s)).hasDerivAt
    have hc := (hqd.scomp s hTd).deriv
    rw [Function.comp_def, h] at hc
    exact deriv_bentPoint_ne_zero σ i u _ ((smul_eq_zero.1 hc.symm).resolve_left (by linarith))
  · obtain ⟨rfl, hT⟩ := eq_of_bentPoint_eq σ u hq ha
    obtain ⟨hd, haff, -, -⟩ := bentTime_facts σ i u
    rw [haff s, haff s', add_right_inj] at hT
    exact ⟨rfl, mul_left_cancel₀ (by linarith) hT⟩
  · obtain ⟨hd, haff, -, -⟩ := bentTime_facts σ i u
    refine abs_fst_bentPoint_lt σ i u ?_ ?_
    · rw [haff s]; nlinarith [hs.1]
    · rw [haff s, haff 1]; nlinarith [hs.2]
  · rw [bentPoint_of_le σ i u (by linarith [(bentTime_facts σ i u).2.2.1])]
    simp only [bentTime]
    exact Prod.ext (by ring) rfl
  · filter_upwards [(hct i).continuous.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show bentTime σ i u 0 < -2 by linarith [(bentTime_facts σ i u).2.2.1]))]
      with s hs
    have hs' : bentTime σ i u s ≤ -2 := le_of_lt hs
    rw [bentPoint_of_le σ i u hs']
    refine ⟨bentLift_far i u (Or.inl hs'), ?_, rfl⟩
    obtain ⟨a0, a1⟩ := abs_le.1 (abs_farPos_le n i)
    obtain ⟨k0, k1⟩ := forgetAmount_mem u
    show _ - _ ≤ (-1 : ℝ)
    nlinarith
  · rw [bentPoint_of_ge σ i u (by linarith [(bentTime_facts σ i u).2.2.2])]
    simp only [bentTime]
    exact Prod.ext (by ring) rfl
  · filter_upwards [(hct i).continuous.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show 1 < bentTime σ i u 1 by linarith [(bentTime_facts σ i u).2.2.2]))]
      with s hs
    have hs' : 1 ≤ bentTime σ i u s := le_of_lt hs
    rw [bentPoint_of_ge σ i u hs']
    exact ⟨bentLift_far i u (Or.inr hs'), hs', rfl⟩

/-- **The first and the last stage have one value.** -/
theorem presentedVal_bentStage {D D' : Diagram (horseBoundary n v) (∅ : Boundary (VectorCat R n v))}
    (hD : D.shape = braidBendShape σ 0 v) (hD' : D'.shape = braidBendShape σ 1 v) :
    D.presentedVal (VectorCat.isRibbon_twist v) (isCentred_horseBoundary n v)
        Boundary.isCentred_empty =
      D'.presentedVal (VectorCat.isRibbon_twist v) (isCentred_horseBoundary n v)
        Boundary.isCentred_empty := by
  let F : Diagram.Family (horseBoundary n v) (∅ : Boundary (VectorCat R n v)) univ :=
    { graph := strands n fun _ => true
      colouring := ⟨fun _ => colour v, fun c => c.elim0⟩
      strand := fun i z => braidBendEdge σ i z.1 z.2
      framing := fun _ _ => (1, 0, 0)
      plaque := fun c => c.elim0
      strand_contDiffOn := fun i => (contDiff_braidBendEdge σ i).contDiffOn
      framing_contDiffOn := fun _ => contDiffOn_const
      plaque_contDiffOn := fun c => c.elim0
      exists_diagram := fun t _ => by
        obtain ⟨E, hE⟩ := exists_bentStage σ t v
        refine ⟨E, hE.trans ?_⟩
        simp only [braidBendShape]
        congr 4
        exact funext fun c => c.elim0 }
  have hs : ∀ t, braidBendShape (R := R) σ t v = F.shapeAt t := fun t => by
    simp only [braidBendShape, F, Diagram.Family.shapeAt]
    congr 4
    exact funext fun c => c.elim0
  rw [F.eq_diagram (mem_univ (0 : ℝ)) (hD.trans (hs 0)),
    F.eq_diagram (mem_univ (1 : ℝ)) (hD'.trans (hs 1))]
  exact Diagram.Family.presentedVal_eq (VectorCat.isRibbon_twist v) _ _ univ F isOpen_univ
    ordConnected_univ (fun _ => rfl) 0 1 (mem_univ _) (mem_univ _)

end Skein.SLnCounit

end
