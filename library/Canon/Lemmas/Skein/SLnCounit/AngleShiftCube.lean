/-
Passing the first leg of a vertex over the top of its coupon.
-/
import Canon.Lemmas.Skein.SLnCounit.AngleShiftCubePoints

/-!
# Raising the first angle of a vertex by a turn

When the angle of the first leg of a vertex is raised by a turn, this leg becomes the last one.
The straight picture of the old choice and the swept picture of the new one have the same legs
after the time `17/10`, and their parts before that time lie in a cube in which they are the
coupon over straight legs and the coupon with the first leg swept over its top.  The values of
these two agree, so the bent drawings have equal values.

## Main results

* `Skein.SLnCounit.legOrder_castSucc_of_turn`, `Skein.SLnCounit.legOrder_last_of_turn`: the order
  after the turn.
* `Skein.SLnCounit.bentVal_straight_eq_swept`: the two bent values agree.
-/

open CategoryTheory MonoidalCategory Real Set RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {m : ℕ} {N : Net (m + 1)} {D : Drawing N} {C C' : Choice N} {c : Fin N.vertices}

section

variable (hC : C.IsAdapted D) (hC' : C'.IsAdapted D)
  (hfirst : C'.angle (C.legOrder c 0).1 = C.angle (C.legOrder c 0).1 + 2 * π)
  (hother : ∀ x, x ≠ (C.legOrder c 0).1 → C'.angle x = C.angle x)
include hC hC' hfirst hother

/-- The order of the legs after raising the first angle by a turn. -/
theorem legOrder_of_turn (j : Fin (m + 1)) :
    C'.legOrder c j =
      (Fin.snoc (α := fun _ => N.legs c) (fun i => C.legOrder c i.succ) (C.legOrder c 0) :
        Fin (m + 1) → N.legs c) j := by
  set σ : Fin (m + 1) → N.legs c :=
    Fin.snoc (α := fun _ => N.legs c) (fun i => C.legOrder c i.succ) (C.legOrder c 0)
  have hσ : ∀ i : Fin m, C'.angle (σ i.castSucc).1 = C.legDirection c i.succ := fun i => by
    simp only [σ, Fin.snoc_castSucc, Choice.legDirection]
    exact hother _ fun e =>
      Fin.succ_ne_zero i ((C.legOrder c).injective (Subtype.ext e))
  have hσ' : C'.angle (σ (Fin.last m)).1 = C.legDirection c 0 + 2 * π := by
    simp only [σ, Fin.snoc_last, Choice.legDirection, hfirst]
  have hmono : StrictMono fun i => C'.angle (σ i).1 := by
    intro i l h
    induction i using Fin.lastCases with
    | last => exact absurd h (not_lt.2 (Fin.le_last _))
    | cast i =>
      induction l using Fin.lastCases with
      | last =>
        show C'.angle _ < C'.angle _
        rw [hσ, hσ']
        exact legDirection_lt_add hC c 0 i.succ
      | cast l =>
        show C'.angle _ < C'.angle _
        rw [hσ, hσ]
        exact strictMono_legDirection hC c (Fin.succ_lt_succ_iff.2 h)
  have hsurj : Function.Surjective σ := fun x => by
    obtain ⟨l, rfl⟩ := (C.legOrder c).surjective x
    induction l using Fin.cases with
    | zero => exact ⟨Fin.last m, Fin.snoc_last _ _⟩
    | succ i => exact ⟨i.castSucc, Fin.snoc_castSucc _ _ _⟩
  have e : C'.legDirection c = fun i => C'.angle (σ i).1 := by
    refine ((strictMono_legDirection hC' c).range_inj hmono).1 ?_
    rw [show (fun i => C'.angle (σ i).1) = (fun x => C'.angle x.1) ∘ σ from rfl,
      show C'.legDirection c = (fun x => C'.angle x.1) ∘ C'.legOrder c from rfl,
      hsurj.range_comp, (C'.legOrder c).surjective.range_comp]
  obtain ⟨l, hl⟩ := (C'.legOrder c).surjective (σ j)
  have : C'.legDirection c l = C'.legDirection c j := by
    conv_rhs => rw [e]
    show C'.angle _ = C'.angle _
    rw [hl]
  exact (congrArg _ ((strictMono_legDirection hC' c).injective this).symm).trans hl

/-- The other legs keep their order. -/
theorem legOrder_castSucc_of_turn (i : Fin m) : C'.legOrder c i.castSucc = C.legOrder c i.succ :=
  (legOrder_of_turn hC hC' hfirst hother _).trans (Fin.snoc_castSucc _ _ _)

/-- The raised leg is the last one. -/
theorem legOrder_last_of_turn : C'.legOrder c (Fin.last m) = C.legOrder c 0 :=
  (legOrder_of_turn hC hC' hfirst hother _).trans (Fin.snoc_last _ _)

end

/-- A polar point after a full turn. -/
theorem polarPoint_add_two_pi (R T : ℝ) : polarPoint R (T + 2 * π) = polarPoint R T := by
  simp [polarPoint]

/-- A turned angle is moved by what both angles are moved by. -/
theorem turnTo_add (θ T s a : ℝ) : turnTo (θ + a) (T + a) s = turnTo θ T s + a := by
  simp only [turnTo]
  ring

variable {R : Type u} [CommRing R] (v : Rˣ) {η δ δ' : ℝ} {r r' : Fin N.vertices → ℝ}

/-- After the time `17/10` the straight legs are outside the cube. -/
theorem straightPicture_add_notMem (θ : Fin (m + 1) → ℝ) (k : Fin (m + 1)) {s : ℝ}
    (hs : 17 / 10 < s) :
    (straightPicture θ (fun j : Fin (m + 1) => rowPlace j) 1).curve k s +
      ((5 / 8, 7 / 10) : ℝ × ℝ) ∉ Icc (0 : ℝ × ℝ) 1 := by
  rintro ⟨⟨a1, a2⟩, b1, b2⟩
  set y : Fin (m + 1) → ℝ := fun j => rowPlace j
  have hy : IsRow y := isRow_rowPlace (m + 1)
  have h0 : lineSlide (y k) s = 0 := by
    rw [lineSlide, smoothStep_of_le (by norm_num) (by linarith), zero_mul]
  simp only [straightPicture, h0, mul_zero, Prod.mk_zero_zero, add_zero] at a1 a2 b1 b2
  rcases le_or_gt s 2 with h2 | h2
  · rw [hy.linesPicture_curve θ k (by linarith) h2] at a2
    norm_num at a2
    linarith
  · have hX := hy.rowCoord_mem k
    have h1 := one_le_lineRadius (X := rowCoord (y k)) (by linarith [hX.2])
      (abs_le.2 ⟨by linarith [hX.1], by linarith [hX.2]⟩) h2.le
    have h := sq_add_sq_polarPoint (lineRadius (rowCoord (y k)) s)
      (turnTo (θ k) (lineMix (rowCoord (y k)) (11 / 30) 1 s) (lineRadius (rowCoord (y k)) s))
    simp only [linesPicture, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
      Prod.fst_one, Prod.snd_one] at a1 a2 b1 b2
    nlinarith

/-- **The straight picture of the old choice and the swept picture of the new one bend the
resolved drawings to equal values.** -/
theorem bentVal_straight_eq_swept (hB : BentFits D C η c δ r) (hB' : BentFits D C' η c δ' r')
    (hup : C'.up = C.up)
    (hfirst : C'.angle (C.legOrder c 0).1 = C.angle (C.legOrder c 0).1 + 2 * π)
    (hother : ∀ x, x ≠ (C.legOrder c 0).1 → C'.angle x = C.angle x) :
    bentVal v D C η c
        (straightPicture (C.legDirection c) (fun j : Fin (m + 1) => rowPlace j) 1) 1 =
      bentVal v D C' η c (sweptPicture (C'.legDirection c) (fun j : Fin m => rowPlace (j + 1))
        (fun j : Fin m => layerPlace j) 1) 1 := by
  have hC := hB.fits.adapted
  have hC' := hB'.fits.adapted
  set θ := C.legDirection c
  set θ' := C'.legDirection c
  set P := straightPicture θ (fun j : Fin (m + 1) => rowPlace j) 1
  set P' := sweptPicture θ' (fun j : Fin m => rowPlace (j + 1)) (fun j : Fin m => layerPlace j) 1
  have hP : P.IsGood θ := (isRow_rowPlace (m + 1)).isGood_straightPicture
    (strictMono_legDirection hC c) (legDirection_lt_add hC c) ⟨zero_le_one, le_rfl⟩
  have hP' : P'.IsGood θ' := (isSweptRow_rowPlace m).isGood_sweptPicture
    (strictMono_legDirection hC' c) (legDirection_lt_add hC' c) ⟨zero_le_one, le_rfl⟩
  have hlast := legOrder_last_of_turn hC hC' hfirst hother
  have hcast := legOrder_castSucc_of_turn hC hC' hfirst hother
  have hlate : ∀ x : N.legs c, ∀ s, 17 / 10 < s →
      P'.curve ((C'.legOrder c).symm x) s = P.curve ((C.legOrder c).symm x) s := by
    intro x s hs
    obtain ⟨j, rfl⟩ := (C.legOrder c).surjective x
    rw [Equiv.symm_apply_apply]
    have h0 : ∀ b, lineSlide b s = 0 := fun b => by
      rw [lineSlide, smoothStep_of_le (by norm_num) (by linarith), zero_mul]
    induction j using Fin.cases with
    | zero =>
      rw [← hlast, Equiv.symm_apply_apply]
      have eθ : θ' (Fin.last m) = θ 0 + 2 * π := by
        simp only [θ, θ', Choice.legDirection, hlast, hfirst]
      simp only [P, P', straightPicture, sweptPicture, Fin.snoc_last, loopPicture, linesPicture,
        h0, loopShift_of_ge (show 6 / 5 ≤ s by linarith), Prod.mk_zero_zero, add_zero,
        sweptRadius_of_ge 1 (show 11 / 10 ≤ s by linarith), loopMix, lineMix, sub_self, zero_mul,
        zero_add, one_mul, loopAngle_eq_lineAngle (show 21 / 20 ≤ s by linarith), eθ, turnTo_add,
        polarPoint_add_two_pi]
      norm_num [rowCoord, rowPlace]
    | succ i =>
      rw [← hcast i, Equiv.symm_apply_apply]
      have eθ : θ' i.castSucc = θ i.succ := by
        simp only [θ, θ', Choice.legDirection, hcast i]
        exact hother _ fun e => Fin.succ_ne_zero i ((C.legOrder c).injective (Subtype.ext e))
      simp only [P, P', straightPicture, sweptPicture, Fin.snoc_castSucc, loopPicture,
        linesPicture, h0, sweepSlide_of_ge _ _ (show 6 / 5 ≤ s by linarith),
        Prod.mk_zero_zero, add_zero, lineMix, sub_self, zero_mul, zero_add, one_mul, eθ,
        Fin.val_succ]
  obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn (straightFirst (R := R) (m := m) v (N.kind c))
  obtain ⟨E', hE'⟩ := exists_sweptFirst (R := R) (m := m) v (N.kind c)
  refine bentVal_eq_of_pictureFigure v hB hB' hup
    (fun x hx => hother x fun e => hx (e ▸ (C.legOrder c 0).2)) hP hP'
    (fun k s hs => straightPicture_add_notMem θ k hs)
    (fun k s hs => ?_) hlate (isCentred_boundary _) (isCentred_boundary _) E E'
    (hE.trans (figure_straightFirst v _ hP)) (hE'.trans (sweptFirstFigure_eq v _ hP'))
    (presentedVal_sweptFirst v _ hE hE')
  obtain ⟨x, rfl⟩ := (C'.legOrder c).symm.surjective k
  rw [hlate x s hs]
  exact straightPicture_add_notMem θ _ hs

end Skein.SLnCounit

end
