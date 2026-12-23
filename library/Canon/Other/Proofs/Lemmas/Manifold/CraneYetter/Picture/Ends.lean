import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Model
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Push

/-!
# The fingers of a block pushed to the arches

The arch over a pair has its disc at the height at which the pair is joined, tilted as the
meridian, whose coordinates turn with the sense in which the meridian is run. A push along the
sides of a block carries the coordinates at the end of a finger to those of the arch of its pair:
conjugated across for the first side of the pair, and reversed both across and along for the
second.

## Main definitions

* `Canon.CraneYetter.blockShift`: the translation of a block to its place in the row;
* `Canon.CraneYetter.archCoord`: the coordinates of the arch of a pair.

## Main results

* `Canon.CraneYetter.push_fingerPoint`, `Canon.CraneYetter.push_of_le`;
* `Canon.CraneYetter.isOpenEmbedding_archCoord`.
-/

open Set Real Topology

noncomputable section

namespace Canon.CraneYetter

open ChainMail

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The translation of the block at a place of the row. -/
def blockShift (p : ℕ) : E := !₂[80 * (p : ℝ), 0, 0]

variable {β : Type*} [DecidableEq β] (L' : List β)

/-- The coordinates of the arch of the pair whose left side ends at a place. -/
def archCoord (q : ℕ) (x : ℂ × ℝ) : E :=
  !₂[16 * (q : ℝ) + 3 / 40 * x.1.re, joinHeight L' - 3 / 40 * x.1.im / 4 + x.2 / 16,
    -(3 / 40 * x.1.im)]

omit [DecidableEq β] in
/-- The coordinates of an arch are affine coordinates on space. -/
theorem isOpenEmbedding_archCoord (q : ℕ) : IsOpenEmbedding (archCoord L' q) := by
  refine Homeomorph.isOpenEmbedding
    { toFun := archCoord L' q
      invFun := fun y => (⟨40 / 3 * (y 0 - 16 * q), -(40 / 3 * y 2)⟩,
        16 * (y 1 - joinHeight L' - y 2 / 4))
      left_inv := fun x => by
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [archCoord] <;> ring
      right_inv := fun y => by
        ext i
        fin_cases i <;> simp [archCoord] <;> ring
      continuous_toFun := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i <;> simp <;> fun_prop
      continuous_invFun := by
        have hp : ∀ i, Continuous fun p : E => p i := fun i => PiLp.continuous_apply 2 _ i
        refine Continuous.prodMk ?_ (by fun_prop)
        exact Complex.equivRealProdCLM.symm.continuous.comp
          (Continuous.prodMk (f := fun y : E => 40 / 3 * (y 0 - 16 * q))
            (g := fun y : E => -(40 / 3 * y 2)) (by fun_prop) (by fun_prop)) }

variable {L L' : List β}

/-- A push fixes everything below the height `23`. -/
theorem push_of_le {s : Finset β} {ψ : E ≃ₜ E}
    (h₁ : ∀ x ∈ s, ∀ p ∈ sideDomain L',
      ψ (sideCurve L L' x p) = sideCurve L L' x (pushShift L' x p))
    (h₂ : ∀ z, (∀ x ∈ s, ∀ p ∈ sideDomain L', p ∈ pushBox L' → z ≠ sideCurve L L' x p) → ψ z = z)
    {z : E} (hz : z 1 ≤ 23) : ψ z = z := by
  by_cases h : ∀ x ∈ s, ∀ p ∈ sideDomain L', p ∈ pushBox L' → z ≠ sideCurve L L' x p
  · exact h₂ z h
  push Not at h
  obtain ⟨x, hx, p, hp, -, rfl⟩ := h
  rcases le_or_gt (p 1) (stepStart L'.length) with hs | hs
  · rw [sideCurve_of_le x hs, rowLeg_apply_one] at hz
    rw [h₁ x hx p hp, pushShift_of_le x hz]
  · linarith [stepStart_lt_sideCurve (L := L) x hp hs, twentyFive_le_stepStart L'.length]

/-- **The fingers reach the arches**, the second side of a pair reflected. -/
theorem push_fingerPoint {s : Finset β} {ψ : E ≃ₜ E}
    (h₁ : ∀ x ∈ s, ∀ p ∈ sideDomain L',
      ψ (sideCurve L L' x p) = sideCurve L L' x (pushShift L' x p))
    {x : β} (hx : x ∈ s) {n : ℕ} {k : Fin 5} (hk : L.idxOf x = 5 * n + k) {z : ℂ} {w : ℝ}
    (hz : ‖z‖ ≤ 1) (hw : w ∈ Icc (-3) (1 / 10)) :
    ψ (blockShift n + fingerPoint k (z, w)) =
      if L'.idxOf x % 2 = 0 then archCoord L' (L'.idxOf x) ((starRingEnd ℂ) z, w)
      else archCoord L' (L'.idxOf x - 1) (-z, -w) := by
  have hre : |3 / 40 * z.re| ≤ 2 / 25 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 40)]
    linarith [Complex.abs_re_le_norm z]
  have him : |3 / 40 * z.im| ≤ 2 / 25 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 40)]
    linarith [Complex.abs_im_le_norm z]
  set p : E := !₂[3 / 40 * z.re, 24 + w / 16, 3 / 40 * z.im] with hpdef
  have hS := twentyFive_le_stepStart L'.length
  have hw0 := hw.1
  have hw1 := hw.2
  have hpd : p ∈ sideDomain L' := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [hpdef, archHeight, -abs_mul]
    · linarith
    · linarith
    · linarith
  have e : blockShift n + fingerPoint k (z, w) = sideCurve L L' x p := by
    rw [sideCurve_of_le x (by simp [hpdef]; linarith), rowLeg_of_le x (by simp [hpdef]; linarith)]
    ext i
    fin_cases i <;> simp [blockShift, fingerPoint, hpdef, hk]
    ring
  rw [e, h₁ x hx p hpd, pushShift_of_mem x (by simpa [hpdef] using hre)
    (by simpa [hpdef] using him) ⟨by simp [hpdef]; linarith, by simp [hpdef]; linarith⟩]
  have hH : archHeight L' = stepStart L'.length + 16 := rfl
  have hJ : joinHeight L' = stepStart L'.length + 1 := rfl
  obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf x) (show |3 / 40 * z.re| ≤ 1 / 8 by linarith)
  obtain ⟨a0, a1⟩ := abs_le.1 him
  have h1 : p 1 = 24 + w / 16 := by simp [hpdef]
  simp only [sideCurve, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
    hpdef, pushTarget]
  set r := archRadius (L'.idxOf x) (3 / 40 * z.re) with hr
  by_cases he : L'.idxOf x % 2 = 0
  · rw [if_pos he, if_pos he, if_neg (by linarith), archSign, if_pos he, one_mul, archPoint,
      archTurn_of_le_neg_one (by rw [div_le_iff₀ (by linarith)]; linarith),
      archRise_of_le_neg_one (by rw [div_le_iff₀ (by linarith)]; linarith),
      mul_div_cancel₀ _ (by linarith)]
    have hc := archCentre_sub_eight he
    have : r = 8 - 3 / 40 * z.re := by rw [hr, archRadius, if_pos he]
    ext i
    fin_cases i <;> simp [archCoord, this] <;> linarith
  · rw [if_neg he, if_neg he, if_neg (by linarith), archSign, if_neg he, neg_one_mul, archPoint,
      archTurn_of_le_neg_one (by rw [← neg_div, div_le_iff₀ (by linarith)]; linarith),
      archRise_of_le_neg_one (by rw [← neg_div, div_le_iff₀ (by linarith)]; linarith),
      mul_neg, mul_neg, mul_div_cancel₀ _ (show r ≠ 0 by linarith)]
    have hd : L'.idxOf x - 1 = 2 * (L'.idxOf x / 2) := by omega
    have : r = 8 + 3 / 40 * z.re := by rw [hr, archRadius, if_neg he]
    ext i
    fin_cases i <;> simp [archCoord, hd, this, archCentre] <;> linarith

end Canon.CraneYetter

end
