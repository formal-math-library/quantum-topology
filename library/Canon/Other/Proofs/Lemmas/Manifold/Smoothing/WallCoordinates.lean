import Canon.Other.Proofs.Lemmas.Manifold.Flow.CollarClock
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.CellWall

/-!
# Coordinates of the middle of a band about the round cylinder

With a modulus for the height, the direction about the axis makes a punctured plane and the time
of a collar makes the line: these are coordinates of the middle of a band about the round
cylinder of radius `3/2`.

## Main results

* `Canon.Smoothing.isLocalDiffeomorphAt_wallCoordinates`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Space as the height and the complex side coordinate. -/
private def heightSide : E3 ≃L[ℝ] ℝ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0, ⟨x 1, x 2⟩)
      invFun := fun p => !₂[p.1, p.2.re, p.2.im]
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun p => by simp
      map_add' := fun x y => Prod.ext (by simp) (Complex.ext (by simp) (by simp))
      map_smul' := fun c x => Prod.ext (by simp) (Complex.ext (by simp) (by simp)) }

/-- A positive number and a side coordinate in a band as a point of the punctured plane and a
time. -/
private def modulusBand (δ : ℝ) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ × ℝ) (ℝ × ℂ) (ℂ × ℝ) ∞ where
  toFun p := ((p.1 / ‖p.2‖) • p.2, collarTime δ (‖p.2‖ - 3 / 2))
  invFun q := (‖q.1‖, ((collarHeight δ q.2 + 3 / 2) / ‖q.1‖) • q.1)
  source := {p | 0 < p.1 ∧ 0 < ‖p.2‖ ∧ |‖p.2‖ - 3 / 2| < δ}
  target := {q | 0 < ‖q.1‖ ∧ 0 < δ ∧ -(3 / 2) < collarHeight δ q.2}
  map_source' := fun p ⟨h1, h2, h3⟩ => ⟨by
    rw [norm_smul, Real.norm_of_nonneg (div_pos h1 h2).le, div_mul_cancel₀ _ h2.ne']
    exact h1, (abs_nonneg _).trans_lt h3, by rw [collarHeight_collarTime h3]; linarith⟩
  map_target' := fun q ⟨h1, h2, h3⟩ => by
    have hn : ‖((collarHeight δ q.2 + 3 / 2) / ‖q.1‖) • q.1‖ = collarHeight δ q.2 + 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) h1.le),
        div_mul_cancel₀ _ h1.ne']
    refine ⟨h1, ?_, ?_⟩ <;> simp only [hn]
    · linarith
    · rw [add_sub_cancel_right]
      exact abs_collarHeight_lt h2 _
  left_inv' := fun p ⟨h1, h2, h3⟩ => by
    have hn : ‖(p.1 / ‖p.2‖) • p.2‖ = p.1 := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos h1 h2).le, div_mul_cancel₀ _ h2.ne']
    refine Prod.ext hn ?_
    simp only [hn, collarHeight_collarTime h3, sub_add_cancel, smul_smul]
    rw [div_mul_div_cancel₀ h1.ne', div_self h2.ne', one_smul]
  right_inv' := fun q ⟨h1, h2, h3⟩ => by
    have hn : ‖((collarHeight δ q.2 + 3 / 2) / ‖q.1‖) • q.1‖ = collarHeight δ q.2 + 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) h1.le),
        div_mul_cancel₀ _ h1.ne']
    refine Prod.ext ?_ ?_
    · simp only [hn, smul_smul]
      rw [div_mul_div_cancel₀ (by linarith : collarHeight δ q.2 + 3 / 2 ≠ 0),
        div_self h1.ne', one_smul]
    · simp only [hn, add_sub_cancel_right]
      exact collarTime_collarHeight h2.ne' q.2
  open_source := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd.norm).inter
      (isOpen_lt (continuous_snd.norm.sub continuous_const).abs continuous_const))
  open_target := (isOpen_lt continuous_const continuous_fst.norm).inter
    (isOpen_const.inter
      (isOpen_lt continuous_const ((contDiff_collarHeight δ).continuous.comp continuous_snd)))
  contMDiffOn_toFun := fun p ⟨_, h2, h3⟩ => by
    have hn : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => ‖p.2‖) p :=
      contDiffAt_snd.norm ℝ (norm_pos_iff.1 h2)
    exact (((contDiffAt_fst.div hn h2.ne').smul contDiffAt_snd).prodMk
      ((contDiffAt_collarTime h3).comp p (f := fun p : ℝ × ℂ => ‖p.2‖ - 3 / 2)
        (hn.sub contDiffAt_const))).contMDiffAt.contMDiffWithinAt
  contMDiffOn_invFun := fun q ⟨h1, _, _⟩ => by
    have hn : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => ‖q.1‖) q :=
      contDiffAt_fst.norm ℝ (norm_pos_iff.1 h1)
    exact (hn.prodMk (((((contDiff_collarHeight δ).contDiffAt.comp q contDiffAt_snd).add
      contDiffAt_const).div hn h1.ne').smul contDiffAt_fst)).contMDiffAt.contMDiffWithinAt

/-- The modulus of the height times the direction about the axis, and the time of the radius, are
coordinates of the middle of a band about the round cylinder. -/
theorem isLocalDiffeomorphAt_wallCoordinates {m : ℝ → ℝ}
    (hm : ∀ t ∈ Ioo (-(11 / 5) : ℝ) (11 / 5), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ m t)
    (hpos : MapsTo m (Ioo (-(11 / 5)) (11 / 5)) (Ioi 0)) {δ η : ℝ} (hη : η ≤ δ) (hη' : η ≤ 1 / 2)
    {x : E3} (hx : x ∈ wallBand η) (hx0 : |x 0| < 11 / 5) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ∞
      (fun y : E3 => ((m (y 0) / cylinderRadius y) • (⟨y 1, y 2⟩ : ℂ),
        collarTime δ (cylinderRadius y - 3 / 2))) x := by
  have ht : x 0 ∈ Ioo (-(11 / 5) : ℝ) (11 / 5) := abs_lt.1 hx0
  have hprod : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞
      (Prod.map m id) (heightSide x) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (hm _ ht).prodMap ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph _)
  have hsrc : Prod.map m id (heightSide x) ∈ (modulusBand δ).source := by
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |cylinderRadius x - 3 / 2| < η from hx)
    refine ⟨hpos ht, ?_, ?_⟩
    · show 0 < ‖(⟨x 1, x 2⟩ : ℂ)‖
      rw [← cylinderRadius_eq_norm]
      linarith
    · show |‖(⟨x 1, x 2⟩ : ℂ)‖ - 3 / 2| < δ
      rw [← cylinderRadius_eq_norm]
      exact lt_of_lt_of_le hx hη
  have h : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞
      (modulusBand δ ∘ Prod.map m id ∘ heightSide) x :=
    (heightSide.toDiffeomorph.isLocalDiffeomorph x).comp (K := 𝓘(ℝ, ℂ × ℝ))
      (g := modulusBand δ ∘ Prod.map m id)
      (hg := hprod.comp (K := 𝓘(ℝ, ℂ × ℝ)) (g := modulusBand δ)
        (hg := ⟨modulusBand δ, hsrc, fun _ _ => rfl⟩))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  show _ = (((m (y 0)) / ‖(⟨y 1, y 2⟩ : ℂ)‖) • (⟨y 1, y 2⟩ : ℂ),
    collarTime δ (‖(⟨y 1, y 2⟩ : ℂ)‖ - 3 / 2))
  rw [← cylinderRadius_eq_norm]

end Canon.Smoothing

end
