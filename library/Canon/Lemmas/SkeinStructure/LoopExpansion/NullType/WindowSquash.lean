/-
Space squashed into the box round the window at a node.
-/
import Canon.Lemmas.Clasper.StdTube
import Canon.Lemmas.Knot.TubeShell
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowPlace

/-!
# Space squashed into the box of a window

Given a scale of the height, space is squashed into the outer box at a node by an embedding that
keeps the orientation and undoes the place of the points of the inner box: the depth, the oblique
abscissa and the height are each squashed by a profile that fixes the interval of the inner box.

## Main definitions

* `SkeinStructure.NullType.squashLine`: the profile.

## Main results

* `SkeinStructure.NullType.exists_windowSquash`: the embedding.
-/

open Set Real Function Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.NullType

open Clasper

/-- The profile bounded above by `d` that fixes the half line up to `c`. -/
def squashAbove (c d t : ℝ) : ℝ := c + (d - c) * compressProfile ((t - c) / (d - c))

/-- The profile with values in `[-d, d]` that fixes `[-c, c]`. -/
def squashLine (c d t : ℝ) : ℝ := squashAbove c d (-squashAbove c d (-t))

/-- The one sided profile fixes the half line up to `c`. -/
theorem squashAbove_of_le {c d t : ℝ} (hcd : c < d) (ht : t ≤ c) : squashAbove c d t = t := by
  rw [squashAbove, compressProfile_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)), mul_div_cancel₀ _ (sub_ne_zero.2 hcd.ne')]
  ring

/-- The one sided profile is at most `d`. -/
theorem squashAbove_le {c d : ℝ} (hcd : c < d) (t : ℝ) : squashAbove c d t ≤ d := by
  have := mul_le_mul_of_nonneg_left (compressProfile_le_one ((t - c) / (d - c)))
    (sub_nonneg.2 hcd.le)
  simp only [squashAbove]
  linarith

/-- The derivative of the one sided profile is positive. -/
theorem exists_hasDerivAt_squashAbove {c d : ℝ} (hcd : c < d) (t : ℝ) :
    ∃ a, 0 < a ∧ HasDerivAt (squashAbove c d) a t := by
  refine ⟨_, ?_, (((hasDerivAt_compressProfile _).comp t
    (((hasDerivAt_id t).sub_const c).div_const (d - c))).const_mul (d - c)).const_add c⟩
  exact mul_pos (sub_pos.2 hcd) (mul_pos (compressProfile_deriv_pos _)
    (one_div_pos.2 (sub_pos.2 hcd)))

/-- The profile is smooth. -/
theorem contDiff_squashLine (c d : ℝ) : ContDiff ℝ ∞ (squashLine c d) := by
  have h : ContDiff ℝ ∞ (squashAbove c d) :=
    contDiff_const.add (contDiff_const.mul (contDiff_compressProfile.comp
      ((contDiff_id.sub contDiff_const).div_const _)))
  exact h.comp (h.comp contDiff_neg).neg

/-- The profile fixes `[-c, c]`. -/
theorem squashLine_of_abs_le {c d t : ℝ} (hcd : c < d) (ht : |t| ≤ c) : squashLine c d t = t := by
  obtain ⟨h0, h1⟩ := abs_le.1 ht
  rw [squashLine, squashAbove_of_le hcd (by linarith : -t ≤ c), neg_neg,
    squashAbove_of_le hcd h1]

/-- The profile has its values in `[-d, d]`. -/
theorem abs_squashLine_le {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) (t : ℝ) :
    |squashLine c d t| ≤ d := by
  refine abs_le.2 ⟨?_, squashAbove_le hcd _⟩
  have hl := squashAbove_le hcd (-t)
  simp only [squashLine]
  rcases le_total (-squashAbove c d (-t)) c with h | h
  · rw [squashAbove_of_le hcd h]
    linarith
  · have h2 : 0 ≤ compressProfile ((-squashAbove c d (-t) - c) / (d - c)) := by
      rcases eq_or_lt_of_le h with h' | h'
      · rw [← h', sub_self, zero_div, compressProfile_of_nonpos le_rfl]
      · exact (compressProfile_pos (div_pos (by linarith) (by linarith))).le
    have := mul_nonneg (sub_nonneg.2 hcd.le) h2
    rw [squashAbove]
    linarith

/-- The derivative of the profile is positive. -/
theorem exists_hasDerivAt_squashLine {c d : ℝ} (hcd : c < d) (t : ℝ) :
    ∃ a, 0 < a ∧ HasDerivAt (squashLine c d) a t := by
  obtain ⟨a, ha, hA⟩ := exists_hasDerivAt_squashAbove hcd (-t)
  obtain ⟨b, hb, hB⟩ := exists_hasDerivAt_squashAbove hcd (-squashAbove c d (-t))
  exact ⟨b * (a * 1), by positivity,
    hB.comp t ((hA.comp t (hasDerivAt_neg t)).neg.congr_deriv (by ring))⟩

/-- The profile is injective. -/
theorem injective_squashLine {c d : ℝ} (hcd : c < d) : Injective (squashLine c d) :=
  (strictMono_of_deriv_pos fun t => by
    obtain ⟨a, ha, hA⟩ := exists_hasDerivAt_squashLine hcd t
    rwa [hA.deriv]).injective

/-- The height squashed in the band, by the inverse `τ` of the scale. -/
def squashHeight (τ : ℝ → ℝ) (u : ℝ) : ℝ := 1 / 2 + squashLine (183 / 100) (184 / 100) (τ u - 1 / 2)

/-- The squash of space into the box, by the inverse `τ` of the scale. -/
def windowSquash (τ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  windowPoint (squashLine (107 / 100) (11 / 10) (y 0 + 3 / 10 * (squashHeight τ (y 2) - 1 / 2)) -
      3 / 10 * (squashHeight τ (y 2) - 1 / 2),
    squashLine (9 / 10) (24 / 25) (y 1), squashHeight τ (y 2))

/-- The oblique abscissa and the height of a squashed point. -/
theorem windowSide_windowSquash (τ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    (windowSquash τ y).1 = -squashLine (9 / 10) (24 / 25) (y 1) ∧
      windowSide (windowSquash τ y).2 =
        squashLine (107 / 100) (11 / 10) (y 0 + 3 / 10 * (squashHeight τ (y 2) - 1 / 2)) ∧
      windowHeight (windowSquash τ y).2 = squashHeight τ (y 2) := by
  have e := windowCoord_windowPoint
    (squashLine (107 / 100) (11 / 10) (y 0 + 3 / 10 * (squashHeight τ (y 2) - 1 / 2)) -
      3 / 10 * (squashHeight τ (y 2) - 1 / 2),
    squashLine (9 / 10) (24 / 25) (y 1), squashHeight τ (y 2))
  simp only [windowCoord, Prod.mk.injEq] at e
  refine ⟨rfl, ?_, e.2.2⟩
  rw [windowSide, windowSquash, e.1, e.2.2]
  ring

/-- The squash is smooth. -/
theorem contDiff_windowSquash {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) :
    ContDiff ℝ ∞ (windowSquash τ) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => y i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hh : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => squashHeight τ (y 2) :=
    contDiff_const.add ((contDiff_squashLine _ _).comp ((hτ.comp (hp 2)).sub contDiff_const))
  exact contDiff_windowPoint.comp
    ((((contDiff_squashLine _ _).comp ((hp 0).add (contDiff_const.mul
      (hh.sub contDiff_const)))).sub (contDiff_const.mul (hh.sub contDiff_const))).prodMk
        (((contDiff_squashLine _ _).comp (hp 1)).prodMk hh))

/-- The squash is injective. -/
theorem injective_windowSquash {τ : ℝ → ℝ} (hτ : Injective τ) : Injective (windowSquash τ) := by
  intro y z e
  obtain ⟨a1, a2, a3⟩ := windowSide_windowSquash τ y
  obtain ⟨b1, b2, b3⟩ := windowSide_windowSquash τ z
  rw [e] at a1 a2 a3
  have h2 : y 2 = z 2 := hτ (sub_left_injective (injective_squashLine (by norm_num)
    (add_right_injective _ (a3.symm.trans b3))))
  have h1 : y 1 = z 1 := injective_squashLine (by norm_num) (neg_injective (a1.symm.trans b1))
  have h0 : y 0 = z 0 := by
    have := injective_squashLine (by norm_num) (a2.symm.trans b2)
    rw [h2] at this
    linarith
  exact PiLp.ext fun i => by fin_cases i <;> assumption

/-- The squash has its values in the outer box. -/
theorem windowSquash_mem_outerBox (τ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    windowSquash τ y ∈ outerBox := by
  obtain ⟨a1, a2, a3⟩ := windowSide_windowSquash τ y
  refine ⟨?_, ?_, ?_⟩
  · rw [a1, abs_neg]
    exact abs_squashLine_le (by norm_num) (by norm_num) _
  · rw [a2]
    exact abs_squashLine_le (by norm_num) (by norm_num) _
  · rw [a3]
    obtain ⟨h0, h1⟩ := abs_le.1 (abs_squashLine_le (show (0 : ℝ) ≤ 183 / 100 by norm_num)
      (show (183 / 100 : ℝ) < 184 / 100 by norm_num) (τ (y 2) - 1 / 2))
    simp only [squashHeight, mem_Icc]
    constructor <;> linarith

/-- The squash keeps the orientation. -/
theorem preservesAt_windowSquash {τ : ℝ → ℝ} (hτd : ∀ u, ∃ a, 0 < a ∧ HasDerivAt τ a u)
    (y : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (windowSquash τ) y := by
  obtain ⟨a, ha, hA⟩ := hτd (y 2)
  obtain ⟨b, hb, hB⟩ := exists_hasDerivAt_squashLine (show (183 / 100 : ℝ) < 184 / 100 by norm_num)
    (τ (y 2) - 1 / 2)
  obtain ⟨c, hc, hC⟩ := exists_hasDerivAt_squashLine (show (9 / 10 : ℝ) < 24 / 25 by norm_num) (y 1)
  obtain ⟨e, he, hE⟩ := exists_hasDerivAt_squashLine (show (107 / 100 : ℝ) < 11 / 10 by norm_num)
    (y 0 + 3 / 10 * (squashHeight τ (y 2) - 1 / 2))
  have hh : HasDerivAt (squashHeight τ) (b * a) (y 2) :=
    (hB.comp (y 2) (hA.sub_const _)).const_add _
  have hy : ∀ i : Fin 3, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => z i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) y := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hH := hh.comp_hasFDerivAt y (hy 2)
  have hU := (hH.sub_const (1 / 2 : ℝ)).const_mul (3 / 10 : ℝ)
  have hX := (hE.comp_hasFDerivAt y ((hy 0).add hU)).sub hU
  have hW := (hH.add (hX.mul_const (1 / 10 : ℝ))).add ((hX.pow 3).mul_const (1 / 2 : ℝ))
  set s := √3 / 2 with hs
  have hQ := ((hC.comp_hasFDerivAt y (hy 1)).neg).prodMk
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp y
      (((hW.mul_const (1 / 2 : ℝ)).sub (hX.const_mul s)).prodMk
        ((hX.mul_const (1 / 2 : ℝ)).neg.sub (hW.const_mul s))))
  have hP := hQ.congr_of_eventuallyEq (f₁ := windowSquash τ)
    (Filter.Eventually.of_forall fun z => Prod.ext rfl (Complex.ext
      (by simp [windowSquash, windowPoint, slotDir_one, Complex.mul_re, ← hs]; ring)
      (by simp [windowSquash, windowPoint, slotDir_one, Complex.mul_im, ← hs]; ring)))
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) Manifold3.finrank_real_prod_complex
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis :
      Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (Manifold3.realComplexBasis : Basis (Fin 3) ℝ (ℝ × ℂ)) ?_ ?_ ?_
  · exact (Basis.orientation_reindex ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).symm
  · exact Manifold3.stdOrientationRealComplex_eq
  · suffices h : 0 < Manifold3.realComplexBasis.det fun i : Fin 3 => fderiv ℝ (windowSquash τ) y
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) by
      rw [mfderiv_eq_fderiv]; exact h
    rw [hP.fderiv, Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]
    have hsq : s ^ 2 = 3 / 4 := sqrt_three_half_mem.2
    have hpos : 0 < c * e * (b * a) := by positivity
    rw [← sub_pos]
    refine lt_of_lt_of_eq hpos ?_
    linear_combination -(c * e * (b * a)) * hsq

/-- The squash undoes the place of a point of the inner box. -/
theorem windowSquash_windowPlace {σ τ : ℝ → ℝ} (hστ : ∀ u, τ (σ u) = u) {p : ℝ × ℂ}
    (hp : p ∈ innerBox) : windowSquash τ (windowPlace σ p) = p := by
  obtain ⟨hd, hs, hH⟩ := hp
  have e0 : squashHeight τ (σ (windowHeight p.2)) = windowHeight p.2 := by
    rw [squashHeight, hστ, squashLine_of_abs_le (by norm_num)
      (abs_le.2 ⟨by linarith [hH.1], by linarith [hH.2]⟩)]
    ring
  have e1 : squashLine (9 / 10) (24 / 25) (-p.1) = -p.1 :=
    squashLine_of_abs_le (by norm_num) (by rwa [abs_neg])
  have e2 : squashLine (107 / 100) (11 / 10) (windowSide p.2) = windowSide p.2 :=
    squashLine_of_abs_le (by norm_num) hs
  conv_rhs => rw [← windowPoint_windowCoord p]
  unfold windowSquash
  congr 1
  have f0 : windowPlace σ p 0 = (windowCoord p).1 := rfl
  have f1 : windowPlace σ p 1 = -p.1 := rfl
  have f2 : windowPlace σ p 2 = σ (windowHeight p.2) := rfl
  rw [f0, f1, f2, e0, e1]
  simp only [windowCoord]
  rw [← windowSide, e2, windowSide]
  refine Prod.ext ?_ rfl
  ring

/-- **Space squashed into the box of a window**: for a scale `σ` of the height that carries the
band over `[-2, 2]`, an orientation preserving embedding of space in the outer box undoes the
place of the inner box, and over `|y 2| ≤ 2` it has the heights of the band. -/
theorem exists_windowSquash {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ u, 0 < deriv σ u)
    (hsurj : Surjective σ) (hlo : σ (-(133 / 100)) ≤ -2) (hhi : 2 ≤ σ (233 / 100)) :
    ∃ P : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ, ContDiff ℝ ∞ P ∧ Injective P ∧
      (∀ y, (Manifold.Orientation.euclidean 3).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) P y) ∧
      (∀ y, P y ∈ outerBox) ∧ (∀ p ∈ innerBox, P (windowPlace σ p) = p) ∧
      ∀ y, |y 2| ≤ 2 → windowHeight (P y).2 ∈ Icc (-(133 / 100) : ℝ) (233 / 100) ∧
        σ (windowHeight (P y).2) = y 2 := by
  have hm : StrictMono σ := strictMono_of_deriv_pos hσ'
  set f := (hm.orderIsoOfSurjective σ hsurj).toHomeomorph with hf
  have hfs : ∀ u, f.symm (σ u) = u := fun u => f.symm_apply_apply u
  have hsf : ∀ u, σ (f.symm u) = u := fun u => f.apply_symm_apply u
  have hd : ∀ u, HasDerivAt σ (deriv σ u) u := fun u =>
    ((hσ.differentiable (by simp)) u).hasDerivAt
  have hτ : ∀ u, ∃ a, 0 < a ∧ HasDerivAt f.symm a u := fun u =>
    ⟨_, inv_pos.2 (hσ' _), (hd (f.symm u)).of_local_left_inverse f.symm.continuous.continuousAt
      (hσ' _).ne' (Filter.Eventually.of_forall hsf)⟩
  refine ⟨windowSquash f.symm,
    contDiff_windowSquash (f.contDiff_symm_deriv (fun u => (hσ' u).ne') hd hσ),
    injective_windowSquash f.symm.injective, preservesAt_windowSquash hτ,
    windowSquash_mem_outerBox _, fun p hp => windowSquash_windowPlace hfs hp, fun y hy => ?_⟩
  obtain ⟨h0, h1⟩ := abs_le.1 hy
  have l : -(133 / 100) ≤ f.symm (y 2) := hm.le_iff_le.1 (by rw [hsf]; linarith)
  have u : f.symm (y 2) ≤ 233 / 100 := hm.le_iff_le.1 (by rw [hsf]; linarith)
  have e : windowHeight (windowSquash f.symm y).2 = f.symm (y 2) := by
    rw [(windowSide_windowSquash _ y).2.2, squashHeight, squashLine_of_abs_le (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring
  rw [e]
  exact ⟨⟨l, u⟩, hsf _⟩

end SkeinStructure.NullType

end
