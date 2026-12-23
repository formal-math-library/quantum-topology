/-
The lower half of the square folded onto the square.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.BoundaryMap

/-!
# Doubling the angle

The cone over the double speed perimeter maps the lower half of the square onto the square.  Only
opposite points of the horizontal diameter get the same image, and the cone over the perimeter at
half speed from the left is a section.

## Main definitions and results

* `LowDimensionalTopology.Tower.doubling`, `LowDimensionalTopology.Tower.halving`.
* `LowDimensionalTopology.Tower.doubling_eq`: the points with one image.
-/

open Set Metric

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The cone over the perimeter at double speed. -/
def doubling : ℝ × ℝ → ℝ × ℝ :=
  radial 0 (loopMap fun u => perimeter (2 * u))

/-- The cone over the perimeter at half speed from the left. -/
def halving : ℝ × ℝ → ℝ × ℝ :=
  radial 0 (loopMap fun u => perimeter (1 / 2 + u / 2))

/-- The right end of the diameter. -/
theorem perimeter_zero : perimeter 0 = (1, 0) := by
  norm_num [perimeter, perimeterWave, show Int.fract (3 / 4 : ℝ) = 3 / 4 by norm_num,
    show Int.fract (-(1 / 4) : ℝ) = 3 / 4 by rw [Int.fract]; norm_num]

/-- The left end of the diameter. -/
theorem perimeter_half : perimeter (1 / 2) = (-1, 0) := by
  norm_num [perimeter, perimeterWave, show Int.fract (1 / 2 : ℝ) = 1 / 2 by norm_num,
    show Int.fract (1 / 4 : ℝ) = 1 / 4 by norm_num]

/-- The lower half of the perimeter. -/
theorem perimeter_snd_nonpos {u : ℝ} (h0 : 1 / 2 ≤ u) (h1 : u ≤ 1) : (perimeter u).2 ≤ 0 := by
  rcases h1.eq_or_lt with rfl | hlt
  · rw [show perimeter 1 = perimeter 0 by simpa using perimeter_add_intCast 0 1, perimeter_zero]
  obtain ⟨a, e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, e⟩ :=
      perimeter_cases (by linarith) hlt <;> (rw [e]; linarith)

/-- The parameter in the lower half of the boundary. -/
theorem perimeterArg_of_snd_nonpos {x : ℝ × ℝ} (hx : ‖x‖ = 1) (h : x.2 ≤ 0) :
    perimeterArg x = 0 ∨ 1 / 2 ≤ perimeterArg x := by
  obtain ⟨⟨h0, h1⟩, hu⟩ := perimeterArg_spec hx
  rw [← hu] at h
  obtain ⟨a, e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, e⟩ := perimeter_cases h0 h1 <;>
    rw [e] at h
  · exact .inl (le_antisymm (by linarith) h0)
  all_goals exact .inr (by linarith)

/-- The double speed loop at a parameter. -/
theorem loopMap_double (u : ℝ) :
    loopMap (fun u => perimeter (2 * u)) (perimeter u) = perimeter (2 * u) := by
  rw [loopMap, perimeterArg_perimeter, Int.fract,
    show 2 * (u - ⌊u⌋) = 2 * u + ((-(2 * ⌊u⌋) : ℤ) : ℝ) by push_cast; ring, perimeter_add_intCast]

/-- The doubling keeps the norm. -/
theorem norm_doubling (y : ℝ × ℝ) : ‖doubling y‖ = ‖y‖ :=
  norm_radial (fun _ _ => norm_perimeter _) y

/-- The halving keeps the norm. -/
theorem norm_halving (y : ℝ × ℝ) : ‖halving y‖ = ‖y‖ :=
  norm_radial (fun _ _ => norm_perimeter _) y

/-- The doubling is continuous. -/
theorem continuous_doubling : Continuous doubling :=
  continuous_radial _ (continuousOn_loopMap (by fun_prop)
    (by simpa using (perimeter_add_intCast 0 2).symm))

/-- The halving is a section of the doubling. -/
theorem doubling_halving (y : ℝ × ℝ) : doubling (halving y) = y := by
  rw [doubling, halving,
    radial_comp (g := loopMap fun u => perimeter (1 / 2 + u / 2)) fun _ _ => norm_perimeter _]
  refine radial_id (fun x hx => ?_) y
  show loopMap _ (perimeter (1 / 2 + perimeterArg x / 2)) = x
  rw [loopMap_double, show 2 * (1 / 2 + perimeterArg x / 2) = perimeterArg x + ((1 : ℤ) : ℝ) by
    push_cast; ring, perimeter_add_intCast, (perimeterArg_spec hx).2]

/-- The halving maps to the lower half. -/
theorem halving_snd_nonpos (y : ℝ × ℝ) : (halving y).2 ≤ 0 := by
  obtain ⟨x, hx, hy⟩ := exists_smul_eq y
  rw [halving, hy, radial_smul (norm_nonneg _) hx, sub_zero, zero_add, Prod.smul_snd, smul_eq_mul,
    loopMap]
  exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (perimeter_snd_nonpos
    (by linarith [(perimeterArg_spec hx).1.1]) (by linarith [(perimeterArg_spec hx).1.2]))

/-- The doubling on the boundary. -/
theorem doubling_perimeter (u : ℝ) : doubling (perimeter u) = perimeter (2 * u) := by
  rw [doubling, radial_eq (norm_perimeter u), loopMap_double]

/-- Opposite points of the diameter have one image. -/
theorem doubling_neg_diameter (a : ℝ) : doubling (-a, 0) = doubling (a, 0) := by
  have key : ∀ b : ℝ, 0 ≤ b → doubling (b, 0) = doubling (-b, 0) := fun b hb => by
    have h : ∀ u, doubling (b • perimeter u) = b • perimeter (2 * u) := fun u => by
      rw [doubling, radial_smul hb (norm_perimeter u), loopMap_double, sub_zero, zero_add]
    have h1 := h 0
    have h2 := h (1 / 2)
    rw [perimeter_zero, Prod.smul_mk, mul_zero, perimeter_zero] at h1
    rw [perimeter_half, Prod.smul_mk,
      show perimeter (2 * (1 / 2)) = perimeter 0 by simpa using perimeter_add_intCast 0 1,
      perimeter_zero] at h2
    simp only [smul_eq_mul, mul_one, mul_zero, mul_neg] at h1 h2
    rw [h1, h2]
  rcases le_total 0 a with h | h
  · exact (key a h).symm
  · simpa using key (-a) (by linarith)

/-- **The fibres of the doubling.**  Two points of the lower half with one image are equal or
opposite points of the diameter. -/
theorem doubling_eq {y y' : ℝ × ℝ} (hy : y.2 ≤ 0) (hy' : y'.2 ≤ 0)
    (h : doubling y = doubling y') : y = y' ∨ y.2 = 0 ∧ y' = -y := by
  have hn : ‖y‖ = ‖y'‖ := by simpa [norm_doubling] using congrArg norm h
  obtain ⟨x, hx, hyx⟩ := exists_smul_eq y
  obtain ⟨x', hx', hyx'⟩ := exists_smul_eq y'
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · exact .inl ((norm_eq_zero.1 h0.symm).trans
      (norm_eq_zero.1 (hn.symm.trans h0.symm)).symm)
  rw [hyx, hyx', ← hn, doubling, radial_smul (norm_nonneg _) hx, radial_smul (norm_nonneg _) hx',
    sub_zero, sub_zero, zero_add, zero_add] at h
  have h2 := congrArg perimeterArg (smul_right_injective _ h0.ne' h)
  simp only [loopMap, perimeterArg_perimeter] at h2
  have hneg : ∀ {r : ℝ} {z w : ℝ × ℝ}, z = r • w → 0 < r → z.2 ≤ 0 → w.2 ≤ 0 :=
    fun e hr hz => by
      rw [e, Prod.smul_snd, smul_eq_mul] at hz
      exact nonpos_of_mul_nonpos_right hz hr |>.trans le_rfl
  obtain ⟨hm, hxu⟩ := perimeterArg_spec hx
  obtain ⟨hm', hxu'⟩ := perimeterArg_spec hx'
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 h2
  rw [hyx, hyx', ← hn, ← hxu, ← hxu']
  rcases perimeterArg_of_snd_nonpos hx (hneg hyx h0 hy) with a | a <;>
    rcases perimeterArg_of_snd_nonpos hx' (hneg hyx' (hn ▸ h0) hy') with b | b
  · exact .inl (by rw [a, b])
  · have : perimeterArg x' = 1 / 2 := by
      have h1 : z = -1 := by
        have l : z < 0 := by exact_mod_cast (show (z : ℝ) < 0 by linarith [hm'.2])
        have g : -2 < z := by exact_mod_cast (show (-2 : ℝ) < z by linarith [hm'.2])
        omega
      rw [h1] at hz; push_cast at hz; linarith
    refine .inr ?_
    rw [a, this, perimeter_zero, perimeter_half]
    simp
  · have : perimeterArg x = 1 / 2 := by
      have h1 : z = 1 := by
        have l : z < 2 := by exact_mod_cast (show (z : ℝ) < 2 by linarith [hm.2])
        have g : 0 < z := by exact_mod_cast (show (0 : ℝ) < z by linarith [hm.2])
        omega
      rw [h1] at hz; push_cast at hz; linarith
    refine .inr ?_
    rw [b, this, perimeter_zero, perimeter_half]
    simp
  · have h1 : z = 0 := by
      have l : z < 1 := by exact_mod_cast (show (z : ℝ) < 1 by linarith [hm.2, hm'.2])
      have g : -1 < z := by exact_mod_cast (show (-1 : ℝ) < z by linarith [hm.2, hm'.2])
      omega
    rw [h1, Int.cast_zero] at hz
    exact .inl (by rw [show perimeterArg x = perimeterArg x' by linarith])

/-- The pieces of the doubling. -/
theorem hasPiecesOn_doubling : HasPiecesOn (coneBound 48) doubling univ := by
  have h : HasPiecesOn (2 * 24) (fun u => perimeter (2 * u)) (Icc 0 1) := by
    let A : ℝ →ᵃ[ℝ] ℝ := (2 : ℝ) • AffineMap.id ℝ ℝ
    let B : ℝ →ᵃ[ℝ] ℝ := (2 : ℝ) • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (-1 : ℝ)
    refine ((HasPiecesOn.union (hasPiecesOn_perimeter.comp
      (hasPiecesOn_affine A (Icc (0 : ℝ) (1 / 2))) fun u hu => ?_)
      ((hasPiecesOn_perimeter.comp (hasPiecesOn_affine B (Icc (1 / 2 : ℝ) 1)) fun u hu => ?_).congr
        (g := fun u => perimeter (2 * u)) fun u _ => ?_)).mono_set
          (by rw [Icc_union_Icc_eq_Icc] <;> norm_num)).mono
            (by norm_num : 4 * 6 * 1 + 4 * 6 * 1 ≤ 2 * 24)
    · show 2 * u ∈ Icc 0 1
      constructor <;> linarith [hu.1, hu.2]
    · show 2 * u + -1 ∈ Icc 0 1
      constructor <;> linarith [hu.1, hu.2]
    · show perimeter (2 * u + -1) = perimeter (2 * u)
      rw [← perimeter_add_intCast (2 * u + -1) 1]
      push_cast; ring_nf
  exact (h.loopMap.radial 0).mono (by unfold coneBound; norm_num)

/-- The pieces of the halving. -/
theorem hasPiecesOn_halving : HasPiecesOn (coneBound 48) halving univ := by
  have h : HasPiecesOn (4 * 6 * 1) (fun u => perimeter (1 / 2 + u / 2)) (Icc 0 1) := by
    let A : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ (1 / 2 : ℝ) + (1 / 2 : ℝ) • AffineMap.id ℝ ℝ
    refine (hasPiecesOn_perimeter.comp (hasPiecesOn_affine A (Icc (0 : ℝ) 1))
      fun u hu => ?_).congr fun u _ => ?_
    · show 1 / 2 + 1 / 2 * u ∈ Icc 0 1
      constructor <;> linarith [hu.1, hu.2]
    · show perimeter (1 / 2 + 1 / 2 * u) = perimeter (1 / 2 + u / 2)
      ring_nf
  exact (h.loopMap.radial 0).mono (by unfold coneBound; norm_num)

end LowDimensionalTopology.Tower
