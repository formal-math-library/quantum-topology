/-
The product of two curves of the torus that cross twice.
-/
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Skein.CheckerAssembly
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# The product of two curves of the torus crossing twice

For integers with `p * s - q * r = 1`, the curves of slopes `(p + r, q + s)` and
`(p - r, q - s)` of the torus cross twice.  In the coordinates of the half frame
`((p + r) / 2, (q + s) / 2)`, `((r - p) / 2, (s - q) / 2)` of the plane, whose covering of the
thickened torus has the checkerboard lattice as deck group, they are the two coordinate axes,
and the curves of slopes `(r, s)` and `(p, q)` are the diagonal and the antidiagonal.

## Main results

* `Skein.curveClass_torusCurve_add_mul_sub_of_det_eq_one`: in the skein algebra of the torus,
  `(p + r, q + s) * (p - r, q - s) = A⁻² ((p, q)² - 2) + A² ((r, s)² - 2)` for
  `p * s - q * r = 1`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- For the half frame of the integer frame `(p, q)`, `(r, s)`, the covering maps the vertical
strip over the first coordinate axis onto the product of the curve of slope `(p + r, q + s)`
with the segment of heights. -/
theorem frameCover_half_image_fst_axis (p q r s : ℤ) (a b : ℝ) :
    frameCover (((p : ℝ) + r) / 2, ((q : ℝ) + s) / 2) (((r : ℝ) - p) / 2, ((s : ℝ) - q) / 2) ''
        {x | x 1 = 0 ∧ x 2 ∈ Icc a b} = torusCurve (p + r) (q + s) ×ˢ Icc a b := by
  have hv : (2 : ℝ) • (((p : ℝ) + r) / 2, ((q : ℝ) + s) / 2) +
      (0 : ℝ) • (((r : ℝ) - p) / 2, ((s : ℝ) - q) / 2) =
        (((p + r : ℤ) : ℝ), ((q + s : ℤ) : ℝ)) := by
    ext <;> simp <;> ring
  rw [← frameCover_image_line hv a b]
  congr 1
  ext x
  simp only [mul_zero, mem_ofPred_eq, and_congr_left_iff]
  intro _
  constructor
  · intro h
    exact ⟨x 0 / 2, by ring, h⟩
  · rintro ⟨t, -, h1⟩
    exact h1

/-- For the half frame, the covering maps the vertical strip over the second coordinate axis
onto the product of the curve of slope `(p - r, q - s)` with the segment of heights. -/
theorem frameCover_half_image_snd_axis (p q r s : ℤ) (a b : ℝ) :
    frameCover (((p : ℝ) + r) / 2, ((q : ℝ) + s) / 2) (((r : ℝ) - p) / 2, ((s : ℝ) - q) / 2) ''
        {x | x 0 = 0 ∧ x 2 ∈ Icc a b} = torusCurve (p - r) (q - s) ×ˢ Icc a b := by
  have hv : (0 : ℝ) • (((p : ℝ) + r) / 2, ((q : ℝ) + s) / 2) +
      (-2 : ℝ) • (((r : ℝ) - p) / 2, ((s : ℝ) - q) / 2) =
        (((p - r : ℤ) : ℝ), ((q - s : ℤ) : ℝ)) := by
    ext <;> simp <;> ring
  rw [← frameCover_image_line hv a b]
  congr 1
  ext x
  simp only [mul_zero, mem_ofPred_eq, and_congr_left_iff]
  intro _
  constructor
  · intro h
    exact ⟨-(x 1 / 2), h, by ring⟩
  · rintro ⟨t, h0, -⟩
    exact h0

/-- For the half frame, the covering maps the vertical strip over the diagonal onto the product
of the curve of slope `(r, s)` with the segment of heights. -/
theorem frameCover_half_image_diagonal (p q r s : ℤ) (a b : ℝ) :
    frameCover (((p : ℝ) + r) / 2, ((q : ℝ) + s) / 2) (((r : ℝ) - p) / 2, ((s : ℝ) - q) / 2) ''
        {x | x 0 = x 1 ∧ x 2 ∈ Icc a b} = torusCurve r s ×ˢ Icc a b := by
  have hv : (1 : ℝ) • (((p : ℝ) + r) / 2, ((q : ℝ) + s) / 2) +
      (1 : ℝ) • (((r : ℝ) - p) / 2, ((s : ℝ) - q) / 2) = ((r : ℝ), (s : ℝ)) := by
    ext <;> simp <;> ring
  rw [← frameCover_image_line hv a b]
  congr 1
  ext x
  simp only [mul_one, mem_ofPred_eq, and_congr_left_iff]
  intro _
  constructor
  · intro h
    exact ⟨x 0, rfl, h.symm⟩
  · rintro ⟨t, h0, h1⟩
    rw [h0, h1]

/-- For the half frame, the covering maps the vertical strip over the antidiagonal onto the
product of the curve of slope `(p, q)` with the segment of heights. -/
theorem frameCover_half_image_antidiagonal (p q r s : ℤ) (a b : ℝ) :
    frameCover (((p : ℝ) + r) / 2, ((q : ℝ) + s) / 2) (((r : ℝ) - p) / 2, ((s : ℝ) - q) / 2) ''
        {x | x 0 = -x 1 ∧ x 2 ∈ Icc a b} = torusCurve p q ×ˢ Icc a b := by
  have hv : (1 : ℝ) • (((p : ℝ) + r) / 2, ((q : ℝ) + s) / 2) +
      (-1 : ℝ) • (((r : ℝ) - p) / 2, ((s : ℝ) - q) / 2) = ((p : ℝ), (q : ℝ)) := by
    ext <;> simp <;> ring
  rw [← frameCover_image_line hv a b]
  congr 1
  ext x
  simp only [mul_one, mul_neg, mem_ofPred_eq, and_congr_left_iff]
  intro _
  constructor
  · intro h
    exact ⟨x 0, rfl, by rw [h]; simp⟩
  · rintro ⟨t, h0, h1⟩
    rw [h0, h1]
    simp

/-- The underlying set of the stack of the vertical bands over two curves of coprime slopes of
the torus. -/
theorem coe_stack_ofSet_torusCurve {p q r s : ℤ} (h₁ : IsCoprime p q) (h₂ : IsCoprime r s) :
    (((FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (torusCurve p q ×ˢ Icc (-1 : ℝ) 1)).stack
      (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (torusCurve r s ×ˢ Icc (-1 : ℝ) 1)) :
        FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)) :
          Set ((Circle × Circle) × ℝ)) =
      torusCurve p q ×ˢ Icc (Real.exp (-1)) (Real.exp 1) ∪
        torusCurve r s ×ˢ Icc (-Real.exp (- -1)) (-Real.exp (-1)) := by
  have hI : (-1 : ℝ) < 1 := by norm_num
  rw [FramedLink.coe_stack, coe_ofSet_torusCurve_prod_Icc h₁ hI,
    coe_ofSet_torusCurve_prod_Icc h₂ hI, prodMap_image_prod, prodMap_image_prod, image_id,
    image_id, Height.image_up_Icc, Height.image_down_Icc]

/-- The product of the classes of the curves of slopes `(p + r, q + s)` and `(p - r, q - s)`
of the torus, for `p * s - q * r = 1`, from the value of two bands crossing twice through a
covering with the checkerboard lattice as deck group. -/
theorem curveClass_torusCurve_add_mul_sub_of_doubleCross (R : Type*) [CommRing R] (A : Rˣ)
    {p q r s : ℤ} (h : p * s - q * r = 1)
    (H : ∀ {a b c d a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ : ℝ}, a < b → c < d → d < a → a₀ < b₀ → c₀ < d₀ →
      d₀ < a₀ → a₁ < b₁ → c₁ < d₁ → d₁ < a₁ →
      ∀ {L L00 Lii : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)},
      (L : Set ((Circle × Circle) × ℝ)) =
        frameCover (((p : ℝ) + r) / 2, ((q : ℝ) + s) / 2)
          (((r : ℝ) - p) / 2, ((s : ℝ) - q) / 2) ''
            ({x | x 1 = 0 ∧ x 2 ∈ Icc a b} ∪ {x | x 0 = 0 ∧ x 2 ∈ Icc c d}) →
      (L00 : Set ((Circle × Circle) × ℝ)) =
        frameCover (((p : ℝ) + r) / 2, ((q : ℝ) + s) / 2)
          (((r : ℝ) - p) / 2, ((s : ℝ) - q) / 2) ''
            ({x | x 0 = x 1 ∧ x 2 ∈ Icc a₀ b₀} ∪ {x | x 0 = x 1 ∧ x 2 ∈ Icc c₀ d₀}) →
      (Lii : Set ((Circle × Circle) × ℝ)) =
        frameCover (((p : ℝ) + r) / 2, ((q : ℝ) + s) / 2)
          (((r : ℝ) - p) / 2, ((s : ℝ) - q) / 2) ''
            ({x | x 0 = -x 1 ∧ x 2 ∈ Icc a₁ b₁} ∪ {x | x 0 = -x 1 ∧ x 2 ∈ Icc c₁ d₁}) →
      SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L =
        (A : R) ^ 2 • SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L00 +
          ((A⁻¹ : Rˣ) : R) ^ 2 •
            SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A Lii -
          (2 * ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
            SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A ∅) :
    curveClass Surface.torusOrientation R A (torusCurve (p + r) (q + s)) *
        curveClass Surface.torusOrientation R A (torusCurve (p - r) (q - s)) =
      ((A ^ (-2 : ℤ) : Rˣ) : R) •
          (curveClass Surface.torusOrientation R A (torusCurve p q) ^ 2 - 2) +
        ((A ^ (2 : ℤ) : Rˣ) : R) •
          (curveClass Surface.torusOrientation R A (torusCurve r s) ^ 2 - 2) := by
  have h1 : IsCoprime p q := ⟨s, -r, by linarith⟩
  have h2 : IsCoprime r s := ⟨-q, p, by linarith⟩
  have h3 : IsCoprime (p + r) (q + s) := ⟨s, -r, by linarith⟩
  have h4 : IsCoprime (p - r) (q - s) := ⟨s, -r, by linarith⟩
  have hab : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
  have hcd : -Real.exp (- -1) < -Real.exp (-1) := neg_lt_neg (Real.exp_lt_exp.2 (by norm_num))
  have hda : -Real.exp (-1) < Real.exp (-1) := by linarith [Real.exp_pos (-1 : ℝ)]
  have key := H hab hcd hda hab hcd hda hab hcd hda
    (L := (FramedLink.ofSet _ (torusCurve (p + r) (q + s) ×ˢ Icc (-1 : ℝ) 1)).stack
      (FramedLink.ofSet _ (torusCurve (p - r) (q - s) ×ˢ Icc (-1 : ℝ) 1)))
    (L00 := (FramedLink.ofSet _ (torusCurve r s ×ˢ Icc (-1 : ℝ) 1)).stack
      (FramedLink.ofSet _ (torusCurve r s ×ˢ Icc (-1 : ℝ) 1)))
    (Lii := (FramedLink.ofSet _ (torusCurve p q ×ˢ Icc (-1 : ℝ) 1)).stack
      (FramedLink.ofSet _ (torusCurve p q ×ˢ Icc (-1 : ℝ) 1)))
    (by rw [coe_stack_ofSet_torusCurve h3 h4, image_union, frameCover_half_image_fst_axis,
      frameCover_half_image_snd_axis])
    (by rw [coe_stack_ofSet_torusCurve h2 h2, image_union, frameCover_half_image_diagonal,
      frameCover_half_image_diagonal])
    (by rw [coe_stack_ofSet_torusCurve h1 h1, image_union, frameCover_half_image_antidiagonal,
      frameCover_half_image_antidiagonal])
  have hA2 : ((A ^ (2 : ℤ) : Rˣ) : R) = (A : R) ^ 2 := by
    rw [zpow_ofNat, Units.val_pow_eq_pow_val]
  have hA2' : ((A ^ (-2 : ℤ) : Rˣ) : R) = ((A⁻¹ : Rˣ) : R) ^ 2 := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
  have h2' : (2 : SkeinAlgebra Surface.torusOrientation R A) =
      (2 : R) • SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A ∅ := by
    rw [← SkeinAlgebra.one_def, ofNat_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
  rw [hA2, hA2', pow_two (curveClass Surface.torusOrientation R A (torusCurve p q)),
    pow_two (curveClass Surface.torusOrientation R A (torusCurve r s)), h2']
  simp only [curveClass_of_boundaryless]
  rw [SkeinAlgebra.mk_mul_mk, SkeinAlgebra.mk_mul_mk, SkeinAlgebra.mk_mul_mk, key]
  simp only [smul_sub, smul_smul, mul_add, add_smul, mul_comm _ (2 : R)]
  abel

/-- **The product of two curves of the torus crossing twice.**  For `p * s - q * r = 1`, in the
skein algebra of the torus,
`(p + r, q + s) * (p - r, q - s) = A⁻² ((p, q)² - 2) + A² ((r, s)² - 2)`:
resolving the two crossings leaves two parallel copies of the curve of slope `(r, s)`, two
parallel copies of the curve of slope `(p, q)`, and twice a trivial loop. -/
theorem curveClass_torusCurve_add_mul_sub_of_det_eq_one (R : Type*) [CommRing R] (A : Rˣ)
    {p q r s : ℤ} (h : p * s - q * r = 1) :
    curveClass Surface.torusOrientation R A (torusCurve (p + r) (q + s)) *
        curveClass Surface.torusOrientation R A (torusCurve (p - r) (q - s)) =
      ((A ^ (-2 : ℤ) : Rˣ) : R) •
          (curveClass Surface.torusOrientation R A (torusCurve p q) ^ 2 - 2) +
        ((A ^ (2 : ℤ) : Rˣ) : R) •
          (curveClass Surface.torusOrientation R A (torusCurve r s) ^ 2 - 2) :=
  curveClass_torusCurve_add_mul_sub_of_doubleCross R A h
    fun hab hcd hda hab₀ hcd₀ hda₀ hab₁ hcd₁ hda₁ _ _ _ hL hL00 hLii =>
      (isLatticeCover_frameCover_half h).mk_doubleCross (preserves_frameCover_half h) R A
        hab hcd hda hab₀ hcd₀ hda₀ hab₁ hcd₁ hda₁ hL hL00 hLii

end Skein
