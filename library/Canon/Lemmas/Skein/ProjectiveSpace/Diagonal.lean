/-
The curve of slope `(1, 1)` of the torus in real projective three-space is the longitude with one
twist of the framing.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.Helix
import Canon.Lemmas.Skein.ProjectiveSpace.Pairing
import Canon.Lemmas.Skein.TorusLinkClass

/-!
# The diagonal relation in projective space

In the coordinates of the tube around the circle `w = 0` of real projective three-space the
curves of slope `(1, k)` of the torus, pushed to the negative levels, are the helix bands with
`k` turns (`Skein.RP3.map_lower_torusThreaded`).  The helix band with one turn is `(-A³)⁻¹`
times the straight band (`Skein.RP3.mk_link_helix_one`), so in the skein module of the open
solid torus the threaded element `(1, 1)_T` is `-A⁻³` times the longitude `(1, 0)_T`, and the
sum `(1, 1)_T + A⁻³ (1, 0)_T` vanishes there.  Products with it vanish in projective space
(`Skein.RP3.map_torusChart_mul_eq_zero`).

## Main results

* `Skein.RP3.map_lower_torusThreaded`: the curve of slope `(1, k)` as a helix band.
* `Skein.RP3.map_torusChart_mul_diagonal`: the relation `x * ((1, 1)_T + A⁻³ (1, 0)_T) = 0` in
  the skein module of projective space.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.RP3

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The image in the open solid torus `|w| < |z|` of the threaded element `(1, k)_T` of the
torus is the class of the framed knot covered by the helix band with `k` turns of the tube,
`(s, t) ↦ (s, e^t cos 2πks, -e^t sin 2πks)`. -/
theorem map_lower_torusThreaded (k : ℤ)
    {b : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamilyMod tubeLattice b)
    (hbk : ∀ i s t, b i (s, t) = !₂[s, Real.exp t * Real.cos (2 * Real.pi * k * s),
      -(Real.exp t * Real.sin (2 * Real.pi * k * s))]) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (modelOrientation.restrictOpens openSolidA) R A lower (torusThreaded R A (1, k)) =
      SkeinModule.mk (modelOrientation.restrictOpens openSolidA) R A
        (isLatticeCover_tubeA.link hb) := by
  have hcop : IsCoprime (1 : ℤ) k := isCoprime_one_left
  have hlt : (-1 : ℝ) < 1 := by norm_num
  -- the helix band in the torus chart
  have key : ∀ s t : ℝ, lower ((Circle.exp (2 * π * s), Circle.exp (2 * π * k * s)), t) =
      tubeA (b 0 (s, t)) := by
    intro s t
    refine Subtype.ext ?_
    have h := torusChart_down_eq_tube s (-(2 * π * k * s)) t
    rw [neg_neg, cos_neg, sin_neg, mul_neg] at h
    rw [hbk]
    exact h
  rw [← mk_ofSet_torusCurve_prod_Icc R A hcop hlt]
  refine SkeinModule.map_mk_of_coe_eq contMDiff_lower injective_lower preserves_lower ?_
  rw [IsLatticeCover.coe_link, coe_ofSet_torusCurve_prod_Icc hcop hlt]
  ext y
  constructor
  · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    refine ⟨((Circle.exp (2 * π * s), Circle.exp (2 * π * k * s)), t),
      ⟨⟨Circle.exp (2 * π * s), ?_⟩, abs_le.1 ht⟩, ?_⟩
    · have e : 2 * π * k * s = k * (2 * π * s) := by ring
      simp [e, Circle.exp_intCast_mul]
    · rw [key, Subsingleton.elim i 0]
  · rintro ⟨⟨⟨l, m⟩, t⟩, ⟨⟨z, hz⟩, ht⟩, rfl⟩
    obtain ⟨s', rfl⟩ := Circle.exp_surjective z
    have hz' := Prod.ext_iff.1 hz
    simp only [zpow_one] at hz'
    have e : 2 * π * k * (s' / (2 * π)) = k * s' := by
      field_simp
    have e' : 2 * π * (s' / (2 * π)) = s' := by
      field_simp
    refine ⟨b 0 (s' / (2 * π), t), ⟨0, s' / (2 * π), t, abs_le.2 ht, rfl⟩, ?_⟩
    rw [← key, e, e', Circle.exp_intCast_mul, ← hz'.1, ← hz'.2]

/-- **The diagonal relation.**  In the skein module of projective space, the curve of slope
`(1, 1)` of the torus below any element of the skein algebra of the torus is `-A⁻³` times the
longitude `(1, 0)` below it: inside the solid torus `|w| ≤ |z|` the curve of slope `(1, 1)` is
the longitude with one negative twist of its framing. -/
theorem map_torusChart_mul_diagonal
    (x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A
      torusChart (x * (torusThreaded R A (1, 1) +
        (((A⁻¹ : Rˣ) : R) ^ 3) • torusThreaded R A (1, 0))) = 0 := by
  refine map_torusChart_mul_eq_zero ?_ x
  rw [map_add, map_smul,
    map_lower_torusThreaded R A 1 (isBandFamilyMod_helix 1 (left_mem_Icc.2 zero_le_one))
      (fun _ s t => helix_zero_apply 1 s t),
    map_lower_torusThreaded R A 0 (isBandFamilyMod_helix 0 (left_mem_Icc.2 zero_le_one))
      (fun _ s t => helix_zero_apply 0 s t),
    mk_link_helix_one A, ← add_smul]
  have h : (((-(A ^ 3)) ^ (-1 : ℤ) : Rˣ) : R) + ((A⁻¹ : Rˣ) : R) ^ 3 = 0 := by
    rw [zpow_neg_one, ← Units.val_pow_eq_pow_val, inv_neg, Units.val_neg, inv_pow,
      neg_add_cancel]
  rw [h, zero_smul]

end Skein.RP3
