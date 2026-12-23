/-
The deformed commutators of three curves of the once-punctured torus that cross pairwise once.
-/
import Canon.Lemmas.Skein.Punctured.CappingTheorem

/-!
# Deformed commutators in the skein algebra of the once-punctured torus

For two curves of the once-punctured torus that cross once there is a third curve crossing each
of them once, and the classes `x₁`, `x₂`, `x₃` of the three curves satisfy the relations
`A xᵢ xᵢ₊₁ - A⁻¹ xᵢ₊₁ xᵢ = (A² - A⁻²) xᵢ₊₂` of the presentation of Bullock and Przytycki.  The
relations follow from the product rule `x_u x_v = A x_(u + ε v) + A⁻¹ x_(u - ε v)` for slopes
`u`, `v` of determinant one.

## Main results

* `Skein.Punctured.exists_link_deformed_commutators`: the three relations for two curves that
  cross once and a suitable third curve, from the relations for the classes of the curves of
  slopes `u`, `v`, `u + ε v` (`Skein.Punctured.slopeClass_deformed_commutators`).
-/

open scoped Manifold ContDiff

namespace Skein.Punctured

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The relations of the presentation of Bullock and Przytycki, on the once-punctured torus: for
any two curves `K₁`, `K₂` that cross once there is a curve `K₃` crossing each of them once such
that the classes `x₁`, `x₂`, `x₃` of the three curves satisfy
`A xᵢ xᵢ₊₁ - A⁻¹ xᵢ₊₁ xᵢ = (A² - A⁻²) xᵢ₊₂` for the three cyclic choices of the indices. -/
theorem exists_link_deformed_commutators
    (K₁ K₂ : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1)
    (h : Surface.CrossOnce K₁.carrier K₂.carrier) :
    ∃ K₃ : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1,
      Surface.CrossOnce K₃.carrier K₁.carrier ∧ Surface.CrossOnce K₃.carrier K₂.carrier ∧
      (A : R) • (curveClass o' R A K₁.carrier * curveClass o' R A K₂.carrier) -
          ((A⁻¹ : Rˣ) : R) • (curveClass o' R A K₂.carrier * curveClass o' R A K₁.carrier) =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • curveClass o' R A K₃.carrier ∧
      (A : R) • (curveClass o' R A K₂.carrier * curveClass o' R A K₃.carrier) -
          ((A⁻¹ : Rˣ) : R) • (curveClass o' R A K₃.carrier * curveClass o' R A K₂.carrier) =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • curveClass o' R A K₁.carrier ∧
      (A : R) • (curveClass o' R A K₃.carrier * curveClass o' R A K₁.carrier) -
          ((A⁻¹ : Rˣ) : R) • (curveClass o' R A K₁.carrier * curveClass o' R A K₃.carrier) =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • curveClass o' R A K₂.carrier := by
  obtain ⟨c₁, w₁, hc₁, hK₁⟩ := exists_isPLoop_of_link K₁
  obtain ⟨c₂, w₂, hc₂, hK₂⟩ := exists_isPLoop_of_link K₂
  rw [← hK₁, ← hK₂] at h ⊢
  have hd := det_eq_one_or_neg_one_of_crossOnce hc₁ hc₂ h
  obtain ⟨c₃, c₄, hc₃, hc₄, h31, h32, h41, h42⟩ := exists_isPLoop_crossOnce hc₁ hc₂ h
  obtain ⟨ε, -, hε, hP1, -⟩ := exists_sign_unit_slopeClass_relations o' R A
  have hw₁ : w₁ ≠ 0 := by
    rintro rfl
    rcases hd with hd | hd <;> simp at hd
  have hw₂ : w₂ ≠ 0 := by
    rintro rfl
    rcases hd with hd | hd <;> simp at hd
  have hco₂ : IsCoprime w₂.1 w₂.2 := hc₂.isCoprime_of_ne_zero hw₂
  obtain ⟨d, hdd, hdet⟩ : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ w₁.1 * w₂.2 - w₁.2 * w₂.1 = d :=
    ⟨_, hd, rfl⟩
  have hv : w₁.1 * (d • w₂).2 - w₁.2 * (d • w₂).1 = 1 := by
    have e : w₁.1 * (d • w₂).2 - w₁.2 * (d • w₂).1 = d * (w₁.1 * w₂.2 - w₁.2 * w₂.1) := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e, hdet]
    rcases hdd with rfl | rfl <;> norm_num
  have hsv : slopeClass o' R A (d • w₂) = slopeClass o' R A w₂ := by
    rcases hdd with rfl | rfl
    · rw [one_smul]
    · rw [neg_one_smul, slopeClass_neg o' R A hco₂]
  have hη : ε * d = 1 ∨ ε * d = -1 := by
    rcases hε with rfl | rfl <;> rcases hdd with rfl | rfl <;> norm_num
  -- the third curve, of period `w₁ + ε d w₂`
  obtain ⟨cA, hcA, hA1, hA2⟩ : ∃ cA : ℝ → ℝ × ℝ,
      IsPLoop cA (w₁ + (ε * d) • w₂) ∧
      Surface.CrossOnce (pSet ![cA]) (pSet ![c₁]) ∧
      Surface.CrossOnce (pSet ![cA]) (pSet ![c₂]) := by
    rcases hη with e | e
    · exact ⟨c₃, by rwa [e, one_smul], h31, h32⟩
    · exact ⟨c₄, by rwa [e, neg_one_smul, ← sub_eq_add_neg], h41, h42⟩
  have hd0 : d ≠ 0 := by rcases hdd with rfl | rfl <;> norm_num
  have huA : w₁ + (ε * d) • w₂ ≠ 0 := by
    intro h0
    have hdetA : (w₁ + (ε * d) • w₂).1 * w₂.2 - (w₁ + (ε * d) • w₂).2 * w₂.1 = d := by
      rw [← hdet]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    exact hd0 (by rw [← hdetA, h0]; simp)
  obtain ⟨K₃, -, hK₃⟩ := hcA.exists_link
  have e₁ : curveClass o' R A (pSet ![c₁]) = slopeClass o' R A w₁ :=
    hc₁.pClass_eq_slopeClass o' R A hw₁
  have e₂ : curveClass o' R A (pSet ![c₂]) = slopeClass o' R A (d • w₂) := by
    rw [hsv]
    exact hc₂.pClass_eq_slopeClass o' R A hw₂
  have eA : curveClass o' R A K₃.carrier =
      slopeClass o' R A (w₁ + ε • d • w₂) := by
    rw [hK₃, ← mul_smul]
    exact hcA.pClass_eq_slopeClass o' R A huA
  refine ⟨K₃, hK₃ ▸ hA1, hK₃ ▸ hA2, ?_⟩
  rw [e₁, e₂, eA]
  exact slopeClass_deformed_commutators o' R A hε hP1 hv

end Skein.Punctured
