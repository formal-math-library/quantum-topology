import Canon.AlgebraicGeometry.GromovWitten.ToricInvariant

/-!
# Tangent weights of toric threefolds

A triangle of a toric Calabi-Yau threefold is a fixed point of the torus. The affine chart around it
has three coordinates, on which the torus acts by characters.

## Main results

* `GromovWitten.ToricTriangulation.exists_coordinates_tangentWeight`: the weights of the tangent
  lines are the characters of the coordinates.
-/

namespace GromovWitten.ToricTriangulation

variable (X : ToricTriangulation)

/-- **The tangent weights at a fixed point are the characters of the coordinates of the affine
chart around it.** The characters `m i` are those that are regular on the chart and generate all of
these: they are dual to the rays through the vertices of the triangle, and a character is regular if
it is nonnegative on the rays. The side `i` is the curve on which the coordinates of its two
vertices vanish, so the torus acts on its tangent line by the character of the third vertex. The
torus that fixes the volume form has the one-parameter subgroups of height zero. -/
theorem exists_coordinates_tangentWeight (σ : Fin X.numTriangles) :
    ∃ m : Fin 3 → ((ℤ × ℤ) × ℤ →ₗ[ℤ] ℤ),
      (∀ i j, m i (X.vertex σ j, 1) = if i = j then 1 else 0) ∧
      (∀ f : (ℤ × ℤ) × ℤ →ₗ[ℤ] ℤ, (∀ j, 0 ≤ f (X.vertex σ j, 1)) ↔
        ∃ n : Fin 3 → ℕ, f = ∑ i, n i • m i) ∧
      ∀ i, X.tangentWeight σ i = m (i + 2) ((1, 0), 0) * equivariantParameter 0 +
        m (i + 2) ((0, 1), 0) * equivariantParameter 1 := by
  have h := X.det_eq_one σ
  simp only [planeDet, Prod.fst_sub, Prod.snd_sub] at h
  let m (i : Fin 3) : (ℤ × ℤ) × ℤ →ₗ[ℤ] ℤ :=
    ((X.vertex σ (i + 1)).2 - (X.vertex σ (i + 2)).2) • .fst ℤ ℤ ℤ ∘ₗ .fst ℤ (ℤ × ℤ) ℤ -
    ((X.vertex σ (i + 1)).1 - (X.vertex σ (i + 2)).1) • .snd ℤ ℤ ℤ ∘ₗ .fst ℤ (ℤ × ℤ) ℤ +
    planeDet (X.vertex σ (i + 1)) (X.vertex σ (i + 2)) • .snd ℤ (ℤ × ℤ) ℤ
  have hm : ∀ i x, m i x = ((X.vertex σ (i + 1)).2 - (X.vertex σ (i + 2)).2) * x.1.1 -
      ((X.vertex σ (i + 1)).1 - (X.vertex σ (i + 2)).1) * x.1.2 +
      planeDet (X.vertex σ (i + 1)) (X.vertex σ (i + 2)) * x.2 := fun i x => rfl
  have h1 : ∀ i j, m i (X.vertex σ j, 1) = if i = j then 1 else 0 := by
    intro i j
    rw [hm, planeDet]
    fin_cases i <;> fin_cases j <;> simp <;>
      first | linear_combination h | linear_combination (0 : ℤ) * h
  have h2 : ∀ x, ∑ j, m j x • (X.vertex σ j, (1 : ℤ)) = x := by
    intro x
    simp only [hm, planeDet, Fin.sum_univ_three]
    ext
    · simp
      linear_combination x.1.1 * h
    · simp
      linear_combination x.1.2 * h
    · simp
      linear_combination x.2 * h
  refine ⟨m, h1, fun f => ⟨fun hf => ?_, ?_⟩, fun i => ?_⟩
  · refine ⟨fun i => (f (X.vertex σ i, 1)).toNat, LinearMap.ext fun x => ?_⟩
    conv_lhs => rw [← h2 x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [nsmul_eq_mul, Int.natCast_toNat_eq_self.2 (hf i), smul_eq_mul, mul_comm]
  · rintro ⟨n, rfl⟩ j
    simp [LinearMap.sum_apply, h1]
  · rw [hm, hm, tangentWeight]
    fin_cases i <;> simp <;> ring

end GromovWitten.ToricTriangulation
