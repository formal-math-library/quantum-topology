/-
A change of frame which keeps the plane of the first two fields on the ends keeps the degree.
-/
import Canon.Lemmas.Manifold.SmoothGramSchmidt
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Horizontal

/-!
# Changes of frame which keep the horizontal plane on the ends

Let two maps to the sphere be related by a field of matrices of positive determinant whose first
two rows are horizontal outside a compact set: the coordinates of one field in two frames with
the same plane of the first two fields on the ends.  The orthonormalised rows are a rotation
about the vertical on the ends, where its angular velocity is vertical, so neither the rotation
nor the step between the two maps leaves a term at infinity.

## Main results

* `SeibergWitten.Cylinder.integral_sum_mul_areaComponent_rows_eq`: rotations.
* `SeibergWitten.Cylinder.integral_sum_mul_areaComponent_eq_of_smul`: changes of frame.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Manifold Matrix MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

/-- A vector orthogonal to two horizontal vectors of a positive triple is vertical. -/
theorem eq_zero_of_orthogonal_horizontal {a b c p : Fin 3 → ℝ} (ha : a 2 = 0) (hb : b 2 = 0)
    (h : 0 < a ⬝ᵥ (b ⨯₃ c)) (hpa : p ⬝ᵥ a = 0) (hpb : p ⬝ᵥ b = 0) : p 0 = 0 ∧ p 1 = 0 := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply, ha, hb] at h hpa hpb
  have hD : a 0 * b 1 - a 1 * b 0 ≠ 0 := fun h0 =>
    h.ne' (by linear_combination c 2 * h0)
  exact ⟨(mul_eq_zero.1 (show p 0 * (a 0 * b 1 - a 1 * b 0) = 0 by
      linear_combination b 1 * hpa - a 1 * hpb)).resolve_right hD,
    (mul_eq_zero.1 (show p 1 * (a 0 * b 1 - a 1 * b 0) = 0 by
      linear_combination a 0 * hpb - b 0 * hpa)).resolve_right hD⟩

/-- The cross product of two horizontal vectors, or of two vertical ones, pairs to zero with a
horizontal vector. -/
theorem dotProduct_cross_eq_zero_of_vertical {n a b : Fin 3 → ℝ} (ha : a 0 = 0) (ha' : a 1 = 0)
    (hb : b 0 = 0) (hb' : b 1 = 0) : n ⬝ᵥ (a ⨯₃ b) = 0 := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply, ha, ha', hb, hb']

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **A rotation about the vertical on the ends.** -/
theorem integral_sum_mul_areaComponent_rows_eq
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {η : Fin 3 → M → ℝ}
    (hη : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (η l)) (hcl : ∀ k x, frameCurl he η k x = 0)
    {n : M → Fin 3 → ℝ} (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    {q : Fin 3 → M → Fin 3 → ℝ} (hq : ∀ i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (q i))
    (hqo : ∀ x i j, q i x ⬝ᵥ q j x = if i = j then 1 else 0)
    (hdet : ∀ x, (Matrix.of fun i => q i x).det = 1) {K : Set M} (hK : IsCompact K)
    (h2 : ∀ x ∉ K, n x 2 = 0) (hq0 : ∀ x ∉ K, q 0 x 2 = 0) (hq1 : ∀ x ∉ K, q 1 x 2 = 0)
    (hq20 : ∀ x ∉ K, q 2 x 0 = 0) (hq21 : ∀ x ∉ K, q 2 x 1 = 0) :
    ∫ x, ∑ k, η k x * areaComponent e (fun y j => q j y ⬝ᵥ n y) (k + 1) (k + 2) x ∂frameVolume e =
      ∫ x, ∑ k, η k x * areaComponent e n (k + 1) (k + 2) x ∂frameVolume e := by
  have hE : ∀ l, ContMDiff I I.tangent ∞ fun x => (⟨x, e l x⟩ : TangentBundle I M) :=
    fun l => contMDiff_totalSpace_of_isLocalFrameOn he l
  set β : Fin 3 → M → ℝ := fun l y => n y ⬝ᵥ angularVelocity e q l y with hβ
  have hβs : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (β l) :=
    fun l => contMDiff_dotProduct hn (contMDiff_angularVelocity hE hq l)
  have hβ0 : ∀ x ∉ K, ∀ l, β l x = 0 := by
    intro x hx l
    have md : ∀ j, MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (q j) x :=
      fun j => (hq j x).mdifferentiableAt (by simp)
    have hev : ∀ {p : M → Prop}, (∀ y ∉ K, p y) → ∀ᶠ y in 𝓝 x, p y :=
      fun h => eventually_of_notMem_isCompact hK h hx
    simp only [hβ, angularVelocity, dotProduct_smul, Fin.sum_univ_three, dotProduct_add]
    rw [dotProduct_cross_eq_zero_of_horizontal (h2 x hx)
        (frameDeriv_apply_eq_zero (md 0) (hev hq0) l) (hq0 x hx),
      dotProduct_cross_eq_zero_of_horizontal (h2 x hx)
        (frameDeriv_apply_eq_zero (md 1) (hev hq1) l) (hq1 x hx),
      dotProduct_cross_eq_zero_of_vertical (frameDeriv_apply_eq_zero (md 2) (hev hq20) l)
        (frameDeriv_apply_eq_zero (md 2) (hev hq21) l) (hq20 x hx) (hq21 x hx)]
    simp
  have hn' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y j => q j y ⬝ᵥ n y :=
    contMDiff_pi_space.2 fun j => contMDiff_dotProduct (hq j) hn
  have h2' : ∀ x ∉ K, q 2 x ⬝ᵥ n x = 0 := fun x hx => by
    simp [dotProduct, Fin.sum_univ_three, hq20 x hx, hq21 x hx, h2 x hx]
  rw [← sub_eq_zero, ← integral_sub (integrable_sum_mul_areaComponent he hη hn' hK h2')
    (integrable_sum_mul_areaComponent he hη hn hK h2), ← neg_eq_zero, ← integral_neg,
    ← integral_sum_mul_frameCurl_eq_zero he hη hβs hcl hK hβ0]
  congr 1
  funext x
  rw [neg_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := dotProduct_cross_frameDeriv_rows he hq hqo hdet hn hn1 (k + 1) (k + 2) x
  unfold areaComponent frameCurl
  rw [h]
  simp only [hβ]
  ring

/-- **A change of frame which keeps the plane on the ends.**  If `n` is a positive multiple of
`∑ i, n' i • a i` for a positive triple `a` whose first two members are horizontal outside a
compact set, where `n'` is horizontal too, then `n` and `n'` pair equally. -/
theorem integral_sum_mul_areaComponent_eq_of_smul
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {η : Fin 3 → M → ℝ}
    (hη : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (η l)) (hcl : ∀ k x, frameCurl he η k x = 0)
    {n n' : M → Fin 3 → ℝ} (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n') (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    (hn'1 : ∀ x, n' x ⬝ᵥ n' x = 1) {a : Fin 3 → M → Fin 3 → ℝ}
    (ha : ∀ i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (a i))
    (hdet : ∀ x, 0 < a 0 x ⬝ᵥ (a 1 x ⨯₃ a 2 x))
    (hrel : ∀ x, ∃ c : ℝ, 0 < c ∧ n x = c • ∑ i, n' x i • a i x) {K : Set M} (hK : IsCompact K)
    (ha0 : ∀ x ∉ K, a 0 x 2 = 0) (ha1 : ∀ x ∉ K, a 1 x 2 = 0) (h2 : ∀ x ∉ K, n' x 2 = 0) :
    ∫ x, ∑ k, η k x * areaComponent e n (k + 1) (k + 2) x ∂frameVolume e =
      ∫ x, ∑ k, η k x * areaComponent e n' (k + 1) (k + 2) x ∂frameVolume e := by
  obtain ⟨q, hq, hqo, -, hqa, hpos, hq1⟩ := exists_contMDiff_orthonormal_triangular I ha hdet
  have hqdet : ∀ x, (Matrix.of fun i => q i x).det = 1 := by
    intro x
    rw [← hq1 x, triple_product_eq_det]
    congr 1
    ext i j
    fin_cases i <;> rfl
  have h2n : ∀ x ∉ K, n x 2 = 0 := by
    intro x hx
    obtain ⟨c, -, hc⟩ := hrel x
    simp [hc, Fin.sum_univ_three, ha0 x hx, ha1 x hx, h2 x hx]
  have hq2 : ∀ x ∉ K, q 2 x 0 = 0 ∧ q 2 x 1 = 0 := fun x hx =>
    eq_zero_of_orthogonal_horizontal (ha0 x hx) (ha1 x hx) (hdet x) (hqa x 0 2 (by decide))
      (hqa x 1 2 (by decide))
  have hqh : ∀ i, i ≠ 2 → ∀ x ∉ K, q i x 2 = 0 := by
    intro i hi x hx
    have h := hqo x i 2
    have h22 := hqo x 2 2
    simp [dotProduct, Fin.sum_univ_three, (hq2 x hx).1, (hq2 x hx).2, hi] at h h22
    rcases h with h | h
    · exact h
    · simp [h] at h22
  set n'' : M → Fin 3 → ℝ := fun y j => q j y ⬝ᵥ n y with hn''def
  have hn'' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n'' :=
    contMDiff_pi_space.2 fun j => contMDiff_dotProduct (hq j) hn
  have hn''1 : ∀ x, n'' x ⬝ᵥ n'' x = 1 := fun x => by
    rw [← hn1 x]
    exact dotProduct_coord_self_of_orthonormal (hqo x) (n x)
  have hna : ∀ x, 1 + n'' x ⬝ᵥ n' x ≠ 0 := by
    intro x
    obtain ⟨c, hc, hx⟩ := hrel x
    exact one_add_dotProduct_coord_ne_zero_of_triangular (hqo x) (hqa x) (hpos x) (hn'1 x) hc hx
      (hn1 x)
  have h2'' : ∀ x ∉ K, n'' x 2 = 0 := fun x hx => by
    simp [hn''def, dotProduct, Fin.sum_univ_three, (hq2 x hx).1, (hq2 x hx).2, h2n x hx]
  rw [← integral_sum_mul_areaComponent_rows_eq he hη hcl hn hn1 hq hqo hqdet hK h2n
    (hqh 0 (by decide)) (hqh 1 (by decide)) (fun x hx => (hq2 x hx).1) (fun x hx => (hq2 x hx).2)]
  exact integral_sum_mul_areaComponent_eq_of_ne_antipodal he hη hcl hn'' hn' hn''1 hn'1 hna hK
    h2'' h2

end SeibergWitten.Cylinder

end
