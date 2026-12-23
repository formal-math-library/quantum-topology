/-
The lengths that belong to coordinates along the lines of an exact field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Coordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExactField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UnitFrames
import Canon.Lemmas.SeibergWitten.Reduction.Main

/-!
# Lengths along lines

Let coordinates run along the lines of an exact field. A field with the same two-form has length one
there and a given quarter turn if and only if its lengths are those of a certain frame.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.exists_vector_eq_smul_vector`: fields with one two-form.
* `SeibergWitten.HeegaardPlug.ExactField.IsLineStrip.congr`: they have the same lines.
* `SeibergWitten.HeegaardPlug.ExactField.IsLineStrip.isLineMap_iff`: lengths and quarter turns.
-/

open Complex Manifold Matrix Module Set SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Three vectors are orthonormal if and only if the first one is a unit vector orthogonal to the
second one and the quarter turn about it takes the second one to the third one. -/
private theorem forall_dotProduct_self_iff_cross {u a b : Fin 3 → ℝ} {k s : ℝ} (hk : 0 < k)
    (hs : 0 < s) (h : u ⬝ᵥ (a ⨯₃ b) = s ^ 2) :
    (∀ d : Fin 3 → ℝ, (d 0 • k • u + d 1 • s⁻¹ • a + d 2 • s⁻¹ • b) ⬝ᵥ
      (d 0 • k • u + d 1 • s⁻¹ • a + d 2 • s⁻¹ • b) = d ⬝ᵥ d) ↔
    u ⬝ᵥ u = 1 ∧ k = 1 ∧ u ⬝ᵥ a = 0 ∧ u ⨯₃ a = b := by
  have hs' := pow_ne_zero 2 hs.ne'
  have h1 (d : Fin 3 → ℝ) : (d 0 • k • u + d 1 • s⁻¹ • a + d 2 • s⁻¹ • b) ⬝ᵥ
      (d 0 • k • u + d 1 • s⁻¹ • a + d 2 • s⁻¹ • b) = d 0 ^ 2 * (k ^ 2 * (u ⬝ᵥ u)) +
        d 1 ^ 2 * ((a ⬝ᵥ a) / s ^ 2) + d 2 ^ 2 * ((b ⬝ᵥ b) / s ^ 2) +
          2 * (d 0 * d 1 * (k * (u ⬝ᵥ a) / s) + d 0 * d 2 * (k * (u ⬝ᵥ b) / s) +
            d 1 * d 2 * ((a ⬝ᵥ b) / s ^ 2)) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm a u, dotProduct_comm b u, dotProduct_comm b a]
    field_simp
    ring
  have h2 (d : Fin 3 → ℝ) : d ⬝ᵥ d = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
    rw [vec3_dotProduct]
    ring
  have h3 : (u ⨯₃ a) ⬝ᵥ (u ⨯₃ a) = (u ⬝ᵥ u) * (a ⬝ᵥ a) - (u ⬝ᵥ a) ^ 2 := by
    rw [cross_dot_cross, dotProduct_comm a u, sq]
  simp only [h1]
  constructor
  · intro h4
    replace h4 (x y z : ℝ) := (h4 ![x, y, z]).trans (h2 _)
    simp only [cons_val_zero, cons_val_one, cons_val] at h4
    have h5 : k ^ 2 * (u ⬝ᵥ u) = 1 := by simpa using h4 1 0 0
    have h6 : a ⬝ᵥ a = s ^ 2 := by simpa [div_eq_one_iff_eq hs'] using h4 0 1 0
    have h7 : b ⬝ᵥ b = s ^ 2 := by simpa [div_eq_one_iff_eq hs'] using h4 0 0 1
    have h8 : u ⬝ᵥ a = 0 := by
      simpa [h5, h6, hs', hs.ne', hk.ne', one_add_one_eq_two] using h4 1 1 0
    have h9 : u ⬝ᵥ b = 0 := by
      simpa [h5, h7, hs', hs.ne', hk.ne', one_add_one_eq_two] using h4 1 0 1
    have h10 : a ⬝ᵥ b = 0 := by simpa [h6, h7, hs', hs.ne', one_add_one_eq_two] using h4 0 1 1
    have h11 := sq_dotProduct_cross u a b
    rw [h, h6, h7, h8, h9, h10] at h11
    have h12 : u ⬝ᵥ u = 1 := mul_right_cancel₀ (mul_ne_zero hs' hs') (by linarith)
    have h13 : b ⬝ᵥ (u ⨯₃ a) = s ^ 2 := by rw [triple_product_permutation, h]
    rw [h12, mul_one] at h5
    refine ⟨h12, (pow_eq_one_iff_of_nonneg hk.le two_ne_zero).1 h5, h8,
      sub_eq_zero.1 (dotProduct_self_eq_zero.1 ?_)⟩
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h3, dotProduct_comm _ b, h13, h12, h6, h7,
      h8]
    ring
  · rintro ⟨h4, rfl, h5, rfl⟩ d
    rw [dotProduct_cross_cross, h4, h5] at h
    have h6 : a ⬝ᵥ a = s ^ 2 := by linarith
    rw [h3, h4, h5, h6, dot_self_cross, dot_cross_self, h2]
    field_simp
    ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

namespace ExactField

/-- Fields with one two-form differ by the determinant of the one frame in the other one. -/
theorem vector_eq_det_smul_vector {F N : ExactField o} {x : M}
    (h : extDeriv (𝓡 3) N.form x = extDeriv (𝓡 3) F.form x) :
    N.vector (N.field x) x = (frameMatrix F.isFrame N.frame x).det • F.vector (F.field x) x := by
  set A := frameMatrix F.isFrame N.frame x with hA
  have h1 (k : Fin 3) : N.field x k = F.field x ⬝ᵥ (A (k + 1) ⨯₃ A (k + 2)) := by
    rw [N.field_apply, h, ← F.extDeriv_apply, hA, sum_frameMatrix_smul, sum_frameMatrix_smul]
  have h2 : Aᵀ *ᵥ N.field x = A.det • F.field x := by
    ext j
    simp only [mulVec, dotProduct, h1, Fin.sum_univ_three, det_fin_three, cross_apply,
      transpose_apply, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, cons_val,
      Fin.isValue, Fin.reduceAdd, zero_add]
    fin_cases j <;> simp <;> ring
  rw [← F.coord_symm_apply, ← map_smul, ← h2, F.coord_symm_apply]
  exact sum_smul_eq F.isFrame _

/-- **Fields with one two-form** have the same direction. -/
theorem exists_vector_eq_smul_vector {F N : ExactField o} {x : M}
    (h : extDeriv (𝓡 3) N.form x = extDeriv (𝓡 3) F.form x) :
    ∃ c : ℝ, 0 < c ∧ N.vector (N.field x) x = c • F.vector (F.field x) x :=
  ⟨_, det_frameMatrix_pos_of_orientation_eq F.isFrame N.isFrame
    (finCongr finrank_euclideanSpace_fin.symm) x ((F.isPositiveFrame.orientation x).trans
      (N.isPositiveFrame.orientation x).symm), vector_eq_det_smul_vector h⟩

/-- Coordinates along the lines depend on the two-form only. -/
theorem IsLineStrip.congr {F N : ExactField o} {τ w : ℝ} {D : Set (ℂ × ℝ)} {n : ℂ × ℝ → M}
    (h : F.IsLineStrip τ w D n)
    (hN : ∀ p ∈ D, extDeriv (𝓡 3) N.form (n p) = extDeriv (𝓡 3) F.form (n p)) :
    N.IsLineStrip τ w D n where
  isOpen := h.isOpen
  contMDiffAt := h.contMDiffAt
  exists_smul p hp := by
    obtain ⟨c, hc, h1⟩ := h.exists_smul p hp
    obtain ⟨c', hc', h2⟩ := exists_vector_eq_smul_vector (hN p hp)
    refine ⟨c / c', div_pos hc hc', ?_⟩
    rw [h1, h2, smul_smul]
    congr 1
    field_simp
  extDeriv_apply p hp := hN p hp ▸ h.extDeriv_apply p hp
  eq_iff := h.eq_iff

/-- The lengths of a frame in the coordinates of a field. -/
theorem hasSameLengths_iff {N : ExactField o} {x : M} {ℓ : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} :
    HasSameLengths N.frame ℓ x ↔ ∀ d : Fin 3 → ℝ, N.coord x (∑ k, d k • ℓ k x) ⬝ᵥ
      N.coord x (∑ k, d k • ℓ k x) = d ⬝ᵥ d := by
  refine ⟨fun h d => h _ d (N.vector_coord x _), fun h c d hcd => ?_⟩
  rw [← h d, ← hcd]
  exact congrArg (fun c => c ⬝ᵥ c) (N.coord_vector x c).symm

/-- **Lengths along lines**: a field has the prescribed quarter turn exactly if it has the lengths
of the frame. -/
theorem IsLineStrip.isLineMap_iff {F N : ExactField o} {τ w : ℝ} {D : Set (ℂ × ℝ)}
    {n : ℂ × ℝ → M} (h : F.IsLineStrip τ w D n) (hτ : τ = 1 ∨ τ = -1) {p : ℂ × ℝ} (hp : p ∈ D)
    (hN : extDeriv (𝓡 3) N.form (n p) = extDeriv (𝓡 3) F.form (n p)) {ν : ℂ} (hν : 0 < ν.im)
    {ℓ : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (hℓ : IsLineFrame τ ν n ℓ p) :
    N.IsLineMap τ ν n p ↔ HasSameLengths N.frame ℓ (n p) := by
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  obtain ⟨c, hc, h1⟩ := h.exists_smul p hp
  obtain ⟨c', hc', h2⟩ := exists_vector_eq_smul_vector hN
  set L := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p
  set a := N.coord (n p) (L (1, 0)) with ha
  set b := N.coord (n p) (L (ν, 0)) with hb
  have h3 : L (0, 1) = (τ * (c / c')) • N.vector (N.field (n p)) (n p) := by
    rw [h1, h2, smul_smul]
    congr 1
    field_simp
  have h4 : extDeriv (𝓡 3) N.form (n p) ![L (1, 0), L (I, 0)] = 1 := hN ▸ h.extDeriv_apply p hp
  have h5 : b = ν.re • a + ν.im • N.coord (n p) (L (I, 0)) := by
    have h5 : (ν, (0 : ℝ)) = ν.re • ((1 : ℂ), (0 : ℝ)) + ν.im • (I, (0 : ℝ)) := by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
    rw [ha, hb, ← map_smul, ← map_smul, ← map_add]
    exact congrArg (N.coord (n p)) ((congrArg L h5).trans ((map_add L _ _).trans
      (congrArg₂ (· + ·) (map_smul L _ _) (map_smul L _ _))))
  have h6 : N.field (n p) ⬝ᵥ (a ⨯₃ b) = √ν.im ^ 2 := by
    rw [Real.sq_sqrt hν.le, h5, map_add, map_smul, map_smul, cross_self, smul_zero, zero_add,
      dotProduct_smul, ← N.extDeriv_apply]
    refine (congrArg (ν.im • ·) ?_).trans (mul_one _)
    refine Eq.trans ?_ h4
    exact congrArg₂ (fun v w => extDeriv (𝓡 3) N.form (n p) ![v, w]) (N.vector_coord _ _)
      (N.vector_coord _ _)
  have h7 (d : Fin 3 → ℝ) : N.coord (n p) (∑ k, d k • ℓ k (n p)) =
      d 0 • (c / c') • N.field (n p) + d 1 • (√ν.im)⁻¹ • a + d 2 • (√ν.im)⁻¹ • b := by
    rw [Fin.sum_univ_three, hℓ.1, hℓ.2.1, hℓ.2.2, h3, smul_smul τ, ← mul_assoc, hττ, one_mul]
    simp only [map_add, map_smul, N.coord_vector]
    rfl
  rw [hasSameLengths_iff]
  simp only [h7]
  rw [forall_dotProduct_self_iff_cross (div_pos hc hc') (Real.sqrt_pos.2 hν) h6]
  have h8 : leftMul N.isFrame N.field (n p) (0, L (1, 0)) =
      (-(N.field (n p) ⬝ᵥ a), N.vector (N.field (n p) ⨯₃ a) (n p)) := by
    refine (N.leftMul_eq _ _).trans (Prod.ext rfl ?_)
    change N.vector ((0 : ℝ) • N.field (n p) + N.field (n p) ⨯₃ a) (n p) = _
    rw [zero_smul, zero_add]
  refine ⟨fun h9 => ?_, fun ⟨h9, h10, h11, h12⟩ => ⟨h.contMDiffAt p hp, h9, ?_, ?_, h4⟩⟩
  · have h10 := congrArg (N.coord (n p)) (h9.mfderiv_apply.symm.trans h3)
    have h11 := h8.symm.trans h9.leftMul_apply
    have h12 := congrArg (fun v : ℝ × EuclideanSpace ℝ (Fin 3) => N.coord (n p) v.2) h11
    rw [map_smul, map_smul, N.coord_vector] at h10
    replace h10 := congrArg (N.field (n p) ⬝ᵥ ·) h10
    simp only [dotProduct_smul, h9.dotProduct_self, smul_eq_mul, mul_one] at h10
    refine ⟨h9.dotProduct_self, ?_, neg_eq_zero.1 (congrArg Prod.fst h11),
      (N.coord_vector _ _).symm.trans h12⟩
    linear_combination (-τ) * h10 + (1 - c / c') * hττ
  · rw [h10, mul_one] at h3
    exact h3
  · refine h8.trans (Prod.ext (by rw [h11, neg_zero]) ?_)
    rw [h12]
    exact N.vector_coord _ _

end ExactField

end SeibergWitten.HeegaardPlug
