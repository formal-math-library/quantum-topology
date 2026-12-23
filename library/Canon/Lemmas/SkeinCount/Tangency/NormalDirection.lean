/-
The normal direction of an almost complex structure along a Lagrangian, in adapted coordinates.
-/
import Canon.Lemmas.SkeinCount.Adapted.Family
import Canon.Lemmas.SkeinCount.StandardBasis

/-!
# The normal direction in adapted coordinates

In adapted coordinates the Lagrangian is `ℝ³` in `ℂ³`.  Let the form tame `J` and let `J` be
compatible with the brane.  For `v` tangent to the Lagrangian take the first two coordinates of `v`,
which are real, and the imaginary parts of those of `J v`.  There is a linear map `β` of the plane
such that the segment from the image of the second vector to the first one avoids zero.  It depends
on the form alone, continuously, so one map serves near a point.

## Main statements

* `SkeinsOnBranes.BraneFamily.IsAdaptedChart.normalPart_eq_zero`: a compatible structure takes the
  third direction to one along the chain.
* `SkeinsOnBranes.ChartFamily.exists_tendsto_pairing`: the form pairs the directions of the
  coordinates continuously.
* `SkeinsOnBranes.ChartFamily.exists_eventually_segment_ne_zero`: the map `β`.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

namespace TangentForm

/-- The entries of the pairing `w` of the first two directions along the kernel of the third. -/
def schur (w : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  w i j - w i 2 * w 2 j / w 2 2

/-- The map of the plane with these entries. -/
def schurMap (w : Fin 3 → Fin 3 → ℝ) : ℂ →L[ℝ] ℂ :=
  schur w 0 0 • Complex.reCLM.smulRight (1 : ℂ) + schur w 0 1 • Complex.imCLM.smulRight (1 : ℂ) +
    (schur w 1 0 • Complex.reCLM.smulRight Complex.I +
      schur w 1 1 • Complex.imCLM.smulRight Complex.I)

/-- Its values. -/
theorem schurMap_apply (w : Fin 3 → Fin 3 → ℝ) (z : ℂ) :
    schurMap w z = ⟨schur w 0 0 * z.re + schur w 0 1 * z.im,
      schur w 1 0 * z.re + schur w 1 1 * z.im⟩ := by
  apply Complex.ext <;> simp [schurMap]

/-- Its determinant. -/
theorem det_schurMap (w : Fin 3 → Fin 3 → ℝ) :
    (schurMap w).det = schur w 0 0 * schur w 1 1 - schur w 0 1 * schur w 1 0 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, schurMap_apply]

/-- The map is continuous in the pairing. -/
theorem continuousAt_schurMap {w : Fin 3 → Fin 3 → ℝ} (hw : w 2 2 ≠ 0) :
    ContinuousAt schurMap w := by
  have h : ∀ i j, ContinuousAt (fun w : Fin 3 → Fin 3 → ℝ => schur w i j) w := fun i j => by
    have hc : ∀ i j, ContinuousAt (fun w : Fin 3 → Fin 3 → ℝ => w i j) w := fun i j =>
      ((continuous_apply j).comp (continuous_apply i)).continuousAt
    exact (hc i j).sub (((hc i 2).mul (hc 2 j)).div (hc 2 2) hw)
  exact (((h 0 0).smul continuousAt_const).add ((h 0 1).smul continuousAt_const)).add
    (((h 1 0).smul continuousAt_const).add ((h 1 1).smul continuousAt_const))

/-- The pairing of the real direction `i` with the imaginary direction `j`. -/
def pairing (η : (Fin 3 → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (i j : Fin 3) : ℝ :=
  η ![Pi.single i 1, Pi.single j Complex.I]

variable {η : (Fin 3 → ℂ) [⋀^Fin 2]→L[ℝ] ℝ}

/-- A real vector is paired with the imaginary part of the other only. -/
theorem apply_realIncl (hη : ∀ a b : Fin 3 → ℝ, η ![realIncl a, realIncl b] = 0) (a : Fin 3 → ℝ)
    (z : Fin 3 → ℂ) :
    η ![realIncl a, z] = ∑ i, ∑ j, a i * pairing η i j * (z j).im := by
  let β := η.toAlternatingMap.bilinForm
  have h1 : z = realIncl (realCoord z) +
      ∑ j, (z j).im • Pi.single (M := fun _ => ℂ) j Complex.I := by
    funext k
    apply Complex.ext <;> fin_cases k <;> simp [realIncl, realCoord, Fin.sum_univ_three]
  have h2 : realIncl a = ∑ i, a i • Pi.single (M := fun _ => ℂ) i (1 : ℂ) := by
    funext k
    apply Complex.ext <;> fin_cases k <;> simp [realIncl, Fin.sum_univ_three]
  have h3 : β (realIncl a) z =
      β (realIncl a) (∑ j, (z j).im • Pi.single (M := fun _ => ℂ) j Complex.I) := by
    conv_lhs => rw [h1]
    rw [map_add]
    exact (congrArg (· + _) (hη a _)).trans (zero_add _)
  refine h3.trans ?_
  rw [h2, map_sum β, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul β, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
  show a i * ((z j).im * pairing η i j) = _
  ring

variable {K : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ)}
  (hη : ∀ a b : Fin 3 → ℝ, η ![realIncl a, realIncl b] = 0)
  (hK : ∀ v, v ≠ 0 → 0 < η ![v, K v]) (hK₂ : normalPart (K (Pi.single 2 1)) = 0)

include hη hK hK₂ in
/-- The third real and the third imaginary direction are not orthogonal. -/
theorem pairing_two_pos : 0 < pairing η 2 2 * (K (Pi.single 2 1) 2).im := by
  have h1 : (Pi.single 2 1 : Fin 3 → ℂ) = realIncl (Pi.single 2 1) := by
    funext k
    apply Complex.ext <;> fin_cases k <;> simp [realIncl]
  have h2 := hK (Pi.single 2 1) (by simp)
  have hn := (normalPart_apply _).symm.trans hK₂
  have h3 : (K (Pi.single 2 1) 0).im = 0 := congrArg Complex.re hn
  have h4 : (K (Pi.single 2 1) 1).im = 0 := congrArg Complex.im hn
  nth_rewrite 1 [h1] at h2
  rw [apply_realIncl hη] at h2
  simpa [Fin.sum_univ_three, h3, h4] using h2

include hη hK hK₂ in
/-- The pairing is positive on the tangent and the normal part. -/
theorem schurMap_pos {a : Fin 3 → ℝ} (ha : tangentPart (realIncl a) ≠ 0) :
    0 < inner ℝ (tangentPart (realIncl a))
      (schurMap (pairing η) (normalPart (K (realIncl a)))) := by
  have h22 : pairing η 2 2 ≠ 0 := left_ne_zero_of_mul (pairing_two_pos hη hK hK₂).ne'
  have hn := (normalPart_apply _).symm.trans hK₂
  have h3 : (K (Pi.single 2 1) 0).im = 0 := congrArg Complex.re hn
  have h4 : (K (Pi.single 2 1) 1).im = 0 := congrArg Complex.im hn
  let c : ℝ := a 2 + (a 0 * pairing η 0 2 + a 1 * pairing η 1 2) / pairing η 2 2
  let a' : Fin 3 → ℝ := ![a 0, a 1, a 2 - c]
  have h1 : realIncl a' = realIncl a - c • (Pi.single 2 1 : Fin 3 → ℂ) := by
    funext k
    apply Complex.ext <;> fin_cases k <;> simp [realIncl, a']
  have h2 : realIncl a' ≠ 0 := fun h0 => ha (by
    have e0 := congrArg Complex.re (congrFun h0 0)
    have e1 := congrArg Complex.re (congrFun h0 1)
    apply Complex.ext
    · simpa [realIncl, a', tangentPart_apply] using e0
    · simpa [realIncl, a', tangentPart_apply] using e1)
  have h5 := hK _ h2
  rw [apply_realIncl hη] at h5
  have h6 : ∀ j, (K (realIncl a') j).im = (K (realIncl a) j).im - c * (K (Pi.single 2 1) j).im := by
    intro j
    rw [h1, map_sub, map_smul]
    simp
  simp only [h6, Fin.sum_univ_three, h3, h4, a', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, sub_zero] at h5
  refine h5.trans_eq ?_
  rw [schurMap_apply, Complex.inner]
  simp only [schur, normalPart_apply, tangentPart_apply, realIncl, c, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, ContinuousLinearMap.coe_pi', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, Complex.ofReal_re]
  field_simp
  ring

/-- A map of the plane which makes acute angles preserves orientation. -/
theorem det_pos_of_inner_pos {p q r s : ℝ}
    (h : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < x * (p * x + q * y) + y * (r * x + s * y)) :
    0 < p * s - q * r := by
  have h1 : 0 < p := by simpa using h 1 0 (by simp)
  have h2 := h (-(q + r)) (2 * p) (Or.inr (by positivity))
  have h3 : 0 < p * (4 * (p * s) - (q + r) ^ 2) := by nlinarith
  have h4 : 0 < 4 * (p * s) - (q + r) ^ 2 := pos_of_mul_pos_right h3 h1.le
  nlinarith [sq_nonneg (q - r)]

/-- The imaginary parts. -/
def imCoord : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i => Complex.imCLM.comp (ContinuousLinearMap.proj i)

/-- The map which is the identity on the real vectors and takes `i a` to `K a` for them. -/
def frameMap (K : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ)) : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ) :=
  realIncl.toLinearMap ∘ₗ realCoord.toLinearMap +
    K ∘ₗ realIncl.toLinearMap ∘ₗ imCoord.toLinearMap

/-- Its values. -/
theorem frameMap_apply (K : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ)) (z : Fin 3 → ℂ) :
    frameMap K z = realIncl (realCoord z) + K (realIncl (imCoord z)) :=
  rfl

/-- Its determinant is that of the imaginary parts. -/
theorem det_frameMap (K : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ)) :
    LinearMap.det (frameMap K) =
      (Matrix.of fun i j : Fin 3 => (K (Pi.single j 1) i).im).det := by
  let b := Complex.basisOneI.smulTower (Pi.basisFun ℂ (Fin 3))
  have hv0 (j : Fin 3) : b (0, j) = Pi.single j 1 := by simp [b]
  have hv1 (j : Fin 3) : b (1, j) = Pi.single j Complex.I := by
    simp [b, ← Pi.single_smul]
  have hb0 (j : Fin 3) : frameMap K (b (0, j)) = b (0, j) := by
    have h : imCoord (b (0, j)) = 0 := by
      funext i
      rw [hv0]
      fin_cases i <;> fin_cases j <;> simp [imCoord]
    rw [frameMap_apply, h, map_zero, map_zero, add_zero]
    exact realIncl_realCoord fun i => congrFun h i
  have hb1 (j : Fin 3) : frameMap K (b (1, j)) = K (Pi.single j 1) := by
    have h : realCoord (b (1, j)) = 0 := by
      funext i
      rw [hv1]
      fin_cases i <;> fin_cases j <;> simp [realCoord]
    have h' : realIncl (imCoord (b (1, j))) = Pi.single j 1 := by
      funext i
      rw [hv1]
      fin_cases i <;> fin_cases j <;> simp [realIncl, imCoord]
    rw [frameMap_apply, h, map_zero, zero_add, h']
  have hr (z : Fin 3 → ℂ) (i : Fin 3) : b.repr z (1, i) = (z i).im := by
    simp [b]
  rw [← LinearMap.det_toMatrix b]
  have hM : (LinearMap.toMatrix b b (frameMap K)).BlockTriangular Prod.fst := by
    rintro ⟨p, i⟩ ⟨q, j⟩ hpq
    have hpq' : q < p := hpq
    obtain rfl : q = 0 := by omega
    obtain rfl : p = 1 := by omega
    rw [LinearMap.toMatrix_apply, hb0, b.repr_self]
    simp
  have h0 : (LinearMap.toMatrix b b (frameMap K)).toSquareBlock Prod.fst 0 = 1 := by
    ext ⟨⟨p, i⟩, hp⟩ ⟨⟨q, j⟩, hq⟩
    obtain rfl : p = 0 := hp
    obtain rfl : q = 0 := hq
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, LinearMap.toMatrix_apply, hb0, b.repr_self]
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  let e : {a : Fin 2 × Fin 3 // a.1 = 1} ≃ Fin 3 :=
    { toFun := fun a => a.1.2
      invFun := fun i => ⟨(1, i), rfl⟩
      left_inv := by
        rintro ⟨⟨p, i⟩, hp⟩
        obtain rfl : p = 1 := hp
        rfl
      right_inv := fun _ => rfl }
  rw [hM.det_fintype, Fin.prod_univ_two, h0, Matrix.det_one, one_mul, ← Matrix.det_reindex_self e]
  congr 1
  ext i j
  refine (LinearMap.toMatrix_apply b b _ _ _).trans ?_
  show b.repr (frameMap K (b (1, j))) (1, i) = (K (Pi.single j 1) i).im
  rw [hr, hb1]

include hη hK hK₂ in
/-- If the imaginary parts of `K` on the real vectors preserve orientation, the map of the plane has
the orientation of the third coordinate. -/
theorem det_schurMap_mul_pos
    (hd : 0 < (Matrix.of fun i j : Fin 3 => (K (Pi.single j 1) i).im).det) :
    0 < (schurMap (pairing η)).det * (K (Pi.single 2 1) 2).im := by
  have hn := (normalPart_apply _).symm.trans hK₂
  have h3 : (K (Pi.single 2 1) 0).im = 0 := congrArg Complex.re hn
  have h4 : (K (Pi.single 2 1) 1).im = 0 := congrArg Complex.im hn
  set w := schur (pairing η) with hw
  have h5 : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < x * (
      (w 0 0 * (K (Pi.single 0 1) 0).im + w 0 1 * (K (Pi.single 0 1) 1).im) * x +
      (w 0 0 * (K (Pi.single 1 1) 0).im + w 0 1 * (K (Pi.single 1 1) 1).im) * y) + y * (
      (w 1 0 * (K (Pi.single 0 1) 0).im + w 1 1 * (K (Pi.single 0 1) 1).im) * x +
      (w 1 0 * (K (Pi.single 1 1) 0).im + w 1 1 * (K (Pi.single 1 1) 1).im) * y) := by
    intro x y hxy
    have h6 : realIncl ![x, y, 0] =
        x • (Pi.single 0 1 : Fin 3 → ℂ) + y • (Pi.single 1 1 : Fin 3 → ℂ) := by
      funext k
      apply Complex.ext <;> fin_cases k <;> simp [realIncl]
    have h7 : tangentPart (realIncl ![x, y, 0]) ≠ 0 := fun h0 => by
      have e0 := congrArg Complex.re h0
      have e1 := congrArg Complex.im h0
      simp [tangentPart_apply, realIncl] at e0 e1
      tauto
    refine (schurMap_pos hη hK hK₂ h7).trans_eq ?_
    rw [schurMap_apply, Complex.inner, ← hw]
    rw [h6, map_add, map_smul, map_smul]
    simp [normalPart_apply, tangentPart_apply]
    ring
  have h8 := det_pos_of_inner_pos h5
  rw [Matrix.det_fin_three] at hd
  simp only [Matrix.of_apply, h3, h4] at hd
  rw [det_schurMap, ← hw]
  set d := (K (Pi.single 0 1) 0).im * (K (Pi.single 1 1) 1).im -
    (K (Pi.single 1 1) 0).im * (K (Pi.single 0 1) 1).im
  have h9 : 0 < (w 0 0 * w 1 1 - w 0 1 * w 1 0) * d := by
    refine h8.trans_eq ?_
    ring
  have h10 : 0 < (K (Pi.single 2 1) 2).im * d := by
    refine hd.trans_eq ?_
    ring
  have h11 := mul_pos h9 h10
  have h12 : 0 < ((w 0 0 * w 1 1 - w 0 1 * w 1 0) * (K (Pi.single 2 1) 2).im) * d ^ 2 := by
    refine h11.trans_eq ?_
    ring
  exact pos_of_mul_pos_left h12 (sq_nonneg d)

/-- If `P` is near the identity and `P z` makes an acute angle with `a`, the segment from `z` to
`a` avoids zero. -/
theorem segment_ne_zero {P : ℂ →L[ℝ] ℂ} (hP : ‖P - ContinuousLinearMap.id ℝ ℂ‖ < 1) {a z : ℂ}
    (hz : 0 < inner ℝ a (P z)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) • z + s • a ≠ 0 := by
  intro h
  have ha : 0 < ‖a‖ := norm_pos_iff.2 fun h0 => by simp [h0] at hz
  have h1 : 0 < inner ℝ a (P a) := by
    have e : P a = a + (P - ContinuousLinearMap.id ℝ ℂ) a := by simp
    rw [e, inner_add_right, real_inner_self_eq_norm_sq]
    have h2 := (abs_real_inner_le_norm a ((P - ContinuousLinearMap.id ℝ ℂ) a)).trans
      (mul_le_mul_of_nonneg_left ((P - ContinuousLinearMap.id ℝ ℂ).le_opNorm a) (norm_nonneg a))
    have h3 := neg_le_of_abs_le h2
    nlinarith [mul_pos ha ha]
  have h2 : inner ℝ a (P ((1 - s) • z + s • a)) = 0 := by rw [h, map_zero, inner_zero_right]
  rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
    real_inner_smul_right] at h2
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · rw [← h0, sub_zero, one_mul, zero_mul, add_zero] at h2
    exact hz.ne' h2
  · nlinarith [mul_pos h0 h1, mul_nonneg (sub_nonneg.2 hs.2) hz.le]

/-- It fixes the real vectors. -/
theorem frameMap_of_real (K : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ)) {z : Fin 3 → ℂ}
    (hz : ∀ i, (z i).im = 0) : frameMap K z = z := by
  have h : imCoord z = 0 := funext hz
  rw [frameMap_apply, h, map_zero, map_zero, add_zero, realIncl_realCoord hz]

/-- On `i` times a real vector it is `K` of the vector. -/
theorem frameMap_smul_I (K : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ)) {z : Fin 3 → ℂ}
    (hz : ∀ i, (z i).im = 0) : frameMap K (Complex.I • z) = K z := by
  have h : realCoord (Complex.I • z) = 0 := by
    funext i
    simp [realCoord, hz]
  have h' : realIncl (imCoord (Complex.I • z)) = z := by
    funext i
    exact Complex.ext (by simp [realIncl, imCoord]) (by simp [realIncl, hz])
  rw [frameMap_apply, h, map_zero, zero_add, h']

include hη hK in
/-- The map is injective, as the form tames `K`. -/
theorem injective_frameMap : Function.Injective (frameMap K) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  rw [frameMap_apply] at hz
  have h1 : realIncl (imCoord z) = 0 := by
    by_contra h0
    have h2 := hK _ h0
    rw [eq_neg_of_add_eq_zero_right hz, ← map_neg, hη] at h2
    exact h2.false
  rw [h1, map_zero, add_zero] at hz
  funext i
  refine Complex.ext ?_ ?_
  · simpa [realIncl, realCoord] using congrFun hz i
  · simpa [realIncl, imCoord] using congrFun h1 i

/-- Every second vector of the frame of `ℂ³` is real. -/
theorem complexFrame_even {k : Fin (finrank ℝ (Fin 3 → ℂ))} (hk : Even (k : ℕ)) (i : Fin 3) :
    (complexFrame k i).im = 0 := by
  have h3 : 3 * 2 = finrank ℝ (Fin 3 → ℂ) := by
    rw [finrank_real_of_complex, finrank_fin_fun]
  have h0 : (finProdFinEquiv.symm ((finCongr h3).symm k)).2 = 0 := Fin.ext (by
    obtain ⟨r, hr⟩ := hk
    simp [finProdFinEquiv, Fin.modNat]
    omega)
  have h1 : complexFrame k = Complex.basisOneI (finProdFinEquiv.symm ((finCongr h3).symm k)).2 •
      Pi.basisFun ℂ (Fin 3) (finProdFinEquiv.symm ((finCongr h3).symm k)).1 := by
    rw [complexFrame, Basis.reindex_apply, Basis.smulTower_apply]
    rfl
  rw [h1, h0, Complex.coe_basisOneI]
  generalize (finProdFinEquiv.symm ((finCongr h3).symm k)).1 = j
  fin_cases i <;> fin_cases j <;> simp

/-- The next vector of the frame is `i` times it. -/
theorem complexFrame_succ {k l : Fin (finrank ℝ (Fin 3 → ℂ))} (hk : Even (k : ℕ))
    (hl : (l : ℕ) = k + 1) : complexFrame l = Complex.I • complexFrame k :=
  SkeinCount.AlmostComplex.smulTower_succ (Pi.basisFun ℂ (Fin 3)) _ hk hl

end TangentForm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

namespace BraneFamily.IsAdaptedChart

variable {B : BraneFamily σ IM M} {s : ℝ} {U : Set X} {Φ : X → Fin 3 → ℂ}
variable (h : B.IsAdaptedChart s U Φ)
include h

/-- In the chart the vectors tangent to the Lagrangian are real. -/
theorem mfderiv_map_eq_realIncl {m : M} (hm : B.map s m ∈ U) (v : F) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m) (mfderiv IM 𝓘(ℝ, E) (B.map s) m v) :
      Fin 3 → ℂ) =
      realIncl (mfderiv IM 𝓘(ℝ, Fin 3 → ℝ) (B.lagrangianCoord s Φ) m v) := by
  have hc (a : Fin 3 → ℝ) : chainSection (Fin.cons 0 a) = realIncl a := by
    funext k
    apply Complex.ext <;> fin_cases k <;> simp [chainSection, realIncl] <;> rfl
  exact (h.isPointChart.chainSection_mfderiv_map hm v).symm.trans
    ((congrArg chainSection (h.isPointChart.chainCoord_mfderiv_map hm v)).trans (hc _))

/-- Every real vector is tangent to the Lagrangian. -/
theorem exists_mfderiv_map_eq {m : M} (hm : B.map s m ∈ U) (a : Fin 3 → ℝ) :
    ∃ v : F, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m)
      (mfderiv IM 𝓘(ℝ, E) (B.map s) m v) : Fin 3 → ℂ) = realIncl a := by
  obtain ⟨v, hv⟩ := (h.bijective_mfderiv_lagrangianCoord hm).2 a
  exact ⟨v, (h.mfderiv_map_eq_realIncl hm v).trans (congrArg realIncl hv)⟩

variable {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- A compatible structure takes the third direction to one along the chain. -/
theorem normalPart_eq_zero (hJB : B.IsCompatible s J) {m : M} (hm : B.map s m ∈ U) {v : F} {r : ℝ}
    (hv : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m) (mfderiv IM 𝓘(ℝ, E) (B.map s) m v) :
      Fin 3 → ℂ) = Pi.single 2 (r : ℂ)) :
    normalPart (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m)
      (J _ (mfderiv IM 𝓘(ℝ, E) (B.map s) m v))) = 0 := by
  let D : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m)
  let di : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s) m
  let Jm : E →L[ℝ] E := J (B.map s m)
  let ξ : F := B.vectorField s m
  -- the field is along the third axis
  obtain ⟨r₀, hr₀, hξ⟩ := h.2.2.2.2.2.1 m hm
  have hξ' : D (di ξ) = Pi.single 2 (r₀ : ℂ) := by
    refine Eq.trans ?_ hξ
    have hmd := (B.contMDiff_map_time s).contMDiffAt (x := m) |>.mdifferentiableAt (by simp)
    exact (DFunLike.congr_fun (mfderiv_comp m (h.isPointChart.mdifferentiableAt hm) hmd) ξ).symm
  -- the chain starts along its image
  have hb : (𝓡∂ 4).IsBoundaryPoint (B.boundaryParam (Sum.inl m)) :=
    show _ ∈ (𝓡∂ 4).boundary B.Chain from B.isBoundary.2.2.1 ▸ mem_range_self (Sum.inl m)
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing hb
  obtain ⟨r', w, hr', hw⟩ := hJB.startsAlongRays (Sum.inl m) ν hν
  have hx := B.chainMap_boundaryParam s (Sum.inl m)
  have key : ∀ x : X, x = B.map s m → ∀ e : E,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ x e = D e := by
    rintro x rfl e
    rfl
  let c : E := mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) (B.boundaryParam (Sum.inl m)) ν
  obtain ⟨q, hq⟩ : ∃ q, D c = chainSection q :=
    ⟨_, (key _ hx _).symm.trans (h.isPointChart.chainSection_mfderiv_chainCoord
      (w := B.boundaryParam (Sum.inl m)) (hx.symm ▸ hm) ν).symm⟩
  have hw' : -c = (1 * r') • Jm (di ξ) + di w := hw
  have h1 : -D c = r' • D (Jm (di ξ)) + D (di w) := by
    rw [← map_neg, hw', map_add, map_smul, one_mul]
  have h2 (k : Fin 3) : (D (di w) k).im = 0 :=
    (congrArg (fun z : Fin 3 → ℂ => (z k).im) (h.mfderiv_map_eq_realIncl hm w)).trans
      (realIncl_im _ k)
  have h3 : (D (Jm (di ξ)) 0).im = 0 := by
    have := congrArg Complex.im (congrFun h1 0)
    rw [hq] at this
    simpa [chainSection_im_zero, h2, hr'.ne'] using this
  have h4 : (D (Jm (di ξ)) 1).im = 0 := by
    have := congrArg Complex.im (congrFun h1 1)
    rw [hq] at this
    simpa [chainSection_im_one, h2, hr'.ne'] using this
  have h5 : di v = (r / r₀) • di ξ := by
    refine (h.isPointChart.bijective_mfderiv hm).1 (hv.trans ?_)
    refine Eq.trans ?_ (map_smul D (r / r₀) (di ξ)).symm
    rw [hξ']
    funext k
    fin_cases k <;> simp [hr₀]
  have h6 : D (Jm (di v)) = (r / r₀) • D (Jm (di ξ)) := by rw [h5, map_smul, map_smul]
  refine (normalPart_apply _).trans ?_
  show (⟨(D (Jm (di v)) 0).im, (D (Jm (di v)) 1).im⟩ : ℂ) = 0
  rw [h6]
  apply Complex.ext <;> simp [h3, h4]

/-- The form and a compatible structure in the chart: `ℝ³` is Lagrangian, the structure takes the
third direction along the chain, and its imaginary parts on `ℝ³` preserve orientation. -/
theorem exists_model (hJ : (σ s).IsTamed J) (hJB : B.IsCompatible s J) {m : M}
    (hm : B.map s m ∈ U) :
    ∃ (η : (Fin 3 → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (K : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ)),
      (∀ u v : E, η ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m) u,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m) v] = (σ s).toFun (B.map s m) ![u, v]) ∧
      (∀ u : E, K (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m) u) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m) (J _ u)) ∧
      (∀ a b : Fin 3 → ℝ, η ![realIncl a, realIncl b] = 0) ∧
      (∀ v, v ≠ 0 → 0 < η ![v, K v]) ∧ normalPart (K (Pi.single 2 1)) = 0 ∧
      0 < (Matrix.of fun i j : Fin 3 => (K (Pi.single j 1) i).im).det := by
  obtain ⟨L, hL, hLo⟩ := h.isPointChart.exists_linearEquiv hm
  let Jm : E →L[ℝ] E := J (B.map s m)
  let f : E [⋀^Fin 2]→L[ℝ] ℝ := (σ s).toFun (B.map s m)
  let L' : (Fin 3 → ℂ) →L[ℝ] E := L.symm.toLinearMap.toContinuousLinearMap
  let η : (Fin 3 → ℂ) [⋀^Fin 2]→L[ℝ] ℝ := f.compContinuousLinearMap L'
  let K : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ) := L.toLinearMap ∘ₗ Jm.toLinearMap ∘ₗ L.symm.toLinearMap
  have hη1 (u v : E) : η ![L u, L v] = f ![u, v] :=
    congrArg f (funext fun i => by fin_cases i <;> exact L.symm_apply_apply _)
  have hK1 (u : E) : K (L u) = L (Jm u) := by simp [K]
  have hη (a b : Fin 3 → ℝ) : η ![realIncl a, realIncl b] = 0 := by
    obtain ⟨v, hv⟩ := h.exists_mfderiv_map_eq hm a
    obtain ⟨w, hw⟩ := h.exists_mfderiv_map_eq hm b
    rw [← hv, ← hw]
    exact (congrArg₂ (fun x y : Fin 3 → ℂ => η ![x, y]) (hL _).symm (hL _).symm).trans
      ((hη1 _ _).trans ((B.isLagrangian s).2.2 m v w))
  have hK (v : Fin 3 → ℂ) (hv : v ≠ 0) : 0 < η ![v, K v] := by
    obtain ⟨u, rfl⟩ := L.surjective v
    rw [hK1, hη1]
    exact hJ (B.map s m) u fun h0 => hv ((congrArg L h0).trans (map_zero L))
  refine ⟨η, K, fun u v => ?_, fun u => ?_, hη, hK, ?_, ?_⟩
  · exact (congrArg₂ (fun x y : Fin 3 → ℂ => η ![x, y]) (hL u).symm (hL v).symm).trans (hη1 u v)
  · exact (congrArg K (hL u).symm).trans ((hK1 u).trans (hL _))
  · obtain ⟨v, hv⟩ := h.exists_mfderiv_map_eq hm (Pi.single 2 1)
    have h1 : realIncl (Pi.single 2 1) = Pi.single 2 ((1 : ℝ) : ℂ) := by
      funext k
      apply Complex.ext <;> fin_cases k <;> simp [realIncl]
    have h2 := h.normalPart_eq_zero hJB hm (hv.trans h1)
    rw [h1] at hv
    rw [← Complex.ofReal_one, ← hv]
    exact (congrArg normalPart ((congrArg K (hL _).symm).trans ((hK1 _).trans (hL _)))).trans h2
  · let A : (Fin 3 → ℂ) ≃ₗ[ℝ] (Fin 3 → ℂ) :=
      LinearEquiv.ofInjectiveEndo (TangentForm.frameMap K) (TangentForm.injective_frameMap hη hK)
    let c' := complexFrame.map A
    have hc' (k) : c' k = TangentForm.frameMap K (complexFrame k) := by
      simp [c', A]
    let c : Basis (Fin (finrank ℝ E)) ℝ E := (c'.map L.symm).reindex (finCongr L.finrank_eq.symm)
    have hc (k : Fin (finrank ℝ E)) : c k = L.symm (c' (finCongr L.finrank_eq k)) := by
      simp [c]
    have hcJ : SkeinCount.AlmostComplex.IsComplexFrame Jm.toLinearMap c := by
      intro k l hk hl
      have h0 : ∀ i, (complexFrame (finCongr L.finrank_eq k) i).im = 0 :=
        TangentForm.complexFrame_even (by simpa using hk)
      rw [hc, hc, hc', hc', TangentForm.complexFrame_succ (k := finCongr L.finrank_eq k)
        (l := finCongr L.finrank_eq l) hk hl, TangentForm.frameMap_smul_I K h0,
        TangentForm.frameMap_of_real K h0]
      exact L.symm_apply_apply _
    obtain ⟨b, hb, hbo⟩ := B.isPositive_ambientOrientation s (B.map s m)
    have h1 : c.orientation = B.ambientOrientation.toFun (B.map s m) :=
      (hJ.orientation_eq hb hcJ).symm.trans hbo
    have h2 : (c.map L).reindex (finCongr L.finrank_eq) = c' := by
      refine Basis.eq_of_apply_eq fun k => ?_
      rw [Basis.reindex_apply, Basis.map_apply, hc, L.apply_symm_apply]
      rfl
    have h3 : complexFrame.orientation = c'.orientation := by
      rw [← hLo, ← h2, Basis.orientation_reindex, Basis.orientation_map]
      exact congrArg (fun o => _root_.Orientation.reindex ℝ (Fin 3 → ℂ) (finCongr L.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ E)) L o)) h1.symm
    rw [Basis.orientation_eq_iff_det_pos, show (c' : _ → Fin 3 → ℂ) =
      TangentForm.frameMap K ∘ complexFrame from funext hc', Basis.det_comp, Basis.det_self,
      mul_one, TangentForm.det_frameMap] at h3
    exact h3

end BraneFamily.IsAdaptedChart

namespace ChartFamily

variable {B : BraneFamily σ IM M} {τ : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ} {U : ℝ → Set X}
  {Φ : ℝ → X → Fin 3 → ℂ} {W : Set (ℝ × X)}
variable (hW : IsOpen W) (hUW : ∀ t ∈ T, ∀ x, x ∈ U t ↔ (t, x) ∈ W)
  (hΦ : ContinuousOn (fun q : ℝ × TangentBundle 𝓘(ℝ, E) X => (Φ q.1 q.2.proj,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ q.1) q.2.proj q.2.2 : Fin 3 → ℂ)))
      {q | q.1 ∈ T ∧ (q.1, q.2.proj) ∈ W})
  (hch : ∀ t ∈ T, B.IsAdaptedChart (τ t) (U t) (Φ t))
  (hτ : ContinuousWithinAt τ T t₀) (ht₀ : t₀ ∈ T)

include hW hUW hΦ hch hτ ht₀ in
/-- The form pairs the directions of the coordinates continuously. -/
theorem exists_tendsto_pairing {m₀ : M} (hm₀ : B.map (τ t₀) m₀ ∈ U t₀) :
    ∃ w : ℝ × M → Fin 3 → Fin 3 → ℝ, Tendsto w (𝓝[T] t₀ ×ˢ 𝓝 m₀) (𝓝 (w (t₀, m₀))) ∧
      ∀ᶠ p : ℝ × M in 𝓝[T] t₀ ×ˢ 𝓝 m₀, p.1 ∈ T ∧ B.map (τ p.1) p.2 ∈ U p.1 ∧
        ∀ (i j : Fin 3) (u v : E),
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ p.1) (B.map (τ p.1) p.2) u : Fin 3 → ℂ) =
            Pi.single i 1 →
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ p.1) (B.map (τ p.1) p.2) v : Fin 3 → ℂ) =
            Pi.single j Complex.I →
          (σ (τ p.1)).toFun (B.map (τ p.1) p.2) ![u, v] = w p i j := by
  set x₀ := B.map (τ t₀) m₀ with hx₀
  set α := extChartAt 𝓘(ℝ, E) x₀ with hα
  set z₀ := α x₀ with hz₀
  obtain ⟨R, hR, hev⟩ := eventually_mem hW hUW ht₀ hm₀
  have hcont : Continuous fun p : ℝ × M => B.map p.1 p.2 := B.contMDiff_map.continuous
  have hmap : Tendsto (fun p : ℝ × M => B.map (τ p.1) p.2) (𝓝[T] t₀ ×ˢ 𝓝 m₀) (𝓝 x₀) :=
    (hcont.tendsto (τ t₀, m₀)).comp ((hτ.tendsto.prodMap tendsto_id).trans nhds_prod_eq.ge)
  have hq : Tendsto (fun p : ℝ × M => α (B.map (τ p.1) p.2)) (𝓝[T] t₀ ×ˢ 𝓝 m₀) (𝓝 z₀) :=
    ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) x₀).tendsto).comp hmap
  have H := tendstoC1At_chart hW hUW hΦ hch ht₀ hm₀
  -- the differentials of the charts, in the coordinates at the point
  let V := Fin 3 → ℂ
  let D₀ : E →L[ℝ] V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (Φ t₀) x₀
  let DD : ℝ × M → E →L[ℝ] V := fun p =>
    fderivWithin ℝ (extChartAt 𝓘(ℝ, V) (Φ t₀ x₀) ∘ Φ p.1 ∘ α.symm) (range 𝓘(ℝ, E))
      (α (B.map (τ p.1) p.2))
  have hq' : Tendsto (fun p : ℝ × M => (p.1, α (B.map (τ p.1) p.2))) (𝓝[T] t₀ ×ˢ 𝓝 m₀)
      (𝓝[T] t₀ ×ˢ 𝓝[range 𝓘(ℝ, E)] z₀) :=
    tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨hq, by simp⟩)
  have hDD : Tendsto DD (𝓝[T] t₀ ×ˢ 𝓝 m₀) (𝓝 D₀) := H.tendsto_fderivWithin.2.comp hq'
  let A₀ : E ≃L[ℝ] V := (LinearEquiv.ofBijective D₀.toLinearMap
    ((hch t₀ ht₀).isPointChart.bijective_mfderiv hm₀)).toContinuousLinearEquiv
  have hA₀ : (A₀ : E →L[ℝ] V) = D₀ := ContinuousLinearMap.ext fun _ => rfl
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hinv : Tendsto (fun p => (DD p).inverse) (𝓝[T] t₀ ×ˢ 𝓝 m₀) (𝓝 D₀.inverse) := by
    refine Tendsto.comp (g := ContinuousLinearMap.inverse) (y := 𝓝 D₀) ?_ hDD
    rw [← hA₀]
    exact (contDiffAt_map_inverse (n := 0) A₀).continuousAt
  have hequiv : ∀ᶠ p in 𝓝[T] t₀ ×ˢ 𝓝 m₀, ∃ A : E ≃L[ℝ] V, (A : E →L[ℝ] V) = DD p :=
    hDD.eventually (hA₀ ▸ A₀.nhds)
  -- the form in these coordinates
  let SS : ℝ × M → E [⋀^Fin 2]→L[ℝ] ℝ := fun p =>
    Manifold.localTwoForm 𝓘(ℝ, E) X (σ (τ p.1)).toFun x₀ (α (B.map (τ p.1) p.2))
  have hSS : Tendsto SS (𝓝[T] t₀ ×ˢ 𝓝 m₀)
      (𝓝 (Manifold.localTwoForm 𝓘(ℝ, E) X (σ (τ t₀)).toFun x₀ z₀)) := by
    have h1 := (B.contDiffAt_form (τ t₀) x₀).continuousAt.tendsto
    exact h1.comp (((hτ.tendsto.comp tendsto_fst).prodMk hq).trans nhds_prod_eq.ge)
  let w : ℝ × M → Fin 3 → Fin 3 → ℝ := fun p i j =>
    SS p ![(DD p).inverse (Pi.single i 1), (DD p).inverse (Pi.single j Complex.I)]
  let w₀ : Fin 3 → Fin 3 → ℝ := fun i j =>
    Manifold.localTwoForm 𝓘(ℝ, E) X (σ (τ t₀)).toFun x₀ z₀
      ![D₀.inverse (Pi.single i 1), D₀.inverse (Pi.single j Complex.I)]
  have hw : Tendsto w (𝓝[T] t₀ ×ˢ 𝓝 m₀) (𝓝 w₀) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hSS.eval (tendsto_pi_nhds.2 ?_)
    have hc (z : V) : Tendsto (fun p => (DD p).inverse z) (𝓝[T] t₀ ×ˢ 𝓝 m₀)
        (𝓝 (D₀.inverse z)) :=
      ((ContinuousLinearMap.apply ℝ E z).continuous.tendsto D₀.inverse).comp hinv
    intro k
    fin_cases k
    exacts [hc _, hc _]
  have hpure : pure (t₀, m₀) ≤ 𝓝[T] t₀ ×ˢ 𝓝 m₀ := by
    rw [← prod_pure_pure]
    exact prod_mono (pure_le_nhdsWithin ht₀) (pure_le_nhds m₀)
  refine ⟨w, tendsto_nhds_unique (hw.mono_left hpure) (tendsto_pure_nhds w _) ▸ hw, ?_⟩
  filter_upwards [hmap.eventually hR, hev.prod_inl (𝓝 m₀), hequiv,
    hmap.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀)] with p hpR hpT ⟨A, hA⟩ hpα
  have hpU := hpT.2 _ hpR
  refine ⟨hpT.1, hpU, fun i j u v hu hv => ?_⟩
  set x := B.map (τ p.1) p.2
  have hy : α x ∈ α.target := α.map_source hpα
  have hyx : α.symm (α x) = x := α.left_inv hpα
  let L : E →L[ℝ] E := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) α.symm (range 𝓘(ℝ, E)) (α x)
  have hd (x' : X) (hx' : x' = x) (e : E) : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (Φ p.1) x' e : V) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (Φ p.1) x e := by
    subst hx'
    rfl
  have hDL (e : E) : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (Φ p.1) x (L e) : V) = DD p e := by
    have h1 := Manifold.hasFDerivWithinAt_extChartAt_comp (IN := 𝓘(ℝ, V)) (y₀ := Φ t₀ x₀) hy
      (hyx ▸ (hch p.1 hpT.1).isPointChart.mdifferentiableAt hpU) (by
        rw [chartAt_self_eq]
        trivial)
    have h2 := h1.fderivWithin (by simp)
    refine Eq.trans ?_ (DFunLike.congr_fun h2 e).symm
    refine (hd _ hyx _).symm.trans ?_
    have h3 (z z' : V) : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) (Φ t₀ x₀)) z z' = z' := by
      rw [extChartAt_model_space_eq_id]
      exact DFunLike.congr_fun mfderiv_id z'
    exact (h3 _ _).symm
  have hLu (e : V) (u : E) (hu : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (Φ p.1) x u : V) = e) :
      L ((DD p).inverse e) = u := by
    refine ((hch p.1 hpT.1).isPointChart.bijective_mfderiv hpU).1
      ((hDL _).trans (Eq.trans ?_ hu.symm))
    rw [← hA, ContinuousLinearMap.inverse_equiv]
    exact A.apply_symm_apply e
  have hf (x' : X) (hx' : x' = x) (a b : E) : (σ (τ p.1)).toFun x' ![a, b] =
      (σ (τ p.1)).toFun x ![a, b] := by
    subst hx'
    rfl
  rw [← hLu _ u hu, ← hLu _ v hv, ← hf _ hyx]
  refine congrArg ((σ (τ p.1)).toFun (α.symm (α x))) (funext fun k => ?_)
  fin_cases k <;> rfl

include hW hUW hΦ hch hτ ht₀ in
/-- **The normal direction of a compatible structure turns with the tangent direction.**  There is a
map `β` of the plane, fixed near a point of the Lagrangian and a time, such that for all compatible
structures the segment from the normal part of `J v`, carried by `β`, to the tangent part of `v`
avoids zero unless `v` is along the third axis.  There the normal part vanishes, and the sign of the
determinant of `β` is that of the third imaginary coordinate. -/
theorem exists_eventually_segment_ne_zero {m₀ : M} (hm₀ : B.map (τ t₀) m₀ ∈ U t₀)
    (hJ : ∃ J, (σ (τ t₀)).IsTamed J ∧ B.IsCompatible (τ t₀) J) :
    ∃ β : ℂ →L[ℝ] ℂ, β.det ≠ 0 ∧
      (∀ J, (σ (τ t₀)).IsTamed J → B.IsCompatible (τ t₀) J → ∀ (v : F) (r : ℝ), r ≠ 0 →
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ t₀) (B.map (τ t₀) m₀)
          (mfderiv IM 𝓘(ℝ, E) (B.map (τ t₀)) m₀ v) : Fin 3 → ℂ) = Pi.single 2 (r : ℂ) →
        normalPart (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ t₀) (B.map (τ t₀) m₀)
          (J _ (mfderiv IM 𝓘(ℝ, E) (B.map (τ t₀)) m₀ v))) = 0 ∧
        0 < β.det * (r * ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ t₀) (B.map (τ t₀) m₀)
          (J _ (mfderiv IM 𝓘(ℝ, E) (B.map (τ t₀)) m₀ v)) : Fin 3 → ℂ) 2).im)) ∧
      ∀ᶠ p : ℝ × M in 𝓝[T] t₀ ×ˢ 𝓝 m₀, ∀ J, (σ (τ p.1)).IsTamed J → B.IsCompatible (τ p.1) J →
        ∀ v : F, tangentPart (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ p.1) (B.map (τ p.1) p.2)
            (mfderiv IM 𝓘(ℝ, E) (B.map (τ p.1)) p.2 v)) ≠ 0 →
          ∀ s ∈ Icc (0 : ℝ) 1,
            (1 - s) • β (normalPart (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ p.1) (B.map (τ p.1) p.2)
              (J _ (mfderiv IM 𝓘(ℝ, E) (B.map (τ p.1)) p.2 v)))) +
            s • tangentPart (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ p.1) (B.map (τ p.1) p.2)
              (mfderiv IM 𝓘(ℝ, E) (B.map (τ p.1)) p.2 v)) ≠ 0 := by
  obtain ⟨w, hw, hev⟩ := exists_tendsto_pairing hW hUW hΦ hch hτ ht₀ hm₀
  have hpure : pure (t₀, m₀) ≤ 𝓝[T] t₀ ×ˢ 𝓝 m₀ := by
    rw [← prod_pure_pure]
    exact prod_mono (pure_le_nhdsWithin ht₀) (pure_le_nhds m₀)
  have hgood₀ := hpure hev
  have hpair {p : ℝ × M} (hp : p.1 ∈ T ∧ B.map (τ p.1) p.2 ∈ U p.1 ∧
      ∀ (i j : Fin 3) (u v : E),
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ p.1) (B.map (τ p.1) p.2) u : Fin 3 → ℂ) =
          Pi.single i 1 →
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ p.1) (B.map (τ p.1) p.2) v : Fin 3 → ℂ) =
          Pi.single j Complex.I →
        (σ (τ p.1)).toFun (B.map (τ p.1) p.2) ![u, v] = w p i j)
      {η : (Fin 3 → ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (hη : ∀ u v : E,
        η ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ p.1) (B.map (τ p.1) p.2) u,
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ p.1) (B.map (τ p.1) p.2) v] =
          (σ (τ p.1)).toFun (B.map (τ p.1) p.2) ![u, v]) :
      TangentForm.pairing η = w p := by
    funext i j
    have hb := (hch p.1 hp.1).isPointChart.bijective_mfderiv hp.2.1
    obtain ⟨u, hu⟩ := hb.2 (Pi.single i (1 : ℂ) : Fin 3 → ℂ)
    obtain ⟨v, hv⟩ := hb.2 (Pi.single j Complex.I : Fin 3 → ℂ)
    refine Eq.trans ?_ ((hη u v).trans (hp.2.2 i j u v hu hv))
    exact (congrArg₂ (fun x y : Fin 3 → ℂ => η ![x, y]) hu hv).symm
  obtain ⟨J₀, hJ₀, hJB₀⟩ := hJ
  obtain ⟨η₀, K₀, hηf₀, -, hη₀, hK₀, hN₀, hd₀⟩ := (hch t₀ ht₀).exists_model hJ₀ hJB₀ hm₀
  have hp₀ : TangentForm.pairing η₀ = w (t₀, m₀) := hpair hgood₀ hηf₀
  have h22 : w (t₀, m₀) 2 2 ≠ 0 :=
    hp₀ ▸ left_ne_zero_of_mul (TangentForm.pairing_two_pos hη₀ hK₀ hN₀).ne'
  have hdet : (TangentForm.schurMap (w (t₀, m₀))).det ≠ 0 :=
    hp₀ ▸ left_ne_zero_of_mul (TangentForm.det_schurMap_mul_pos hη₀ hK₀ hN₀ hd₀).ne'
  refine ⟨TangentForm.schurMap (w (t₀, m₀)), hdet, fun J hJ hJB v r hr hv =>
    ⟨(hch t₀ ht₀).normalPart_eq_zero hJB hm₀ hv, ?_⟩, ?_⟩
  · obtain ⟨η, K, hηf, hKf, hη, hK, hN, hd⟩ := (hch t₀ ht₀).exists_model hJ hJB hm₀
    have h1 := TangentForm.det_schurMap_mul_pos hη hK hN hd
    rw [hpair hgood₀ hηf] at h1
    have h2 : (Pi.single 2 (r : ℂ) : Fin 3 → ℂ) = r • (Pi.single 2 1 : Fin 3 → ℂ) := by
      funext k
      fin_cases k <;> simp
    have h3 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ t₀) (B.map (τ t₀) m₀)
        (J _ (mfderiv IM 𝓘(ℝ, E) (B.map (τ t₀)) m₀ v)) : Fin 3 → ℂ) = r • K (Pi.single 2 1) :=
      (hKf _).symm.trans ((congrArg K (hv.trans h2)).trans (map_smul K r _))
    have h4 : ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ t₀) (B.map (τ t₀) m₀)
        (J _ (mfderiv IM 𝓘(ℝ, E) (B.map (τ t₀)) m₀ v)) : Fin 3 → ℂ) 2).im =
        r * (K (Pi.single 2 1) 2).im := by
      refine (congrArg (fun z : Fin 3 → ℂ => (z 2).im) h3).trans ?_
      simp
    rw [h4]
    have h5 := mul_pos h1 (mul_self_pos.2 hr)
    nlinarith
  · let β : ℂ ≃L[ℝ] ℂ := (TangentForm.schurMap (w (t₀, m₀))).toContinuousLinearEquivOfDetNeZero hdet
    have hβ (z : ℂ) : β.symm (TangentForm.schurMap (w (t₀, m₀)) z) = z := β.symm_apply_apply z
    have hP : Tendsto (fun p => (TangentForm.schurMap (w p)).comp (β.symm : ℂ →L[ℝ] ℂ))
        (𝓝[T] t₀ ×ˢ 𝓝 m₀) (𝓝 (ContinuousLinearMap.id ℝ ℂ)) := by
      have h1 := ((TangentForm.continuousAt_schurMap h22).tendsto.comp hw)
      have h2 : ContinuousLinearMap.id ℝ ℂ =
          (TangentForm.schurMap (w (t₀, m₀))).comp (β.symm : ℂ →L[ℝ] ℂ) :=
        ContinuousLinearMap.ext fun z => (β.apply_symm_apply z).symm
      rw [h2]
      exact (((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip (β.symm : ℂ →L[ℝ] ℂ)).continuous.tendsto
        _).comp h1
    filter_upwards [hev, hP.eventually (Metric.ball_mem_nhds _ one_pos)] with p hp hpP J hJ hJB v hv
      s hs
    obtain ⟨η, K, hηf, hKf, hη, hK, hN, -⟩ := (hch p.1 hp.1).exists_model hJ hJB hp.2.1
    have h1 := (hch p.1 hp.1).mfderiv_map_eq_realIncl hp.2.1 v
    have h2 := TangentForm.schurMap_pos hη hK hN
      (a := mfderiv IM 𝓘(ℝ, Fin 3 → ℝ) (B.lagrangianCoord (τ p.1) (Φ p.1)) p.2 v) (h1 ▸ hv)
    rw [hpair hp hηf, ← h1] at h2
    refine TangentForm.segment_ne_zero (P := (TangentForm.schurMap (w p)).comp
      (β.symm : ℂ →L[ℝ] ℂ)) (mem_ball_iff_norm.1 hpP) (h2.trans_eq ?_) hs
    exact congrArg (inner ℝ _) (congrArg (TangentForm.schurMap (w p))
      ((congrArg normalPart (hKf _)).trans (hβ _).symm))

end ChartFamily

end SkeinsOnBranes
