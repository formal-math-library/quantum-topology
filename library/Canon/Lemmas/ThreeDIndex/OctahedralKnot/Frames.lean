/-
The frames of the developed octahedra.
-/
import Canon.Lemmas.ThreeDIndex.OctahedralKnot.Gluing

/-!
# Frames of the developed octahedra

A developed tetrahedron carries a linear similarity from the standard octahedron, with vertices
at the null vectors `(1, ±eᵢ)`, to its null vectors.  Across a face two such frames differ by an
integral isometry of the Lorentz form, so the vectors at the vertices of all translates have
integral coordinates in each frame.

## Main definitions

* `FundamentalShadowLink.OneComponent.axisVector`: the vertices of the standard octahedron.
* `FundamentalShadowLink.OneComponent.frame`: the frame of a tetrahedron.

## Main results

* `FundamentalShadowLink.OneComponent.exists_crossing_frame`: frames across a face.
-/

noncomputable section

open Matrix
open UpperHalfSpace (minkowskiPairing minkowskiPairing_comm minkowskiPairing_smul_left
  minkowskiPairing_smul_right minkowskiPairing_add_left minkowskiPairing_add_right
  minkowskiPairing_sum_left minkowskiPairing_sum_right)
open Hyperbolic Hyperbolic.UpperHalfSpace
open TuraevViro TuraevViro.IdealDeveloping

namespace FundamentalShadowLink.OneComponent

/-- The vertices of the standard octahedron: the null vectors `(1, eⱼ)` and `(1, -eⱼ)`. -/
def intVertex : Fin 6 → Fin 4 → ℤ :=
  ![![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![1, -1, 0, 0], ![1, 0, -1, 0], ![1, 0, 0, -1]]

/-- The vertices of the standard octahedron as real vectors. -/
def axisVector (n : Fin 6) : Fin 4 → ℝ := fun i => (intVertex n i : ℝ)

/-- The vertices of the standard octahedron at the vertices of a tetrahedron: the strands, read
in a mirror in the first layer so that all tetrahedra have one orientation. -/
def label (t : Bool × Fin 4) (a : Fin 4) : Fin 6 :=
  if t.1 then strands t a else Equiv.swap 1 4 (strands t a)

/-- The integral Lorentz form. -/
def intPairing (x y : Fin 4 → ℤ) : ℤ := x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3

theorem minkowskiPairing_intCast (x y : Fin 4 → ℤ) :
    minkowskiPairing (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) = intPairing x y := by
  simp [minkowskiPairing, intPairing]

theorem intPairing_label : ∀ (t : Bool × Fin 4) (a b : Fin 4),
    intPairing (intVertex (label t a)) (intVertex (label t b)) =
      if strands t a = strands t b then 0 else if strands t b = strands t a + 3 then 2 else 1 := by
  decide +kernel

theorem minkowskiPairing_axis_label (t : Bool × Fin 4) (a b : Fin 4) :
    minkowskiPairing (axisVector (label t a)) (axisVector (label t b)) =
      2 * Octahedron.octPairing (strands t a) (strands t b) := by
  rw [show minkowskiPairing (axisVector (label t a)) (axisVector (label t b)) = _ from
    minkowskiPairing_intCast _ _, intPairing_label, Octahedron.octPairing]
  split_ifs <;> norm_num

theorem det_intVertex_label : ∀ t : Bool × Fin 4,
    (Matrix.of fun a => intVertex (label t a)).det = -2 := by
  decide +kernel

theorem det_axis_label (t : Bool × Fin 4) :
    (Matrix.of fun a => axisVector (label t a)).det = -2 := by
  have h := congrArg (fun n : ℤ => (n : ℝ)) (det_intVertex_label t)
  simp only [Int.cast_det, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The integral isometry by which the frames differ across a face. -/
def crossingMatrix : Fin 16 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![2, 1, 1, -1; -1, 0, -1, 1; 1, 1, 0, -1; 1, 1, 1, 0],
    1,
    1,
    !![2, -1, 1, -1; 1, -1, 1, 0; 1, -1, 0, -1; -1, 0, -1, 1],
    !![2, 1, -1, -1; -1, -1, 0, 1; 1, 1, -1, 0; -1, 0, 1, 1],
    1,
    !![2, -1, -1, -1; 1, 0, -1, -1; -1, 1, 0, 1; 1, -1, -1, 0],
    !![2, 1, -1, 1; -1, 0, 1, -1; -1, -1, 0, -1; -1, -1, 1, 0],
    1,
    !![2, 1, 1, 1; -1, -1, -1, 0; -1, 0, -1, -1; 1, 1, 0, 1],
    !![2, -1, 1, 1; 1, 0, 1, 1; 1, -1, 0, 1; -1, 1, -1, 0],
    1,
    1,
    !![2, -1, -1, -1; 1, -1, -1, 0; -1, 1, 0, 1; -1, 0, 1, 1],
    1,
    1]

theorem crossingMatrix_apply : ∀ (f : Fin 16) (b : Fin 4), b ≠ (pairing (f, false)).2 →
    crossingMatrix f *ᵥ intVertex (label (pairing (f, false)).1 b) =
      intVertex (label (pairing (f, true)).1 (glueMap f b)) := by
  decide +kernel

theorem det_crossingMatrix : ∀ f : Fin 16, (crossingMatrix f).det = 1 := by
  decide +kernel

theorem crossingMatrix_isometry : ∀ f : Fin 16, (crossingMatrix f)ᵀ *
    Matrix.diagonal ![1, -1, -1, -1] * crossingMatrix f = Matrix.diagonal ![1, -1, -1, -1] := by
  decide +kernel

/-- A matrix of integers as a linear map of the real vectors. -/
def realMap (B : Matrix (Fin 4) (Fin 4) ℤ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  Matrix.toLin' (B.map (Int.cast : ℤ → ℝ))

theorem realMap_intCast (B : Matrix (Fin 4) (Fin 4) ℤ) (z : Fin 4 → ℤ) :
    realMap B (fun i => (z i : ℝ)) = fun i => ((B *ᵥ z) i : ℝ) := by
  funext i
  simp [realMap, Matrix.mulVec, dotProduct]

theorem realMap_one : realMap 1 = LinearMap.id := by
  simp [realMap, Matrix.map_one]

theorem realMap_mul (B C : Matrix (Fin 4) (Fin 4) ℤ) :
    realMap (B * C) = realMap B ∘ₗ realMap C := by
  simp only [realMap]
  rw [← Matrix.toLin'_mul]
  exact congrArg _ (Matrix.map_mul (f := Int.castRingHom ℝ))

/-- An integral isometry keeps the pairing. -/
theorem minkowskiPairing_realMap {B : Matrix (Fin 4) (Fin 4) ℤ}
    (hB : Bᵀ * Matrix.diagonal ![1, -1, -1, -1] * B = Matrix.diagonal ![1, -1, -1, -1])
    (x y : Fin 4 → ℝ) : minkowskiPairing (realMap B x) (realMap B y) = minkowskiPairing x y := by
  have hp : ∀ u v : Fin 4 → ℝ, minkowskiPairing u v =
      u ⬝ᵥ (Matrix.diagonal ![(1 : ℝ), -1, -1, -1] *ᵥ v) := fun u v => by
    simp [minkowskiPairing, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four]
    ring
  have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℤ => A.map (Int.castRingHom ℝ)) hB
  simp only [Matrix.map_mul, Matrix.transpose_map, Matrix.diagonal_map (map_zero _)] at h
  have hd : (Int.castRingHom ℝ ∘ ![1, -1, -1, -1] : Fin 4 → ℝ) = ![(1 : ℝ), -1, -1, -1] := by
    funext i
    fin_cases i <;> simp
  rw [show (fun m => Int.castRingHom ℝ (![1, -1, -1, -1] m)) = ![(1 : ℝ), -1, -1, -1] from hd] at h
  rw [hp, hp, realMap, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, ← Matrix.mul_assoc]
  change x ᵥ* ((B.map (Int.castRingHom ℝ))ᵀ * _ * B.map (Int.castRingHom ℝ)) ⬝ᵥ y = _
  rw [h, ← Matrix.dotProduct_mulVec]

theorem det_realMap (B : Matrix (Fin 4) (Fin 4) ℤ) : LinearMap.det (realMap B) = B.det := by
  rw [realMap, LinearMap.det_toLin', Int.cast_det]

/-- The basis of the standard vertices of a tetrahedron. -/
def axisBasis (t : Bool × Fin 4) : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank
    (b := fun a => axisVector (label t a))
    (Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of fun a => axisVector (label t a))
      (by rw [det_axis_label]; norm_num))
    (Module.finrank_fin_fun ℝ).symm

@[simp] theorem axisBasis_apply (t : Bool × Fin 4) (a : Fin 4) :
    axisBasis t a = axisVector (label t a) := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) a

/-- Isometries of the form that agree on three null vectors of positive pairings and have one
orientation agree. -/
theorem eq_of_agree {P Q : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)} {c : ℝ} (hc : c ≠ 0)
    (hP : ∀ x y, minkowskiPairing (P x) (P y) = c * minkowskiPairing x y)
    (hQ : ∀ x y, minkowskiPairing (Q x) (Q y) = c * minkowskiPairing x y)
    (hd : 0 < LinearMap.det P * LinearMap.det Q)
    (v : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ)) (a : Fin 4)
    (hnull : ∀ b, b ≠ a → minkowskiPairing (v b) (v b) = 0)
    (hpos : ∀ b d, b ≠ a → d ≠ a → b ≠ d → 0 < minkowskiPairing (v b) (v d))
    (h : ∀ b, b ≠ a → P (v b) = Q (v b)) : P = Q := by
  have hQd : LinearMap.det Q ≠ 0 := fun h0 => by simp [h0] at hd
  let Qe := Q.equivOfDetNeZero hQd
  have hQe : ∀ x, Q (Qe.symm x) = x := Qe.apply_symm_apply
  set C := Qe.symm.toLinearMap ∘ₗ P with hC
  have hQC : Q ∘ₗ C = P := LinearMap.ext fun x => hQe _
  have hCp : ∀ x y, minkowskiPairing (C x) (C y) = minkowskiPairing x y := fun x y => by
    have := hQ (C x) (C y)
    rw [show Q (C x) = P x from hQe _, show Q (C y) = P y from hQe _, hP] at this
    exact (mul_left_cancel₀ hc this).symm
  have hC1 : LinearMap.det C = 1 := by
    rcases sq_eq_one_iff.1 (det_sq_eq_one hCp) with h1 | h1
    · exact h1
    · rw [← hQC, LinearMap.det_comp, h1] at hd
      nlinarith [mul_self_nonneg (LinearMap.det Q)]
  have hfix : ∀ b, b ≠ a → C (v b) = v b := fun b hb => by
    show Qe.symm (P (v b)) = v b
    rw [h b hb]
    exact Qe.symm_apply_apply _
  -- the fourth vector moves by a vector that pairs to zero with the three
  set r := v.repr (C (v a)) with hr
  have hexp : C (v a) = ∑ b, r b • v b := (v.sum_repr _).symm
  have hdet : r a = 1 := by
    have hM : LinearMap.toMatrix v v C = (1 : Matrix (Fin 4) (Fin 4) ℝ).updateCol a r := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.updateCol_apply]
      by_cases hj : j = a
      · subst hj; simp [r]
      · rw [if_neg hj, hfix j hj, v.repr_self, Matrix.one_apply, Finsupp.single_apply]
        exact if_congr eq_comm rfl rfl
    have := LinearMap.det_toMatrix v C
    rw [hM, hC1, ← Matrix.cramer_apply, Matrix.cramer_one] at this
    simpa using this
  have horth : ∀ b, b ≠ a → minkowskiPairing (C (v a) - v a) (v b) = 0 := fun b hb => by
    have := hCp (v a) (v b)
    rw [hfix b hb] at this
    simp only [minkowskiPairing, Pi.sub_apply] at this ⊢
    linarith
  have hzero : ∀ b, b ≠ a → r b = 0 := by
    have hsub : C (v a) - v a = ∑ b, (if b = a then 0 else r b) • v b := by
      have h1 : v a = ∑ b, (if b = a then (1 : ℝ) else 0) • v b := by simp
      conv_lhs => rw [hexp, h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with hb
      · subst hb; simp [hdet]
      · simp
    intro b hb
    obtain ⟨d, e, hbd, hbe, hde, hd', he, hall⟩ : ∃ d e, b ≠ d ∧ b ≠ e ∧ d ≠ e ∧ d ≠ a ∧ e ≠ a ∧
        (Finset.univ : Finset (Fin 4)) = {a, b, d, e} := by
      have : ∀ a b : Fin 4, b ≠ a → ∃ d e, b ≠ d ∧ b ≠ e ∧ d ≠ e ∧ d ≠ a ∧ e ≠ a ∧
          (Finset.univ : Finset (Fin 4)) = {a, b, d, e} := by decide
      exact this a b hb
    have key : ∀ s, s ≠ a → r b * minkowskiPairing (v b) (v s) +
        r d * minkowskiPairing (v d) (v s) + r e * minkowskiPairing (v e) (v s) = 0 := fun s hs => by
      have := horth s hs
      rw [hsub, minkowskiPairing_sum_left, hall] at this
      simpa [minkowskiPairing_smul_left, show ∀ y, minkowskiPairing 0 y = 0 from fun y => by
        simp [minkowskiPairing], hb, hb.symm, hd', hd'.symm, he, he.symm, hbd, hbe, hde,
        add_assoc] using this
    have e1 := key b hb
    have e2 := key d hd'
    have e3 := key e he
    have p1 := hpos b d hb hd' hbd
    have p2 := hpos b e hb he hbe
    have p3 := hpos d e hd' he hde
    rw [hnull b hb] at e1
    rw [hnull d hd'] at e2
    rw [hnull e he] at e3
    rw [minkowskiPairing_comm (v d) (v b), minkowskiPairing_comm (v e) (v b)] at e1
    rw [minkowskiPairing_comm (v e) (v d)] at e2
    set p := minkowskiPairing (v b) (v d)
    set q := minkowskiPairing (v b) (v e)
    set s := minkowskiPairing (v d) (v e)
    have : r b * (2 * p * q) = 0 := by linear_combination q * e2 + p * e3 - s * e1
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · exact absurd h0 (by positivity)
  have hCa : C (v a) = v a := by
    rw [hexp, Finset.sum_eq_single a (fun b _ hb => by rw [hzero b hb, zero_smul]) (by simp),
      hdet, one_smul]
  have : C = LinearMap.id := v.ext fun b => by
    by_cases hb : b = a
    · subst hb; exact hCa
    · exact hfix b hb
  rw [← hQC, this, LinearMap.comp_id]

variable (F : FittedDecoration triangulation fun _ => (1 + Complex.I) / 2)
  (G : triangulation.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)

/-- The frame of a tetrahedron: the standard vertices go to the placed null vectors. -/
def frame (t : Bool × Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  (axisBasis t).constr ℝ fun a => linearOf (G t) (F.vec t a)

theorem frame_axisVector (t : Bool × Fin 4) (a : Fin 4) :
    frame F G t (axisVector (label t a)) = linearOf (G t) (F.vec t a) := by
  rw [← axisBasis_apply, frame, Module.Basis.constr_basis]

variable {F G}

/-- A frame is a similarity. -/
theorem minkowskiPairing_frame
    (hp : ∀ t a b, minkowskiPairing (F.vec t a) (F.vec t b) =
      Octahedron.octPairing (strands t a) (strands t b))
    (t : Bool × Fin 4) (x y : Fin 4 → ℝ) :
    minkowskiPairing (frame F G t x) (frame F G t y) = 1 / 2 * minkowskiPairing x y := by
  conv_lhs => rw [← (axisBasis t).sum_repr x, ← (axisBasis t).sum_repr y]
  conv_rhs => rw [← (axisBasis t).sum_repr x, ← (axisBasis t).sum_repr y]
  simp only [map_sum, map_smul, axisBasis_apply, frame_axisVector, minkowskiPairing_sum_left,
    minkowskiPairing_sum_right, minkowskiPairing_smul_left, minkowskiPairing_smul_right,
    minkowskiPairing_linearOf, hp, minkowskiPairing_axis_label, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- A frame keeps the orientation. -/
theorem det_frame_pos (hG : ∀ t, G t ∈ orientationPreserving) (t : Bool × Fin 4) :
    0 < LinearMap.det (frame F G t) := by
  have h := det_of_map (frame F G t) fun a => axisVector (label t a)
  simp only [frame_axisVector] at h
  rw [det_of_map, det_axis_label] at h
  have h1 := F.det_vec_neg t
  have h2 : 0 < LinearMap.det (linearOf (G t)) := (det_linearOf_pos_iff _).2 (hG t)
  nlinarith

/-- **Across a face** the translated frame of the first tetrahedron is the frame of the second
composed with the integral isometry of the face. -/
theorem exists_crossing_frame {S : CompleteStructure (InteriorSpace triangulation)}
    (hD : IsDevelopment isOrientedIdeal.1 F S G)
    (hp : ∀ t a b, minkowskiPairing (F.vec t a) (F.vec t b) =
      Octahedron.octPairing (strands t a) (strands t b))
    (f : Fin 16) :
    ∃ γ ∈ S.Γ,
      linearOf γ ∘ₗ frame F G (pairing (f, false)).1 =
        frame F G (pairing (f, true)).1 ∘ₗ realMap (crossingMatrix f) ∧
      ∀ x : OpenTruncated, x.1 (pairing (f, false)).2 = 0 →
        γ (G (pairing (f, false)).1 (straighten (F.isDecoration (pairing (f, false)).1) x)) =
          G (pairing (f, true)).1
            (straighten (F.isDecoration (pairing (f, true)).1) (permTruncated (glueMap f) x)) := by
  obtain ⟨γ, hγ, -, hvec⟩ := hD.isPlacement.exists_crossing f (isOrientedIdeal.2 f)
  refine ⟨γ, hγ, ?_, fun x hx => apply_straighten_eq (f := γ * G _) _ _ fun a ha =>
    hvec a fun h => ha (h ▸ hx)⟩
  set t := (pairing (f, false)).1
  set t' := (pairing (f, true)).1
  refine eq_of_agree (c := (1 / 2 : ℝ)) (by norm_num) (fun x y => ?_) (fun x y => ?_) ?_
    (axisBasis t) (pairing (f, false)).2 (fun b _ => ?_) (fun b d hb hd hbd => ?_) fun b hb => ?_
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, minkowskiPairing_linearOf,
      minkowskiPairing_frame hp]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, minkowskiPairing_frame hp,
      minkowskiPairing_realMap (crossingMatrix_isometry f)]
  · rw [LinearMap.det_comp, LinearMap.det_comp, det_realMap, det_crossingMatrix, Int.cast_one,
      mul_one]
    exact mul_pos (mul_pos ((det_linearOf_pos_iff γ).2 (hD.group_le hγ)) (det_frame_pos hD.mem t))
      (det_frame_pos hD.mem t')
  · simp [minkowskiPairing_axis_label, Octahedron.octPairing]
  · rw [axisBasis_apply, axisBasis_apply, minkowskiPairing_axis_label, Octahedron.octPairing,
      if_neg ((strands_injective t).ne hbd)]
    split_ifs <;> norm_num
  · rw [axisBasis_apply, LinearMap.comp_apply, LinearMap.comp_apply, frame_axisVector]
    rw [show realMap (crossingMatrix f) (axisVector (label t b)) =
        axisVector (label t' (glueMap f b)) from
      (realMap_intCast _ _).trans (by rw [crossingMatrix_apply f b hb]; rfl), frame_axisVector,
      ← LinearMap.comp_apply, ← linearOf_mul]
    exact hvec b hb

end FundamentalShadowLink.OneComponent

end
