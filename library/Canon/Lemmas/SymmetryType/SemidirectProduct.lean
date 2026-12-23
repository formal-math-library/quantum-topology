/-
The semidirect product of `SO(2)` and `O(2)` has a Lorentzian real form.
-/
import Canon.Lemmas.Checks.SymmetryType.TimeReversal
import Canon.Lemmas.SymmetryType.CircleRotation
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The semidirect product of `SO(2)` and `O(2)`

The rotations of the plane act on `O(2)`: a rotation fixes the rotations and is composed with the
reflections.  Freed and Hopkins (*Reflection positivity and invertible topological phases*, 2.4 and
2.13) name the semidirect product, with its projection to `SO(2)`, as a pair without a Lorentzian
real form.  It has one: half of a rotation of `O(2)` makes up for the twist, so the complex group
contains boosts that commute with `O(2)`.

## Main definition

* `SymmetryType.reflectionTwist`: the action of the rotations on `O(2)`.

## Main result

* `SymmetryType.exists_symmetryType_semidirectProduct`: the projection of the semidirect product is
  the homomorphism of a symmetry type, hence has a Lorentzian real form.
-/

open Matrix SemidirectProduct
open scoped ComplexConjugate

noncomputable section

namespace SymmetryType

/-- An orthogonal matrix of determinant one commutes with the rotations of the plane. -/
theorem mul_circleRotation {A : orthogonalGroup (Fin 2) ℝ} (hA : A.1.det = 1) (z : Circle) :
    A * circleRotation z = circleRotation z * A := by
  obtain ⟨w, hw⟩ := exists_circleRotation_eq (mem_specialOrthogonalGroup_iff.2 ⟨A.2, hA⟩)
  obtain rfl : circleRotation w = A := Subtype.ext hw
  rw [← map_mul, mul_comm, map_mul]

/-- An orthogonal matrix that is no rotation has determinant `-1`. -/
theorem det_eq_neg_one {A : orthogonalGroup (Fin 2) ℝ} (hA : A.1.det ≠ 1) : A.1.det = -1 := by
  have h := congrArg det ((mem_orthogonalGroup_iff (Fin 2) ℝ).1 A.2)
  rw [det_mul, det_transpose, det_one] at h
  exact (mul_self_eq_one_iff.1 h).resolve_left hA

/-- The reflections of the plane. -/
theorem exists_reflection_eq {A : orthogonalGroup (Fin 2) ℝ} (hA : A.1.det ≠ 1) :
    ∃ w : Circle, A.1 = !![(w : ℂ).re, (w : ℂ).im; (w : ℂ).im, -(w : ℂ).re] := by
  have hσ : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, -1] = 1 := by
    rw [mul_fin_two, one_fin_two]
    norm_num
  have hσ' : !![1, 0; 0, -1] ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff, show (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      !![1, 0; 0, -1] by ext i j; fin_cases i <;> fin_cases j <;> rfl, hσ]
  obtain ⟨w, hw⟩ := exists_circleRotation_eq (mem_specialOrthogonalGroup_iff.2
    ⟨mul_mem A.2 hσ', by rw [det_mul, det_eq_neg_one hA, det_fin_two_of]; norm_num⟩)
  refine ⟨w, ?_⟩
  rw [← mul_one A.1, ← hσ, ← mul_assoc, ← hw]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [circleRotation]

/-- A reflection of the plane conjugates every rotation into its inverse. -/
theorem mul_circleRotation_inv {A : orthogonalGroup (Fin 2) ℝ} (hA : A.1.det ≠ 1) (z : Circle) :
    A * circleRotation z⁻¹ = circleRotation z * A := by
  obtain ⟨w, hw⟩ := exists_reflection_eq hA
  refine Subtype.ext ?_
  change A.1 * (circleRotation z⁻¹).1 = (circleRotation z).1 * A.1
  rw [hw]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [circleRotation] <;> ring

theorem det_circleRotation (z : Circle) : (circleRotation z).1.det = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  change det !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] = 1
  rw [det_fin_two_of]
  linarith

/-- Rotations do not change the determinant. -/
theorem det_circleRotation_mul (z : Circle) (A : orthogonalGroup (Fin 2) ℝ) :
    (circleRotation z * A).1.det = A.1.det :=
  (det_mul _ _).trans (by rw [det_circleRotation, one_mul])

/-- **The action of the rotations of the plane on `O(2)`**: the rotation by `z` fixes the rotations
and is composed with the reflections. -/
def reflectionTwist : Circle →* MulAut (orthogonalGroup (Fin 2) ℝ) where
  toFun z :=
  { toFun A := if A.1.det = 1 then A else circleRotation z * A
    invFun A := if A.1.det = 1 then A else circleRotation z⁻¹ * A
    left_inv A := by
      by_cases h : A.1.det = 1
      · simp only [h, if_true]
      · simp only [h, if_false, det_circleRotation_mul]
        rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    right_inv A := by
      by_cases h : A.1.det = 1
      · simp only [h, if_true]
      · simp only [h, if_false, det_circleRotation_mul]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    map_mul' A B := by
      have hd : (A * B).1.det = A.1.det * B.1.det := det_mul _ _
      by_cases hA : A.1.det = 1 <;> by_cases hB : B.1.det = 1
      · simp only [hd, hA, hB, mul_one, if_true]
      · simp only [hd, hA, hB, one_mul, if_true, if_false]
        rw [← mul_assoc, ← mul_assoc, mul_circleRotation hA]
      · simp only [hd, hA, hB, mul_one, if_true, if_false, mul_assoc]
      · rw [if_pos (by rw [hd, det_eq_neg_one hA, det_eq_neg_one hB]; norm_num), if_neg hA,
          if_neg hB, ← mul_circleRotation_inv hA, mul_assoc, ← mul_assoc (circleRotation _),
          ← map_mul, inv_mul_cancel, map_one, one_mul] }
  map_one' := by
    ext1 A
    change (if _ then _ else _) = _
    rw [map_one, one_mul, ite_self]
    rfl
  map_mul' z w := by
    ext1 A
    change (if A.1.det = 1 then A else circleRotation (z * w) * A) =
      if (if A.1.det = 1 then A else circleRotation w * A).1.det = 1
        then if A.1.det = 1 then A else circleRotation w * A
        else circleRotation z * if A.1.det = 1 then A else circleRotation w * A
    by_cases h : A.1.det = 1
    · simp only [h, if_true]
    · simp only [h, if_false, det_circleRotation_mul]
      rw [map_mul, mul_assoc]

theorem reflectionTwist_of_det_eq_one {A : orthogonalGroup (Fin 2) ℝ} (hA : A.1.det = 1)
    (z : Circle) : reflectionTwist z A = A :=
  if_pos hA

theorem reflectionTwist_of_det_ne_one {A : orthogonalGroup (Fin 2) ℝ} (hA : A.1.det ≠ 1)
    (z : Circle) : reflectionTwist z A = circleRotation z * A :=
  if_neg hA

/-- The twisted matrix depends continuously on the rotation and on the matrix. -/
theorem continuous_reflectionTwist :
    Continuous fun x : Circle × orthogonalGroup (Fin 2) ℝ => reflectionTwist x.1 x.2 := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
  have h (x : Circle × orthogonalGroup (Fin 2) ℝ) : (reflectionTwist x.1 x.2).1 =
      ((1 + x.2.1.det) / 2) • x.2.1 + ((1 - x.2.1.det) / 2) • ((circleRotation x.1).1 * x.2.1) := by
    by_cases hA : x.2.1.det = 1
    · rw [reflectionTwist_of_det_eq_one hA, hA]
      norm_num
    · rw [reflectionTwist_of_det_ne_one hA, det_eq_neg_one hA]
      norm_num
  refine Continuous.congr ?_ fun x => (h x).symm
  have hR := continuous_subtype_val.comp (continuous_circleRotation.comp
    (continuous_fst (X := Circle) (Y := orthogonalGroup (Fin 2) ℝ)))
  have hA := continuous_subtype_val.comp (continuous_snd (X := Circle)
    (Y := orthogonalGroup (Fin 2) ℝ))
  have hd := hA.matrix_det
  exact (((continuous_const.add hd).div_const 2).smul hA).add
    (((continuous_const.sub hd).div_const 2).smul (hR.matrix_mul hA))

/-- A twisted matrix and a rotation. -/
theorem reflectionTwist_mul_circleRotation (z : Circle) (A : orthogonalGroup (Fin 2) ℝ) :
    reflectionTwist z A * circleRotation z = circleRotation z * reflectionTwist z⁻¹ A := by
  by_cases hA : A.1.det = 1
  · rw [reflectionTwist_of_det_eq_one hA, reflectionTwist_of_det_eq_one hA, mul_circleRotation hA]
  · rw [reflectionTwist_of_det_ne_one hA, reflectionTwist_of_det_ne_one hA, mul_assoc]
    congr 1
    simpa using mul_circleRotation_inv hA z⁻¹

/-- The reversal of time of the semidirect product. -/
def semidirectReversal : orthogonalGroup (Fin 2) ℝ ⋊[reflectionTwist] Circle →*
    orthogonalGroup (Fin 2) ℝ ⋊[reflectionTwist] Circle where
  toFun x := ⟨x.left * circleRotation x.right, x.right⁻¹⟩
  map_one' := SemidirectProduct.ext (by simp) (by simp)
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ (by simp [mul_comm])
    simp only [mul_left, mul_right, map_mul, mul_assoc]
    rw [reflectionTwist_of_det_eq_one (det_circleRotation _), ← mul_assoc (circleRotation _),
      ← reflectionTwist_mul_circleRotation, mul_assoc]

/-- The element `diag(1, z⁻¹)`, in the basis of the common eigenvectors of the rotations. -/
def halfTurn : Circle →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun z := !![(1 + conj (z : ℂ)) / 2, Complex.I * (1 - conj (z : ℂ)) / 2;
    -(Complex.I * (1 - conj (z : ℂ)) / 2), (1 + conj (z : ℂ)) / 2]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    have h := Complex.I_mul_I
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · linear_combination (1 - conj (z : ℂ)) * (1 - conj (w : ℂ)) / 4 * h
    · ring
    · ring
    · linear_combination (1 - conj (z : ℂ)) * (1 - conj (w : ℂ)) / 4 * h

/-- Conjugation by the half turn is the twist. -/
theorem halfTurn_mul (z : Circle) (A : orthogonalGroup (Fin 2) ℝ) :
    halfTurn z * A.1.map (algebraMap ℝ ℂ) =
      (reflectionTwist z A).1.map (algebraMap ℝ ℂ) * halfTurn z := by
  by_cases hA : A.1.det = 1
  · rw [reflectionTwist_of_det_eq_one hA]
    obtain ⟨w, hw⟩ := exists_circleRotation_eq (mem_specialOrthogonalGroup_iff.2 ⟨A.2, hA⟩)
    rw [← hw]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, circleRotation, halfTurn] <;> ring
  · obtain ⟨w, hw⟩ := exists_reflection_eq hA
    rw [reflectionTwist_of_det_ne_one hA]
    change _ = ((circleRotation z).1 * A.1).map (algebraMap ℝ ℂ) * _
    rw [hw]
    have hs : conj (z : ℂ) = (z : ℂ).re - (z : ℂ).im * Complex.I :=
      Complex.ext (by simp) (by simp)
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    have hC : ((z : ℂ).re : ℂ) * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := mod_cast h
    have hI := Complex.I_mul_I
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, circleRotation, halfTurn, hs]
    all_goals generalize ((z : ℂ).re : ℂ) = x at *
    all_goals generalize ((z : ℂ).im : ℂ) = y at *
    all_goals generalize ((w : ℂ).re : ℂ) = a at *
    all_goals generalize ((w : ℂ).im : ℂ) = b at *
    · linear_combination -(a + Complex.I * b) / 2 * hC + y / 2 * (b + x * b + y * a) * hI
    · linear_combination -(b - Complex.I * a) / 2 * hC - y / 2 * (a + x * a - y * b) * hI
    · linear_combination -(b - Complex.I * a) / 2 * hC - y / 2 * (a + x * a - y * b) * hI
    · linear_combination (a + Complex.I * b) / 2 * hC - y / 2 * (b + x * b + y * a) * hI

/-- A faithful representation of the semidirect product in the plane. -/
def planeRepresentation :
    orthogonalGroup (Fin 2) ℝ ⋊[reflectionTwist] Circle →* GL (Fin 2) ℂ :=
  MonoidHom.toHomUnits
    { toFun x := x.left.1.map (algebraMap ℝ ℂ) * halfTurn x.right
      map_one' := by simp
      map_mul' x y := by
        rw [mul_left, mul_right, map_mul, Matrix.mul_assoc _ (halfTurn _),
          ← Matrix.mul_assoc (halfTurn _) _ (halfTurn _), halfTurn_mul, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul]
        rfl }

theorem planeRepresentation_injective : Function.Injective planeRepresentation := by
  refine (injective_iff_map_eq_one _).2 fun x hx => ?_
  have h : x.left.1.map (algebraMap ℝ ℂ) * halfTurn x.right = 1 := congrArg Units.val hx
  have h' : x.left.1.map (algebraMap ℝ ℂ) = halfTurn x.right⁻¹ := by
    rw [← mul_one (x.left.1.map _), ← map_one halfTurn, ← mul_inv_cancel x.right, map_mul,
      ← mul_assoc, h, one_mul]
  have h₀ := congrArg Complex.im (congrFun (congrFun h' 0) 1)
  have h₁ : ((x.right : Circle) : ℂ).re = 1 := by
    simp [halfTurn] at h₀
    linarith
  have h₂ := Circle.normSq_coe x.right
  rw [Complex.normSq_apply, h₁, mul_one, add_eq_left, mul_self_eq_zero] at h₂
  have h₃ : x.right = 1 := Circle.ext (Complex.ext h₁ h₂)
  rw [h₃, inv_one, map_one, ← Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)] at h'
  exact SemidirectProduct.ext (Subtype.ext (Matrix.map_injective Complex.ofReal_injective h')) h₃

variable [TopologicalSpace (orthogonalGroup (Fin 2) ℝ ⋊[reflectionTwist] Circle)]

/-- **The semidirect product of `SO(2)` and `O(2)` is a symmetry type**: its projection to `SO(2)`
has a Lorentzian real form. -/
theorem exists_symmetryType_semidirectProduct
    (h : Topology.IsInducing fun x : orthogonalGroup (Fin 2) ℝ ⋊[reflectionTwist] Circle =>
      (x.left, x.right)) :
    ∃ S : SymmetryType 2 (orthogonalGroup (Fin 2) ℝ ⋊[reflectionTwist] Circle),
      S.ρ = circleRotation.comp rightHom := by
  have hl : Continuous fun x : orthogonalGroup (Fin 2) ℝ ⋊[reflectionTwist] Circle => x.left :=
    continuous_fst.comp h.continuous
  have hr : Continuous fun x : orthogonalGroup (Fin 2) ℝ ⋊[reflectionTwist] Circle => x.right :=
    continuous_snd.comp h.continuous
  have hR := continuous_circleRotation.comp hr
  have : IsTopologicalGroup (orthogonalGroup (Fin 2) ℝ ⋊[reflectionTwist] Circle) :=
  { continuous_mul := h.continuous_iff.2 <|
      ((hl.comp continuous_fst).mul (continuous_reflectionTwist.comp
        ((hr.comp continuous_fst).prodMk (hl.comp continuous_snd)))).prodMk
        ((hr.comp continuous_fst).mul (hr.comp continuous_snd))
    continuous_inv := h.continuous_iff.2 <|
      (continuous_reflectionTwist.comp (hr.inv.prodMk hl.inv)).prodMk hr.inv }
  have := compactSpace_orthogonalGroup 2
  have : CompactSpace (orthogonalGroup (Fin 2) ℝ ⋊[reflectionTwist] Circle) := by
    refine isCompact_univ_iff.1 (h.isCompact_iff.2 ?_)
    rw [Set.image_univ, Set.range_eq_univ.2 fun p => ⟨⟨p.1, p.2⟩, rfl⟩]
    exact isCompact_univ
  refine Checks.LorentzianForm.exists_symmetryType_of_involution (f := planeRepresentation) ?_
    planeRepresentation_injective hR (fun A hA => ?_) (c := semidirectReversal)
    (h.continuous_iff.2 ((hl.mul hR).prodMk hr.inv)) (fun x => ?_) (fun x => ?_) fun x hx => ?_
  · have hT : Continuous halfTurn := continuous_matrix fun i j => by
      fin_cases i <;> fin_cases j <;> simp [halfTurn] <;> fun_prop
    have hf : Continuous fun x : orthogonalGroup (Fin 2) ℝ ⋊[reflectionTwist] Circle =>
        x.left.1.map (algebraMap ℝ ℂ) * halfTurn x.right :=
      ((continuous_subtype_val.comp hl).matrix_map Complex.continuous_ofReal).matrix_mul
        (hT.comp hr)
    exact Units.continuous_iff.2 ⟨hf, hf.comp continuous_inv⟩
  · obtain ⟨z, hz⟩ := exists_circleRotation_eq hA
    exact ⟨inr z, hz⟩
  · refine SemidirectProduct.ext ?_ (inv_inv _)
    change x.left * circleRotation x.right * circleRotation x.right⁻¹ = x.left
    rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  · change (circleRotation x.right⁻¹).1 = lorentzForm 2 * (circleRotation x.right).1 * lorentzForm 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [circleRotation, lorentzForm]
  · have h₁ : x.right = 1 := circleRotation_injective (hx.trans (map_one _).symm)
    refine SemidirectProduct.ext ?_ ?_
    · change x.left * circleRotation x.right = x.left
      rw [h₁, map_one, mul_one]
    · change x.right⁻¹ = x.right
      rw [h₁, inv_one]

end SymmetryType

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
