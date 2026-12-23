import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.LongExclusionCategory
import Canon.Lemmas.TensorCat.PositiveSpherical

/-!
# Characters of a fusion category from one right multiplication

Let `I` be an object of a fusion category and let the eigenvalue `μ` of the right multiplication
by `I` have no eigenvector that vanishes at the unit. The left multiplications commute with that
by `I`, so an eigenvector with value `1` at the unit is a character of the fusion rule. If it is
real its formal codegree is the sum of its squares, and if it is positive it is the
Frobenius–Perron dimension.

## Main results

* `FarTopology.Subfactor.mul_eq_sum_of_eigen`: the character.
* `FarTopology.Subfactor.exists_natCast_mul_sq_eq_of_eigen`: natural multiplicities whose
  dimension times the sum of the squares of the eigenvector is the global dimension, up to sign.
-/

open CategoryTheory MonoidalCategory TensorCat CategoryTheory.Semisimple

universe v u

namespace FarTopology.Subfactor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]
  [Fintype (SimpleClass C)]

/-- The right multiplication by an object is a combination of those by the classes. -/
theorem classVec_tensor_eq_sum (I : C) (y z : SimpleClass C) :
    classVec (y.out ⊗ I) z = ∑ i, classVec I i * fusionCoeff ℂ y.out i.out z.out := by
  rw [classVec_tensor_left, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finsupp.smul_apply, smul_eq_mul, classVec_tensor_apply]

/-- The left multiplications commute with the right multiplication by an object. -/
theorem sum_fusionCoeff_mul_classVec_comm (I : C) (x y z : SimpleClass C) :
    ∑ u : SimpleClass C, classVec (y.out ⊗ I) u * fusionCoeff ℂ x.out u.out z.out =
      ∑ u : SimpleClass C, fusionCoeff ℂ x.out y.out u.out * classVec (u.out ⊗ I) z := by
  simp only [classVec_tensor_eq_sum, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← sum_fusionCoeff_assoc x y i z, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- **An eigenvector of the right multiplication by `I` with value `1` at the unit is a
character**, when no eigenvector of its eigenvalue vanishes at the unit. -/
theorem mul_eq_sum_of_eigen (I : C) {μ : ℝ} {f : SimpleClass C → ℝ}
    (h1 : f (SimpleClass.unit ℂ C) = 1)
    (heig : ∀ y, ∑ z, (classVec (y.out ⊗ I) z : ℝ) * f z = μ * f y)
    (huniq : ∀ g : SimpleClass C → ℝ, (∀ y, ∑ z, (classVec (y.out ⊗ I) z : ℝ) * g z = μ * g y) →
      g (SimpleClass.unit ℂ C) = 0 → g = 0)
    (x y : SimpleClass C) :
    f x * f y = ∑ z, (fusionCoeff ℂ x.out y.out z.out : ℝ) * f z := by
  classical
  set g : SimpleClass C → ℝ := fun y => ∑ z, (fusionCoeff ℂ x.out y.out z.out : ℝ) * f z with hg
  have hge : ∀ y, ∑ z, (classVec (y.out ⊗ I) z : ℝ) * g z = μ * g y := fun y => by
    calc ∑ u, (classVec (y.out ⊗ I) u : ℝ) * g u
        = ∑ z, ((∑ u : SimpleClass C, classVec (y.out ⊗ I) u * fusionCoeff ℂ x.out u.out z.out : ℕ) : ℝ) * f z := by
          simp only [hg, Finset.mul_sum, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ u : SimpleClass C, (fusionCoeff ℂ x.out y.out u.out : ℝ) *
            ∑ z, (classVec (u.out ⊗ I) z : ℝ) * f z := by
          simp only [sum_fusionCoeff_mul_classVec_comm, Nat.cast_sum, Nat.cast_mul,
            Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = μ * g y := by
          simp only [heig, hg, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by ring
  have hunit : g (SimpleClass.unit ℂ C) = f x := by
    obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
    have h : ∀ z, fusionCoeff ℂ x.out (SimpleClass.unit ℂ C).out z.out =
        if x = z then 1 else 0 := fun z => by
      rw [← classVec_tensor_apply, classVec_congr (whiskerLeftIso x.out e ≪≫ ρ_ x.out),
        classVec_simple, SimpleClass.mk_out, Finsupp.single_apply]
    simp [hg, h]
  have h0 := huniq (fun y => g y - f x * f y) (fun y => by
    simp only [mul_sub, Finset.sum_sub_distrib, hge]
    rw [show ∑ z, (classVec (y.out ⊗ I) z : ℝ) * (f x * f z) = f x * (μ * f y) by
      rw [← heig y, Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring]
    ring) (by simp [hunit, h1])
  have h2 : g y - f x * f y = 0 := congrFun h0 y
  linarith

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A real character takes the same value at a class and at its dual. -/
theorem apply_dual_of_character {f : SimpleClass C → ℝ} (h1 : f (SimpleClass.unit ℂ C) = 1)
    (hf : ∀ x y, f x * f y = ∑ z, (fusionCoeff ℂ x.out y.out z.out : ℝ) * f z)
    (x : SimpleClass C) : f (SimpleClass.dual ℂ x) = f x := by
  have hS : 0 < ∑ y, f y ^ 2 :=
    Finset.sum_pos' (fun y _ => sq_nonneg _) ⟨SimpleClass.unit ℂ C, Finset.mem_univ _, by simp [h1]⟩
  refine mul_right_cancel₀ hS.ne' ?_
  calc f (SimpleClass.dual ℂ x) * ∑ y, f y ^ 2
      = ∑ y, ∑ z, (fusionCoeff ℂ (SimpleClass.dual ℂ x).out y.out z.out : ℝ) * f z * f y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by rw [sq, ← mul_assoc, hf, Finset.sum_mul]
    _ = ∑ z, ∑ y, (fusionCoeff ℂ x.out z.out y.out : ℝ) * f y * f z := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by
          rw [fusionCoeff_frobenius_left ℂ x z y]
          ring
    _ = f x * ∑ y, f y ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by rw [← Finset.sum_mul, ← hf, sq, mul_assoc]

/-- **The dimension over the codegree, from eigenvectors.** In a pseudo-unitary fusion category
let `f` and a positive `w` be eigenvectors of the right multiplication by `I` with value `1` at
the unit, for eigenvalues without eigenvectors vanishing there. Some natural multiplicities `v`
have `(∑ f ^ 2) ^ 2 (∑ v w) ^ 2 = (∑ w ^ 2) ^ 2`. -/
theorem exists_natCast_mul_sq_eq_of_eigen [RightRigidCategory C]
    (hnorm : ∀ a : SimpleClass C, squaredNorm ℂ a.out = (FPdim a.out : ℂ) ^ 2)
    (I : C) {μ μ' : ℝ} {f w : SimpleClass C → ℝ} (hf1 : f (SimpleClass.unit ℂ C) = 1)
    (hf : ∀ y, ∑ z, (classVec (y.out ⊗ I) z : ℝ) * f z = μ * f y)
    (huf : ∀ g : SimpleClass C → ℝ, (∀ y, ∑ z, (classVec (y.out ⊗ I) z : ℝ) * g z = μ * g y) →
      g (SimpleClass.unit ℂ C) = 0 → g = 0)
    (hw0 : ∀ x, 0 < w x) (hw1 : w (SimpleClass.unit ℂ C) = 1)
    (hw : ∀ y, ∑ z, (classVec (y.out ⊗ I) z : ℝ) * w z = μ' * w y)
    (huw : ∀ g : SimpleClass C → ℝ, (∀ y, ∑ z, (classVec (y.out ⊗ I) z : ℝ) * g z = μ' * g y) →
      g (SimpleClass.unit ℂ C) = 0 → g = 0) :
    ∃ v : SimpleClass C → ℕ,
      (∑ x, f x ^ 2) ^ 2 * (∑ x, (v x : ℝ) * w x) ^ 2 = (∑ x, w x ^ 2) ^ 2 := by
  classical
  have hF := mul_eq_sum_of_eigen I hf1 hf huf
  have hW : ∀ x : SimpleClass C, FPdim x.out = w x :=
    FPdim_out_eq_of_mul_eq_sum ℂ w hw0 hw1 (mul_eq_sum_of_eigen I hw1 hw huw)
  obtain ⟨v, -, hv⟩ := exists_central_mul_sq_eq_of_squaredNorm hnorm (m := Fin 1)
    (ρ := fun x => ((f x : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
    (fun x y => by
      rw [smul_mul_smul_comm, one_mul, ← Complex.ofReal_mul, hF x y, Complex.ofReal_sum,
        Finset.sum_smul]
      simp [mul_smul, Nat.cast_smul_eq_nsmul])
    (by simp [hf1])
    (fun A _ => ⟨A 0 0, by ext i j; fin_cases i; fin_cases j; simp⟩)
    (f := ((∑ x, f x ^ 2 : ℝ) : ℂ))
    (by
      simp only [smul_mul_smul_comm, one_mul, apply_dual_of_character hf1 hF, Fintype.card_fin,
        Nat.cast_one, ← Finset.sum_smul]
      congr 1
      push_cast
      exact Finset.sum_congr rfl fun x _ => (sq _).symm)
  refine ⟨v, ?_⟩
  simp only [hW] at hv
  exact_mod_cast hv

end FarTopology.Subfactor
