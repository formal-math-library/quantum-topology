/-
The matrix of induction multiplicities of a symmetric separable algebra commutes with the S-matrix.
-/
import Canon.Lemmas.TensorCat.FRS.LoopTrace
import Canon.Lemmas.TensorCat.HomTrace
import Canon.Lemmas.TensorCat.AxisLoopCongruence
import Canon.Lemmas.TensorCat.ModularRelations

/-!
# The S-matrix commutes with the induction multiplicities

* `TensorCat.IsPremodular.sum_sMatrix_mul_inductionMultiplicity`: the S-matrix exchanges the two
  readings of the induction multiplicities as traces of loops.
* `TensorCat.IsRibbon.sMatrix_mul_torusMatrix`: with an invertible S-matrix, the matrix of the
  induction multiplicities commutes with it.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion k C] [Fintype (SimpleClass C)]
  {θ : 𝟭 C ≅ 𝟭 C} {A : C} [MonObj A]

/-- The S-matrix exchanges `Z(b^∨, ·)` and `Z(·, i^∨)`. -/
theorem IsPremodular.sum_sMatrix_mul_inductionMultiplicity (hC : IsPremodular k θ)
    (S : SymmetricSeparability θ A) (i b : SimpleClass C) :
    ∑ c : SimpleClass C, sMatrix k θ i c *
        (inductionMultiplicity k true false A (SimpleClass.dual k b).out c.out : k) =
      ∑ c : SimpleClass C,
        (inductionMultiplicity k true false A c.out (SimpleClass.dual k i).out : k) *
          sMatrix k θ c b := by
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  obtain ⟨eb⟩ := SimpleClass.nonempty_dual_out_iso k b (b.outᘁ : C)
  obtain ⟨ei⟩ := SimpleClass.nonempty_dual_out_iso k i (i.outᘁ : C)
  refine Eq.trans ?_ ((hC.sum_sMatrix_mul_trace_leftAxisLoop k b i
    (μ[A] ≫ copairingComul S.copairing)).trans ?_)
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [inductionMultiplicity_congr k S hfin eb (Iso.refl _),
      inductionMultiplicity_dual_left k S hC.2 hfin]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [inductionMultiplicity_congr k S hfin (Iso.refl _) ei,
      inductionMultiplicity_dual_right k S hfin]

variable [DecidableEq (SimpleClass C)]

/-- With an invertible S-matrix the induction multiplicities commute with it. -/
theorem IsRibbon.sMatrix_mul_torusMatrix (hθ : IsRibbon θ) (hdet : IsUnit (sMatrix k θ).det)
    (S : SymmetricSeparability θ A) :
    let Z : Matrix (SimpleClass C) (SimpleClass C) k := Matrix.of fun i j =>
      (inductionMultiplicity k true false A i.out j.out : k)
    sMatrix k θ * Z = Z * sMatrix k θ := by
  intro Z
  set s := sMatrix k θ with hs
  let σ : SimpleClass C → SimpleClass C := SimpleClass.dual k
  have hσ : Function.Involutive σ := SimpleClass.dual_involutive k
  have hsymm : ∀ x y, s x y = s y x := sMatrix_symm k θ
  have hsd : ∀ x y, s (σ x) (σ y) = s x y := hθ.sMatrix_dual_dual k
  set D := ∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2
  have h2 : ∀ y z, (s * s) y z = if y = σ z then D else 0 :=
    ModularData.S_mul_S_apply (N := fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
      (dual := SimpleClass.dual k) (one := SimpleClass.unit k C) hdet
      (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_unit k)
      (SimpleClass.fusionCoeff_dual_frobenius k)
      (fun x y z => fusionCoeff_comm k x.out y.out z.out) (sMatrix_mul_sMatrix k θ hθ.1)
      (sMatrix_symm k θ) (sMatrix_unit_right k θ) (hθ.sMatrix_dual_dual k)
      (fun x => ribbonScalarDim_ne_zero k θ x.out) (hθ.ribbonScalarDim_dual_out k)
      (ribbonScalarDim_unit_out k θ hθ.1)
  have hD : D ≠ 0 := by
    intro h0
    have : s * s = 0 := Matrix.ext fun y z => by rw [h2, h0]; simp
    have h3 := congrArg Matrix.det this
    have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit k C⟩
    rw [Matrix.det_mul, Matrix.det_zero] at h3
    exact hdet.ne_zero (mul_self_eq_zero.1 h3)
  let R : Matrix (SimpleClass C) (SimpleClass C) k := Matrix.of fun x y => s x (σ y)
  have hRZ : R * Z = Z * R := by
    ext x y
    have h := IsPremodular.sum_sMatrix_mul_inductionMultiplicity k ⟨inferInstance, hθ⟩ S (σ y) (σ x)
    rw [show SimpleClass.dual k (σ x) = x from hσ x,
      show SimpleClass.dual k (σ y) = y from hσ y] at h
    rw [Matrix.mul_apply, Matrix.mul_apply]
    calc _ = ∑ c, Z c y * s c (σ x) := Finset.sum_congr rfl fun c _ => by
          change s x (σ c) * Z c y = Z c y * s c (σ x)
          rw [mul_comm, ← hsd x (σ c), hσ c, hsymm (σ x) c]
      _ = ∑ c, s (σ y) c * Z x c := h.symm
      _ = _ := Finset.sum_congr rfl fun c _ => by
          change s (σ y) c * Z x c = Z x c * s c (σ y)
          rw [mul_comm, hsymm c (σ y)]
  have hR2 : R * R = s * s := by
    ext x y
    rw [Matrix.mul_apply, Matrix.mul_apply,
      ← Equiv.sum_comp (hσ.toPerm σ) fun c => R x c * R c y]
    refine Finset.sum_congr rfl fun c _ => ?_
    change s x (σ (σ c)) * s (σ c) (σ y) = _
    rw [hσ c, hsd]
  have hR3 : R * R * R = D • s := by
    ext x y
    rw [hR2, Matrix.mul_apply, Finset.sum_eq_single (σ x)]
    · change (s * s) x (σ x) * s (σ x) (σ y) = D • s x y
      rw [h2, if_pos (hσ x).symm, hsd, smul_eq_mul]
    · intro c _ hc
      rw [h2, if_neg, zero_mul]
      rintro rfl
      exact hc (hσ c).symm
    · simp
  have hc : Commute (R * R * R) Z := (Commute.mul_left hRZ hRZ).mul_left hRZ
  rw [hR3] at hc
  have h4 : D • (s * Z) = D • (Z * s) := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    exact hc
  exact smul_right_injective _ hD h4

end TensorCat
