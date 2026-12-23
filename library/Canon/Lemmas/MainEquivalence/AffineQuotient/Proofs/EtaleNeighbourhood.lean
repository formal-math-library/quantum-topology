import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.MainEquivalence.AffineQuotient.EtaleLifts
import Canon.Lemmas.MainEquivalence.HighestParts.InverseMatrix
import Canon.MainEquivalence.MatrixAction

/-!
# An étale neighbourhood of a reductive group of matrices

A connected reductive subgroup `G` of `GL_n` has a `G × G`-equivariant étale neighbourhood in `GL_n`
with an equivariant retraction to `G`. It consists of the products `(1 + y) g` for points `g` of `G`
and matrices `y` normal to `G`.

## Main results

* `MainEquivalence.exists_etale_neighbourhood`: the neighbourhood.

## See more

* D. Luna, *Slices étales*, Section III
-/

noncomputable section

universe u

open FDComod HopfAlgebra SatakeTheory.DerivedFoundations TensorProduct
open MainEquivalence.GroupNeighbourhood

namespace MainEquivalence

section GeneralLinear

variable {k A T : Type*} [Field k] {n : ℕ} [CommRing A] [Algebra k A]
  [Algebra (MvPolynomial (Fin n × Fin n) k) A] [IsScalarTower k (MvPolynomial (Fin n × Fin n) k) A]
  [IsLocalization.Away (Matrix.mvPolynomialX (Fin n) (Fin n) k).det A] [CommRing T] [Algebra k T]

/-- Maps from functions on invertible matrices are determined by the generic matrix. -/
theorem algHom_ext_of_mvPolynomialX {f g : A →ₐ[k] T}
    (h : ((Matrix.mvPolynomialX (Fin n) (Fin n) k).map (algebraMap _ A)).map f =
      ((Matrix.mvPolynomialX (Fin n) (Fin n) k).map (algebraMap _ A)).map g) : f = g :=
  IsLocalization.algHom_ext (.powers (Matrix.mvPolynomialX (Fin n) (Fin n) k).det)
    (MvPolynomial.algHom_ext fun p => congrFun₂ h p.1 p.2)

variable (A) in
/-- An invertible matrix is a point of the general linear group. -/
theorem exists_map_mvPolynomialX_eq {M : Matrix (Fin n) (Fin n) T} (hM : IsUnit M.det) :
    ∃ f : A →ₐ[k] T,
      ((Matrix.mvPolynomialX (Fin n) (Fin n) k).map (algebraMap _ A)).map f = M := by
  let f : MvPolynomial (Fin n × Fin n) k →ₐ[k] T := MvPolynomial.aeval fun p => M p.1 p.2
  have hf : (Matrix.mvPolynomialX (Fin n) (Fin n) k).map f = M :=
    Matrix.ext fun i j => MvPolynomial.aeval_X _ _
  have hd : ∀ s : Submonoid.powers (Matrix.mvPolynomialX (Fin n) (Fin n) k).det, IsUnit (f s) := by
    rintro ⟨_, m, rfl⟩
    rw [map_pow, AlgHom.map_det, AlgHom.mapMatrix_apply, hf]
    exact hM.pow m
  refine ⟨IsLocalization.liftAlgHom hd, Eq.trans ?_ hf⟩
  ext i j
  exact IsLocalization.lift_eq _ _

end GeneralLinear

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The generic invertible matrix `x` goes to `v x w⁻¹`. -/
theorem map_generalLinearCoaction {n : ℕ} {v w : Fin n → Fin n → H}
    (hv : FDComod.IsComatrix (k := k) v) (hw : FDComod.IsComatrix (k := k) w)
    {X : Matrix (Fin n) (Fin n) (Localization.Away (Matrix.mvPolynomialX (Fin n) (Fin n) k).det)}
    (hX : X = (Matrix.mvPolynomialX (Fin n) (Fin n) k).map (algebraMap _ _)) :
    X.map (generalLinearCoaction hv hw).coact = (Matrix.of v).map (· ⊗ₜ 1) * X.map (1 ⊗ₜ ·) *
      (Matrix.of w).map (antipode k · ⊗ₜ 1) := by
  let A := Localization.Away (Matrix.mvPolynomialX (Fin n) (Fin n) k).det
  let j : MvPolynomial (Fin n × Fin n) k →ₐ[k] A := IsScalarTower.toAlgHom k _ A
  let f := Algebra.TensorProduct.map (.id k H) j
  have h₁ : (generalLinearCoaction hv hw).coact.comp j = f.comp (matrixCoaction hv hw).coact :=
    awayCoaction_comp (matrixCoaction hv hw) (isUnit_det_mul hv hw) (matrixCoaction_det hv hw)
  have h₂ := congrArg (fun M => M.map f) (map_matrixCoaction hv hw)
  rw [Matrix.map_mul, Matrix.map_mul] at h₂
  rw [hX]
  refine (congrArg (fun f : MvPolynomial (Fin n × Fin n) k →ₐ[k] H ⊗[k] A =>
    (Matrix.mvPolynomialX (Fin n) (Fin n) k).map f) h₁).trans (h₂.trans ?_)
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · ext a b
    simp [f]
  · ext a b
    simp [f, j]
    rfl
  · ext a b
    simp [f]

/-- **An étale neighbourhood of a reductive group of matrices**: a `G × G`-equivariant étale map to
`GL_n` from an affine scheme with an equivariant map `α` to `G` and a point that the diagonal
fixes. -/
theorem exists_etale_neighbourhood [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {n : ℕ} {v : Fin n → Fin n → H}
    (hv : FDComod.IsComatrix (k := k) v)
    (hgen : Algebra.adjoin k (insert (antipode k (Matrix.of v).det)
      (Set.range fun p : Fin n × Fin n => v p.1 p.2)) = ⊤) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (c : AffineCoaction k (H ⊗[k] H) R)
      (φ : Localization.Away (Matrix.mvPolynomialX (Fin n) (Fin n) k).det →ₐ[k] R)
      (α : H →ₐ[k] R) (p : R →ₐ[k] k), φ.toRingHom.Etale ∧ IsTwoSidedMap c α ∧
        IsDiagonalPoint c p ∧
          c.coact.comp φ = (Algebra.TensorProduct.map (.id k _) φ).comp
            (generalLinearCoaction (hv.map (i := includeLeftBialgHom k H H))
              (hv.map (i := includeRightBialgHom k H H))).coact := by
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨P, hP, hP'⟩ := exists_isEquivariant hv hμ
  have _ : Algebra.Smooth k H := hH.1
  obtain ⟨R, _, _, α, Y, _, hR⟩ := exists_isUniversal H P
  obtain ⟨c, hc⟩ := hR.exists_coaction hP'
  have hn : IsNormal P (0 : Matrix (Fin n) (Fin n) k) := by
    simp [IsNormal, productDet, productMatrix]
  let A := Localization.Away (Matrix.mvPolynomialX (Fin n) (Fin n) k).det
  let X : Matrix (Fin n) (Fin n) A :=
    (Matrix.mvPolynomialX (Fin n) (Fin n) k).map (algebraMap _ A)
  have hXα : IsUnit (nearMatrix hv Y α).det := by
    rw [nearMatrix, Matrix.det_mul]
    exact (isUnit_of_mul_isUnit_left hR.1.2).mul
      (Matrix.isUnit_det_of_right_inverse (pointMatrix_mul_inv hv _))
  obtain ⟨φ, hφ⟩ := exists_map_mvPolynomialX_eq A (k := k) hXα
  obtain ⟨p, ⟨hp, hp'⟩, -⟩ := hR.2 k (Bialgebra.counitAlgHom k H) 0 hn
  have h₀ : Algebra.FiniteType (MvPolynomial (Fin n × Fin n) k) A :=
    IsLocalization.finiteType_of_monoid_fg
      (.powers (Matrix.mvPolynomialX (Fin n) (Fin n) k).det) A
  have _ : Algebra.FiniteType k A := .trans inferInstance h₀
  refine ⟨R, _, _, c, φ, α, p, etale_of_existsUnique φ fun B _ _ I hI ξ x' hx' => ?_,
    fun T g x => (hc T g x).1, ?_, ?_⟩
  · have h₁ (x : R →ₐ[k] B) : x.comp φ = ξ ↔ (nearMatrix hv Y α).map x = X.map ξ := by
      rw [← hφ]
      exact ⟨fun h => congrArg (fun f : A →ₐ[k] B => X.map f) h,
        fun h => algHom_ext_of_mvPolynomialX h⟩
    simp only [h₁]
    refine hR.existsUnique_lift hP hgen hI x' ?_
    rw [← hφ]
    exact congrArg (fun f : A →ₐ[k] B ⧸ I => X.map f) hx'.symm
  · let g : Points k (H ⊗[k] H) H := Points.ofAlgHom k _ (Algebra.TensorProduct.lmul' k)
    have hg : leftPoint g = rightPoint g := algHom_injective (AlgHom.ext fun a => by
      change Algebra.TensorProduct.lmul' k (a ⊗ₜ[k] (1 : H)) =
        Algebra.TensorProduct.lmul' k ((1 : H) ⊗ₜ[k] a)
      rw [Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul, mul_comm])
    have h := hc H g ((Algebra.ofId k H).comp p)
    have h₁ : Points.ofAlgHom k H (((Algebra.ofId k H).comp p).comp α) = 1 := by
      rw [AlgHom.comp_assoc, hp]
      exact algHom_injective rfl
    have h₂ : Y.map ((Algebra.ofId k H).comp p) = 0 := by
      refine Eq.trans ?_ ((congrArg (fun M : Matrix (Fin n) (Fin n) k => M.map (Algebra.ofId k H))
        hp').trans (Matrix.map_zero _ (map_zero _)))
      rfl
    rw [h₁, h₂, hg, mul_one, mul_inv_cancel, mul_zero, zero_mul, algHom_ofAlgHom] at h
    exact hR.algHom_ext (bijective_ofAlgHom.1 (h.1.trans h₁.symm)) (h.2.trans h₂.symm)
  · refine algHom_ext_of_mvPolynomialX (n := n) (A := A) ?_
    let T := (H ⊗[k] H) ⊗[k] R
    let i₁ : H ⊗[k] H →ₐ[k] T := Algebra.TensorProduct.includeLeft
    let i₂ : R →ₐ[k] T := Algebra.TensorProduct.includeRight
    let g : Points k (H ⊗[k] H) T := Points.ofAlgHom k _ i₁
    have hcg : translate c.coact (algHom g) i₂ = c.coact := by
      rw [algHom_ofAlgHom]
      exact translate_include c.coact
    have h := hc T g i₂
    rw [hcg] at h
    have h₁ : X.map (c.coact.comp φ) = pointMatrix hv T (leftPoint g) *
        (nearMatrix hv Y α).map i₂ * pointMatrix hv T (rightPoint g)⁻¹ := by
      have h₂ : X.map (c.coact.comp φ) = (nearMatrix hv Y α).map c.coact :=
        congrArg (fun M : Matrix (Fin n) (Fin n) R => M.map c.coact) hφ
      have h₃ : pointMatrix hv T (leftPoint g)⁻¹ * pointMatrix hv T (leftPoint g) = 1 := by
        rw [← map_mul, inv_mul_cancel, map_one]
      have h₄ (a a' y b b' : Matrix (Fin n) (Fin n) T) (h : a' * a = 1) :
          (1 + a * y * a') * (a * b * b') = a * ((1 + y) * b) * b' := by
        have h₅ : (1 + a * y * a') * (a * b * b') = a * b * b' + a * y * (a' * a) * b * b' := by
          noncomm_ring
        rw [h₅, h]
        noncomm_ring
      rw [h₂, map_nearMatrix, map_nearMatrix, nearMatrix, nearMatrix, h.1, h.2, map_mul, map_mul,
        h₄ _ _ _ _ _ h₃]
    refine h₁.trans ?_
    have h₂ := congrArg (fun M => M.map (Algebra.TensorProduct.map (.id k (H ⊗[k] H)) φ))
      (map_generalLinearCoaction (hv.map (i := includeLeftBialgHom k H H))
        (hv.map (i := includeRightBialgHom k H H)) rfl)
    refine Eq.trans ?_ h₂.symm
    rw [Matrix.map_mul, Matrix.map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
    · ext i j
      exact congrArg (fun r : R => (v i j ⊗ₜ[k] (1 : H)) ⊗ₜ[k] r) (map_one φ).symm
    · rw [← hφ]
      rfl
    · rw [← map_inv]
      ext i j
      exact congrArg (fun r : R => (antipode k ((1 : H) ⊗ₜ[k] v i j)) ⊗ₜ[k] r) (map_one φ).symm

end MainEquivalence

end
