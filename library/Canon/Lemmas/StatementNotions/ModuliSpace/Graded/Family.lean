/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Groups.PointMatrix
import Canon.Lemmas.MainEquivalence.Reduced.WeightMatrix
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedFamily
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup

/-!
# The degeneration of a glued bundle to a direct sum

Let a bundle with trivial determinant on a curve be glued from trivial bundles on two charts by a
matrix `G`, and let `P` and `P'` be idempotent matrices of a subbundle on the charts.  Then `G` is
block triangular for them.  Multiplying the part outside of the diagonal by `t ^ n` gives a family
over the affine line whose members for `t ≠ 0` are isomorphic to the given bundle, while the member
at `t = 0` is the sum of the subbundle and the quotient.

## Main definitions

* `StatementNotions.scaledMatrix`: the matrices that glue the family.

## Main results

* `StatementNotions.exists_scaledFamily`: the family.
-/

noncomputable section

universe u

open HopfAlgebra TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped Matrix Polynomial

namespace StatementNotions

section Matrices

variable {ι B B' : Type*} [Fintype ι] [DecidableEq ι] [CommRing B] [CommRing B']

/-- The part of a matrix outside of the diagonal blocks is multiplied by `s`. -/
def scaledMatrix (P P' G : Matrix ι ι B) (s : B) : Matrix ι ι B :=
  P * G * P' + (1 - P) * G * (1 - P') + s • ((1 - P) * G * P')

/-- The scaled matrices after a map of rings. -/
theorem scaledMatrix_map (f : B →+* B') (P P' G : Matrix ι ι B) (s : B) :
    (scaledMatrix P P' G s).map f = scaledMatrix (P.map f) (P'.map f) (G.map f) (f s) := by
  have h (M : Matrix ι ι B) : (s • M).map f = f s • M.map f := Matrix.ext fun i j ↦ map_mul f _ _
  have h1 : (1 : Matrix ι ι B).map f = 1 := Matrix.map_one f (map_zero f) (map_one f)
  simp only [scaledMatrix, Matrix.map_add f (map_add f), Matrix.map_sub f (map_sub f), h, h1,
    Matrix.map_mul]

/-- The scaled matrices are equivalent to the given one if the factor is invertible. -/
theorem mul_scaledMatrix {P P' G : Matrix ι ι B} (hP : IsIdempotentElem P)
    (h : P * G * P' = P * G) (s : B) :
    (s • P + (1 - P)) * scaledMatrix P P' G s = G * (s • P' + (1 - P')) := by
  have h1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP.eq, sub_self]
  have h2 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP.eq, sub_self]
  have h3 : (1 - P) * G * (1 - P') = G * (1 - P') := by
    rw [sub_mul, sub_mul, one_mul, mul_sub (P * G), mul_one, h, sub_self, sub_zero]
  have h4 : P * G * P' + (1 - P) * G * P' = G * P' := by
    rw [← add_mul, ← add_mul, add_sub_cancel, one_mul]
  have h5 : P * scaledMatrix P P' G s = P * G * P' := by
    rw [scaledMatrix, mul_add, mul_add, mul_smul_comm]
    simp only [← mul_assoc, h1, hP.eq, zero_mul, smul_zero, add_zero]
  have h6 : (1 - P) * scaledMatrix P P' G s = G * (1 - P') + s • ((1 - P) * G * P') := by
    rw [scaledMatrix, mul_add, mul_add, mul_smul_comm, ← h3]
    simp only [← mul_assoc, h2, hP.one_sub.eq, zero_mul, zero_add]
  rw [add_mul, smul_mul_assoc, h5, h6, mul_add, mul_smul_comm, ← h4, smul_add]
  abel

end Matrices

section Points

variable {k : Type u} [Field k] {n : ℕ} {B : Type u} [CommRing B] [Algebra k B]

variable (k n) in
/-- The entries are the coefficients of a comodule. -/
private theorem isComatrix_entry :
    FDComod.IsComatrix (k := k) (SpecialLinearFunctions.entry k n) :=
  ⟨SpecialLinearFunctions.comulAlg_entry k n, fun i j ↦
    (SpecialLinearFunctions.counitAlg_entry k n i j).trans (Matrix.one_apply ..)⟩

variable (k n) in
/-- The coefficients of the dual of the standard representation. -/
abbrev dualEntry (i l : Fin n) : SpecialLinearFunctions k n :=
  antipode k (SpecialLinearFunctions.entry k n l i)

variable (k n) in
/-- They are the coefficients of a comodule. -/
theorem isComatrix_dualEntry : FDComod.IsComatrix (k := k) (dualEntry k n) :=
  (isComatrix_entry k n).transpose_antipode

/-- The matrix of a point in the dual representation is inverse and transposed. -/
theorem pointMatrix_dualEntry_mul (g : Points k (SpecialLinearFunctions k n) B) :
    CellDatum.pointMatrix (dualEntry k n) g *
      (SpecialLinearFunctions.pointMatrix (BialgEquiv.refl k _) g)ᵀ = 1 := by
  ext i j
  have h := congrArg g.toAlgHom ((isComatrix_entry k n).sum_mul_antipode j i)
  rw [map_sum, apply_ite g.toAlgHom, map_one, map_zero] at h
  rw [Matrix.mul_apply, Matrix.one_apply, if_congr eq_comm rfl rfl, ← h]
  exact Finset.sum_congr rfl fun l _ ↦ (mul_comm _ _).trans (map_mul g.toAlgHom _ _).symm

/-- Points of the special linear group are matrices of determinant one. -/
theorem exists_pointMatrix_dualEntry {M : Matrix (Fin n) (Fin n) B} (hM : M.det = 1) :
    ∃ g : Points k (SpecialLinearFunctions k n) B,
      CellDatum.pointMatrix (dualEntry k n) g = M := by
  have hM' : IsUnit M.det := hM ▸ isUnit_one
  obtain ⟨g, hg⟩ := SpecialLinearFunctions.exists_pointMatrix_eq
    (BialgEquiv.refl k (SpecialLinearFunctions k n)) (M := M⁻¹ᵀ)
    (by rw [Matrix.det_transpose, Matrix.det_nonsing_inv, hM, Ring.inverse_one])
  have h := pointMatrix_dualEntry_mul g
  rw [hg, Matrix.transpose_transpose] at h
  exact ⟨g, by rw [← one_mul M, ← h, Matrix.nonsing_inv_mul_cancel_right _ _ hM']⟩

/-- A point is determined by its matrix in the dual representation. -/
theorem pointMatrix_dualEntry_injective : Function.Injective
    (CellDatum.pointMatrix (dualEntry k n) : Points k (SpecialLinearFunctions k n) B → _) := by
  refine fun g h hgh ↦ SpecialLinearFunctions.pointMatrix_injective (BialgEquiv.refl k _)
    (Matrix.transpose_injective ?_)
  have h1 := pointMatrix_dualEntry_mul g
  rw [hgh] at h1
  exact left_inv_eq_right_inv (mul_eq_one_comm.1 h1) (pointMatrix_dualEntry_mul h)

/-- The matrix of a point in the dual representation has determinant one. -/
theorem det_pointMatrix_dualEntry (g : Points k (SpecialLinearFunctions k n) B) :
    (CellDatum.pointMatrix (dualEntry k n) g).det = 1 := by
  have h := congrArg Matrix.det (pointMatrix_dualEntry_mul g)
  rwa [Matrix.det_mul, Matrix.det_transpose, SpecialLinearFunctions.det_pointMatrix, mul_one,
    Matrix.det_one] at h

/-- The matrix of the image of a point. -/
theorem pointMatrix_pointsMap {B' : Type u} [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B')
    (g : Points k (SpecialLinearFunctions k n) B) :
    CellDatum.pointMatrix (dualEntry k n) (pointsMap k _ f g) =
      (CellDatum.pointMatrix (dualEntry k n) g).map f :=
  rfl

end Points

section Family

variable {k : Type u} [Field k] {n : ℕ} {C : TwoChartCurve k}

/-- The constant matrices over a chart. -/
private abbrev constMatrix {A : Type u} [CommRing A] [Algebra k A] (R : Type u) [CommRing R]
    [Algebra k R] (M : Matrix (Fin n) (Fin n) (k ⊗[k] A)) : Matrix (Fin n) (Fin n) (R ⊗[k] A) :=
  M.map (Algebra.TensorProduct.map (Algebra.ofId k R) (AlgHom.id k A))

/-- Constant matrices after a change of the parameters. -/
private theorem constMatrix_map {A : Type u} [CommRing A] [Algebra k A] {R R' : Type u} [CommRing R]
    [Algebra k R] [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
    (M : Matrix (Fin n) (Fin n) (k ⊗[k] A)) : (constMatrix R M).map
      (Algebra.TensorProduct.map f (AlgHom.id k A)) = constMatrix R' M := by
  have h : (Algebra.TensorProduct.map f (AlgHom.id k A)).comp
      (Algebra.TensorProduct.map (Algebra.ofId k R) (AlgHom.id k A)) =
        Algebra.TensorProduct.map (Algebra.ofId k R') (AlgHom.id k A) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
    exact congrArg (Algebra.TensorProduct.map · _) (AlgHom.ext f.commutes)
  exact Matrix.ext fun i j ↦ DFunLike.congr_fun h _

/-- The points that scale the subbundle where the parameter `t` is invertible. -/
private theorem exists_scaling {A L : Type u} [CommRing A] [Algebra k A] [CommRing L] [Algebra k L]
    {p : Matrix (Fin n) (Fin n) (k ⊗[k] A)} {r : ℕ}
    (hp : ∀ {B : Type u} [CommRing B] (f : k ⊗[k] A →+* B) (s : B),
      (s • p.map f + (1 - p.map f)).det = s ^ r) {t t' : L} (ht : t * t' = 1) :
    ∃ ε : Points k (SpecialLinearFunctions k n) (L ⊗[k] A),
      CellDatum.pointMatrix (dualEntry k n) ε = ((t' ^ r) ⊗ₜ[k] (1 : A)) •
        (((t ^ n) ⊗ₜ[k] (1 : A)) • constMatrix L p + (1 - constMatrix L p)) := by
  refine exists_pointMatrix_dualEntry ?_
  have h := hp (Algebra.TensorProduct.map (Algebra.ofId k L) (AlgHom.id k A)).toRingHom
    ((t ^ n) ⊗ₜ[k] (1 : A))
  rw [Matrix.det_smul, Fintype.card_fin]
  refine (congrArg _ h).trans ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_pow, mul_one, ← pow_mul, ← pow_mul,
    mul_comm n r, ← mul_pow, mul_comm, ht, one_pow]
  rfl

/-- The restrictions of the scaling points to the overlap. -/
private theorem scaling_map {A A' L : Type u} [CommRing A] [Algebra k A] [CommRing A']
    [Algebra k A'] [CommRing L] [Algebra k L] (i : A →ₐ[k] A')
    (p : Matrix (Fin n) (Fin n) (k ⊗[k] A)) (s s' : L) :
    ((s' ⊗ₜ[k] (1 : A)) • ((s ⊗ₜ[k] (1 : A)) • constMatrix L p + (1 - constMatrix L p))).map
        (Algebra.TensorProduct.map (AlgHom.id L L) i) =
      (s' ⊗ₜ[k] (1 : A')) • ((s ⊗ₜ[k] (1 : A')) • constMatrix L
        (p.map (Algebra.TensorProduct.map (AlgHom.id k k) i)) + (1 - constMatrix L
          (p.map (Algebra.TensorProduct.map (AlgHom.id k k) i)))) := by
  ext a b
  have h := TwoChartTorsor.map_res i (Algebra.ofId k L) (p a b)
  simp [Matrix.one_apply, apply_ite (Algebra.TensorProduct.map (AlgHom.id L L) i), h, mul_add]

/-- **The degeneration of a glued bundle** to the sum of a subbundle and the quotient. -/
theorem exists_scaledFamily (hn : n ≠ 0) {T : TwoChartTorsor (SpecialLinearFunctions k n) C k}
    {g : Points k (SpecialLinearFunctions k n) (k ⊗[k] C.A)} (hT : T.IsGluedBy g)
    {p₀ : Matrix (Fin n) (Fin n) (k ⊗[k] C.A₀)} {p₁ : Matrix (Fin n) (Fin n) (k ⊗[k] C.A₁)}
    (hp₀ : IsIdempotentElem p₀) {P P' G : Matrix (Fin n) (Fin n) (k ⊗[k] C.A)}
    (hP : p₀.map (C.res₀ k) = P) (hP' : p₁.map (C.res₁ k) = P')
    (hG : CellDatum.pointMatrix (dualEntry k n) g = G) (h : P * G * P' = P * G) {r : ℕ}
    (h₀ : ∀ {B : Type u} [CommRing B] (f : k ⊗[k] C.A₀ →+* B) (s : B),
      (s • p₀.map f + (1 - p₀.map f)).det = s ^ r)
    (h₁ : ∀ {B : Type u} [CommRing B] (f : k ⊗[k] C.A₁ →+* B) (s : B),
      (s • p₁.map f + (1 - p₁.map f)).det = s ^ r) :
    ∃ (F : TwoChartTorsor (SpecialLinearFunctions k n) C k[X])
      (U : TwoChartTorsor (SpecialLinearFunctions k n) C (Localization.Away (Polynomial.X : k[X])))
      (g₁ : Points k (SpecialLinearFunctions k n) (k ⊗[k] C.A)),
      CellDatum.pointMatrix (dualEntry k n) g₁ = P * G * P' + (1 - P) * G * (1 - P') ∧
      Nonempty (TwoChartTorsor.Hom (Algebra.ofId k _) T U) ∧
      Nonempty (TwoChartTorsor.Hom (IsScalarTower.toAlgHom k k[X] _) F U) ∧
      ∀ T₁ : TwoChartTorsor (SpecialLinearFunctions k n) C k, T₁.IsGluedBy g₁ →
        Nonempty (TwoChartTorsor.Hom (Polynomial.aeval (0 : k)) F T₁) := by
  let L := Localization.Away (Polynomial.X : k[X])
  let j : k[X] →ₐ[k] L := IsScalarTower.toAlgHom k k[X] L
  let t : L := j Polynomial.X
  obtain ⟨t', ht⟩ : ∃ t', t * t' = 1 :=
    ⟨_, IsLocalization.Away.mul_invSelf (S := L) (Polynomial.X : k[X])⟩
  -- the matrices over an algebra
  let γ (R : Type u) [CommRing R] [Algebra k R] (s : R) : Matrix (Fin n) (Fin n) (R ⊗[k] C.A) :=
    scaledMatrix (constMatrix R P) (constMatrix R P') (constMatrix R G) ((s ^ n) ⊗ₜ 1)
  have hγ {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
      (s : R) : (γ R s).map (Algebra.TensorProduct.map f (AlgHom.id k C.A)) = γ R' (f s) := by
    refine (scaledMatrix_map (Algebra.TensorProduct.map f (AlgHom.id k C.A)).toRingHom _ _ _
      _).trans ?_
    have h1 : Algebra.TensorProduct.map f (AlgHom.id k C.A) ((s ^ n) ⊗ₜ 1) = (f s ^ n) ⊗ₜ 1 := by
      rw [Algebra.TensorProduct.map_tmul, map_pow, map_one]
    exact congr(scaledMatrix $(constMatrix_map f P) $(constMatrix_map f P')
      $(constMatrix_map f G) $h1)
  -- changes of the trivialisations where the parameter is invertible
  obtain ⟨ε, hε⟩ := exists_scaling h₀ ht
  obtain ⟨δ, hδ⟩ := exists_scaling h₁ ht
  have hεδ : (CellDatum.pointMatrix (dualEntry k n) ε).map (C.res₀ L) * γ L t =
      constMatrix L G * (CellDatum.pointMatrix (dualEntry k n) δ).map (C.res₁ L) := by
    rw [hε, hδ, scaling_map, scaling_map, smul_mul_assoc, mul_smul_comm, hP, hP']
    refine congrArg _ (mul_scaledMatrix ?_ ?_ _)
    · rw [IsIdempotentElem, ← Matrix.map_mul, ← hP, ← Matrix.map_mul, hp₀.eq]
    · rw [← Matrix.map_mul, ← Matrix.map_mul, h]
  have hdet : (γ k[X] Polynomial.X).det = 1 := by
    have hj : Function.Injective j := IsLocalization.injective L
      (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)
    have hj' : Function.Injective (Algebra.TensorProduct.map j (AlgHom.id k C.A)) :=
      Module.Flat.rTensor_preserves_injective_linearMap j.toLinearMap hj
    have hd {A : Type u} [CommRing A] [Algebra k A] (f : A →ₐ[k] L ⊗[k] C.A)
        (x : Points k (SpecialLinearFunctions k n) A) :
        ((CellDatum.pointMatrix (dualEntry k n) x).map f).det = 1 :=
      det_pointMatrix_dualEntry (pointsMap k _ f x)
    have h2 := congrArg Matrix.det hεδ
    have h3 : ((CellDatum.pointMatrix (dualEntry k n) ε).map (C.res₀ L)).det = 1 :=
      hd ((C.res₀ L).restrictScalars k) ε
    have h4 : ((CellDatum.pointMatrix (dualEntry k n) δ).map (C.res₁ L)).det = 1 :=
      hd ((C.res₁ L).restrictScalars k) δ
    rw [Matrix.det_mul, Matrix.det_mul, constMatrix, ← hG, hd, h3, h4, one_mul, one_mul] at h2
    exact hj' ((AlgHom.map_det _ (γ k[X] Polynomial.X)).trans ((congrArg Matrix.det
      (hγ j Polynomial.X)).trans (h2.trans
        (map_one (Algebra.TensorProduct.map j (AlgHom.id k C.A))).symm)))
  obtain ⟨u, hu⟩ := exists_pointMatrix_dualEntry (k := k) hdet
  have hglue {R : Type u} [CommRing R] [Algebra k R]
      (v : Points k (SpecialLinearFunctions k n) (R ⊗[k] C.A)) :
      (TwoChartTorsor.glue C v).IsGluedBy v :=
    TwoChartTorsor.isGluedBy_iff.2 ⟨_, _, TwoChartTorsor.isTransition_glue v⟩
  have hsame {R : Type u} [CommRing R] [Algebra k R]
      (v : Points k (SpecialLinearFunctions k n) (R ⊗[k] C.A)) : C.GluesSame v v := ⟨1, 1, by simp⟩
  refine ⟨.glue C u, .glue C (paramMap _ C.A j u), paramMap _ C.A (Polynomial.aeval 0) u, ?_,
    (hT.nonempty_hom_iff (hglue _)).2 ⟨ε, δ⁻¹, ?_⟩,
    ((hglue _).nonempty_hom_iff (hglue _)).2 (hsame _),
    fun T₁ hT₁ ↦ ((hglue _).nonempty_hom_iff hT₁).2 (hsame _)⟩
  · have h1 (M : Matrix (Fin n) (Fin n) (k ⊗[k] C.A)) : constMatrix k M = M := by
      have h2 : Algebra.TensorProduct.map (Algebra.ofId k k) (AlgHom.id k C.A) = AlgHom.id k _ :=
        Algebra.TensorProduct.map_id
      exact Matrix.ext fun a b ↦ DFunLike.congr_fun h2 _
    rw [pointMatrix_pointsMap, hu, hγ, Polynomial.aeval_X]
    simp only [γ, h1, scaledMatrix, zero_pow hn, zero_tmul, zero_smul, add_zero]
  · rw [map_inv, eq_mul_inv_iff_mul_eq]
    refine pointMatrix_dualEntry_injective ?_
    rw [CellDatum.pointMatrix_mul (isComatrix_dualEntry k n),
      CellDatum.pointMatrix_mul (isComatrix_dualEntry k n)]
    simp only [pointMatrix_pointsMap, hu, hγ, hG]
    exact hεδ.symm

end Family

end StatementNotions
