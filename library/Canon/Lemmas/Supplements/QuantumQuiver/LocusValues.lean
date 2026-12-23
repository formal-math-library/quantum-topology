/-
The values of quantum Frobenius on the functions of the open locus of a quiver.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.FrobeniusInjective
import Canon.Lemmas.ShortProofs.QuiverMoment.MomentIdeal
import Canon.Lemmas.ShortProofs.QuiverReduction.ChartMoment
import Canon.Lemmas.ShortProofs.QuiverReduction.MomentSquare

/-!
# Values of quantum Frobenius on `O(M_fr(Q, d)°)`

Let `X` and `Y` be the matrices of coordinate functions of an arrow and of its reverse.  A
homomorphism out of `O(M_fr(Q, d)°)` is determined by its values on `X` and `-Y (1 + X Y)⁻¹` at the
arrows between different vertices and on `1 + X Y` and the inverse of `X` at the loops.  The chart
`momentChart` followed by the quantum Frobenius embedding has `ℓ`-th powers as these values, and it
carries the classical moment map to the quantum one.

## Main results

* `Supplements.locusHom_ext`: homomorphisms that agree on the coordinate functions are equal.
* `Supplements.frobeniusComp_arrow`, `Supplements.exists_frobeniusComp_loop`: the values.
* `Supplements.exists_frobeniusComp_momentMap`: the square of the two moment maps.
-/

noncomputable section

universe u v

namespace Supplements

open QuantumGroup SourceTargetQuiver QuiverFrobenius ShortProofs.QuiverReduction

section Maps

variable {A B C : Type*} [Semiring A] [Semiring B] [Semiring C] [Algebra ℂ A] [Algebra ℂ B]
  [Algebra ℂ C]

/-- A composite of homomorphisms on a matrix. -/
theorem map_algHom_comp {m n : Type*} (g : B →ₐ[ℂ] C) (f : A →ₐ[ℂ] B) (M : Matrix m n A) :
    M.map (g.comp f) = (M.map f).map g :=
  rfl

/-- A composite of injective homomorphisms is injective. -/
theorem injective_algHom_comp {g : B →ₐ[ℂ] C} {f : A →ₐ[ℂ] B} (hg : Function.Injective g)
    (hf : Function.Injective f) : Function.Injective (g.comp f) :=
  hg.comp hf

/-- A homomorphism takes inverse matrices to inverse matrices. -/
theorem map_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n] (g : B →ₐ[ℂ] C) {M N : Matrix n n B}
    (h : M * N = 1) : M.map g * N.map g = 1 := by
  rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero g) (map_one g)]

end Maps

section Pair

variable {Z A : Type*} [CommRing Z] [Ring A] {φ ψ : Z →+* A}

/-- A homomorphism takes the identity matrix to the identity matrix. -/
theorem map_matrix_one {n : Type*} [DecidableEq n] (φ : Z →+* A) :
    (1 : Matrix n n Z).map φ = 1 :=
  Matrix.map_one φ (map_zero φ) (map_one φ)

/-- Two homomorphisms that agree on `X` and on `-Y (1 + X Y)⁻¹` agree on `Y`. -/
theorem map_eq_of_twist {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {X : Matrix m n Z} {Y : Matrix n m Z} (hu : IsUnit (1 + X * Y).det) (hX : X.map φ = X.map ψ)
    (hY : (Y * -(1 + X * Y)⁻¹).map φ = (Y * -(1 + X * Y)⁻¹).map ψ) : Y.map φ = Y.map ψ := by
  have e : 1 + X * (Y * -(1 + X * Y)⁻¹) = (1 + X * Y)⁻¹ := one_add_mul_twist hu
  have hPU : -(Y * -(1 + X * Y)⁻¹ * (1 + X * Y)) = Y := by
    rw [Matrix.mul_assoc, Matrix.neg_mul, Matrix.nonsing_inv_mul _ hu, Matrix.mul_neg,
      Matrix.mul_one, neg_neg]
  generalize Y * -(1 + X * Y)⁻¹ = P at hY e hPU
  have hU : (1 + X * Y).map φ = (1 + X * Y).map ψ := by
    refine left_inv_eq_right_inv (a := (1 + X * P).map φ) ?_ ?_
    · rw [← Matrix.map_mul, e, Matrix.mul_nonsing_inv _ hu, map_matrix_one]
    · rw [Matrix.map_add _ (map_add φ), Matrix.map_mul, hX, hY, map_matrix_one,
        ← map_matrix_one ψ, ← Matrix.map_mul, ← Matrix.map_add _ (map_add ψ), ← Matrix.map_mul, e,
        Matrix.nonsing_inv_mul _ hu]
  rw [← hPU, Matrix.map_neg _ (map_neg φ), Matrix.map_neg _ (map_neg ψ), Matrix.map_mul,
    Matrix.map_mul, hY, hU]

/-- Two homomorphisms that agree on `1 + X Y` and on the inverse of `X` agree on `X` and `Y`. -/
theorem map_eq_of_loop {I : Type*} {n : I → ℕ} {r c : I} (h : r = c)
    {X : Matrix (Fin (n r)) (Fin (n c)) Z} {Y : Matrix (Fin (n c)) (Fin (n r)) Z}
    {B : Matrix (Fin (n r)) (Fin (n r)) A} (hB : IsUnit B)
    (hφ : (X.submatrix id (Fin.cast (congrArg n h))).map φ * B = 1)
    (hψ : (X.submatrix id (Fin.cast (congrArg n h))).map ψ * B = 1)
    (hU : (1 + X * Y).map φ = (1 + X * Y).map ψ) : X.map φ = X.map ψ ∧ Y.map φ = Y.map ψ := by
  subst h
  simp only [Fin.cast_refl, Matrix.submatrix_id_id] at hφ hψ
  have hX : X.map φ = X.map ψ := hB.mul_right_cancel (hφ.trans hψ.symm)
  rw [Matrix.map_add _ (map_add φ), Matrix.map_add _ (map_add ψ), map_matrix_one,
    map_matrix_one, Matrix.map_mul, Matrix.map_mul, hX] at hU
  have hu : IsUnit (X.map ψ) :=
    ⟨hB.unit⁻¹, Units.inv_eq_of_mul_eq_one_left (u := hB.unit) hψ⟩
  exact ⟨hX, hu.mul_left_cancel (add_left_cancel hU)⟩

/-- The chart at a loop: `(1 + X Y)⁻¹ = A` and `X D = 1` for `X = D⁻¹`, `Y = D (A⁻¹ - 1)`. -/
theorem chart_loop {I : Type*} {n : I → ℕ} {r c : I} (h : r = c)
    {A : Matrix (Fin (n r)) (Fin (n c)) Z} {D : Matrix (Fin (n c)) (Fin (n r)) Z}
    (hA : IsUnit (A.submatrix id (Fin.cast (congrArg n h))).det)
    (hD : IsUnit (D.submatrix id (Fin.cast (congrArg n h.symm))).det) :
    (1 + chartFst h D * chartSnd h A D)⁻¹ = A.submatrix id (Fin.cast (congrArg n h)) ∧
      (chartFst h D).submatrix id (Fin.cast (congrArg n h)) *
        D.submatrix (Fin.cast (congrArg n h)) id = 1 := by
  subst h
  simp only [Fin.cast_refl, Matrix.submatrix_id_id] at hA hD ⊢
  have e : 1 + D⁻¹ * (D * (A⁻¹ - 1)) = A⁻¹ := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD, Matrix.one_mul, add_sub_cancel]
  exact ⟨(congrArg _ e).trans (Matrix.nonsing_inv_nonsing_inv _ hA), Matrix.nonsing_inv_mul _ hD⟩

end Pair

/-- The coordinate matrix of `GL_N` is invertible. -/
theorem isUnit_glGen (N : ℕ) : IsUnit (glGen N) :=
  (Module.GeneralLinearBasis.points ℂ N (Module.GeneralLinearBasis.CoordRing ℂ N)
    (AlgHom.id ℂ _)).isUnit

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} [Fintype Q.I₁]

/-- Homomorphisms out of `O(M_fr(Q, d)°)` that agree on the coordinate functions are equal. -/
theorem locusHom_ext {A : Type*} [Ring A] [Algebra ℂ A] {φ ψ : FramedLocusRing ℂ Q d →ₐ[ℂ] A}
    (h : ∀ x, (FramedLocusRing.gen ℂ Q d x).map φ = (FramedLocusRing.gen ℂ Q d x).map ψ) :
    φ = ψ := by
  let L := Localization.Away (locusDeterminant ℂ Q d)
  let φ' : L →ₐ[ℂ] A := φ
  let ψ' : L →ₐ[ℂ] A := ψ
  let ι := IsScalarTower.toAlgHom ℂ (MvPolynomial (Q.Entry d) ℂ) L
  have e : φ'.comp ι = ψ'.comp ι :=
    MvPolynomial.algHom_ext fun ⟨x, i, j⟩ => congrFun (congrFun (h x) i) j
  have e' : φ'.toRingHom = ψ'.toRingHom := IsLocalization.ringHom_ext
    (Submonoid.powers (locusDeterminant ℂ Q d)) (congrArg AlgHom.toRingHom e)
  exact AlgHom.coe_ringHom_injective e'

variable [DecidableEq Q.I₀]

/-- The values of the chart at an arrow between different vertices. -/
theorem momentChart_arrow {e : Q.I₁} (h : Q.s e ≠ Q.t e) :
    let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) _ := FramedLocusRing.gen ℂ Q d (.inl e)
    let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) _ := FramedLocusRing.gen ℂ Q d (.inr e)
    X.map (momentChart Q d) = FramedCoordinateRing.gen ℂ Q d (.inl e) ∧
      (Y * -(1 + X * Y)⁻¹).map (momentChart Q d) = FramedCoordinateRing.gen ℂ Q d (.inr e) := by
  intro X Y
  have hX : X.map locusTwist = X := map_locusTwist_gen (.inl e)
  have hY : Y.map locusTwist = Y * -(1 + X * Y)⁻¹ := map_locusTwist_gen (.inr e)
  rw [momentChart, AlgHom.coe_comp, ← Matrix.map_map, ← Matrix.map_map, hX]
  refine ⟨(map_locusChart_gen (.inl e)).trans (dif_neg h), ?_⟩
  exact (congrArg (Matrix.map · locusChart) (map_twist (f := (locusTwist (Q := Q)
    (d := d)).toRingHom) (isUnit_det_locusFactor e).1 hX hY)).trans
      ((map_locusChart_gen (.inr e)).trans (dif_neg h))

/-- The values of the chart at a loop. -/
theorem momentChart_loop {e : Q.I₁} (h : Q.s e = Q.t e) :
    let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) _ := FramedLocusRing.gen ℂ Q d (.inl e)
    let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) _ := FramedLocusRing.gen ℂ Q d (.inr e)
    (1 + X * Y).map (momentChart Q d) = (FramedCoordinateRing.gen ℂ Q d (.inl e)).submatrix id
        (Fin.cast (congrArg d h)) ∧
      (X.submatrix id (Fin.cast (congrArg d h))).map (momentChart Q d) *
        (FramedCoordinateRing.gen ℂ Q d (.inr e)).submatrix (Fin.cast (congrArg d h)) id = 1 := by
  intro X Y
  obtain ⟨uA, uD⟩ := isUnit_det_factor_gen (Q := Q) (d := d) e
  simp only [sourceFactor, targetFactor, dif_pos h] at uA uD
  obtain ⟨e₁, e₂⟩ := chart_loop h uA uD
  have hX : X.map (momentChart Q d) = chartFst h (FramedCoordinateRing.gen ℂ Q d (.inr e)) := by
    have hX : X.map locusTwist = X := map_locusTwist_gen (.inl e)
    rw [momentChart, AlgHom.coe_comp, ← Matrix.map_map, hX]
    exact (map_locusChart_gen (.inl e)).trans (dif_pos h)
  refine ⟨(map_momentFactor (Q := Q) (d := d) e).1.trans (Eq.trans ?_ e₁), ?_⟩
  · simp only [chartFamily, dif_pos h]
    rfl
  · rw [← Matrix.submatrix_map, hX]
    exact e₂

variable [LinearOrder Q.I₁] {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
  (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- The quantum Frobenius embedding at an arrow between different vertices. -/
theorem frobeniusEmbedding_arrow {e : Q.I₁} (h : Q.s e ≠ Q.t e) :
    (FramedCoordinateRing.gen ℂ Q d (.inl e)).map (frobeniusEmbedding Q d hℓ hℓ1 hq) =
        ((q : ℂ) - ↑q⁻¹) ^ ℓ • (DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inl e)).map (· ^ ℓ) ∧
      (FramedCoordinateRing.gen ℂ Q d (.inr e)).map (frobeniusEmbedding Q d hℓ hℓ1 hq) =
        (DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inr e)).map (· ^ ℓ) :=
  (ShortProofs.QuiverMoment.isPowerFamily_frobeniusEmbedding hℓ hℓ1 hq).edge e h

/-- The quantum Frobenius embedding at a loop. -/
theorem exists_loopHom {e : Q.I₁} (h : Q.s e = Q.t e) :
    ∃ a b : ReflectionAlgebra q (d (Q.s e)) →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d,
      (reflGen q _).map a = (DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inl e)).submatrix id
          (Fin.cast (congrArg d h)) ∧
        (reflGen q _).map b = (DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inr e)).submatrix
            (Fin.cast (congrArg d h)) id ∧
          (glGen _).map (a.comp (reflectionFrobenius hℓ hℓ1 hq _)) =
              ((FramedCoordinateRing.gen ℂ Q d (.inl e)).submatrix id
                (Fin.cast (congrArg d h))).map (frobeniusEmbedding Q d hℓ hℓ1 hq) ∧
            (glGen _).map (b.comp (reflectionFrobenius hℓ hℓ1 hq _)) =
              ((FramedCoordinateRing.gen ℂ Q d (.inr e)).submatrix (Fin.cast (congrArg d h))
                id).map (frobeniusEmbedding Q d hℓ hℓ1 hq) := by
  obtain ⟨a, b, ha, hb, hCa, hCb⟩ :=
    (ShortProofs.QuiverMoment.isPowerFamily_frobeniusEmbedding (Q := Q) (d := d) hℓ hℓ1 hq).loop e h
  have hC := (isPowerMatrix_reflectionFrobenius hℓ hℓ1 hq (d (Q.s e))).eq_reflectionCoeff hℓ1
  simp only [sourceFactor, targetFactor, dif_pos h] at ha hb hCa hCb
  rw [← hC] at hCa hCb
  exact ⟨a, b, ha, hb, hCa, hCb⟩

/-- The chart followed by the quantum Frobenius embedding has central values. -/
theorem frobeniusComp_comm (z : FramedLocusRing ℂ Q d)
    (a : DetLocalizedQuantumQuiverAlgebra q Q d) :
    (frobeniusEmbedding Q d hℓ hℓ1 hq).comp (momentChart Q d) z * a =
      a * (frobeniusEmbedding Q d hℓ hℓ1 hq).comp (momentChart Q d) z := by
  rw [AlgHom.comp_apply]
  exact (Subalgebra.mem_center_iff.1 (frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq _) a).symm

/-- The chart followed by the quantum Frobenius embedding is injective. -/
theorem frobeniusComp_injective :
    Function.Injective ((frobeniusEmbedding Q d hℓ hℓ1 hq).comp (momentChart Q d)) :=
  injective_algHom_comp (FurtherTheory.QuiverAzumaya.frobeniusEmbedding_injective hℓ hℓ1 hq)
    momentChart_injective

/-- The values of the chart followed by the quantum Frobenius embedding, at an arrow between
different vertices. -/
theorem frobeniusComp_arrow {e : Q.I₁} (h : Q.s e ≠ Q.t e) :
    let F := (frobeniusEmbedding Q d hℓ hℓ1 hq).comp (momentChart Q d)
    let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) _ := FramedLocusRing.gen ℂ Q d (.inl e)
    let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) _ := FramedLocusRing.gen ℂ Q d (.inr e)
    X.map F = ((q : ℂ) - ↑q⁻¹) ^ ℓ •
        (DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inl e)).map (· ^ ℓ) ∧
      (Y * -(1 + X * Y)⁻¹).map F =
        (DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inr e)).map (· ^ ℓ) := by
  intro F X Y
  obtain ⟨h₁, h₂⟩ := momentChart_arrow (d := d) h
  rw [map_algHom_comp, map_algHom_comp, h₁, h₂]
  exact frobeniusEmbedding_arrow hℓ hℓ1 hq h

/-- The values of the chart followed by the quantum Frobenius embedding, at a loop. -/
theorem exists_frobeniusComp_loop {e : Q.I₁} (h : Q.s e = Q.t e) :
    let F := (frobeniusEmbedding Q d hℓ hℓ1 hq).comp (momentChart Q d)
    let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) _ := FramedLocusRing.gen ℂ Q d (.inl e)
    let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) _ := FramedLocusRing.gen ℂ Q d (.inr e)
    ∃ a b : ReflectionAlgebra q (d (Q.s e)) →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d,
      (reflGen q _).map a = (DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inl e)).submatrix id
          (Fin.cast (congrArg d h)) ∧
        (reflGen q _).map b = (DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inr e)).submatrix
            (Fin.cast (congrArg d h)) id ∧
          (1 + X * Y).map F = (glGen _).map (a.comp (reflectionFrobenius hℓ hℓ1 hq _)) ∧
            (X.submatrix id (Fin.cast (congrArg d h))).map F *
              (glGen _).map (b.comp (reflectionFrobenius hℓ hℓ1 hq _)) = 1 := by
  intro F X Y
  obtain ⟨a, b, ha, hb, hA, hD⟩ := exists_loopHom (Q := Q) (d := d) hℓ hℓ1 hq h
  obtain ⟨h₁, h₂⟩ := momentChart_loop (d := d) h
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · rw [hA, map_algHom_comp, h₁]
    rfl
  · rw [hD, map_algHom_comp]
    exact map_mul_eq_one _ h₂

/-- The chart followed by the quantum Frobenius embedding takes the classical moment map to the
quantum one. -/
theorem exists_frobeniusComp_momentMap (v : Q.I₀) :
    ∃ μ : ReflectionAlgebra q (d v) →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d,
      (reflGen q (d v)).map μ = DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v ∧
        (glGen (d v)).map (μ.comp (reflectionFrobenius hℓ hℓ1 hq (d v))) =
          (FramedLocusRing.momentMap ℂ Q d v).map
            ((frobeniusEmbedding Q d hℓ hℓ1 hq).comp (momentChart Q d)) := by
  obtain ⟨μ, h, hμ⟩ :=
    ShortProofs.QuiverMoment.exists_momentHom_frobeniusEmbedding (Q := Q) (d := d) hℓ hℓ1 hq v
  refine ⟨μ, h, ?_⟩
  rw [map_algHom_comp, map_algHom_comp, map_momentMap, ← hμ,
    (isPowerMatrix_reflectionFrobenius hℓ hℓ1 hq (d v)).eq_reflectionCoeff hℓ1]

end Supplements

end
