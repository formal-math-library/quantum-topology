/-
The square of the two moment maps, read on matrices.
-/
import Canon.QuantumGroup.QuantumQuiver.Reduction.MomentSquare

/-!
# The square of the two moment maps on matrices

The square of the moment maps commutes exactly if the quantum moment map takes the matrix of `ℓ`-th
powers to the image of the classical one.

* `QuantumGroup.isPowerMatrix_reflectionFrobenius`: the values of quantum Frobenius.
* `QuantumGroup.FramedLocusRing.isUnit_momentMap`: the classical moment map has values in `GL_d`.
* `QuantumGroup.intertwinesMomentMaps_iff`: the square on matrices.
-/

noncomputable section

universe u v

namespace QuantumGroup

open Module.GeneralLinearBasis SourceTargetQuiver QuiverFrobenius

/-- An invertible matrix over a commutative algebra gives a homomorphism out of `O(GL_N)`. -/
theorem exists_map_glGen {N : ℕ} {B : Type*} [CommRing B] [Algebra ℂ B]
    {M : Matrix (Fin N) (Fin N) B} (hM : IsUnit M) :
    ∃ f : CoordRing ℂ N →ₐ[ℂ] B, (glGen N).map f = M := by
  obtain ⟨U, rfl⟩ := hM
  let e : EntryPoly ℂ N →ₐ[ℂ] B :=
    MvPolynomial.aeval fun x => (bif x.1 then U.inv else U.val) x.2.1 x.2.2
  have he : ∀ c, (genericMat ℂ N c).map e = bif c then U.inv else U.val := fun c => by
    ext i j
    simp [e, genericMat]
  have h : ∀ c i j, e ((genericMat ℂ N c * genericMat ℂ N !c) i j - (1 : Matrix _ _ _) i j) = 0 := by
    intro c i j
    have : (genericMat ℂ N c * genericMat ℂ N !c).map e = (1 : Matrix (Fin N) (Fin N) _).map e := by
      rw [Matrix.map_mul, he, he, Matrix.map_one _ (map_zero e) (map_one e)]
      cases c
      · exact U.val_inv
      · exact U.inv_val
    rw [map_sub, sub_eq_zero]
    exact congrFun (congrFun this i) j
  refine ⟨Ideal.Quotient.liftₐ (Ideal.span (relations ℂ N)) e fun r hr => ?_, he false⟩
  refine (Ideal.span_le.2 ?_ : _ ≤ RingHom.ker e) hr
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact h false x.1 x.2
  · exact h true x.1 x.2

variable {q : ℂˣ} {ℓ : ℕ} {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ}

variable (hℓ hℓ1 hq) in
/-- Quantum Frobenius takes the coordinate matrix to the matrix of `ℓ`-th powers. -/
theorem isPowerMatrix_reflectionFrobenius (N : ℕ) :
    IsPowerMatrix q ℓ ((glGen N).map (reflectionFrobenius hℓ hℓ1 hq N)) :=
  (existsUnique_reflectionFrobenius hℓ hℓ1 hq N).choose_spec.1

/-- The functions on `GL_N` are central in the reflection equation algebra. -/
theorem reflectionFrobenius_mem_center {N : ℕ} (x : CoordRing ℂ N) :
    reflectionFrobenius hℓ hℓ1 hq N x ∈ Subalgebra.center ℂ (ReflectionAlgebra q N) := by
  obtain ⟨f, hf⟩ := exists_centralHom hℓ hℓ1 hq N
  rw [algHom_ext_glGen (((isPowerMatrix_reflectionFrobenius hℓ hℓ1 hq N).eq_reflectionCoeff
    hℓ1).trans hf.symm)]
  exact (f x).2

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ}

/-- The values of the classical moment map are invertible. -/
theorem FramedLocusRing.isUnit_momentMap (v : Q.I₀) :
    IsUnit (FramedLocusRing.momentMap ℂ Q d v) := by
  let f : MvPolynomial (Q.Entry d) ℂ →+* FramedLocusRing ℂ Q d :=
    algebraMap (MvPolynomial (Q.Entry d) ℂ) (Localization.Away (locusDeterminant ℂ Q d))
  have hf : IsUnit (f (locusDeterminant ℂ Q d)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (locusDeterminant ℂ Q d)) _
  rw [locusDeterminant, map_prod] at hf
  have hdet : ∀ {m n : ℕ} (X : Matrix (Fin m) (Fin n) (MvPolynomial (Q.Entry d) ℂ))
      (D : Matrix (Fin n) (Fin m) (MvPolynomial (Q.Entry d) ℂ)),
      IsUnit (f (1 + X * D).det) → IsUnit (1 + X.map f * D.map f) := fun X D h => by
    rw [RingHom.map_det, map_add, map_one, RingHom.mapMatrix_apply, Matrix.map_mul] at h
    exact (Matrix.isUnit_iff_isUnit_det _).2 h
  have hu : ∀ a, IsUnit (momentFactor ℂ Q d a) := by
    have h := fun e => isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ (Finset.mem_univ e)) hf
    simp only [map_mul] at h
    rintro (e | e)
    · exact hdet _ _ (isUnit_of_mul_isUnit_left (h e))
    · exact Matrix.isUnit_nonsing_inv_iff.2 (hdet _ _ (isUnit_of_mul_isUnit_right (h e)))
  refine List.prod_isUnit fun M hM => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hM
  split_ifs with h
  · subst h
    exact hu a
  · exact isUnit_one

/-- The square commutes exactly if the quantum moment map takes the matrix of `ℓ`-th powers to the
image of the classical one. -/
theorem intertwinesMomentMaps_iff
    {φ : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}
    {hφ : ∀ z a, φ z * a = a * φ z} {hi : Function.Injective φ} :
    IntertwinesMomentMaps hℓ hℓ1 hq hφ hi ↔
      IsFrobeniusEquivariant (FramedLocusRing.action Q d)
        (DetLocalizedQuantumQuiverAlgebra.action Q d q) φ ∧
      ∀ v, ∃ C : Matrix (Fin (d v)) (Fin (d v)) (ReflectionAlgebra q (d v)), IsPowerMatrix q ℓ C ∧
        ∃ μ : ReflectionAlgebra q (d v) →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d,
          (reflGen q (d v)).map μ = DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v ∧
            C.map μ = (FramedLocusRing.momentMap ℂ Q d v).map φ := by
  refine and_congr_right fun _ => forall_congr' fun v =>
    ⟨fun ⟨μ, μq, h, hq', e⟩ => ?_, fun ⟨C, hC, μq, hq', e⟩ => ?_⟩
  · refine ⟨_, isPowerMatrix_reflectionFrobenius hℓ hℓ1 hq (d v), μq, hq', ?_⟩
    rw [← h]
    exact congrArg (fun f : CoordRing ℂ (d v) →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d =>
      (glGen (d v)).map f) e
  · obtain ⟨μ, h⟩ := exists_map_glGen (FramedLocusRing.isUnit_momentMap (Q := Q) (d := d) v)
    refine ⟨μ, μq, h, hq', algHom_ext_glGen ?_⟩
    rw [hC.eq_reflectionCoeff hℓ1, ← (isPowerMatrix_reflectionFrobenius hℓ hℓ1 hq
      (d v)).eq_reflectionCoeff hℓ1, ← h] at e
    exact e

end QuantumGroup

end
