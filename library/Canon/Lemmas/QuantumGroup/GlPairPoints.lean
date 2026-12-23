/-
The points of the coordinate ring of the pairs of invertible matrices.
-/
import Canon.QuantumGroup.QuantumQuiver.FramedLocus
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The points of `GL_N × GL_N`

The algebra maps from `O(GL_N × GL_N)` to a commutative algebra `B` are the pairs of invertible
`N × N` matrices over `B`: a map corresponds to the images of the two matrices of coordinates.

## Main results

* `QuantumGroup.GlPairCoordinateRing.exists_points_equiv`
-/

universe w

namespace QuantumGroup.GlPairCoordinateRing

open SourceTargetQuiver

variable {k : Type w} [CommRing k] {N : ℕ}

/-- The matrices of coordinates are invertible. -/
private theorem isUnit_gen : IsUnit (gen k N (.inl 0)) ∧ IsUnit (gen k N (.inr 0)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (glPairDeterminant k N))
    (glPairDeterminant k N)
  rw [glPairDeterminant, map_mul, RingHom.map_det, RingHom.map_det, IsUnit.mul_iff] at h
  exact h.imp (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_iff_isUnit_det _).2

variable {B : Type*} [CommRing B] [Algebra k B]

/-- A map is determined by the images of the coordinates. -/
private theorem hom_ext {φ ψ : GlPairCoordinateRing k N →ₐ[k] B}
    (h : ∀ x, (gen k N x).map φ = (gen k N x).map ψ) : φ = ψ :=
  IsLocalization.algHom_ext (L := Localization.Away (glPairDeterminant k N))
    (Submonoid.powers (glPairDeterminant k N)) <| MvPolynomial.algHom_ext fun ⟨x, i, j⟩ =>
      congrFun (congrFun (h x) i) j

/-- Two invertible matrices are the images of the matrices of coordinates. -/
private theorem exists_lift (A D : GL (Fin N) B) : ∃ φ : GlPairCoordinateRing k N →ₐ[k] B,
    (gen k N (.inl 0)).map φ = A ∧ (gen k N (.inr 0)).map φ = D := by
  let f : MvPolynomial (oneLoop.Entry fun _ => N) k →ₐ[k] B := MvPolynomial.aeval fun z =>
    Sum.elim (fun _ => A.1 z.2.1 z.2.2) (fun _ => D.1 z.2.1 z.2.2) z.1
  have h : IsUnit (f (glPairDeterminant k N)) := by
    rw [glPairDeterminant, map_mul, AlgHom.map_det, AlgHom.map_det]
    convert ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).mul
      ((Matrix.isUnit_iff_isUnit_det _).1 D.isUnit) using 3 <;>
    · ext i j
      simp [f]
  refine ⟨IsLocalization.Away.liftAlgHom (S := Localization.Away (glPairDeterminant k N)) _ h,
    ?_, ?_⟩ <;>
  · ext i j
    refine (IsLocalization.Away.lift_eq (S := Localization.Away (glPairDeterminant k N)) _ h
      _).trans ?_
    simp [f]

/-- **The points of `GL_N × GL_N`**: the algebra maps from the coordinate ring to a commutative
algebra correspond to the pairs of invertible matrices over that algebra, a map going to the images
of the two matrices of coordinates. -/
theorem exists_points_equiv :
    ∃ e : (GlPairCoordinateRing k N →ₐ[k] B) ≃ GL (Fin N) B × GL (Fin N) B,
      ∀ φ, (e φ).1 = (gen k N (.inl 0)).map φ ∧ (e φ).2 = (gen k N (.inr 0)).map φ := by
  refine ⟨Equiv.ofBijective (fun φ => ((isUnit_gen.1.map φ.mapMatrix).unit,
    (isUnit_gen.2.map φ.mapMatrix).unit)) ⟨fun φ ψ h => hom_ext ?_, fun p => ?_⟩,
    fun _ => ⟨rfl, rfl⟩⟩
  · rintro (x | x) <;> obtain rfl := Subsingleton.elim x 0
    exacts [congrArg (fun p => p.1.1) h, congrArg (fun p => p.2.1) h]
  · obtain ⟨φ, hA, hD⟩ := exists_lift (k := k) p.1 p.2
    exact ⟨φ, Prod.ext (Units.ext hA) (Units.ext hD)⟩

end QuantumGroup.GlPairCoordinateRing
