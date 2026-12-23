import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoreCoverExists
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Chart

/-!
# The Lie algebra as a module of a cusp lattice

In the frame of a cusp the lattice acts by the unipotent matrices of translations: the lower-left
coordinate is invariant, and it is the only obstruction to solving the equations of a cocycle or
of a commutator.

## Main results

* `Canon.IsCuspData.frameAdjoint_meridian`
* `Canon.IsCuspData.exists_adjoint_sub_eq`
* `Canon.IsCuspData.exists_cocycle_normalForm`
-/

noncomputable section

open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

/-- An element of the Lie algebra in the coordinates of the frame `a`. -/
def Sl2.frameAdjoint (a : SL(2, ℂ)) : Sl2 →L[ℝ] Sl2 := Sl2.adjoint (toIsometryEquiv a⁻¹)

/-- The action of a translation in the coordinates `(a, b, c)`. -/
theorem Sl2.adjoint_translationMatrix (w : ℂ) (X : Sl2) :
    Sl2.adjoint (toIsometryEquiv (translationMatrix w)) X =
      !₂[X 0 + w * X 2, X 1 - 2 * w * X 0 - w ^ 2 * X 2, X 2] := by
  have hinv : ((translationMatrix w)⁻¹).1 = !![1, -w; 0, 1] := by
    rw [Matrix.SpecialLinearGroup.coe_inv]
    show (!![1, w; 0, 1]).adjugate = _
    rw [Matrix.adjugate_fin_two_of]
    simp
  rw [Sl2.adjoint_toIsometryEquiv, hinv]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [Sl2.ofMatrix, Sl2.toMatrix, translationMatrix] <;> ring

/-- The frame is undone by the frame matrix. -/
theorem Sl2.adjoint_frameAdjoint (a : SL(2, ℂ)) (X : Sl2) :
    Sl2.adjoint (toIsometryEquiv a) (Sl2.frameAdjoint a X) = X := by
  rw [Sl2.frameAdjoint, ← Sl2.adjoint_mul, ← map_mul, mul_inv_cancel, map_one, Sl2.adjoint_one]

/-- The coordinates in a frame of an element given by them. -/
theorem Sl2.frameAdjoint_adjoint (a : SL(2, ℂ)) (X : Sl2) :
    Sl2.frameAdjoint a (Sl2.adjoint (toIsometryEquiv a) X) = X := by
  rw [Sl2.frameAdjoint, ← Sl2.adjoint_mul, ← map_mul, inv_mul_cancel, map_one, Sl2.adjoint_one]

/-- Elements with the same coordinates in a frame are equal. -/
theorem Sl2.frameAdjoint_injective (a : SL(2, ℂ)) : Function.Injective (Sl2.frameAdjoint a) :=
  Function.LeftInverse.injective (Sl2.adjoint_frameAdjoint a)

namespace IsCuspData

variable {ι : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ}

variable (hD : IsCuspData Γ g h m l τ)
include hD

/-- A lattice element translates the coordinates in the frame. -/
theorem frameAdjoint_lattice (i : ι) (a b : ℤ) (X : Sl2) :
    Sl2.frameAdjoint (g i) (Sl2.adjoint (m i ^ a * l i ^ b).1 X) =
      Sl2.adjoint (toIsometryEquiv (translationMatrix (b * τ i + a * 1)))
        (Sl2.frameAdjoint (g i) X) := by
  rw [Sl2.frameAdjoint, ← Sl2.adjoint_mul, ← Sl2.adjoint_mul]
  refine DFunLike.congr_fun (congrArg Sl2.adjoint (IsometryEquiv.ext fun p => ?_)) X
  show (g i)⁻¹ • (m i ^ a * l i ^ b) • p = translationMatrix (b * τ i + a * 1) • (g i)⁻¹ • p
  exact hD.lattice_smul i a b p

/-- The meridian translates the coordinates in the frame by one. -/
theorem frameAdjoint_meridian (i : ι) (X : Sl2) :
    Sl2.frameAdjoint (g i) (Sl2.adjoint (m i).1 X) =
      !₂[Sl2.frameAdjoint (g i) X 0 + Sl2.frameAdjoint (g i) X 2,
        Sl2.frameAdjoint (g i) X 1 - 2 * Sl2.frameAdjoint (g i) X 0 - Sl2.frameAdjoint (g i) X 2,
        Sl2.frameAdjoint (g i) X 2] := by
  simpa [Sl2.adjoint_translationMatrix] using hD.frameAdjoint_lattice i 1 0 X

/-- The longitude translates the coordinates in the frame by the shape. -/
theorem frameAdjoint_longitude (i : ι) (X : Sl2) :
    Sl2.frameAdjoint (g i) (Sl2.adjoint (l i).1 X) =
      !₂[Sl2.frameAdjoint (g i) X 0 + τ i * Sl2.frameAdjoint (g i) X 2,
        Sl2.frameAdjoint (g i) X 1 - 2 * τ i * Sl2.frameAdjoint (g i) X 0 -
          τ i ^ 2 * Sl2.frameAdjoint (g i) X 2,
        Sl2.frameAdjoint (g i) X 2] := by
  simpa [Sl2.adjoint_translationMatrix] using hD.frameAdjoint_lattice i 0 1 X

/-- The lower-left coordinate in the frame is invariant under the lattice. -/
theorem frameAdjoint_lattice_two (i : ι) (a b : ℤ) (X : Sl2) :
    Sl2.frameAdjoint (g i) (Sl2.adjoint (m i ^ a * l i ^ b).1 X) 2 =
      Sl2.frameAdjoint (g i) X 2 := by
  rw [hD.frameAdjoint_lattice, Sl2.adjoint_translationMatrix]
  rfl

/-- The lattice fixes the translation direction. -/
theorem adjoint_lattice_upperRight (i : ι) (a b : ℤ) (β : ℂ) :
    Sl2.adjoint (m i ^ a * l i ^ b).1 (Sl2.adjoint (toIsometryEquiv (g i)) !₂[0, β, 0]) =
      Sl2.adjoint (toIsometryEquiv (g i)) !₂[0, β, 0] := by
  refine Sl2.frameAdjoint_injective (g i) ?_
  rw [hD.frameAdjoint_lattice, Sl2.frameAdjoint_adjoint, Sl2.adjoint_translationMatrix]
  refine PiLp.ext fun j => ?_
  fin_cases j <;> simp

/-- An element with lower-left coordinate zero is moved to zero by the meridian. -/
theorem exists_adjoint_sub_eq (i : ι) {C : Sl2} (hC : Sl2.frameAdjoint (g i) C 2 = 0) :
    ∃ v : Sl2, Sl2.adjoint (m i).1 v - v = C := by
  set F := Sl2.frameAdjoint (g i)
  refine ⟨Sl2.adjoint (toIsometryEquiv (g i)) !₂[-(F C 1 + F C 0) / 2, 0, F C 0],
    Sl2.frameAdjoint_injective (g i) ?_⟩
  rw [map_sub, hD.frameAdjoint_meridian, Sl2.frameAdjoint_adjoint]
  refine PiLp.ext fun j => ?_
  fin_cases j <;> simp [hC, F]
  ring

/-- A cocycle on the lattice with class zero is a coboundary plus a translation on the
longitude. -/
theorem exists_cocycle_normalForm (i : ι) {u w : Sl2}
    (h₀ : Sl2.adjoint (m i).1 w - w = Sl2.adjoint (l i).1 u - u)
    (hu : Sl2.frameAdjoint (g i) u 2 = 0) :
    ∃ (v : Sl2) (β : ℂ), Sl2.adjoint (m i).1 v - v = u ∧
      Sl2.adjoint (l i).1 v - v + Sl2.adjoint (toIsometryEquiv (g i)) !₂[0, β, 0] = w := by
  obtain ⟨v, hv⟩ := hD.exists_adjoint_sub_eq i hu
  have hm := congrArg (Sl2.frameAdjoint (g i)) h₀
  have hvm := congrArg (Sl2.frameAdjoint (g i)) hv
  rw [map_sub, map_sub, hD.frameAdjoint_meridian, hD.frameAdjoint_longitude] at hm
  rw [map_sub, hD.frameAdjoint_meridian] at hvm
  set p := Sl2.frameAdjoint (g i) v with hp
  set q := Sl2.frameAdjoint (g i) w with hq
  set o := Sl2.frameAdjoint (g i) u with ho
  refine ⟨v, q 1 + (2 * τ i * p 0 + τ i ^ 2 * p 2), hv, Sl2.frameAdjoint_injective (g i) ?_⟩
  rw [map_add, map_sub, hD.frameAdjoint_longitude, Sl2.frameAdjoint_adjoint, ← hp, ← hq]
  have e0 := congrArg (fun X : Sl2 => X 0) hm
  have e1 := congrArg (fun X : Sl2 => X 1) hm
  have f0 := congrArg (fun X : Sl2 => X 0) hvm
  simp at e0 e1 f0
  refine PiLp.ext fun j => ?_
  fin_cases j <;> simp
  · linear_combination (1 / 2 : ℂ) * e1 + (1 / 2 : ℂ) * e0 + τ i * f0 +
      ((τ i - τ i ^ 2) / 2) * hu
  · ring
  · linear_combination -e0 - τ i * hu

end IsCuspData

end Canon

end
