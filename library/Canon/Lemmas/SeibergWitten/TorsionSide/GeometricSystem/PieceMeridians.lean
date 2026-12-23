/-
Homomorphisms of the classes of a link exterior are given on the meridians.
-/
import Canon.Lemmas.Kirby.BraidExterior.ExteriorPiece

/-!
# Homomorphisms given on the meridians

The classes of the exterior of a link in the 3-sphere modulo torsion are free on the meridians.

* `Knot.Tube.exists_hom_pieceMeridian`, `Knot.Tube.hom_ext_pieceMeridian`: homomorphisms are
  given on the meridians.
-/

open scoped Manifold
open Metric

noncomputable section

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

namespace Knot.Tube

open SeibergWitten.TorsionSide

variable {n : ℕ} {L : Link (𝓡 3) S3 n}

/-- A homomorphism to a free group is determined by its values on the meridians. -/
theorem hom_ext_pieceMeridian (T : Tube L) {A : Type*} [AddCommGroup A] [Module.Free ℤ A]
    {f g : (linkPiece T o3).H →+ A} (h : ∀ i, f (T.pieceMeridian i) = g (T.pieceMeridian i)) :
    f = g := by
  let B := Module.Free.chooseBasis ℤ A
  refine AddMonoidHom.ext fun x => B.ext_elem fun j => ?_
  let φ : A →+ ℤ := (B.coord j).toAddMonoidHom
  exact DFunLike.congr_fun ((T.existsUnique_hom_pieceMeridian fun i =>
    φ (f (T.pieceMeridian i))).unique (y₁ := φ.comp f) (y₂ := φ.comp g) (fun _ => rfl)
    fun i => congrArg φ (h i).symm) x

/-- A homomorphism takes any given values on the meridians. -/
theorem exists_hom_pieceMeridian (T : Tube L) {A : Type*} [AddCommGroup A] (v : Fin n → A) :
    ∃ f : (linkPiece T o3).H →+ A, ∀ i, f (T.pieceMeridian i) = v i := by
  classical
  choose ξ hξ _ using fun i : Fin n =>
    T.existsUnique_hom_pieceMeridian fun j => if i = j then 1 else 0
  refine ⟨∑ i, ((zmultiplesHom A) (v i)).comp (ξ i), fun j => ?_⟩
  simp [AddMonoidHom.finsetSum_apply, hξ, ite_smul]

end Knot.Tube

end
