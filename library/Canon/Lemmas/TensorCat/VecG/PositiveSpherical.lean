import Canon.Lemmas.TensorCat.PositiveSpherical
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.ToricModular
import Canon.Lemmas.TensorCat.VecG.TrivialTwistPivotal

/-!
# Positive spherical structures on graded vector spaces

* `TensorCat.VecG.isPositiveSpherical`: for every finite group `G`, commutative or not, and
  every 3-cocycle `ω`, the pivotal structure of `TensorCat.VecG k ω` is a positive spherical
  structure for every embedding of the real cyclotomic numbers of the field into `ℝ`: every
  simple object has dimension `1`.
* `TensorCat.VecG.not_isPositiveSpherical_twistPivotal_refl_sVec`: in the model of super vector
  spaces, the spherical structure of the trivial twist, for which the odd line has dimension
  `-1`, is not positive for any such embedding.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

/-- The pivotal structure of graded vector spaces of a finite group is a positive spherical
structure for every embedding of the real cyclotomic numbers of the field into `ℝ`. -/
theorem isPositiveSpherical {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]
    (ω : mulCocycles₃ G kˣ) (ϕ : maxCyclotomicReal k →+* ℝ) : IsPositiveSpherical ϕ (VecG k ω) :=
  ⟨inferInstance, inferInstance, fun a =>
    ⟨1, (scalarDim_simpleClass_out k ω a).symm, by rw [map_one]; exact one_pos⟩⟩

/-- In the model of super vector spaces, the spherical structure of the trivial twist is not
positive for any embedding of the real cyclotomic numbers of the field into `ℝ`: the odd line
has dimension `-1`. -/
theorem not_isPositiveSpherical_twistPivotal_refl_sVec (k : Type u) [Field k]
    (ϕ : maxCyclotomicReal k →+* ℝ) :
    ¬ @IsPositiveSpherical k _ ϕ (VecG k (toCocycle (sVecCocycle k))) _ _ _ _ _
      (twistPivotal (Iso.refl (𝟭 (VecG k (toCocycle (sVecCocycle k)))))
        (isRibbon_refl (sVecCocycle k) sVecCocycle_pairing).1) := by
  intro h
  obtain ⟨z, hz, hpos⟩ := h.2.2
    (simpleClassEquiv k (toCocycle (sVecCocycle k)) (Multiplicative.ofAdd 1))
  rw [scalarDim_twistPivotal_refl_sVec, if_neg (by decide)] at hz
  have hz1 : z = -1 := Subtype.ext hz
  rw [hz1, map_neg, map_one] at hpos
  linarith

end VecG

end TensorCat
