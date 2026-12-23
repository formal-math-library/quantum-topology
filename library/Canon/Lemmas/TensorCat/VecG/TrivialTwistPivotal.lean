import Canon.Lemmas.TensorCat.TwistPivotalDim
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.TrivialTwist

/-!
# The spherical structure of the trivial twist on graded vector spaces

Let `ζ = (ω, c)` be an abelian 3-cocycle on an abelian group `G` whose braiding is symmetric,
so that the identity is a ribbon structure on `TensorCat.VecG k ζ.toCocycle`.  Its spherical
structure gives the simple object of degree `g` the dimension `c(g, g)⁻¹`
(`TensorCat.VecG.scalarDim_twistPivotal_refl_out`); for the model of super vector spaces the odd
line has dimension `-1` (`TensorCat.VecG.scalarDim_twistPivotal_refl_sVec`).

Graded vector spaces of a group that is not commutative carry no braiding
(`TensorCat.VecG.isEmpty_braidedCategory`).
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

section Symmetric

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- With the spherical structure of the trivial twist, the dimension of the simple object of
degree `g` is the scalar `c(g, g)⁻¹`. -/
theorem scalarDim_twistPivotal_refl_out (hsym : ∀ g h, ζ.1.2 g h * ζ.1.2 h g = 1) (g : G) :
    @PivotalCategoryB.scalarDim (VecG k (toCocycle ζ)) _ _ _ k _ _ _
        (twistPivotal (Iso.refl (𝟭 (VecG k (toCocycle ζ)))) (isRibbon_refl ζ hsym).1)
        (simpleClassEquiv k (toCocycle ζ) g).out = (((ζ.1.2 g g)⁻¹ : kˣ) : k) := by
  rw [(isRibbon_refl ζ hsym).scalarDim_twistPivotal k, ribbonScalarDim_refl_out]

end Symmetric

section SVec

variable (k : Type u) [Field k]

/-- In the model of super vector spaces, the spherical structure of the trivial twist gives the
even line the dimension `1` and the odd line the dimension `-1`. -/
theorem scalarDim_twistPivotal_refl_sVec (a : Multiplicative (ZMod 2)) :
    @PivotalCategoryB.scalarDim (VecG k (toCocycle (sVecCocycle k))) _ _ _ k _ _ _
        (twistPivotal (Iso.refl (𝟭 (VecG k (toCocycle (sVecCocycle k)))))
          (isRibbon_refl (sVecCocycle k) sVecCocycle_pairing).1)
        (simpleClassEquiv k (toCocycle (sVecCocycle k)) a).out = if a = 1 then 1 else -1 := by
  rw [scalarDim_twistPivotal_refl_out (sVecCocycle k) sVecCocycle_pairing, sVecCocycle_braid]
  have h : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
  rcases h a with rfl | rfl
  · simp [zsign_zero]
  · rw [if_neg (by decide)]
    simp [zsign_one]

end SVec

section NotBraided

variable {k : Type u} [Field k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- Graded vector spaces of a group that is not commutative carry no braiding: a braiding would
give an isomorphism between the lines of degrees `g h` and `h g`. -/
theorem isEmpty_braidedCategory {g h : G} (hgh : g * h ≠ h * g) :
    IsEmpty (BraidedCategory (VecG k ω)) := by
  refine ⟨fun B => hgh ?_⟩
  exact single_iso_iff.1
    ⟨(singleTensorIso g h).symm ≪≫ (@BraidedCategory.braiding _ _ _ B (single k ω g)
      (single k ω h)) ≪≫ singleTensorIso h g⟩

end NotBraided

end VecG

end TensorCat
