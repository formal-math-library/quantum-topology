/-
The twist of a character on graded vector spaces: when it commutes with duals.
-/
import Canon.Lemmas.TensorCat.VecG.Ribbon

/-!
# Twists multiplied by a character, and duals

On the graded vector spaces `Vec_G^(ω,c)` of an abelian 3-cocycle, the twist `c g g`
multiplied by a character `χ` of `G` is again a twist. It is a ribbon structure only when
`χ` takes the same value on every element and its inverse, that is, when `χ² = 1`.

* `TensorCat.VecG.map_inv_deg_of_rightAdjointMate_charAut_hom_app`: if the automorphism of a
  character commutes with the dual of an object, the character takes the same value on the
  degree of every basis vector and on its inverse.
* `TensorCat.VecG.isTwist_twist_trans_charAut`: the twist multiplied by a character is a
  twist.
* `TensorCat.VecG.isRibbon_twist_trans_charAut_iff`: it is a ribbon structure exactly when the
  values of the character have square `1`.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

section Character

variable {k : Type u} [CommRing k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)
  (χ : G →* kˣ)

/-- If the automorphism of a character `χ` commutes with the dual of an object `X`, then `χ`
takes the same value on the degree of every basis vector of `X` and on its inverse. -/
theorem map_inv_deg_of_rightAdjointMate_charAut_hom_app (X : VecG k ω)
    (h : ((charAut ω χ).hom.app X)ᘁ = (charAut ω χ).hom.app (Xᘁ : VecG k ω)) (i : X.ι) :
    χ (X.deg i)⁻¹ = χ (X.deg i) := by
  have h1 := rightAdjointMate_comp_evaluation ((charAut ω χ).hom.app X)
  rw [h, charAut_hom_app, charAut_hom_app, mono_whiskerRight, whiskerLeft_mono] at h1
  have h2 := congrArg (fun f => mat f (i, i) PUnit.unit) h1
  rw [mat_mono_comp, mat_mono_comp] at h2
  have h3 : mat (ε_ X (Xᘁ : VecG k ω)) (i, i) PUnit.unit = (evScalar ω (X.deg i) : k) := by
    rw [mat_rightEv]
    exact if_pos rfl
  have h4 : ((χ (X.deg i)⁻¹ : kˣ) : k) * (evScalar ω (X.deg i) : k) =
      ((χ (X.deg i) : kˣ) : k) * (evScalar ω (X.deg i) : k) := by
    rw [← h3]
    exact h2
  exact Units.ext ((evScalar ω (X.deg i)).isUnit.mul_left_inj.mp h4)

end Character

section CharacterTwist

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)
  (χ : G →* kˣ)

/-- The twist `c g g` multiplied by a character is a twist. -/
theorem isTwist_twist_trans_charAut : IsTwist (twist ζ ≪≫ charAut (toCocycle ζ) χ) :=
  (isTwist_twist ζ).trans (charAut_hom_app_tensor _ χ)

/-- The twist `c g g` multiplied by a character `χ` is a ribbon structure exactly when the
values of `χ` have square `1`: the twist of the dual of the line of degree `g` is
`c g g * χ g⁻¹`, and the dual of the twist of that line is `c g g * χ g`. -/
theorem isRibbon_twist_trans_charAut_iff :
    IsRibbon (twist ζ ≪≫ charAut (toCocycle ζ) χ) ↔ ∀ g, χ g ^ 2 = 1 := by
  refine ⟨fun h g => ?_, isRibbon_twist_trans_charAut ζ χ⟩
  have hX : ((twist ζ ≪≫ charAut (toCocycle ζ) χ).hom.app (single k (toCocycle ζ) g))ᘁ =
      (twist ζ ≪≫ charAut (toCocycle ζ) χ).hom.app
        ((single k (toCocycle ζ) g)ᘁ : VecG k (toCocycle ζ)) :=
    h.2 (single k (toCocycle ζ) g)
  have hθ : ((twist ζ).hom.app (single k (toCocycle ζ) g))ᘁ =
      (twist ζ).hom.app ((single k (toCocycle ζ) g)ᘁ : VecG k (toCocycle ζ)) :=
    (isRibbon_twist ζ).2 (single k (toCocycle ζ) g)
  have hn := (twist ζ).hom.naturality ((charAut (toCocycle ζ) χ).hom.app
    ((single k (toCocycle ζ) g)ᘁ : VecG k (toCocycle ζ)))
  simp only [Functor.id_obj, Functor.id_map] at hn
  rw [Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app, comp_rightAdjointMate, hθ, ← hn]
    at hX
  have hmate := (cancel_mono _).mp hX
  have h1 := map_inv_deg_of_rightAdjointMate_charAut_hom_app (toCocycle ζ) χ
    (single k (toCocycle ζ) g) hmate PUnit.unit
  change χ g⁻¹ = χ g at h1
  rw [map_inv] at h1
  rw [sq]
  nth_rw 1 [← h1]
  exact inv_mul_cancel _

end CharacterTwist

end VecG

end TensorCat
