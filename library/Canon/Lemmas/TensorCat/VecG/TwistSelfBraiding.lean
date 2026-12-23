import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.Lemmas.TensorCat.VecG.Ribbon

/-!
# The twist of a graded vector space with self-braiding `-𝟙`

On a graded vector space `X` of `Vec_G^(ω,c)` whose braiding with itself is `-𝟙`, every basis
vector has a degree `g` with `c g g = -1`, so the twist `c g g` is `-𝟙` on `X`
(`TensorCat.VecG.twist_hom_app_eq_neg_id`).
-/

universe u v

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory groupCohomology groupCohomology.mulAbelianCocycles₃

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- On a graded vector space whose braiding with itself is `-𝟙`, the twist `c g g` is `-𝟙`. -/
theorem twist_hom_app_eq_neg_id (X : VecG k (toCocycle ζ))
    (hβ : (β_ X X).hom = -𝟙 (X ⊗ X)) : (twist ζ).hom.app X = -𝟙 X := by
  refine hom_ext fun (i j : X.ι) => ?_
  change mat ((twist ζ).hom.app X) i j = -mat (𝟙 X) i j
  rw [mat_twist_hom_app]
  by_cases hij : i = j
  · subst hij
    have h1 := mat_braiding_hom_swap X X i i
    rw [hβ, mat_neg_apply, mat_id_apply_self] at h1
    rw [if_pos rfl, ← h1]
    exact congrArg Neg.neg (mat_id_apply_self X i).symm
  · rw [if_neg hij]
    exact (neg_eq_zero.2 (mat_id_apply_ne X hij)).symm

end VecG

end TensorCat
