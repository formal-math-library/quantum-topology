import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.PlaneSeparation
import Canon.Published3.Surface.QuadraticRefinement

/-!
# The quadratic refinement with prescribed values

`StableMappingClass.TorelliAbelianisation.familyQuadratic` writes the quadratic refinement of an
alternating form modulo two in the coordinates of a symplectic family. It is the official one.

## Main results

* `Published3.Links.QuadraticRefinement.familyQuadratic_eq`
-/

namespace Published3.Links.QuadraticRefinement

open StableMappingClass.TorelliAbelianisation

/-- **The quadratic refinement.** For an alternating form the function of the proof is the official
quadratic refinement, with the same prescribed values, of the form modulo two. -/
theorem familyQuadratic_eq {ι H : Type*} [Fintype ι] [AddCommGroup H]
    {ω : LinearMap.BilinForm ℤ H} (hω : ω.IsAlt) (e f : ι → H) (s : ι ⊕ ι → ZMod 2) :
    familyQuadratic ω e f s =
      quadraticRefinement (ω.compr₂ (Int.castAddHom (ZMod 2)).toIntLinearMap) e f
        (fun i => s (.inl i)) (fun i => s (.inr i)) := by
  funext x
  have h (i : ι) : (ω x (e i) : ZMod 2) = ω (e i) x := by
    rw [← hω.neg_eq x (e i), Int.cast_neg, ZMod.neg_eq_self_mod_two]
  simp [familyQuadratic, quadraticRefinement, h]

end Published3.Links.QuadraticRefinement
