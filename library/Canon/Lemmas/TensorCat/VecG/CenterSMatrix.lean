import Canon.Lemmas.TensorCat.VecG.CenterLift
import Canon.Lemmas.TensorCat.VecG.ToricModular
import Canon.Lemmas.TensorCat.RankFiniteness.Braidings
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# The S-pairing of the lines in the centre of vector spaces graded by an abelian group

For a commutative group `G`, a pair of an element `g` and a character `χ` gives a line in the
Drinfeld centre of the `G`-graded vector spaces: the space of degree `g`, exchanged with a
space of degree `u` by the factor `χ u`. The double braiding of the lines of `(g, χ)` and
`(g', χ')` is the factor `χ g' * χ' g`, and this is their S-pairing for the twist of the
pivotal structure of the centre. Over the complex numbers and for finite `G` the lines are
simple.

## Main statements

* `TensorCat.VecG.centerLine_braiding_sq`: the double braiding of two lines.
* `TensorCat.VecG.sPairing_centerLine`: their S-pairing.
* `TensorCat.VecG.simple_centerLine`: the lines are simple.
-/

open CategoryTheory MonoidalCategory groupCohomology
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe u v

namespace TensorCat

namespace VecG

noncomputable section

variable {k : Type u} [Field k] {G : Type v} [CommGroup G]

/-- The projection of pairs of an element and a character to the element, between the trivial
cocycles. -/
def centerLineHom : CocycleHom (1 : mulCocycles₃ (G × (G →* kˣ)) kˣ) (1 : mulCocycles₃ G kˣ) :=
  CocycleHom.ofTrivial (MonoidHom.fst G (G →* kˣ)) fun _ _ _ => rfl

/-- The pairing of a pair of an element and a character with an element: the value of the
character. -/
def centerLinePairing : (G × (G →* kˣ)) →* G →* kˣ :=
  MonoidHom.snd G (G →* kˣ)

/-- The line of the Drinfeld centre given by an element and a character. -/
def centerLine (p : G × (G →* kˣ)) : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)) :=
  liftObj centerLineHom centerLinePairing
    (single k (1 : mulCocycles₃ (G × (G →* kˣ)) kˣ) p)

/-- The double braiding of two lines is the product of the two values of the characters. -/
theorem centerLine_braiding_sq (p q : G × (G →* kˣ)) :
    (β_ (centerLine p) (centerLine q)).hom ≫ (β_ (centerLine q) (centerLine p)).hom =
      ((p.2 q.1 : k) * (q.2 p.1 : k)) • 𝟙 (centerLine p ⊗ centerLine q) := by
  apply DrinfeldCenter.hom_ext
  rw [DrinfeldCenter.forget_map_smul, CategoryTheory.Functor.map_id]
  change (liftBraidingIso centerLineHom centerLinePairing _
      (pushObj (1 : mulCocycles₃ G kˣ) centerLineHom.toMonoidHom
        (single k (1 : mulCocycles₃ (G × (G →* kˣ)) kˣ) q))).hom ≫
    (liftBraidingIso centerLineHom centerLinePairing _
      (pushObj (1 : mulCocycles₃ G kˣ) centerLineHom.toMonoidHom
        (single k (1 : mulCocycles₃ (G × (G →* kˣ)) kˣ) p))).hom = _
  apply hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rw [liftBraidingIso_hom, liftBraidingIso_hom, mono_comp_mono]
  refine (mat_mono_apply _ _ _ _ _).trans ((if_pos rfl).trans ?_)
  refine Eq.trans ?_ (congrArg (fun t : k => ((p.2 q.1 : k) * (q.2 p.1 : k)) * t)
    (mat_id_apply_self _ _).symm)
  exact (mul_one _).symm

/-- The S-pairing of two lines for the twist of the pivotal structure of the centre. -/
theorem sPairing_centerLine (p q : G × (G →* kˣ)) :
    sPairing (pivotalTwist (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)))
        pivotalIso pivotalIso_naturality) (centerLine p) (centerLine q) =
      ((p.2 q.1 : k) * (q.2 p.1 : k)) • 𝟙 (𝟙_ _) :=
  sPairing_pivotalTwist_drinfeldCenter _ _ rfl rfl _ (centerLine_braiding_sq p q)

/-- Over the complex numbers the lines of the centre are simple when the group is finite. -/
theorem simple_centerLine {G : Type v} [CommGroup G] [Finite G] (p : G × (G →* ℂˣ)) :
    Simple (centerLine p) :=
  DrinfeldCenter.simple_of_simple_forget ℂ _ (VecG.single_simple p.1)

end

end VecG

end TensorCat
