/-
The endomorphisms of the algebra of functions on a finite group are the right translations.
-/
import Canon.Lemmas.ComplementaryLemmas.Perverse.FiniteSchemes
import Canon.TensorCat.Gauging.DeEquivariantization

/-!
# The endomorphisms of the algebra of functions on a group

The algebra of functions on a finite group `G` is an algebra of the representations of `G`, with
`G` acting by left translations.  The right translations are endomorphisms of this algebra, and it
has no others.  The same holds for its image in a braided category of which the representations of
`G` are a full subcategory.

## Main results

* `Rep.FinDim.existsUnique_eq_regularAlgebraTranslation`: in the representations of `G`.
* `TensorCat.existsUnique_eq_deEquivTranslation`: in a braided category that contains them.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

universe w v u

namespace Rep.FinDim

variable {k : Type v} [Field k] {G : Type v} [Group G] [Finite G]

/-- Every endomorphism of the algebra of functions on `G` is the right translation by exactly one
element of `G`. -/
theorem existsUnique_eq_regularAlgebraTranslation
    (f : regularAlgebraMon k G ⟶ regularAlgebraMon k G) :
    ∃! g : G, f = regularAlgebraTranslation k G g := by
  classical
  let F : (G → k) →ₗ[k] (G → k) := f.hom.hom.hom.toLinearMap
  have hone : F 1 = 1 := LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap
    (congrArg Rep.Hom.hom (congrArg InducedCategory.Hom.hom f.isMonHom_hom.one_hom))) (1 : k)
  have hmul (a b : G → k) : F (a * b) = F a * F b :=
    LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap
      (congrArg Rep.Hom.hom (congrArg InducedCategory.Hom.hom f.isMonHom_hom.mul_hom)))
        (a ⊗ₜ[k] b)
  have hρ (h : G) (a : G → k) : F (fun x => a (h⁻¹ * x)) = fun x => F a (h⁻¹ * x) :=
    Representation.IntertwiningMap.isIntertwining _ _ f.hom.hom.hom h a
  obtain ⟨g, hg⟩ := ComplementaryLemmas.Perverse.exists_eq_apply
    ((Pi.evalAlgHom k (fun _ : G => k) 1).comp (AlgHom.ofLinearMap F hone hmul))
  have hF (a : G → k) : F a = fun x => a (x * g) := funext fun x => by
    have h := (congrFun (hρ x⁻¹ a) 1).symm.trans (hg _)
    simpa using h
  refine ⟨g, Mon.Hom.ext (InducedCategory.hom_ext (Rep.hom_ext
    (Representation.IntertwiningMap.ext (LinearMap.ext hF)))), fun g' h' => ?_⟩
  have h : F (Pi.single g 1) 1 = (Pi.single g 1 : G → k) (1 * g') :=
    congrFun (LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap
      (congrArg Rep.Hom.hom (congrArg InducedCategory.Hom.hom (congrArg Mon.Hom.hom h'))))
        (Pi.single g 1 : G → k)) 1
  by_contra hne
  have h₁ : (Pi.single g 1 : G → k) (1 * g) = (Pi.single g 1 : G → k) (1 * g') :=
    (congrFun (hF _) 1).symm.trans h
  rw [one_mul, one_mul, Pi.single_eq_same, Pi.single_eq_of_ne hne] at h₁
  exact one_ne_zero h₁

end Rep.FinDim

namespace TensorCat

variable {k : Type v} [Field k] {G : Type v} [Group G] [Finite G] {D : Type u} [Category.{w} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]

/-- **The endomorphisms of the algebra `A` are the right translations**, each by exactly one element
of `G`, if `D` contains the representations of `G` as a full subcategory. -/
theorem existsUnique_eq_deEquivTranslation (ι : Rep.FinDim k G ⥤ D) [ι.Braided] [ι.Full]
    (hι : IsTensorFunctor k ι) (f : deEquivAlgebra ι ⟶ deEquivAlgebra ι) :
    ∃! g : G, f = deEquivTranslation ι g := by
  have := hι.2.2.1
  obtain ⟨f, rfl⟩ := ι.mapMon.map_surjective f
  obtain ⟨g, rfl, hg⟩ := Rep.FinDim.existsUnique_eq_regularAlgebraTranslation f
  exact ⟨g, rfl, fun g' h => hg g' (ι.mapMon.map_injective h)⟩

end TensorCat

end
