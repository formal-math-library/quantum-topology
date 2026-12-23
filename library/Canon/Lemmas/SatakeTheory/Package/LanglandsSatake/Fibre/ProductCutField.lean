import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.SatakeTheory.Package.DerivedGeometry.SmoothCrystals.InverseImageTensor.CoordinateFields
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.RationalSliceZeros
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Kunneth.ProductChart

/-!
# A vector field along the coordinate of a line factor

On a product with a factor having one coordinate `t` the coordinates of the other factor and `t`
are coordinates, so near every point a vector field takes the value one on the pullback of `t`.
This is the derivative needed at the cut by the pullback of a coordinate of the parameters.

## Main results

* `LanglandsSatake.exists_vectorField_apply_eq_one_snd`
* `LanglandsSatake.exists_vectorField_apply_parameterFunction`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  SatakePackage.DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k]

/-- On a product with a factor with a coordinate `t` some vector field near each point takes the
value one on the pullback of `t`. -/
theorem exists_vectorField_apply_eq_one_snd {X Y P : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Y.hom] {p : P ⟶ X} {q : P ⟶ Y}
    (H : IsPullback p.left q.left X.hom Y.hom) (hY : IsAffineOpen (⊤ : Y.left.Opens))
    (e : CoordinateSystem k Γ(Y.left, ⊤) (Fin 1)) (x : P.left) :
    ∃ (T : P.left.Opens) (v : differentialOperatorsOn P T), x ∈ T ∧ IsVectorField v ∧
      v.1 ⟨T, le_rfl⟩ (restrictSections P (le_top : T ≤ ⊤) (q.left.appTop (e.coord 0))) = 1 := by
  obtain ⟨U, -, hx, hU, m, ⟨c⟩⟩ :=
    exists_coordinates_le X (W := ⊤) (show p.left x ∈ (⊤ : X.left.Opens) from trivial)
  obtain ⟨c', hc'⟩ := exists_prodCoordinates H hU hY c e
  have hT := isAffineOpen_prodOpen H hU hY
  refine ⟨prodOpen p q U ⊤, coordinateField hT c' (Fin.natAdd m 0), ⟨hx, trivial⟩,
    isVectorField_coordinateField hT c' _, ?_⟩
  have h : restrictSections P (le_top : prodOpen p q U ⊤ ≤ ⊤) (q.left.appTop (e.coord 0)) =
      c'.coord (Fin.natAdd m 0) := by
    rw [hc', Fin.append_right, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact restrict_pullbackSections q (le_refl (q.left ⁻¹ᵁ ⊤)) inf_le_right _
  rw [h, coordinateField_apply, CoordinateSystem.deriv_coord, if_pos rfl]

variable {R : Type u} [CommRing R] [Algebra k R]

variable (k R) in
/-- An algebra is the functions on its spectrum. -/
def baseSectionsEquiv : R ≃ₐ[k] Γ((baseOver k R).left, ⊤) :=
  .ofRingEquiv (f := (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv)
    fun a => by
      refine (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k R))) a).trans ?_
      exact (restrictSections_self (baseOver k R) _ _).symm

/-- On a product with the spectrum of an algebra with a coordinate `t` some vector field near each
point takes the value one on the pullback of `t`. -/
theorem exists_vectorField_apply_parameterFunction [Algebra.Smooth k R]
    (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    (e : MvPolynomial (Fin 1) k ≃ₐ[k] R) (x : (X ⨯ baseOver k R).left) :
    ∃ (T : (X ⨯ baseOver k R).left.Opens) (v : differentialOperatorsOn (X ⨯ baseOver k R) T),
      x ∈ T ∧ IsVectorField v ∧ v.1 ⟨T, le_rfl⟩ (restrictSections (X ⨯ baseOver k R)
        (le_top : T ≤ ⊤) (parameterFunction X (e (MvPolynomial.X 0)))) = 1 := by
  have : Smooth (baseOver k R).hom :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.2 ‹_›)
  exact exists_vectorField_apply_eq_one_snd
    (isPullback_prod_left X (baseOver k R)) (isAffineOpen_top (Spec (CommRingCat.of R)))
    (.ofMvPolynomial (e.trans (baseSectionsEquiv k R))) x

end SatakePackage.LanglandsSatake

end
