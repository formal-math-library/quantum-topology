import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.ColourForms
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.PolynomialCoordinates
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.Restriction

/-!
# Linear coordinates of quotients of affine spaces

Let a group act on an affine space such that the coordinates are a basis of a representation `V`,
and let `N` be the sheaf of `V` on the classifying stack.  Over the trivial torsor the quotient
stack is the affine space and `N` is a sum of copies of the structure sheaf.  The coordinates are
the values on its summands of a map from the pullback of `N` to the structure sheaf of the quotient
stack.

## Main results

* `MainEquivalence.IsAffineQuotient.hasCoordinates_fst`: the fibre over the trivial torsor.
* `MainEquivalence.IsAffineQuotient.exists_coordinates_of_factors`,
  `MainEquivalence.IsAffineQuotient.exists_coordinates`: the linear coordinates.
-/

universe u

open CategoryTheory Limits MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.DerivedFoundations
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {B Z : Prestack k} {η₀ : classifyingPoints k H ⟶ B.obj} {J : Type}
  {c : AffineCoaction k H (MvPolynomial J k)}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ B}

/-- **The fibre of the quotient of an affine space** over the trivial torsor has the coordinates of
the affine space. -/
theorem IsAffineQuotient.hasCoordinates_fst (hη : IsClassifyingStack k H η₀)
    (h : IsAffineQuotient η₀ c ζ f) (χ : MvPolynomial J k ≃ₐ[k] End (CoarseFunctor.unitObject
      (strictPullback (trivialTorsorMap η₀) f h.leftFibrations_points))) :
    HasCoordinates
      (colourPullback (strictPullback.fst (trivialTorsorMap η₀) f h.leftFibrations_points)) fun j =>
        colourFunction (isCoCartesianFamily_moduleFamilyProj k) _ (χ (MvPolynomial.X j)) := by
  have hg : SSet.leftFibrations (Hom.points
      (strictPullback.fst (trivialTorsorMap η₀) f h.leftFibrations_points)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (strictPullback.isPullback_points _ f h.leftFibrations_points).flip h.leftFibrations_points
  obtain ⟨S, adj, -⟩ := exists_affineProjection (isCoCartesianFamily_moduleFamilyProj k) _ hg
    ((h.isAffineMorphism hη).of_isPullback_over h.leftFibrations_points B.property
      (by rw [Hom.points_proj]; exact (pointSlice B _).property)
      (strictPullback.isPullback_points _ f h.leftFibrations_points).flip)
  obtain ⟨y, hy, hyk⟩ := exists_isOverResolution_field η₀
  obtain ⟨s, hs⟩ := exists_isResolvedLift
    (D := nerveMap (TrivialTorsors.toBase k H)) (x := η₀.left) (Over.w η₀)
  obtain ⟨σ, hσ, -, x, -, -, hx, -, hax, -⟩ := h.exists_torsorSquare hη hs
  exact hasCoordinates_of_algEquiv adj hy hyk hx
    (isOverResolution_of_map _ hax (isOverResolution_of_resolved hσ.1 _)) χ

variable [Finite J] {V : Comod.{u, u, u} k H} {w : V ⟶ functionComodule c}
  {e : Module.Basis J k V.carrier} {N : sheafColours B}

/-- **Linear coordinates of the quotient of an affine space**, over the trivial torsor, if all maps
of the linear functions to the functions are linear. -/
theorem IsAffineQuotient.exists_coordinates_of_factors (hη : IsClassifyingStack k H η₀)
    (h : IsAffineQuotient η₀ c ζ f) (he : ∀ j, w.1 (e j) = MvPolynomial.X j)
    (hw : ∀ w' : V ⟶ functionComodule c, ∃ s : V ⟶ V, s ≫ w = w')
    (hN : IsRepresentationClass η₀ (inDegreeZero V) (toSkeleton N)) :
    let p := pointSlice.toBase B (η₀.left.app _ (trivialTorsor k H))
    let g := strictPullback.fst p f h.leftFibrations_points
    ∃ (α : (colourPullback f).obj N ⟶ 𝟙_ _) (u : J → (𝟙_ _ ⟶ (colourPullback p).obj N)),
      Nonempty (IsColimit (Cofan.mk _ u)) ∧ HasCoordinates (colourPullback g) fun j =>
        (ε (colourPullback g) ≫ (colourPullback g).map (u j) ≫
          restrictFunctions (strictPullback.condition p f h.leftFibrations_points).symm α) := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨x, hx⟩ := exists_sheafClass_eq (toSkeleton N)
  rw [← hx] at hN
  obtain ⟨i⟩ : Nonempty ((toColours hm B).obj (hoObj x) ≅ N) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hx
  have hφ : Function.Injective w.1 := LinearMap.injective_of_linearIndependent e.span_eq
    ((congrArg (fun v : J → MvPolynomial J k => LinearIndependent k v) (funext he)).mpr
      (MvPolynomial.linearIndependent_X J k))
  have := Module.Finite.of_basis e
  obtain ⟨α, t, χ, hχ⟩ := h.exists_linearSections hη hN hφ hw
  refine ⟨sectionForm i f α, fun j => sectionVector hm i (trivialTorsorMap η₀) (t (e j)),
    nonempty_isColimit_sections hN i t e, ?_⟩
  refine (congrArg (HasCoordinates _) (funext fun j => ?_)).mp (h.hasCoordinates_fst hη χ.symm)
  rw [← he, ← hχ, AlgEquiv.symm_apply_apply]
  exact (map_sectionVector_comp_sectionForm i _ α (t (e j)) _).symm

/-- **Linear coordinates of the quotient of an affine space**, over the trivial torsor. -/
theorem IsAffineQuotient.exists_coordinates (hη : IsClassifyingStack k H η₀)
    (h : IsAffineQuotient η₀ c ζ f) (he : ∀ j, w.1 (e j) = MvPolynomial.X j)
    (hw : ∀ w' : V ⟶ functionComodule c, ∃ a : k, w' = a • w)
    (hN : IsRepresentationClass η₀ (inDegreeZero V) (toSkeleton N)) :
    let p := pointSlice.toBase B (η₀.left.app _ (trivialTorsor k H))
    let g := strictPullback.fst p f h.leftFibrations_points
    ∃ (α : (colourPullback f).obj N ⟶ 𝟙_ _) (u : J → (𝟙_ _ ⟶ (colourPullback p).obj N)),
      Nonempty (IsColimit (Cofan.mk _ u)) ∧ HasCoordinates (colourPullback g) fun j =>
        (ε (colourPullback g) ≫ (colourPullback g).map (u j) ≫
          restrictFunctions (strictPullback.condition p f h.leftFibrations_points).symm α) :=
  h.exists_coordinates_of_factors hη he (fun w' => (hw w').elim fun a ha =>
    ⟨a • 𝟙 V, ha ▸ Comod.hom_ext (LinearMap.ext fun n => map_smul w.1 a n)⟩) hN

end MainEquivalence
