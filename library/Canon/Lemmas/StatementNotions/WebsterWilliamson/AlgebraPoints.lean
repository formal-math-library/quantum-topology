import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.UnitCoordinates
import Canon.StatementNotions.WebsterWilliamson.BraidStack
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Functors of points of affine schemes

## Main results

* `WebsterWilliamson.isoAlgSpec`: the functor that an algebra corepresents is the functor of points
  of its spectrum.
* `WebsterWilliamson.nonempty_corepresentableBy_splitTorus`: an algebra corepresents a split torus.
-/

open AlgebraicGeometry CategoryTheory Opposite

namespace WebsterWilliamson

/-- A functor with a universal element is corepresentable. -/
noncomputable def corepresentableByOfExistsUnique {C : Type*} [Category C] {F : C ⥤ Type*} {X : C}
    (x : F.obj X) (hx : ∀ Y (y : F.obj Y), ∃! f : X ⟶ Y, F.map f x = y) :
    F.CorepresentableBy X where
  homEquiv {Y} := .ofBijective (fun f ↦ F.map f x)
    ⟨fun _ _ h ↦ (hx Y _).unique h rfl, fun y ↦ (hx Y y).exists⟩
  homEquiv_comp _ _ := congr($(F.map_comp _ _) x)

variable {k : Type} [Field k]

/-- The functor that an algebra corepresents is the functor of points of its spectrum. -/
noncomputable def isoAlgSpec
    {P : CommAlgCat.{0} k ⥤ Type} {A : CommAlgCat.{0} k} (h : P.CorepresentableBy A) :
    P ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj ((algSpec (.of k)).obj (op A)) :=
  h.toIso.symm ≪≫ NatIso.ofComponents
    (fun B ↦ Equiv.toIso ((opEquiv (op B) (op A)).symm.trans
      (algSpec.fullyFaithful (R := .of k)).homEquiv))
    (fun f ↦ by ext g; exact (algSpec _).map_comp _ _)

section

variable (A : CommAlgCat.{0} k)

instance isAffine_algSpec : IsAffine ((algSpec (.of k)).obj (op A)).left :=
  inferInstanceAs (IsAffine (Spec _))

instance quasiCompact_algSpec : QuasiCompact ((algSpec (.of k)).obj (op A)).hom :=
  inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k A))))

instance isSeparated_algSpec : IsSeparated ((algSpec (.of k)).obj (op A)).hom :=
  inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k A))))

instance locallyOfFiniteType_algSpec [Algebra.FiniteType k A] :
    LocallyOfFiniteType ((algSpec (.of k)).obj (op A)).hom :=
  locallyOfFiniteType_specOverSpec (R := .of k) (A := .of A)

instance smooth_algSpec [Algebra.Smooth k A] : Smooth ((algSpec (.of k)).obj (op A)).hom :=
  HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 ‹_›)

end

/-- A split torus is an affine algebraic group. -/
theorem nonempty_corepresentableBy_splitTorus (κ : Type) [Fintype κ] :
    Nonempty ((splitTorus k κ ⋙ forget GrpCat).CorepresentableBy
      (.of k (UnitCoordinates k (Finset.univ : Finset κ)))) := by
  have h (i : κ) := UnitCoordinates.isUnit_coordinate k _ (Finset.mem_univ i)
  refine ⟨corepresentableByOfExistsUnique
    (fun i ↦ (h i).unit : κ → (UnitCoordinates k Finset.univ)ˣ) fun B (y : κ → Bˣ) ↦ ?_⟩
  obtain ⟨f, h₁, h₂⟩ := UnitCoordinates.exists_ringHom (U := Finset.univ) (algebraMap k B)
    (v := fun i ↦ (y i : B)) fun i _ ↦ (y i).isUnit
  refine ⟨CommAlgCat.ofHom ⟨f, h₁⟩, funext fun i ↦ Units.ext (h₂ i), fun g hg ↦ ?_⟩
  refine CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective (UnitCoordinates.ringHom_ext
    (fun c ↦ (g.hom.commutes c).trans (h₁ c).symm) fun i ↦ ?_))
  exact congr(($hg i).1).trans (h₂ i).symm

end WebsterWilliamson
