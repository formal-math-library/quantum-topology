import Canon.Lemmas.MainEquivalence.Centre.DeterminantLine
import Canon.Lemmas.MainEquivalence.Centre.LineCharacter
import Canon.Lemmas.MainEquivalence.LeviTwist.SectionsLine

/-!
# Scalars of central points on lines of sections

The points of a central subgroup of an affine group are automorphisms of all bundles, so they act on
the lines of sections of line bundles on the stack of bundles by scalars. At the inverse images of a
fixed bundle the scalars are the values of a character. On the determinants of cohomology of the
bundles associated with a representation, a point that acts trivially on the representation has the
scalar one.

## Main definitions

* `SatakeTheory.MainEquivalence.ActsBy`: a central point acts by a given scalar.

## Main results

* `SatakeTheory.MainEquivalence.exists_actsBy`: the character of a fixed bundle.
* `SatakeTheory.MainEquivalence.ActsBy.eq_one`: points that act trivially on the representation.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement MainEquivalence.LeviTwist
open FurtherNotions.BunCentre (constant IsCentral centralMap twistedBundleComparison_centralMap)
open scoped MonObj

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {V : FDComod.{u, u} k H}
  {X F : Over (Spec (CommRingCat.of k))} {M : X.left.Modules}

/-- Central points that act trivially on a representation act trivially on the determinants of
cohomology of its associated bundles. -/
theorem FurtherNotions.BunCentre.IsCentral.map_normalisedDet {g : WithConv (H →ₐ[k] k)}
    (hg : IsCentral H g) (hV : pointOp V g = LinearMap.id)
    (P : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) :
    (Bun.normalisedDet V M).map (centralMap hg P) = (Bun.normalisedDet V M).map (𝟙 P) := by
  have h := twistedBundleComparison_centralMap hg (c := 1) (by rw [hV, one_smul]) P
    (Bun.perfectTwist M)
  rw [map_one, Scheme.Modules.scale_one, Category.comp_id] at h
  have h : (Bun.detCohomologyModule V M).map (centralMap hg P) =
      (Bun.detCohomologyModule V M).map (𝟙 P) :=
    congrArg (fun t => detBaseChange _ _ ≫ detCohomologyHom t) h
  exact congrArg (fun t => Scheme.Modules.tensorPullback _ _ _ ≫ Scheme.Modules.tensorMap t _) h

namespace SatakeTheory.MainEquivalence

variable {j : F ⟶ hopfGroup k H} (hj : IsCentralPoint j)
  {D : StackModule (Bun.toBase (C := X) (G := hopfGroup k H))} (lD : D.IsLineBundle)

/-- A point of a central subgroup acts on a line of sections at a bundle by the scalar `c`. -/
def ActsBy (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F) (a : BunPoint X (hopfGroup k H)) (c : k) :
    Prop :=
  ∀ y : (sectionsLine lD).module a, (sectionsLine lD).map (centralHom hj z a) y =
    algebraMap k ((bunStack X (hopfGroup k H)).p.obj a) c • y

variable {hj lD} {z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F} {a : BunPoint X (hopfGroup k H)}
  {c : k}

/-- On the square of a line bundle a central point acts by the square of the scalar. -/
theorem ActsBy.tensor (h : ActsBy hj lD z a c) : ActsBy hj (lD.tensor lD) z a (c * c) := fun y =>
  ((sectionsTensorIso lD lD).symm.map_eq_smul (StackLine.tensor_map_eq_smul h h) y).trans
    (congrArg (· • y) (map_mul _ c c).symm)

variable (hj lD) in
/-- **The points of a central subgroup act by a character** at the inverse images of a bundle. -/
theorem exists_actsBy [GrpObj F] [IsMonHom j] (ξ : SchemeTorsor (hopfGroup k H) X) :
    ∃ r : (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F) →* kˣ, ∀ (A : CommAlgCat.{u} k) z,
      ActsBy hj lD z ⟨A, ξ.pullback (fst X _)⟩ (r z) := by
  let b (A : CommAlgCat.{u} k) : (bunStack X (hopfGroup k H)).obj := ⟨A, ξ.pullback (fst X _)⟩
  obtain ⟨r, hr⟩ := (sectionsLine lD).exists_character (bunCentre hj)
    (a₀ := b (CommAlgCat.of k k)) Function.bijective_id
  let m (A : CommAlgCat.{u} k) : b (CommAlgCat.of k k) ⟶ b A :=
    ⟨CommAlgCat.ofHom (Algebra.ofId k A), pullbackFstMap ξ _⟩
  exact ⟨r, fun A z y => hr (m A) z y⟩

/-- Points that act trivially on a representation have the scalar one on the determinants of
cohomology of its associated bundles. -/
theorem ActsBy.eq_one [Nontrivial a.algebra] {h : (Bun.normalisedDet V M).IsLineBundle}
    (hc : ActsBy hj h z a c) (hV : ∀ g : WithConv (H →ₐ[k] k),
      (∀ T, constant g T = toUnit T ≫ z ≫ j) → pointOp V g = LinearMap.id) : c = 1 := by
  obtain ⟨g, hg, hz⟩ := exists_isCentral (H := H) hj z
  let D := Bun.normalisedDet V M
  have h₁ (y : (sectionsLine h).module a) : (sectionsLine h).map (centralHom hj z a) y = y := by
    refine (congrArg (fun t => (D.map t).app ⊤ (Scheme.Modules.pullbackSec (Bun.toBase.map t).left
      (D.obj (bunFamily a)) ⊤ y)) (bunFamilyMap_centralHom hj z hg hz a)).trans ?_
    refine Eq.trans ?_ (h.map_pullbackSec_id (𝟙 (bunFamily a)) rfl y)
    exact congrArg (fun l => l.app ⊤ (Scheme.Modules.pullbackSec (𝟙 _) (D.obj (bunFamily a)) ⊤ y))
      (hg.map_normalisedDet (hV g hz) (bunFamily a))
  exact (algebraMap k a.algebra).injective (((sectionsLine h).eq_one_of_smul_eq fun y =>
    (hc y).symm.trans (h₁ y)).trans (map_one _).symm)

end SatakeTheory.MainEquivalence

end
