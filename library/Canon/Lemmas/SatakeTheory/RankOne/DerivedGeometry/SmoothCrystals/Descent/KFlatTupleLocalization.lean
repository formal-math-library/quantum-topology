import Canon.DerivedGeometry.CrystalComparison
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Slots
import Canon.Lemmas.DerivedGeometry.FamilyTupleLocalization
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.KFlatFamily.Family

/-!
# Families localise tuples of K-flat complexes if they localise K-flat complexes

The quasi-isomorphisms of tuples over identities are the tuples of quasi-isomorphisms, and the
tuples on a scheme over `{*, 1, …, n}` are the `n`-th power of the K-flat complexes.  So the
functor of a family of categories of tuples on a scheme is a localisation at the quasi-isomorphisms
as soon as it is one on tuples of length one.

## Main results

* `AlgebraicGeometry.Scheme.KFlatTuple.verticalPart_quasiIso`;
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry InfinityCat.RelativeLocalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.KFlatTuple

open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.KFlatTuple

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

instance respectsIso_quasiIso : (quasiIso P).RespectsIso :=
  MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun f g e hf => by
    obtain ⟨X, n, K, L, φ, hφ, ⟨i⟩⟩ := hf
    exact ⟨X, n, K, L, φ, hφ, ⟨e.symm ≪≫ i⟩⟩

/-- A quasi-isomorphism in the fibres projects to an isomorphism. -/
theorem isIso_map_proj_of_quasiIso {A B : KFlatTuple P} {f : A ⟶ B} (hf : quasiIso P f) :
    IsIso ((proj.{u} (P := P)).map f) := by
  obtain ⟨X, n, K, L, φ, -, ⟨i⟩⟩ := hf
  have h₁ : IsIso ((proj.{u} (P := P)).map (ofHoms φ)) :=
    inferInstanceAs (IsIso (𝟙 ((proj.{u} (P := P)).obj ⟨X, n, K⟩)))
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    ((proj.{u} (P := P)).mapArrow.mapIso i)).2 h₁

/-- The quasi-isomorphisms over identities are the tuples of quasi-isomorphisms. -/
theorem verticalPart_quasiIso :
    DerivedGeometry.verticalPart (proj.{u} (P := P)) (quasiIso P) = verticalQuasiIso P := by
  ext A B f
  refine ⟨fun ⟨hv, hq⟩ => ?_,
    fun h => ⟨isHomLift_of_verticalQuasiIso h, quasiIso_of_verticalQuasiIso h⟩⟩
  obtain ⟨X, n, K, L, φ, hφ, ⟨i⟩⟩ := hq
  let p := proj.{u} (P := P)
  have hb : p.obj B = p.obj A := IsHomLift.codomain_eq p (𝟙 (p.obj A)) f
  have : IsIso i.inv.left := ((Arrow.leftFunc).mapIso i).symm.isIso_hom
  have : IsIso i.inv.right := ((Arrow.rightFunc).mapIso i).symm.isIso_hom
  have hsq : i.inv.left ≫ f = ofHoms φ ≫ i.inv.right := Arrow.w i.inv
  have hw : p.map (ofHoms φ) = 𝟙 (p.obj ⟨X, n, K⟩) := rfl
  have hlift : p.IsHomLift (p.map i.inv.left) i.inv.right := by
    refine IsHomLift.of_fac' _ _ _ rfl hb ?_
    have e := congrArg (fun t => p.map t) hsq
    have hv' := IsHomLift.fac' p (𝟙 (p.obj A)) f
    simp only [Functor.map_comp, hw, hv'] at e
    simp only [Category.id_comp, eqToHom_refl] at e ⊢
    exact (Eq.trans e (Category.id_comp _)).symm
  exact isStableVertical_verticalQuasiIso.transport (p.map i.inv.left) i.inv.left i.inv.right
    (ofHoms φ) f inferInstance
    (DerivedGeometry.isStronglyCocartesian_of_isHomLift_of_self inferInstance hlift) hv hsq
    (verticalQuasiIso.of_quasiIso X n K L φ hφ)

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.KFlatTuple
