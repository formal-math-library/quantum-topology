import Canon.ClassicalLanglands.BunStack
import Canon.ClassicalLanglands.Picard.Maps
import Canon.ClassicalLanglands.TrivialisedTorsor
import Canon.LanglandsStatement.Hecke.Projections

/-!
# Torsors at moving points of the curve

A torsor on `X × X` with a section off the diagonal gives at every family `x` of points of `X` a
torsor on the curve over the parameters with a section off the graph of `x`, strictly functorial in
the parameters.

## Main definitions

* `AlgebraicGeometry.TrivialisedTorsor.atPoint`: the torsor at a family of points.
* `AlgebraicGeometry.TrivialisedTorsor.atPointMap`: its functoriality.
* `AlgebraicGeometry.TrivialisedTorsor.atPointSection`: the section off the graph.
* `AlgebraicGeometry.TrivialisedTorsor.pointFunctor`: the morphism from the curve to bundles.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open ClassicalLanglands DerivedGeometry LanglandsStatement

namespace AlgebraicGeometry.TrivialisedTorsor

open SchemeTorsor (MapOver)

section Scheme

variable {B : Scheme.{u}} {X G S S' S'' : Over B} [GrpObj G]

/-- Torsors on `X × X` with a section off the diagonal. -/
abbrev OffDiagonal (X G : Over B) [GrpObj G] : Type (u + 1) :=
  TrivialisedTorsor G (graphsComplementι fun _ : PUnit.{u + 1} => 𝟙 X)

variable (D : OffDiagonal X G)

/-- **The torsor at a family of points.** -/
abbrev atPoint (x : S ⟶ X) : SchemeTorsor G (X ⊗ S) :=
  D.torsor.pullback (X ◁ x)

/-- The map of the torsors at two families of points over a map of parameters. -/
def atPointMap (a : S' ⟶ S) {x : S ⟶ X} {x' : S' ⟶ X} (h : x' = a ≫ x) :
    MapOver (X ◁ a) (D.atPoint x') (D.atPoint x) :=
  (MapOver.ofPullback D.torsor (X ◁ x)).lift (.ofPullback D.torsor (X ◁ x')) (X ◁ a)
    (by rw [h, MonoidalCategory.whiskerLeft_comp])

/-- The map of the torsors lies over the torsor on `X × X`. -/
@[reassoc]
theorem atPointMap_hom_fst (a : S' ⟶ S) {x : S ⟶ X} {x' : S' ⟶ X} (h : x' = a ≫ x) :
    (D.atPointMap a h).hom ≫ D.torsor.pullbackFst (X ◁ x) = D.torsor.pullbackFst (X ◁ x') :=
  MapOver.lift_hom_fst _ _ _ _

/-- The map over an identity is the identity. -/
theorem atPointMap_id {a : S ⟶ S} {x : S ⟶ X} (h : x = a ≫ x) (ha : a = 𝟙 S)
    (hf : X ◁ a = 𝟙 (X ⊗ S)) : D.atPointMap a h = .idMap (D.atPoint x) hf := by
  subst ha
  refine MapOver.hom_ext_of_comp (MapOver.ofPullback D.torsor (X ◁ x)) ?_
  exact (D.atPointMap_hom_fst _ h).trans (Category.id_comp _).symm

/-- The map over a composite is the composite. -/
theorem atPointMap_comp (a : S' ⟶ S) (b : S'' ⟶ S') {c : S'' ⟶ S} {x : S ⟶ X} {x' : S' ⟶ X}
    {x'' : S'' ⟶ X} (h : x' = a ≫ x) (h' : x'' = b ≫ x') (h'' : x'' = c ≫ x)
    (w : (X ◁ b) ≫ X ◁ a = X ◁ c) :
    D.atPointMap c h'' = (D.atPointMap b h').compOver (D.atPointMap a h) w := by
  refine MapOver.hom_ext_of_comp (MapOver.ofPullback D.torsor (X ◁ x)) ?_
  refine (D.atPointMap_hom_fst c h'').trans (Eq.symm ?_)
  change ((D.atPointMap b h').hom ≫ (D.atPointMap a h).hom) ≫ D.torsor.pullbackFst (X ◁ x) = _
  rw [Category.assoc, atPointMap_hom_fst, atPointMap_hom_fst]

variable [IsSeparated X.hom]

/-- **The section off the graph.** -/
def atPointSection (x : PUnit.{u + 1} → (S ⟶ X)) : graphsComplement x ⟶ (D.atPoint (x ⟨⟩)).tot :=
  (D.pullback (X ◁ x ⟨⟩) (graphsComplementMap (x ⟨⟩) (fun _ => 𝟙 X) x fun _ => by simp)
    (graphsComplementMap_ι _ _ _ _)).triv

/-- The section lies over the complement of the graph. -/
theorem atPointSection_proj (x : PUnit.{u + 1} → (S ⟶ X)) :
    D.atPointSection x ≫ (D.atPoint (x ⟨⟩)).proj = graphsComplementι x :=
  TrivialisedTorsor.triv_proj _

/-- The section is the given one on `X × X`. -/
theorem atPointSection_fst (x : PUnit.{u + 1} → (S ⟶ X)) :
    D.atPointSection x ≫ D.torsor.pullbackFst (X ◁ x ⟨⟩) =
      graphsComplementMap (x ⟨⟩) (fun _ => 𝟙 X) x (fun _ => by simp) ≫ D.triv :=
  D.pullback_triv_fst _ _ _

/-- The sections are functorial in the parameters. -/
theorem atPointSection_map (a : S' ⟶ S) (x : PUnit.{u + 1} → (S ⟶ X))
    (x' : PUnit.{u + 1} → (S' ⟶ X)) (h : ∀ i, x' i = a ≫ x i) :
    D.atPointSection x' ≫ (D.atPointMap a (h ⟨⟩)).hom =
      graphsComplementMap a x x' h ≫ D.atPointSection x := by
  apply (D.torsor.isPullback_pullbackFst (X ◁ x ⟨⟩)).hom_ext
  · rw [Category.assoc, atPointMap_hom_fst, atPointSection_fst, Category.assoc,
      atPointSection_fst, ← Category.assoc]
    refine congrArg (· ≫ D.triv) (graphsComplement.hom_ext ?_)
    rw [graphsComplementMap_ι, Category.assoc, graphsComplementMap_ι, graphsComplementMap_ι_assoc,
      h, MonoidalCategory.whiskerLeft_comp]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (D.atPointMap a (h ⟨⟩)).isPullback.w).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ X ◁ a) (D.atPointSection_proj x')).trans ?_)))
    exact (graphsComplementMap_ι a x x' h).symm.trans ((congrArg (_ ≫ ·)
      (D.atPointSection_proj x).symm).trans (Category.assoc _ _ _).symm)

end Scheme

section Stack

variable {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G] (D : OffDiagonal X G)

/-- **The morphism from the curve to bundles** given by a torsor on `X × X`. -/
def pointFunctor : (schemePrestack X).toBasedCategory ⥤ᵇ (bunStack X G).toBasedCategory where
  obj y := ⟨y.1, D.atPoint y.2⟩
  map {y z} f := ⟨f.1, D.atPointMap _ f.2.symm⟩
  map_id y := BunPoint.Hom.ext rfl (congrArg MapOver.hom
    (D.atPointMap_id (𝟙 y : y ⟶ y).2.symm (by
      change (algSpec k).map (𝟙 y.1).op = 𝟙 _
      simp) (by
      change X ◁ (algSpec k).map (𝟙 y.1).op = 𝟙 _
      simp)))
  map_comp {x y z} f g := BunPoint.Hom.ext rfl (congrArg MapOver.hom
    (D.atPointMap_comp _ _ f.2.symm g.2.symm (f ≫ g).2.symm (by
      change _ = X ◁ (algSpec k).map (f.1 ≫ g.1).op
      simp)))
  w := rfl

end Stack

end AlgebraicGeometry.TrivialisedTorsor

end
