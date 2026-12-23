import Canon.Lemmas.LanglandsSpectral.HK.Segal.Density
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.PointTorsor
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.Twist

/-!
# Modifications that are twists

A torsor `D` on `X × X` with a section off the diagonal twists a bundle at a point `x` of the curve,
without changing it off the graph of `x`. A point of the Hecke stack is a twist when its modified
bundle is that twist of the first one, compatibly with the modification. By density this
identification is unique, hence natural in the points of the Hecke stack.

## Main definitions

* `SatakeTheory.Tori.heckeProduct`: the first bundle with the torsor at the point.
* `SatakeTheory.Tori.heckeTwist`: the twist of the first bundle at the point.
* `SatakeTheory.Tori.IsTwist`: the modified bundle is the twist.

## Main results

* `SatakeTheory.Tori.exists_hom_of_isTwist`: the identification is natural.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.TrivialisedTorsor ClassicalLanglands
  DerivedGeometry LanglandsTheory.BunPicard LanglandsStatement
open scoped MonObj

namespace SatakeTheory.Tori

section Functors

variable {k : CommRingCat.{u}} {X G G' : Over (Spec k)} [GrpObj G] [GrpObj G']
  [IsSeparated X.hom] (D : OffDiagonal X G')

/-- The first bundle of a point of the Hecke stack with the torsor at the point of the curve. -/
def heckeProductFunctor : HeckePoint X G PUnit.{u + 1} ⥤ BunPoint X (G ⊗ G') where
  obj A := ⟨A.algebra, A.source.prod (D.atPoint (A.points ⟨⟩))⟩
  map m := ⟨m.map, prodMapOver m.source (D.atPointMap _ (m.points_eq ⟨⟩))⟩
  map_id A := BunPoint.Hom.ext rfl (congrArg MapOver.hom ((congrArg (prodMapOver _)
    (D.atPointMap_id (HeckePoint.Hom.points_eq (𝟙 A) ⟨⟩) (by
      change (algSpec k).map (𝟙 A.algebra).op = 𝟙 _
      simp) (by
      change X ◁ (algSpec k).map (𝟙 A.algebra).op = 𝟙 _
      simp))).trans (prodMapOver_idMap _)))
  map_comp {A B C} m n := BunPoint.Hom.ext rfl (congrArg MapOver.hom ((congrArg (prodMapOver _)
    (D.atPointMap_comp _ _ (m.points_eq ⟨⟩) (n.points_eq ⟨⟩)
      (HeckePoint.Hom.points_eq (m ≫ n) ⟨⟩) (by
        change _ = X ◁ (algSpec k).map (m.map ≫ n.map).op
        simp))).trans (prodMapOver_compOver _ _ _ _ _)))

/-- **The first bundle with the torsor at the point**, as a morphism of stacks. -/
def heckeProduct :
    (heckeStack X G PUnit.{u + 1}).toBasedCategory ⥤ᵇ (bunStack X (G ⊗ G')).toBasedCategory where
  toFunctor := heckeProductFunctor D
  w := rfl

variable (ρ : G ⊗ G' ⟶ G) [IsMonHom ρ] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

/-- **The twist of the first bundle at the point.** -/
def heckeTwist :
    (heckeStack X G PUnit.{u + 1}).toBasedCategory ⥤ᵇ (bunStack X G).toBasedCategory :=
  (heckeProduct D).comp (bunStackMap X ρ)

variable {ρ}

/-- The identification of the first bundle of a point of the Hecke stack with its twist off the
graph. -/
def offTwist (hρ : lift (𝟙 G) 1 ≫ ρ = 𝟙 G) (A : HeckePoint X G PUnit.{u + 1}) :
    MapOver (graphsComplementι A.points) (A.source.pullback (graphsComplementι A.points))
      (twist ρ A.source (D.atPoint (A.points ⟨⟩))) :=
  toTwist hρ (.ofPullback A.source _) (D.atPointSection A.points) (D.atPointSection_proj A.points)

/-- The modified bundle of a point of the Hecke stack is the twist of the first one. -/
def IsTwist (hρ : lift (𝟙 G) 1 ≫ ρ = 𝟙 G) (A : HeckePoint X G PUnit.{u + 1}) : Prop :=
  ∃ θ : MapOver (X ◁ (algSpec k).map (𝟙 A.algebra).op) A.target
      (twist ρ A.source (D.atPoint (A.points ⟨⟩))),
    A.modification.hom.hom ≫ A.target.pullbackFst (graphsComplementι A.points) ≫ θ.hom =
      (offTwist D hρ A).hom

variable {D} in
/-- The identifications of modified bundles with twists are natural off the graphs. -/
theorem twist_naturality_off {hρ : lift (𝟙 G) 1 ≫ ρ = 𝟙 G} {A C : HeckePoint X G PUnit.{u + 1}}
    (m : A ⟶ C) {θ : MapOver (X ◁ (algSpec k).map (𝟙 A.algebra).op) A.target
      (twist ρ A.source (D.atPoint (A.points ⟨⟩)))}
    (hθ : A.modification.hom.hom ≫ A.target.pullbackFst (graphsComplementι A.points) ≫ θ.hom =
      (offTwist D hρ A).hom)
    {θ' : MapOver (X ◁ (algSpec k).map (𝟙 C.algebra).op) C.target
      (twist ρ C.source (D.atPoint (C.points ⟨⟩)))}
    (hθ' : C.modification.hom.hom ≫ C.target.pullbackFst (graphsComplementι C.points) ≫ θ'.hom =
      (offTwist D hρ C).hom) :
    C.target.pullbackFst (graphsComplementι C.points) ≫ θ'.hom ≫
        (twistMap ρ m.source (D.atPointMap _ (m.points_eq ⟨⟩))).hom =
      C.target.pullbackFst (graphsComplementι C.points) ≫ m.target.hom ≫ θ.hom := by
  have : IsIso C.modification.hom.hom := isIso_hom _
  rw [← cancel_epi C.modification.hom.hom, reassoc_of% hθ', reassoc_of% m.modification_comm, hθ,
    offTwist, offTwist]
  exact toTwist_twistMap hρ _ _ m.source _ _ (MapOver.restrict_hom_fst _ _ _)
    (D.atPointSection_map _ A.points C.points m.points_eq)

variable {D} in
/-- A natural identification with the twist, as a square of bundles. -/
theorem heckeTwist_map_comp {A C : HeckePoint X G PUnit.{u + 1}} (m : A ⟶ C)
    {θ : MapOver (X ◁ (algSpec k).map (𝟙 A.algebra).op) A.target
      (twist ρ A.source (D.atPoint (A.points ⟨⟩)))}
    {θ' : MapOver (X ◁ (algSpec k).map (𝟙 C.algebra).op) C.target
      (twist ρ C.source (D.atPoint (C.points ⟨⟩)))}
    (w : (X ◁ (algSpec k).map (𝟙 C.algebra).op) ≫ (X ◁ (algSpec k).map m.map.op) =
      X ◁ (algSpec k).map m.map.op)
    (w' : (X ◁ (algSpec k).map m.map.op) ≫ (X ◁ (algSpec k).map (𝟙 A.algebra).op) =
      X ◁ (algSpec k).map m.map.op)
    (h : θ'.compOver (twistMap ρ m.source (D.atPointMap _ (m.points_eq ⟨⟩))) w =
      m.target.compOver θ w') :
    (heckeTwist D ρ).map m ≫
        (⟨𝟙 C.algebra, θ'⟩ : (heckeTwist D ρ).obj C ⟶ (heckeModified X _ _).obj C) =
      (⟨𝟙 A.algebra, θ⟩ : (heckeTwist D ρ).obj A ⟶ (heckeModified X _ _).obj A) ≫
        (heckeModified X _ _).map m :=
  BunPoint.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm) (congrArg MapOver.hom h)

end Functors

section Curve

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **Maps of torsors on the curve are determined off the graphs of points.** -/
theorem compOver_eq_of_off {I : Type u} [Fintype I] {R : CommAlgCat.{u} (CommRingCat.of k)}
    (x : I → ((algSpec (CommRingCat.of k)).obj (op R) ⟶ X))
    {Y Y₁ Y₂ : Over (Spec (CommRingCat.of k))}
    {f : X ⊗ (algSpec (CommRingCat.of k)).obj (op R) ⟶ Y} {P : SchemeTorsor (hopfGroup k H) Y}
    {P₁ : SchemeTorsor (hopfGroup k H) Y₁} {P₂ : SchemeTorsor (hopfGroup k H) Y₂}
    {Q : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (CommRingCat.of k)).obj (op R))}
    {g₁ : _ ⟶ Y₁} {f₁ : Y₁ ⟶ Y} {g₂ : _ ⟶ Y₂} {f₂ : Y₂ ⟶ Y} {m₁ : MapOver g₁ Q P₁}
    {n₁ : MapOver f₁ P₁ P} {m₂ : MapOver g₂ Q P₂} {n₂ : MapOver f₂ P₂ P} (w₁ : g₁ ≫ f₁ = f)
    (w₂ : g₂ ≫ f₂ = f) (h : Q.pullbackFst (graphsComplementι x) ≫ m₁.hom ≫ n₁.hom =
      Q.pullbackFst (graphsComplementι x) ≫ m₂.hom ≫ n₂.hom) :
    m₁.compOver n₁ w₁ = m₂.compOver n₂ w₂ := by
  have : IsAffine ((algSpec (CommRingCat.of k)).obj (op R)).left :=
    inferInstanceAs (IsAffine (Spec _))
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve x
  exact LanglandsSpectral.mapOver_eq_of_hasGlueCharts
    (hi.hasGlueCharts (exists_regular_equation (R := R) x)) (.ofPullback Q _) h

variable {G' : Over (Spec (CommRingCat.of k))} [GrpObj G'] (D : OffDiagonal X G')
  {ρ : hopfGroup k H ⊗ G' ⟶ hopfGroup k H} [IsMonHom ρ] [IsAffineHom (hopfGroup k H).hom]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hρ : lift (𝟙 (hopfGroup k H)) 1 ≫ ρ = 𝟙 (hopfGroup k H))

/-- **Modified bundles are twists of the first ones, naturally** in the points of a family of
modifications that are twists. -/
theorem exists_hom_of_isTwist {Y : ClassicalPrestack k} {S : Y.obj → Prop}
    {h : Y.toBasedCategory ⥤ᵇ (heckeStack X (hopfGroup k H) PUnit.{u + 1}).toBasedCategory}
    (hS : ∀ a, S a → IsTwist D hρ (h.obj a)) :
    ∃ α : ∀ a, S a → ((h.comp (heckeTwist D ρ)).obj a ⟶ (h.comp (heckeModified X _ _)).obj a),
      (∀ a ha, (bunStack X (hopfGroup k H)).p.map (α a ha) =
        eqToHom (((h.comp (heckeTwist D ρ)).w_obj a).trans
          ((h.comp (heckeModified X _ _)).w_obj a).symm)) ∧
      ∀ {a b : Y.obj} (ha : S a) (hb : S b) (f : a ⟶ b),
        (h.comp (heckeTwist D ρ)).map f ≫ α b hb =
          α a ha ≫ (h.comp (heckeModified X _ _)).map f := by
  choose θ hθ using hS
  refine ⟨fun a ha => ⟨𝟙 _, θ a ha⟩, fun a ha => rfl, fun {a b} ha hb f => ?_⟩
  exact heckeTwist_map_comp (h.map f) (by simp) (by simp) (compOver_eq_of_off (h.obj b).points _ _
    (twist_naturality_off (h.map f) (hθ a ha) (hθ b hb)))

end Curve

end SatakeTheory.Tori

end
