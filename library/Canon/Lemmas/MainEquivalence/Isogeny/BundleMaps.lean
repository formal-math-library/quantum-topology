import Canon.LanglandsStatement.CrossChain
import Canon.LanglandsStatement.StackLine.Tensor
import Canon.Lemmas.MainEquivalence.Isogeny.TorsorMaps
import Canon.Lemmas.SatakeTheory.Tori.BundleCoordinates

/-!
# Lines on the stacks of bundles of two groups

Let a line on the stack of bundles of a group be the inverse image of one for a second group, along
a homomorphism.  Then its value at a bundle is that of the second line at any induced bundle.

## Main definitions

* `MainEquivalence.fromBunImage`: the isomorphism of the image of a bundle with an induced bundle.
* `MainEquivalence.lineAlong`: the comparison of the values of the two lines.

## Main results

* `MainEquivalence.map_lineAlong`: it commutes with maps of bundles.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral LanglandsTheory.BunPicard SatakeTheory.Tori

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))}

variable (φ) in
/-- The map from a bundle to its image. -/
def toBunImage (P : BunPoint X (hopfGroup k H₁)) :
    TorsorMapAlong φ P.torsor (BunPoint.torsor ((bunHopfMap X φ).obj P)) :=
  haveI : IsAffineHom (hopfGroup k H₂).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  haveI := flat_hopfGroup k H₂
  haveI := locallyOfFinitePresentation_hopfGroup k H₂
  haveI := BorelTorus.isMonHom_algHomEquivSpec φ
  { hom := toInducedAlong (algHomEquivSpec (φ : H₂ →ₐ[k] H₁)) P.torsor
    hom_proj := toInducedAlong_proj _ _
    act_hom := act_toInducedAlong _ _ }

theorem toBunImage_map {P P' : BunPoint X (hopfGroup k H₁)} (g : P ⟶ P') :
    (toBunImage φ P').hom ≫ (BunPoint.Hom.torsor ((bunHopfMap X φ).map g)).hom =
      (BunPoint.Hom.torsor g).hom ≫ (toBunImage φ P).hom :=
  haveI : IsAffineHom (hopfGroup k H₂).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  haveI := flat_hopfGroup k H₂
  haveI := locallyOfFinitePresentation_hopfGroup k H₂
  haveI := BorelTorus.isMonHom_algHomEquivSpec φ
  toInducedAlong_inducedMapOver (π := algHomEquivSpec (φ : H₂ →ₐ[k] H₁)) (BunPoint.Hom.torsor g)

/-- Composites through two equal maps agree. -/
theorem comp_eq_of_triangle {C : Type*} [Category* C] {U V W Y Y' Z : C} {v : U ⟶ V} {a : V ⟶ W}
    {b : W ⟶ Z} {t : U ⟶ W} {m : V ⟶ Y} {c : Y ⟶ Z} {g : U ⟶ Y'} {w : Y' ⟶ Y} {s : Y' ⟶ Z}
    (h₁ : v ≫ a = t) (h₂ : t ≫ b = g ≫ s) (h₃ : v ≫ m = g ≫ w) (h₄ : w ≫ c = s) :
    v ≫ a ≫ b = v ≫ m ≫ c := by
  rw [reassoc_of% h₁, h₂, reassoc_of% h₃, h₄]

variable {P P' : BunPoint X (hopfGroup k H₁)}
  {F : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme P.algebra)}
  {F' : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme P'.algebra)}

/-- The isomorphism of the image of a bundle with an induced one. -/
def fromBunImage (v : TorsorMapAlong φ P.torsor F) :
    (bunHopfMap X φ).obj P ⟶ (⟨P.algebra, F⟩ : BunPoint X (hopfGroup k H₂)) where
  map := 𝟙 P.algebra
  torsor := mapAlong v (toBunImage φ P) (SchemeTorsor.MapOver.idMap P.torsor
    (whiskerLeft_testHom_id P.algebra))

theorem hom_fromBunImage (v : TorsorMapAlong φ P.torsor F) :
    v.hom ≫ (BunPoint.Hom.torsor (fromBunImage v)).hom = (toBunImage φ P).hom :=
  (hom_mapAlong _ _ _).trans (Category.id_comp _)

/-- The map of induced bundles over a map of bundles. -/
def bunMapAlong (v : TorsorMapAlong φ P.torsor F) (v' : TorsorMapAlong φ P'.torsor F')
    (g : BunPoint.Hom P P') :
    BunPoint.Hom (⟨P.algebra, F⟩ : BunPoint X (hopfGroup k H₂)) ⟨P'.algebra, F'⟩ where
  map := g.map
  torsor := mapAlong v' v g.torsor

/-- It commutes with maps of bundles. -/
theorem map_comp_fromBunImage (v : TorsorMapAlong φ P.torsor F) (v' : TorsorMapAlong φ P'.torsor F')
    (g : BunPoint.Hom P P') :
    (bunHopfMap X φ).map g ≫ fromBunImage v' = fromBunImage v ≫ bunMapAlong v v' g :=
  BunPoint.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (hom_ext_along v' (m := BunPoint.Hom.torsor ((bunHopfMap X φ).map g ≫ fromBunImage v'))
      (n := BunPoint.Hom.torsor (fromBunImage v ≫ bunMapAlong v v' g))
      (comp_eq_of_triangle (hom_fromBunImage v') (toBunImage_map g) (hom_mapAlong v' v g.torsor)
        (hom_fromBunImage v)))

/-- The value of a line at a bundle, as a module over the algebra. -/
abbrev bunLine {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (L : StackLine (bunStack X G))
    (P : BunPoint X G) : ModuleCat.{u} P.algebra :=
  L.module P

variable {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ)))

/-- The value of the first line at a bundle maps to that of the second at an induced one. -/
def lineMapAlong (v : TorsorMapAlong φ P.torsor F) :
    bunLine L₁ P →ₗ[P.algebra] bunLine L₂ ⟨P.algebra, F⟩ where
  toFun x := L₂.map (fromBunImage v) (i.app P x)
  map_add' x y := (congrArg (L₂.map (fromBunImage v)) (map_add (i.app P) x y)).trans
    (map_add (L₂.map (fromBunImage v)) _ _)
  map_smul' r x := (congrArg (L₂.map (fromBunImage v)) (((i.app P).map_smul' r x).trans
    (transportModule_smul_self (L₂.module ((bunHopfMap X φ).obj P)) r _))).trans
      (L₂.map_smul (fromBunImage v) r _)

theorem surjective_lineMapAlong (v : TorsorMapAlong φ P.torsor F) :
    Function.Surjective (lineMapAlong i v) := by
  refine LinearMap.range_eq_top.1 (top_unique ((L₂.span_range_map (fromBunImage v)).ge.trans
    (Submodule.span_le.2 ?_)))
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := (i.app P).surjective x
  exact ⟨y, rfl⟩

/-- **The value of the first line at a bundle is that of the second at an induced one.** -/
def lineAlong (v : TorsorMapAlong φ P.torsor F) :
    bunLine L₁ P ≃ₗ[P.algebra] bunLine L₂ ⟨P.algebra, F⟩ :=
  haveI : Module.Invertible P.algebra (bunLine L₁ P) := L₁.invertible P
  haveI : Module.Invertible P.algebra (bunLine L₂ ⟨P.algebra, F⟩) := L₂.invertible ⟨P.algebra, F⟩
  LinearEquiv.ofBijective (lineMapAlong i v)
    (Module.Invertible.bijective_of_surjective (surjective_lineMapAlong i v))

/-- It commutes with maps of bundles. -/
theorem map_lineAlong (v : TorsorMapAlong φ P.torsor F) (v' : TorsorMapAlong φ P'.torsor F')
    (g : BunPoint.Hom P P') (x : bunLine L₁ P) :
    L₂.map (bunMapAlong v v' g) (lineAlong i v x) = lineAlong i v' (L₁.map g x) :=
  (L₂.map_comp (fromBunImage v) (bunMapAlong v v' g) _).symm.trans
    ((congrArg (fun t => L₂.map t (i.app P x)) (map_comp_fromBunImage v v' g).symm).trans
      ((L₂.map_comp ((bunHopfMap X φ).map g) (fromBunImage v') _).trans
        (congrArg (L₂.map (fromBunImage v')) (i.naturality g x).symm)))

end MainEquivalence
