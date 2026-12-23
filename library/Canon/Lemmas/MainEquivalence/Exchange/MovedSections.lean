import Canon.Lemmas.MainEquivalence.Hecke.ModificationClass

/-!
# The class of a modification, read on an open part

Let a bundle on a curve have a section on the disc at a moving point. A modification of the bundle
at the point has a class in the affine Grassmannian. It can be read in each torsor on an open part
around the point that maps to the modification, also over more parameters.

## Main results

* `SatakeTheory.MainEquivalence.PointSection.discMapOff_bandSection_fst` and
  `SatakeTheory.MainEquivalence.PointSection.discMapOff_bandSection_proj`: the section off the point,
  over more parameters.
* `SatakeTheory.MainEquivalence.PointSection.seriesClass_ofPart`: the class.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.OpenWindow
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre (puncture allPunctured)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence.PointSection

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {P : BunPoint X (hopfGroup k H)} {x : testScheme P.algebra ⟶ X}
  {I : Type u} [Fintype I] [Nonempty I] {y : I → (testScheme P.algebra ⟶ X)} (hy : ∀ i, y i = x)
  {A B : CommAlgCat.{u} k} (σ : PointSection P x)

section Section

variable {φ : P.algebra →ₐ[k] A} {f : A ⟶ B} {z : testScheme B ⟶ X}
  (hz : z = testHom f ≫ movedPoint x φ)

/-- The section of a bundle off a point, over more parameters. -/
theorem discMapOff_bandSection_fst {D : PuncturedDiscData X} (g : pointDisc x ⟶ D)
    (g' : D ⟶ pointDisc z) (h : CommAlgCat.ofHom φ ≫ f = g.map ≫ g'.map) :
    (functionsTestHom X (discMapOff f hz) ≫ σ.bandSection hy φ) ≫
        P.torsor.pullbackFst (offToBase y φ) =
      functionsTestHom X (puncture (pointDisc z)) ≫ functionsTestHom X g' ≫
        functionsTestHom X g ≫ σ.hom := by
  rw [Category.assoc, bandSection_fst, ← Category.assoc, discMapOff_comp, Category.assoc,
    ← Category.assoc (functionsTestHom X (discMap f hz)), ← Category.assoc (functionsTestHom X g')]
  refine congrArg (fun q => _ ≫ q ≫ σ.hom) ?_
  exact (ChainPoint.functionsTestHom_comp _ _ (g ≫ g') h).trans
    (ChainPoint.functionsTestHom_comp _ _ _ rfl).symm

/-- The section lies over the punctured disc. -/
theorem discMapOff_bandSection_proj {w : I → (testScheme B ⟶ X)} (hw : ∀ i, w i = z)
    (h : ∀ i, w i = testHom f ≫ paramTuple y φ i) :
    (functionsTestHom X (discMapOff f hz) ≫ σ.bandSection hy φ) ≫
        (P.torsor.pullback (offToBase y φ)).proj =
      pointBand hw ≫ graphsComplementMap (testHom f) (paramTuple y φ) w h := by
  rw [Category.assoc, bandSection_proj]
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, (isPullback_pointBand (paramTuple_eq_movedPoint hy φ)).w, ← Category.assoc,
    discMapOff_comp, Category.assoc,
    discMap_comp f hz (isDiscToCurve_pointDiscι _) (isDiscToCurve_pointDiscι _), Category.assoc,
    graphsComplementMap_ι, ← Category.assoc (pointBand hw), (isPullback_pointBand hw).w,
    Category.assoc]

end Section

variable {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)

/-- **The class of a modification**, read in a torsor on an open part that maps to it. -/
theorem seriesClass_ofPart (M : Modification A y P.torsor) {f : A ⟶ B} {z : testScheme B ⟶ X}
    (hz : z = testHom f ≫ movedPoint x M.map) (hD : IsDiscIn V (pointDisc z))
    {W : Over (Spec (CommRingCat.of k))} {c : W ⟶ X ⊗ testScheme A}
    {N : SchemeTorsor (hopfGroup k H) W} (m : MapOver c N M.source)
    {u : testScheme (functionsFunctor.obj (pointDisc z)) ⟶ W}
    (hu : u ≫ c = pointDiscι z ≫ X ◁ testHom f)
    {t : testScheme (functionsFunctor.obj (allPunctured (pointDisc z))) ⟶ N.tot}
    (ht : t ≫ N.proj = functionsTestHom X (puncture (pointDisc z)) ≫ u)
    (h : t ≫ m.hom = functionsTestHom X (discMapOff f hz) ≫ σ.bandSection hy M.map ≫ M.off.hom) :
    seriesClass hV hs hD (TrivialisedTorsor.ofPart N u _ t ht).toClass =
      (torsorGrassmannian (hopfGroup k H)).map f (σ.modificationClass hy hV hs hx M) := by
  have hE : IsDiscIn V (pointDisc (movedPoint x M.map)) := isDiscIn_pointDisc fun _ _ => hx trivial
  have e : (TrivialisedTorsor.ofPart N u _ t ht).toClass = (σ.nearPoint hy M).toClass.pullback
      (functionsTestHom X (discMap f hz)) (functionsTestHom X (discMapOff f hz))
      (discMapOff_comp f hz) :=
    TrivialisedTorsor.toClass_ofPart m
      ((discMap_comp f hz (isDiscToCurve_pointDiscι _) (isDiscToCurve_pointDiscι _)).trans hu.symm)
      (discMapOff_comp f hz) _ _ h
  rw [e]
  exact seriesClass_pullback hV hs hE hD (σ.nearPoint hy M).toClass (discMap f hz)
    (discMapOff f hz) rfl (discMapOff_comp f hz)

end SatakeTheory.MainEquivalence.PointSection

end
