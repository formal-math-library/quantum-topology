import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.LanglandsSpectral.RK1.ClassifyingGm
import Canon.Lemmas.SatakeTheory.Tori.IdentityLift

/-!
# Line bundles of one degree are points of a scheme and line bundles

If `W` represents the part of degree `d` of the rigidified Picard functor of `(X, x)`, a family of
line bundles of degree `d` is a point of `W` and the line bundle at `x`.  So the part of degree `d`
of the Picard stack is the product of `W` and the classifying stack of `𝔾ₘ`.

## Main definitions

* `SatakeTheory.Tori.timesGmPair`: the two components of a point of `W × pt/𝔾ₘ`;
* `SatakeTheory.Tori.degreeCoordinates`: the point of `W` and the value at `x` of a line bundle.

## Main results

* `SatakeTheory.Tori.fullyFaithful_comp_timesGmPair`.
* `SatakeTheory.Tori.fullyFaithful_degreeCoordinates`.

See more: Kleiman, *The Picard scheme*, Section 9.2.
-/

universe v v' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsTheory.BunPicard
  LanglandsSpectral.RK1 LanglandsStatement.RankOne

open scoped CategoryTheory.Bicategory

noncomputable section

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] (G : C ⥤ Type v')
  (Φ : LocallyDiscrete C ⥤ᵖ Cat.{v', v' + 1})

/-- The projection from the product with a presheaf of sets. -/
def discreteProdSnd :
    StrongTrans (discreteProd G Φ : LocallyDiscrete C ⥤ᵖ Cat.{v', v' + 1}) Φ where
  app c := (CategoryTheory.Prod.snd (Discrete (G.obj c.as)) (Φ.obj c)).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality {a b f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    simp only [PrelaxFunctor.map₂_id]
    apply Cat.Hom₂.ext
    ext p
    rfl
  naturality_id a := by
    apply Cat.Hom₂.ext
    ext p
    exact (Category.id_comp _).trans
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    ext p
    show 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (Φ.map g).toFunctor.map (𝟙 _) ≫ 𝟙 _
    simp only [Functor.map_id, Category.comp_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- A morphism of points is the second component of one of pairs. -/
theorem grothendieck_map_discreteProdSnd {A : Type*} [Category* A] (K : A ⥤ C)
    {x y : Grothendieck (K.toPseudofunctor.comp (discreteProd G Φ))} (n :
      (Grothendieck.map (StrongTrans.compLeft K.toPseudofunctor (discreteProdSnd G Φ))).obj x ⟶
        (Grothendieck.map (StrongTrans.compLeft K.toPseudofunctor (discreteProdSnd G Φ))).obj y)
    (d : (((K.toPseudofunctor.comp (discreteProd G Φ)).map n.base.toLoc).toFunctor.obj
      x.fiber).1 ⟶ y.fiber.1) :
    (Grothendieck.map (StrongTrans.compLeft K.toPseudofunctor (discreteProdSnd G Φ))).map
      (⟨n.base, (d, n.fiber)⟩ : x ⟶ y) = n :=
  Grothendieck.Hom.ext _ _ rfl ((Category.id_comp _).trans (Category.id_comp n.fiber))

end CategoryTheory.Pseudofunctor

namespace SatakeTheory.Tori

variable {k : CommRingCat.{u}} (W : Over (Spec k))

/-- The line bundle of a point of `W × B𝔾ₘ`. -/
def timesGmLine : (schemeTimesGm W).toBasedCategory ⥤ᵇ (classifyingGm k).toBasedCategory :=
  ofPseudofunctorMap (Pseudofunctor.StrongTrans.compLeft (algSpec k).rightOp.toPseudofunctor
    (Pseudofunctor.discreteProdSnd (yoneda.obj W) (classifyingStackGm (Spec k))))

/-- A point of `W × B𝔾ₘ` is a point of `W` and a line bundle. -/
def timesGmPair : (schemeTimesGm W).toBasedCategory ⥤ᵇ
    ((schemePrestack W).prod (classifyingGm k)).toBasedCategory :=
  prodLift (timesGmProj W) (timesGmLine W)

/-- The pair is faithful. -/
theorem faithful_timesGmPair : (timesGmPair W).toFunctor.Faithful where
  map_injective {x y} f g h := by
    have h₁ : (timesGmLine W).map f = (timesGmLine W).map g := congrArg FiberProductPoint.Hom.snd h
    obtain ⟨f, φ⟩ := f
    obtain ⟨g, ψ⟩ := g
    obtain rfl : f = g := congrArg (·.base) h₁
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ((Category.id_comp _).trans ?_)
    refine Prod.ext (Subsingleton.elim _ _) ?_
    have h₂ := Pseudofunctor.Grothendieck.Hom.congr h₁
    exact (Category.id_comp φ.2).symm.trans (h₂.trans ((Category.id_comp _).trans
      (Category.id_comp ψ.2)))

/-- The pair is full. -/
theorem full_timesGmPair : (timesGmPair W).toFunctor.Full where
  map_surjective {x y} μ := by
    let m : (timesGmProj W).obj x ⟶ (timesGmProj W).obj y := μ.fst
    let n : (timesGmLine W).obj x ⟶ (timesGmLine W).obj y := μ.snd
    have hmn : m.1 = n.base :=
      (Category.comp_id _).symm.trans ((show m.1 ≫ 𝟙 _ = 𝟙 _ ≫ n.base from μ.w).trans
        (Category.id_comp _))
    let f : x ⟶ y :=
      { base := n.base
        fiber := (Discrete.eqToHom (hmn ▸ m.2), n.fiber) }
    refine ⟨f, FiberProductPoint.Hom.ext (CategoryOfElements.ext _ _ _ hmn.symm) ?_⟩
    exact Pseudofunctor.grothendieck_map_discreteProdSnd (yoneda.obj W)
      (classifyingStackGm (Spec k)) (algSpec k).rightOp n _

/-- Every pair comes from a point of `W × B𝔾ₘ`. -/
theorem reachesPoints_timesGmPair : ReachesPoints (timesGmPair W) := fun P => by
  obtain ⟨p, ⟨S, L⟩, i, hi⟩ := P
  have h : S = p.1 := FiberProductPoint.base_eq (F := (schemePrestack W).toFinal)
    (G := (classifyingGm k).toFinal) ⟨p, ⟨S, L⟩, i, hi⟩
  subst h
  let x : (schemeTimesGm W).obj := ⟨p.1, (⟨p.2⟩, L)⟩
  obtain ⟨μ, hμ, -⟩ := exists_prod_hom (P := (timesGmPair W).obj x)
    (Q := (⟨p, ⟨p.1, L⟩, i, hi⟩ : ((schemePrestack W).prod (classifyingGm k)).obj)) (R := p.1)
    (𝟙 p) (𝟙 _) (hφ := IsHomLift.id rfl) (hψ := IsHomLift.id rfl)
  exact ⟨x, μ, hμ⟩

variable {W}

/-- **The points of a stack equivalent to `W × B𝔾ₘ`** are the pairs of a point of `W` and a line
bundle. -/
theorem fullyFaithful_comp_timesGmPair {F : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}}
    {hF : ∀ R, IsGroupoid (F.obj R)} (α : Pseudofunctor.StrongTrans F (schemeTimesGmPoints W))
    (h : ∀ R, (α.app R).toFunctor.IsEquivalence) :
    let D := (ofPseudofunctorMap (hF := hF) (hG := isGroupoid_schemeTimesGmPoints W) α).comp
      (timesGmPair W)
    D.toFunctor.Full ∧ D.toFunctor.Faithful ∧ ReachesPoints D := by
  let D : (ofPseudofunctor F hF).toBasedCategory ⥤ᵇ (schemeTimesGm W).toBasedCategory :=
    ofPseudofunctorMap α
  have hD (a b : (ofPseudofunctor F hF).obj) : Function.Bijective (D.map : (a ⟶ b) → _) :=
    bijective_ofPseudofunctorMap_map α a b
      (@Functor.FullyFaithful.ofFullyFaithful _ _ _ _ _ (h ⟨b.base⟩).full (h ⟨b.base⟩).faithful)
  have : D.toFunctor.Full := ⟨fun f => (hD _ _).2 f⟩
  have : D.toFunctor.Faithful := ⟨fun {a b} f g e => (hD _ _).1 e⟩
  have := full_timesGmPair W
  have := faithful_timesGmPair W
  refine ⟨inferInstanceAs (D.toFunctor ⋙ (timesGmPair W).toFunctor).Full,
    inferInstanceAs (D.toFunctor ⋙ (timesGmPair W).toFunctor).Faithful,
    ReachesPoints.comp (fun y => ?_) (reachesPoints_timesGmPair W)⟩
  let e := @Functor.objObjPreimageIso _ _ _ _ _ (h ⟨y.base⟩).essSurj y.fiber
  exact ⟨⟨y.base, @Functor.objPreimage _ _ _ _ _ (h ⟨y.base⟩).essSurj y.fiber⟩,
    (Pseudofunctor.Grothendieck.fibreInclusion (schemeTimesGmPoints W) y.base).map e.hom,
    isHomLift_id_of_map_eq (schemeTimesGm W) _ rfl rfl rfl⟩

variable {X : Over (Spec k)} (x : 𝟙_ (Over (Spec k)) ⟶ X)
  (hS : ∀ (S : Over (Spec k)) (V : S.left.Opens), Function.Surjective ((snd X S).left.app V))
  {d : ℤ} (r : (picardDegreeFunctor x d).RepresentableBy W)

/-- The point of `W` of a line bundle of degree `d` and its value at `x`. -/
def degreeCoordinates : (degreePiece X d).toBasedCategory ⥤ᵇ
    ((schemePrestack W).prod (classifyingGm k)).toBasedCategory :=
  (degreePieceSplit x hS r).comp (timesGmPair W)

/-- **A line bundle of degree `d` is a point of `W` and a line bundle on the base.** -/
theorem fullyFaithful_degreeCoordinates :
    (degreeCoordinates x hS r).toFunctor.Full ∧ (degreeCoordinates x hS r).toFunctor.Faithful ∧
      ReachesPoints (degreeCoordinates x hS r) :=
  fullyFaithful_comp_timesGmPair _ fun _ => isEquivalence_degreeSplitTrans_app x hS r _

end SatakeTheory.Tori

end
