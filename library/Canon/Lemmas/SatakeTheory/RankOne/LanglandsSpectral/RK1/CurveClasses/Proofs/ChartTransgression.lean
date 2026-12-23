import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.PointFrames
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.Proofs.Transgression

/-!
# Transgression on two charts

Let a class of degree two on the de Rham prestack of a prestack with automorphisms `𝔾ₘ` vanish on
a scheme.  On two affine charts with frames, the pullback of the transgressed class along the
transition of the frames is a difference of classes of degree one on the charts.

Original citation: Bott, Tu, Differential Forms in Algebraic Topology.
See more: Stacks Project, Tag 0FU8.

## Main results

* `LanglandsSpectral.FrameTorsor.exists_transgression_charts`.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite
open InfinityCat InfinityFoundations
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.ClassicalPrestack
  DerivedGeometry.Prestack
open LanglandsSpectral.RK1 SatakeTheory.RankOne.LanglandsSpectral.RK1 AlgebraicGeometry
open LanglandsStatement (schemeDeRham)
open SatakeTheory.RankOne.LanglandsStatement.RankOne (gmSpec)
open SatakeTheory.RankOne.DerivedGeometry.ReductionPoint (schemeDeRhamPrestackMap)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.FrameTorsor

open _root_.LanglandsSpectral.FrameTorsor

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves
  preadditive_hoSheaves hasShift_hoSheaves hasZeroObject_hoSheaves
  additive_shift_hoSheaves pretriangulated_hoSheaves

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The unit of the points of a spectrum is the identity. -/
theorem schemePointsCorepresentable_id (R : CommAlgCat.{u} k) :
    (schemePointsCorepresentable (k := CommRingCat.of k) R).homEquiv (𝟙 R) =
      𝟙 ((algSpec (CommRingCat.of k)).obj (op R)) :=
  (algSpec (CommRingCat.of k)).map_id _

variable {X : ClassicalPrestack k}
  (G : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)

omit [CharZero k] in
/-- The map of points of a map from a spectrum sends the identity to it. -/
theorem schemePoints_map_universal {R : CommAlgCat.{u} k}
    {Y : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    (x : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).obj R) :
    ((Scheme.schemePoints (CommRingCat.of k)).map x).app R
      ((schemePointsCorepresentable (k := CommRingCat.of k) R).homEquiv (𝟙 R)) = x := by
  rw [schemePointsCorepresentable_id]
  change 𝟙 ((algSpec (CommRingCat.of k)).obj (op R)) ≫ (x : (algSpec _).obj (op R) ⟶ Y) = x
  exact Category.id_comp _

omit [CharZero k] in
/-- A map of spectra sends the universal point to its map of algebras. -/
theorem schemePoints_map_corepresentable {R S : CommAlgCat.{u} k} (ρ : R ⟶ S) :
    ((Scheme.schemePoints (CommRingCat.of k)).map ((algSpec (CommRingCat.of k)).map ρ.op)).app S
        ((schemePointsCorepresentable (k := CommRingCat.of k) S).homEquiv (𝟙 S)) =
      (schemePointsCorepresentable (k := CommRingCat.of k) R).homEquiv ρ :=
  (schemePoints_map_universal ((algSpec (CommRingCat.of k)).map ρ.op)).trans rfl

variable (e : ∀ R : (ClassicalPrestack.base k).obj, {g : G.obj R ⟶ G.obj R // X.p.map g = 𝟙 _} ≃
    ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k))).obj
      ((ClassicalPrestack.base k).p.obj R))
  (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G.obj R ⟶ G.obj R)
    (hg : X.p.map g = 𝟙 _) (g' : G.obj R' ⟶ G.obj R') (hg' : X.p.map g' = 𝟙 _),
    G.map m ≫ g' = g ≫ G.map m →
      e R' ⟨g', hg'⟩ = ((Scheme.schemePoints (CommRingCat.of k)).obj
        (gmSpec (CommRingCat.of k))).map
          ((ClassicalPrestack.base k).p.map m) (e R ⟨g, hg⟩))
  (hG : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)),
    ∃ (z : (ClassicalPrestack.base k).obj) (b : X.obj) (m : x ⟶ b), Nonempty (G.obj z ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

include e he hG in
/-- **Transgression on two charts.** -/
theorem exists_transgression_charts {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (iL : L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    (c : unitSheaf X.deRham ⟶ (hoPullback (toPoint X.deRham)).obj L) (hc : c ≠ 0) :
    ∃ tG : unitSheaf (k := k) (LanglandsStatement.schemeDeRham (gmSpec (CommRingCat.of k))) ⟶
        (hoPullback (toPoint (k := k) (LanglandsStatement.schemeDeRham
          (gmSpec (CommRingCat.of k))))).obj
          ((unitSheaf (Prestack.point k))⟦(1 : ℤ)⟧),
      tG ≠ 0 ∧ ∀ {Y : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
        (f : (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj Y)).toBasedCategory ⥤ᵇ
          X.toBasedCategory),
        pointClassPullback (k := k) (ClassicalPrestack.deRhamMap f) c = 0 →
        ∀ {R₁ R₂ R : CommAlgCat.{u} k} (ρ₁ : R₁ ⟶ R) (ρ₂ : R₂ ⟶ R)
          (x₁ : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).obj R₁)
          (x₂ : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).obj R₂)
          (x : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).obj R)
          (h₁ : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).map ρ₁ x₁ = x)
          (h₂ : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).map ρ₂ x₂ = x)
          (φ₁ : ClassicalPrestack.Frame G X.toFinal (f.obj ⟨R₁, x₁⟩))
          (φ₂ : ClassicalPrestack.Frame G X.toFinal (f.obj ⟨R₂, x₂⟩))
          (v : ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k))).obj R),
          ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k))).map
              (eqToHom (f.w_obj ⟨R, x⟩)) (frameTransition G e he (f.obj ⟨R, x⟩)
                ((frames G X.toFinal).map (f.map (CategoryOfElements.homMk
                  (((Scheme.schemePoints (CommRingCat.of k)).obj Y).elementsMk R₁ x₁)
                  (((Scheme.schemePoints (CommRingCat.of k)).obj Y).elementsMk R x) ρ₁ h₁)) φ₁)
                ((frames G X.toFinal).map (f.map (CategoryOfElements.homMk
                  (((Scheme.schemePoints (CommRingCat.of k)).obj Y).elementsMk R₂ x₂)
                  (((Scheme.schemePoints (CommRingCat.of k)).obj Y).elementsMk R x) ρ₂ h₂)) φ₂)) =
            v →
          ∃ ω₁ ω₂, pointClassPullback (k := k) (schemeDeRhamPrestackMap v) tG =
            pointClassPullback (k := k) (schemeDeRhamPrestackMap
              ((algSpec (CommRingCat.of k)).map ρ₂.op))
                ω₂ -
              pointClassPullback (k := k) (schemeDeRhamPrestackMap
                ((algSpec (CommRingCat.of k)).map ρ₁.op))
                ω₁ := by
  obtain ⟨tG, htG, key⟩ := exists_transgression G e he hG iL c hc
  refine ⟨tG, htG, fun {Y} f hf {R₁ R₂ R} ρ₁ ρ₂ x₁ x₂ x h₁ h₂ φ₁ φ₂ v hv => ?_⟩
  let P := (Scheme.schemePoints (CommRingCat.of k)).obj Y
  let hF := fun S : CommAlgCat.{u} k =>
    schemePointsCorepresentable (k := CommRingCat.of k) S
  let α := fun {S : CommAlgCat.{u} k} (y : P.obj S) =>
    (Scheme.schemePoints (CommRingCat.of k)).map y
  let β := fun {S T : CommAlgCat.{u} k} (ρ : S ⟶ T) =>
    (Scheme.schemePoints (CommRingCat.of k)).map ((algSpec (CommRingCat.of k)).map ρ.op)
  have hc' : ∀ {U V W : ClassicalPrestack k} (F : U.toBasedCategory ⥤ᵇ V.toBasedCategory)
      (F' : V.toBasedCategory ⥤ᵇ W.toBasedCategory), ClassicalPrestack.deRhamMap (F.comp F') =
        ClassicalPrestack.deRhamMap F ≫ ClassicalPrestack.deRhamMap F' := fun _ _ => rfl
  let g := fun {S : CommAlgCat.{u} k} (y : P.obj S)
      (φ : ClassicalPrestack.Frame G X.toFinal (f.obj (P.elementsMk S y))) =>
    frameLift G ((ofFunctorMap (α y)).comp f)
      (pointFrames G (hF S) f (α y) y (schemePoints_map_universal y) φ)
      (pointFrames_map G (hF S) f (α y) y (schemePoints_map_universal y) φ)
  have hres : ∀ {S : CommAlgCat.{u} k} (ρ : S ⟶ R) (y : P.obj S) (h : P.map ρ y = x)
      (φ : ClassicalPrestack.Frame G X.toFinal (f.obj (P.elementsMk S y))),
      ((ofFunctorMap (β ρ)).comp (g y φ)).toFunctor = (g x ((frames G X.toFinal).map (f.map
        (CategoryOfElements.homMk (P.elementsMk S y) (P.elementsMk R x) ρ h)) φ)).toFunctor :=
    fun {S} ρ y h φ => frameLift_pointFrames_restrict G (hF S) f (α y) y
      (schemePoints_map_universal y) (hF R) (β ρ) (α x)
      (((Scheme.schemePoints (CommRingCat.of k)).map_comp _ _).symm.trans
        (congrArg (fun t => (Scheme.schemePoints (CommRingCat.of k)).map t) h))
      x (schemePoints_map_universal x) ρ (schemePoints_map_corepresentable ρ) h φ
  have hg : ∀ {S : CommAlgCat.{u} k} (y : P.obj S)
      (φ : ClassicalPrestack.Frame G X.toFinal (f.obj (P.elementsMk S y))),
      ClassicalPrestack.deRhamMap (g y φ) ≫ ClassicalPrestack.deRhamMap (toTarget G) =
        ClassicalPrestack.deRhamMap (ofFunctorMap (α y)) ≫ ClassicalPrestack.deRhamMap f :=
    fun y φ => (hc' _ _).symm.trans ((congrArg ClassicalPrestack.deRhamMap
      (show (g y φ).comp (toTarget G) = (ofFunctorMap (α y)).comp f from rfl)).trans (hc' _ _))
  rw [show schemeDeRhamPrestackMap v = _ from ((hc' _ _).symm.trans
      (deRhamMap_congr (pairLift_pointFrames_element G (hF R) f (α x) x
      (schemePoints_map_universal x) e he _ _ ((Scheme.schemePoints (CommRingCat.of k)).map v)
      ((schemePoints_map_universal v).trans hv.symm)))).symm]
  refine key (ClassicalPrestack.deRhamMap f) hf
    (ClassicalPrestack.deRhamMap (g x₁ φ₁)) (ClassicalPrestack.deRhamMap (g x₂ φ₂))
    (schemeDeRhamPrestackMap x₁) (schemeDeRhamPrestackMap x₂)
    (schemeDeRhamPrestackMap ((algSpec (CommRingCat.of k)).map ρ₁.op))
    (schemeDeRhamPrestackMap ((algSpec (CommRingCat.of k)).map ρ₂.op)) _ (hg x₁ φ₁) (hg x₂ φ₂)
    ?_ ?_ ?_
  · exact (ReductionPoint.schemeDeRhamPrestackMap_comp _ _).symm.trans
      ((congrArg schemeDeRhamPrestackMap (h₁.trans h₂.symm)).trans
        (ReductionPoint.schemeDeRhamPrestackMap_comp _ _))
  · exact (hc' _ _).symm.trans
      ((deRhamMap_congr (hres ρ₁ x₁ h₁ φ₁).symm).trans
        (hc' _ _))
  · exact (hc' _ _).symm.trans
      ((deRhamMap_congr ((pairLift_comp_pairSnd G e he _ _ _ _ _).trans
        (hres ρ₂ x₂ h₂ φ₂).symm)).trans (hc' _ _))

end SatakeTheory.RankOne.LanglandsSpectral.FrameTorsor

end
