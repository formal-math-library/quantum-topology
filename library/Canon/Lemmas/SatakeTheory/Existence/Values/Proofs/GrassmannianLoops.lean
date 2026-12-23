import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.Fibre
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.ClassValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.LoopSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.FramedLoops
import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.CoveredWindow
import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.PointCoordinate
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.RestrictedSections
import Canon.Lemmas.SatakeTheory.OpenWindow.Proofs.LevelWindow

/-!
# Loops of points of the Grassmannian with a chart with spinors

The loops of the charted points of the Grassmannian at a rational point, and of those over an open
subset of the curve, are the loops of their classes.

## Main definitions and results

* `SatakeTheory.grassmannianLoops`: the loops of points of the Grassmannian.
* `SatakeTheory.nonempty_grassmannianLoops_hom`: they are those of the classes.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.FactorisationOperation (identity Label)
open LanglandsTheory.ChainMoves (Disc)
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open SatakeTheory.PointFibre (lastNode)
open SatakeTheory.OneLabel
open LanglandsTheory.Hecke (forgetRoots chainBase_exists_lift chainBase_existsUnique_factor)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

private theorem eq_of_toFunctor_eq {C : Type*} [Category* C] {A B : BasedCategory C} {F G : A ⥤ᵇ B}
    (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F
  cases G
  cases h
  rfl

private theorem lift_comp_eq {B C E : Type*} [Category* B] [Category* C] [Category* E]
    {P P' : ObjectProperty C} (h : P ≤ P') {F G : B ⥤ C} (e : F = G) (hF : ∀ b, P (F.obj b))
    (hG : ∀ b, P' (G.obj b)) (R : P'.FullSubcategory ⥤ E) :
    P.lift F hF ⋙ ObjectProperty.ιOfLE h ⋙ R = P'.lift G hG ⋙ R := by
  subst e
  rfl

theorem hasOneLabel_identity : HasOneLabel (identity (heckeColour.{u} 0)) where
  isHecke := rfl
  subsingleton := inferInstanceAs (Subsingleton (Fin 1))
  subsingleton_input _ := inferInstanceAs (Subsingleton (Fin 1))

variable {Q : ClassicalPrestack k}
  (T : Q.toBasedCategory ⥤ᵇ (grassmannianGerbe k H X 0).toBasedCategory)
  (hT : ∀ a : Q.obj, hasSpinorChart 𝒜 F (pointAt T a).point.chain)

/-- **The loops of points of the Grassmannian** with a chart with spinors. -/
@[reducible]
def grassmannianLoops : Q.toBasedCategory ⥤ᵇ (loopPrestack k H (Fin 2)).toBasedCategory :=
  loopsOf hH 𝒜 F hasOneLabel_identity hL startEnd (T.comp (grassmannianRooted hL 0)) hT

/-- They are the loops of the chosen charts. -/
theorem grassmannianLoops_eq : grassmannianLoops hH 𝒜 F hL T hT = (chartedPoints (T := T) fun a =>
    isCharted_of_hasSpinorChart startEnd (hT a)).comp (chartedLoops k H X) := by
  let Φ := forgetRoots (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) chainBase_exists_lift chainBase_existsUnique_factor
      (identity (heckeColour 0))
  have hΦ : (grassmannianRooted hL 0).comp Φ = OpenWindow.grassmannianChains k H X := rfl
  have h : (spinorLoops hH 𝒜 F hasOneLabel_identity startEnd).toFunctor =
      ObjectProperty.ιOfLE (fun _ => isCharted_of_hasSpinorChart startEnd) ⋙
        (chartedLoops k H X).toFunctor := by
    delta spinorLoops chartedLoops
    dsimp only
    rfl
  have h₁ : (chainsOf hL (hasSpinorChart_of_hom hH hasOneLabel_identity)
      (T.comp (grassmannianRooted hL 0)) hT).toFunctor =
        ObjectProperty.lift _ ((T.comp (grassmannianRooted hL 0)).comp Φ).toFunctor hT := by
    delta chainsOf DerivedGeometry.ClassicalPrestack.restrictPointsLift
    dsimp only
  refine eq_of_toFunctor_eq ?_
  rw [BasedFunctor.comp_toFunctor, BasedFunctor.comp_toFunctor, h, h₁]
  delta chartedPoints
  dsimp only
  exact lift_comp_eq _ (congrArg BasedFunctor.toFunctor (congrArg T.comp hΦ)) _ _ _

variable {T} [Algebra.FinitePresentation k H]
  {coord : ∀ a : Q.obj, (functionsFunctor.obj (wholeDisc (pointAt T a).point.chain) : Type u)}
  (hcoord : ∀ a, graphsFunctionsIdeal (wholeDisc (pointAt T a).point.chain) =
    Ideal.span {coord a}) {c : OpenWindow.NaturalClass H Q}
  (h : ∀ a, ∃ g, loopTorsorClass k H (Q.p.obj a) g = c.cls a)

/-- **They are those of the classes**, when maps of points keep coordinates with these classes. -/
theorem nonempty_grassmannianLoops_hom
    (hmap : ∀ {a b : Q.obj} (f : a ⟶ b), (functionsFunctor.map (wholeDiscHom
      (RootedGrassmannianPoint.Hom.hom (T.map f : (T.obj a : (grassmannianGerbe k H X 0).obj) ⟶
        T.obj b).hom).chain)).hom (coord a) = coord b)
    (hcls : ∀ (a : Q.obj) {s : Disc (pointAt T a).point.chain (lastNode (pointAt T a)) ⟶
        ((pointAt T a).point.chain.torsor (lastNode (pointAt T a))).tot}
      (hs : s ≫ ((pointAt T a).point.chain.torsor (lastNode (pointAt T a))).proj = 𝟙 _),
      (torsorGrassmannian (hopfGroup k H)).map (eqToHom (T.w_obj a))
        (loopTorsorClass k H _ ((framedChart (hcoord a) hs).loop 1)) = c.cls a) :
    Nonempty ((grassmannianLoops hH 𝒜 F hL T hT).comp
      ((BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory).comp
        (LoopChain.restrict ![0, 1])) ⟶ c.loops h) := by
  have hsec (a : Q.obj) := (hT a).choose_spec.exists_frame (lastNode (pointAt T a))
  rw [grassmannianLoops_eq]
  have e := nonempty_chartedLoops_hom hcoord (fun a => (hsec a).choose_spec)
    (fun a => isCharted_of_hasSpinorChart startEnd (hT a)) h hmap fun a => hcls a _
  rw [← BasedFunctor.comp_assoc] at e
  exact e

section Rational

open SatakeTheory.PointFibre (ratPoint pointCoordinate span_pointCoordinate map_pointCoordinate
  loopTorsorClass_framedChart)

variable {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)

omit [Algebra.FinitePresentation k H] in
variable (x) in
/-- The charted points at a rational point, in the Grassmannian. -/
@[reducible] def chartedFibreι : (chartedFibre 𝒜 F x hH).toBasedCategory ⥤ᵇ
    (grassmannianGerbe k H X 0).toBasedCategory :=
  (restrictPointsι (grassmannianGerbeAt (H := H) x) (isChartedAt 𝒜 F x) (isChartedAt.map hH)).comp
    (grassmannianGerbeAt.inclusion x)

/-- **The loops of charted points at a rational point** are those of their classes. -/
theorem nonempty_fibreLoops_hom :
    Nonempty ((grassmannianLoops hH 𝒜 F hL (chartedFibreι hH 𝒜 F x) fun a => a.property).comp
      ((BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory).comp
        (LoopChain.restrict ![0, 1])) ⟶ (chartedClass hH 𝒜 F ht).loops
          (exists_loopTorsorClass_eq_chartedClass hH 𝒜 F ht)) :=
  nonempty_grassmannianLoops_hom hH 𝒜 F hL (T := chartedFibreι hH 𝒜 F x) (fun a => a.property)
    (fun a => span_pointCoordinate ht a.obj.property) _
    (fun {a b} f => map_pointCoordinate ht a.obj.property b.obj.property f.hom.hom.hom)
    fun a _ hs => (Functor.map_id_apply _ _ _).trans
      (loopTorsorClass_framedChart ht a.obj.property hs)

end Rational

section Open

open SatakeTheory.OpenWindow

variable {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)

omit [Algebra.FinitePresentation k H] in
variable (V) in
/-- The charted points over an open subset of the curve, in the Grassmannian. -/
@[reducible] def chartedOpenι : (chartedOpen V 𝒜 F hH).toBasedCategory ⥤ᵇ
    (grassmannianGerbe k H X 0).toBasedCategory :=
  (restrictPointsι (openGrassmannian H V) (isChartedIn V 𝒜 F) (isChartedIn.map hH)).comp
    (openGrassmannianι H V)

/-- **The loops of charted points over an open subset** with a coordinate are those of their
classes. -/
theorem nonempty_openLoops_hom :
    Nonempty ((grassmannianLoops hH 𝒜 F hL (chartedOpenι hH 𝒜 F V) fun a => a.property).comp
      ((BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory).comp
        (LoopChain.restrict ![0, 1])) ⟶ (chartedMovingClass hV hs hH 𝒜 F).loops
          (exists_loopTorsorClass_eq_movingClass hV hs hH 𝒜 F)) :=
  nonempty_grassmannianLoops_hom hH 𝒜 F hL (T := chartedOpenι hH 𝒜 F V) (fun a => a.property)
    (fun a => span_openCoordinate a.obj.property.isDiscIn hV hs) _
    (fun {a b} f => map_openCoordinate s a.obj.property.isDiscIn b.obj.property.isDiscIn
      (wholeDiscHom f.hom.hom.hom.hom.chain))
    fun a _ ht => (Functor.map_id_apply _ _ _).trans
      (loopTorsorClass_framedChart hV hs a.obj.property ht)

end Open

end SatakeTheory

end
