import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ClassLoops
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.FramedCharts
import Canon.Lemmas.SatakeTheory.OpenWindow.Proofs.ChartedOpen

/-!
# Loops of points of the Grassmannian from chosen charts

Let the points of a prestack be points of the Grassmannian of one point whose chains have charts,
with coordinates that maps keep.  The loops of any choice of charts are then those of the classes
of the points, up to a change of the coordinate and of the frames.

## Main definitions and results

* `SatakeTheory.OpenWindow.NaturalClass.nonempty_loops_hom`: chains of loops with given classes.
* `SatakeTheory.OneLabel.chartedLoops`: the loops of the chosen charts.
* `SatakeTheory.OneLabel.nonempty_chartedLoops_hom`: they are those of the classes.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory.ChainMoves LanglandsTheory.LoopFamilies DerivedGeometry LanglandsTheory
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.FactorisationOperation (identity Label)
open SatakeTheory.PointFibre (lastNode)

namespace SatakeTheory

namespace OpenWindow.NaturalClass

open SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {P : ClassicalPrestack k} {c : NaturalClass H P}
  (h : ∀ a, ∃ g, loopTorsorClass k H (P.p.obj a) g = c.cls a)
  {ℓ : P.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H (Fin 2)}

/-- The map to the chain of a class from a chain with this class. -/
def toLoopsAt {a : P.obj} {L : LoopChain k H (Fin 2)} (e : L.base = P.p.obj a) (h₀ : L.loop 0 = 1)
    (h₁ : (torsorGrassmannian (hopfGroup k H)).map (eqToHom e)
      (loopTorsorClass k H L.base (L.loop 1)) = c.cls a) : LoopChain.Hom L (c.loopsAt h a) where
  change := DiscChange.ofUnit (eqToHom e) 1
  shift := 1
  isArc := Fin.forall_fin_two.2 ⟨mem_range_of_map_loopTorsorClass
      ((OneLabel.map_loopTorsorClass _ _).trans
        (congrArg _ ((congrArg _ h₀).trans (map_one _)))),
    mem_range_of_map_loopTorsorClass (h₁.trans (h a).choose_spec.symm)⟩

/-- **Chains of two bundles with the classes of the points** map to those of the classes, when maps
of points change neither the coordinate nor the frame off the point. -/
theorem nonempty_loops_hom
    (hc : ∀ {a b : P.obj} (f : a ⟶ b), LoopChain.Hom.change (ℓ.map f) =
      DiscChange.ofUnit (LoopChain.Hom.change (ℓ.map f)).base 1)
    (hs : ∀ {a b : P.obj} (f : a ⟶ b), LoopChain.Hom.shift (ℓ.map f) = 1)
    (h₀ : ∀ a, LoopChain.loop (ℓ.obj a) 0 = 1)
    (h₁ : ∀ a, (torsorGrassmannian (hopfGroup k H)).map (eqToHom (ℓ.w_obj a))
      (loopTorsorClass k H _ (LoopChain.loop (ℓ.obj a) 1)) = c.cls a) :
    Nonempty (ℓ ⟶ c.loops h) := by
  refine ⟨{ toNatTrans :=
              { app a := c.toLoopsAt h (ℓ.w_obj a) (h₀ a) (h₁ a)
                naturality a b f := LoopChain.Hom.ext ?_ ?_ }
            isHomLift' a := IsHomLift.of_fac' _ _ _ (ℓ.w_obj a) rfl ?_ }⟩
  · have key {F G : P.obj ⥤ CommAlgCat.{u} k} (w : F = G) :
        F.map f ≫ eqToHom (congrArg (·.obj b) w) = eqToHom (congrArg (·.obj a) w) ≫ G.map f := by
      subst w
      simp
    exact (congrArg (DiscChange.comp · _) (hc f)).trans ((DiscChange.ofUnit_comp_one _ _).symm.trans
      ((congrArg (DiscChange.ofUnit · 1) (key ℓ.w)).trans (DiscChange.ofUnit_comp_one _ _)))
  · refine (congrArg (_ * ·) ((congrArg _ (hs f)).trans (map_one _))).trans ?_
    exact (congrArg (_ * ·) (map_one _)).symm
  · rw [Category.id_comp]
    exact (Category.comp_id _).symm

end OpenWindow.NaturalClass

namespace OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

local instance : Subsingleton (Label (identity (heckeColour.{u} 0))) :=
  inferInstanceAs (Subsingleton (Fin 1))

/-- The bundles at the start and at the end of the chains of the points. -/
@[reducible] def startEnd : Fin 2 → ChainNode (identity (heckeColour.{u} 0)) :=
  ![ChainPoint.startNode rfl, ChainPoint.endNode rfl]

variable [IsAlgClosed k] {Q : ClassicalPrestack k}
  (T : Q.toBasedCategory ⥤ᵇ (grassmannianGerbe k H X 0).toBasedCategory)

/-- The point of the Grassmannian of a point. -/
@[reducible] def pointAt (a : Q.obj) : RootedGrassmannianPoint k H X 0 :=
  (T.obj a : (grassmannianGerbe k H X 0).obj).obj

variable
  {coord : ∀ a : Q.obj, (functionsFunctor.obj (wholeDisc (pointAt T a).point.chain) : Type u)}
  (hcoord : ∀ a, graphsFunctionsIdeal (wholeDisc (pointAt T a).point.chain) =
    Ideal.span {coord a})
  {sec : ∀ a, Disc (pointAt T a).point.chain (lastNode (pointAt T a)) ⟶
    ((pointAt T a).point.chain.torsor (lastNode (pointAt T a))).tot}
  (hsec : ∀ a, sec a ≫ ((pointAt T a).point.chain.torsor (lastNode (pointAt T a))).proj = 𝟙 _)

/-- The charts of points with coordinates and sections. -/
def framedCharts : Q.obj ⥤ ChartedChain.{u, 0, u + 1} X H (Fin 2) where
  obj a := framedChart (hcoord a) (hsec a)
  map {a b} f := framedHom (hcoord a) (hsec a) (hcoord b) (hsec b)
    (T.map f : (T.obj a : (grassmannianGerbe k H X 0).obj) ⟶ T.obj b).hom
  map_id a := ChartedChain.Hom.ext (congrArg (fun φ : (T.obj a : (grassmannianGerbe k H X 0).obj) ⟶
    T.obj a => φ.hom.hom.chain) (T.map_id a))
  map_comp {a _ c} f g := ChartedChain.Hom.ext (congrArg
    (fun φ : (T.obj a : (grassmannianGerbe k H X 0).obj) ⟶ T.obj c => φ.hom.hom.chain)
      (T.map_comp f g))

/-- Their loops. -/
def framedLoops : Q.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H (Fin 2) where
  toFunctor := framedCharts T hcoord hsec ⋙ ChartedChain.toLoops
  w := T.w

variable (k H X) in
/-- **The loops of the chosen charts.** -/
def chartedLoops : (chartedChains k H X startEnd).toBasedCategory ⥤ᵇ
    LoopChain.overAlgebras k H (Fin 2) where
  toFunctor := toCharted startEnd rfl ⋙ ChartedChain.toLoops
  w := rfl

variable {T}
  (hT : ∀ a : Q.obj,
    isCharted k H X startEnd ((OpenWindow.grassmannianChains k H X).obj (T.obj a)))

/-- The chains of points with a chart. -/
def chartedPoints : Q.toBasedCategory ⥤ᵇ (chartedChains k H X startEnd).toBasedCategory where
  toFunctor := ObjectProperty.lift _ (T.comp (OpenWindow.grassmannianChains k H X)).toFunctor hT
  w := T.w

/-- The identity of the chain as a map of charts. -/
def chosenHom (a : Q.obj) : (toCharted startEnd rfl).obj ((chartedPoints hT).obj a) ⟶
    (framedCharts T hcoord hsec).obj a :=
  have h := nodeAt_endNodes (pointAt T a).operation_eq.symm rfl (pointAt T a).isHecke
  { chain := 𝟙 (pointAt T a).point.chain
    cut_le := Fin.forall_fin_two.2
      ⟨(congrArg (aroundAll · ∅) h.1).le.trans (ChainNode.lift_id _).ge,
        (congrArg (aroundAll · ∅) h.2).le.trans (ChainNode.lift_id _).ge⟩
    top_le := (ChainNode.lift_id _).ge }

/-- The chosen charts give the loops of the charts with the trivialisation. -/
def chartedLoopsHom : (chartedPoints hT).comp (chartedLoops k H X) ⟶ framedLoops T hcoord hsec where
  toNatTrans :=
    { app a := ChartedChain.toLoops.map (chosenHom hcoord hsec hT a)
      naturality _ _ _ := (ChartedChain.toLoops.map_comp _ _).symm.trans
        ((congrArg ChartedChain.toLoops.map (ChartedChain.Hom.ext
          ((Category.comp_id _).trans (Category.id_comp _).symm))).trans
            (ChartedChain.toLoops.map_comp _ _)) }
  isHomLift' a := IsHomLift.of_fac' _ _ _ (T.w_obj a) (T.w_obj a) (by
    rw [Category.id_comp]
    exact (eqToHom_trans (T.w_obj a) (T.w_obj a).symm).symm)

variable [Algebra.FinitePresentation k H] {c : OpenWindow.NaturalClass H Q}
  (h : ∀ a, ∃ g, loopTorsorClass k H (Q.p.obj a) g = c.cls a)

include hcoord hsec in
/-- **The loops of the chosen charts are those of the classes**, when maps of points keep the
coordinates. -/
theorem nonempty_chartedLoops_hom
    (hmap : ∀ {a b : Q.obj} (f : a ⟶ b), (functionsFunctor.map (wholeDiscHom
      (RootedGrassmannianPoint.Hom.hom (T.map f : (T.obj a : (grassmannianGerbe k H X 0).obj) ⟶
        T.obj b).hom).chain)).hom (coord a) = coord b)
    (hcls : ∀ a, (torsorGrassmannian (hopfGroup k H)).map (eqToHom (T.w_obj a))
      (loopTorsorClass k H _ ((framedChart (hcoord a) (hsec a)).loop 1)) = c.cls a) :
    Nonempty ((chartedPoints hT).comp ((chartedLoops k H X).comp (LoopChain.restrict ![0, 1])) ⟶
      c.loops h) := by
  obtain ⟨γ⟩ := c.nonempty_loops_hom h
    (ℓ := (framedLoops T hcoord hsec).comp (LoopChain.restrict ![0, 1]))
    (fun f => change_framedHom _ (hmap f)) (fun _ => shift_framedHom _)
    (fun a => loop_framedChart_zero (hs := hsec a)) hcls
  exact ⟨BasedCategory.whiskerRight (chartedLoopsHom hcoord hsec hT) (LoopChain.restrict ![0, 1]) ≫
    γ⟩

end OneLabel

end SatakeTheory

end
