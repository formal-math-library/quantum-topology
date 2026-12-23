import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SectionAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.TrivialArrows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.TrivialEnds
import Canon.Lemmas.FurtherNotions.ModuleTensor.Proofs.FunctorRestriction

/-!
# Arrows between trivial algebras have adjoints

In a Morita category an arrow between trivial algebras is an object of the symmetric monoidal
infinity-category.  If the object is dualisable, then the arrow has a right adjoint.

## Main results

* `Supplements.PointedMorita.hasRightAdjointArrow_of_trivialEnds`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat

noncomputable section

namespace Supplements

/-- The values of a map of simplicial subsets that comes from a map. -/
theorem app_val_of_comp_ι {X Y : SSet.{u}} {A : X.Subcomplex} {B : Y.Subcomplex}
    {g : (A : SSet.{u}) ⟶ (B : SSet.{u})} {φ : X ⟶ Y} (e : g ≫ B.ι = A.ι ≫ φ)
    (d : SimplexCategoryᵒᵖ) (y : (A : SSet.{u}).obj d) : (g.app d y).1 = φ.app d y.1 := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app e d) y
  exact h

/-- The diagram of a restricted algebra. -/
theorem homVertexEquiv_symm_restrAlg {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    {P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop} (h : PredStable p P)
    {I J : Fin n → SimplexCategory} (f : I ⟶ J) (y : (predAlg p P J : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv (NDelta.over.{u} I) C).symm ((restrAlg h f).app (op ⦋0⦌) y).1 =
      (NDelta.overFunctor.{u} n).map f ≫ (homVertexEquiv (NDelta.over.{u} J) C).symm y.1 := by
  have e : restrAlg h f ≫ (predAlg p P I).ι = (predAlg p P J).ι ≫
      (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map f)).app C := SSet.Subcomplex.lift_ι _ _
  have e' : ((restrAlg h f).app (op ⦋0⦌) y).1 =
      ((MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map f)).app C).app (op ⦋0⦌) y.1 :=
    app_val_of_comp_ι e (op ⦋0⦌) y
  rw [e']
  exact FurtherNotions.homVertexEquiv_symm_pre ((NDelta.overFunctor.{u} n).map f) y.1

namespace PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V}

section Diagrams

variable {n : ℕ} (P : PointedMorita q w n) (h : IsPointing q w) (hn : 1 ≤ n) {k : ℕ}
  (x : lastFamily (P.plain.obj (1 : ℕ)) _⦋k⦌ _⦋0⦌)

/-- The diagram of a simplex lies over the sets of cells. -/
theorem diagram_comp : P.diagram h hn x ≫ q = NDelta.overProj.{u} _ ≫ NDelta.cut.{u} n := by
  rw [diagram, Category.assoc, powerValue_comp h.isSymmetricMonoidal.isCoCartesianFibration,
    ← Category.assoc]
  exact congrArg (· ≫ NDelta.cut.{u} n)
    (sectionsWith_vertex ((P.familyIso h hn).hom.app (op ⦋k⦌) |>.app _ x)).1

/-- The diagram of a simplex sends inert edges to coCartesian ones. -/
theorem isCoCartesianEdge_diagram_of_isInertEdge
    (e : (NDelta.over.{u} ((lastShape n).obj ⦋k⦌)) _⦋1⦌)
    (he : NDelta.IsInertEdge ((NDelta.overProj.{u} _).app _ e)) :
    IsCoCartesianEdge q ((P.diagram h hn x).app _ e) := by
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  have hM := (sectionsWith_vertex ((P.familyIso h hn).hom.app (op ⦋k⦌) |>.app _ x)).2
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact (isCoCartesianEdge_powerValue_iff hq _).2
    (hM.2.2.1.2 _ (isCoCartesianEdge_nerveMap_over_forget_op _ f) he)

/-- The diagram of a face. -/
theorem diagram_map {l : ℕ} (f : ⦋l⦌ ⟶ ⦋k⦌) :
    P.diagram h hn (((lastFamily (P.plain.obj (1 : ℕ))).map f.op).app _ x) =
      (NDelta.overFunctor.{u} n).map ((lastShape n).map f) ≫ P.diagram h hn x := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app ((P.familyIso h hn).hom.naturality f.op)
    (op ⦋0⦌)) x
  have e' := homVertexEquiv_symm_restrAlg ((exists_predStable_deltaPower
    h.isMonoidalFibration.base hn h.isMonoidalFibration.good).1 (1 : ℕ)) ((lastShape n).map f)
      ((P.familyIso h hn).hom.app (op ⦋k⦌) |>.app _ x)
  exact (congrArg (fun y : (composite q (1 : ℕ) ((lastShape n).obj ⦋l⦌)) _⦋0⦌ =>
    (homVertexEquiv _ _).symm y.1 ≫ powerValue q n) e).trans
      ((congrArg (· ≫ powerValue q n) e').trans (Category.assoc _ _ _))

end Diagrams

/-- **An arrow between trivial algebras has a right adjoint** if its underlying object is
dualisable. -/
theorem hasRightAdjointArrow_of_trivialEnds (P : PointedMorita q w 1) (h : IsPointing q w)
    (x : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌)
    (hx : ∀ (i : Fin 2) e, IsCoCartesianEdge q ((P.diagram h le_rfl
      (((lastFamily (P.plain.obj (1 : ℕ))).δ i).app _ x)).app (op ⦋1⦌) e))
    (v : (underlying q : SSet.{u}) _⦋0⦌)
    (hv : (P.diagram h le_rfl x).app (op ⦋0⦌) (nerveEquiv.symm (op (Over.mk (𝟙 _)))) = v.1)
    (hd : IsDualisable q v) : HasRightAdjointArrow x := by
  have hq := h.isSymmetricMonoidal
  have hx' (i : Fin 2) (e) : IsCoCartesianEdge q (((NDelta.overFunctor.{u} 1).map
      (fun _ => SimplexCategory.δ i) ≫ P.diagram h le_rfl x).app (op ⦋1⦌) e) :=
    (congrArg (fun D => IsCoCartesianEdge q (D.app (op ⦋1⦌) e))
      (P.diagram_map h le_rfl x (SimplexCategory.δ i))).mp (hx i e)
  obtain ⟨σ, rfl, e, he⟩ := P.exists_section_isInvertibleEdge h (isCoCartesianEdge_of_ends hq
    (P.diagram_comp h le_rfl x) (P.isCoCartesianEdge_diagram_of_isInertEdge h le_rfl x) hx') v hv
  exact .of_isInvertibleEdge e he
    ((hasRightAdjointArrow_gammaSections hq σ hd).map (P.ofSections h))

end PointedMorita

end Supplements

end
