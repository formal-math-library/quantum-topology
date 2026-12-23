/-
The 3-morphisms of spaces of composite algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.Faithful
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.ConstantEnds
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.ConstantSimplices
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.DiagramRestrictions

/-!
# The 3-morphisms of spaces of composite algebras

The 3-morphisms between two 2-morphisms of composite algebras form a discrete space: each simplex is
constant.  Their diagrams have the same ends, and each 3-morphism is determined by its diagram.

## Main definitions and results

* `Supplements.threeIncl`: the inclusion of the 3-morphisms into the cells.
* `Supplements.exists_threeMorphism_eq_const`: the simplices are constant.
* `Supplements.threeDiagram`, `Supplements.eq_of_threeDiagram_eq`: a 3-morphism is determined by
  its diagram.
-/

universe w u

noncomputable section

open CategoryTheory Opposite Simplicial SSet InfinityCat HigherCat HigherCat.Bridge MonoidalCategory
open Canon.MultiSimplicialSpace Published2.DuskinNerve
open Canon (MultiSimplex MultiSimplicialSpace)
open ComparisonTheorems.TCPresentation

namespace Supplements

section

variable {X : MultiSimplicialSpace.{u} 3} {x y : X.Object} {f g : (Hom x y).Object}
  (F G : (Hom f g).Object)

/-- The inclusion of the space of 3-morphisms into that of the cells. -/
def threeIncl : (Hom F G).obj (op (MultiSimplex.zero 0)) ⟶ X.obj (op (triple ⦋1⦌ ⦋1⦌ ⦋1⦌)) :=
  ((homι F G).app _ ≫ (homι f g).app _) ≫ (homι x y).app _

/-- The 3-morphisms have constant ends in all directions. -/
theorem hasConstantEnds_threeIncl (i : Fin 3) : HasConstantEnds X i (threeIncl F G) :=
  match i with
  | 0 => (hasConstantEnds_homι x y _).comp ((homι F G).app _ ≫ (homι f g).app _)
  | 1 => HasConstantEnds.succ (i := 0) ((hasConstantEnds_homι f g _).comp ((homι F G).app _))
  | 2 => HasConstantEnds.succ (i := 1) (HasConstantEnds.succ (i := 0) (hasConstantEnds_homι F G _))

/-- The morphisms are among the simplices of their space. -/
theorem mono_homι {n : ℕ} {X : MultiSimplicialSpace.{u} (n + 1)} (x y : X.Object)
    (k : (MultiSimplex n)ᵒᵖ) : Mono ((homι x y).app k) :=
  inferInstanceAs (Mono (homSubcomplex x y k.unop).ι)

/-- The 3-morphisms are among the cells. -/
theorem mono_threeIncl : Mono (threeIncl F G) :=
  have h₁ := mono_homι F G (op (MultiSimplex.zero 0))
  have h₂ := mono_homι f g (op ((MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0)))
  have h₃ := mono_homι x y (op ((MultiSimplex.cons 1).obj (⦋1⦌,
    (MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0))))
  @mono_comp _ _ _ _ _ _ (@mono_comp _ _ _ _ _ _ h₁ _ h₂) _ h₃

variable {F G} in
/-- The 3-morphisms with given source and target have the same restrictions to the ends. -/
theorem map_threeIncl_eq (z z' : (Hom F G).Object) (i : Fin 3) {K : MultiSimplex 3}
    (w : K ⟶ triple ⦋1⦌ ⦋1⦌ ⦋1⦌) (h : K i = ⦋0⦌) :
    (X.map w.op).app _ ((threeIncl F G).app _ z) = (X.map w.op).app _ ((threeIncl F G).app _ z') :=
  (hasConstantEnds_threeIncl F G i).map_eq w h z z'

end

section Diagrams

universe v v' v''

variable {B : Type v} [Bicategory.{v', v''} B] {X : MultiSimplicialSpace.{max v v' v''} 3}
  (j : X ⟶ (rowsAmbient (rows B) 1).obj (1 : ℕ)) {x y : X.Object} {f g : (Hom x y).Object}
  {F G : (Hom f g).Object}

/-- The diagram of a 3-morphism. -/
abbrev threeDiagram (z : (Hom F G).Object) :
    Diagram (cellShape (triple ⦋1⦌ ⦋1⦌ ⦋1⦌)) (Chains B ⦋1⦌) :=
  pointDiagram j ((threeIncl F G).app _ z)

variable (z z' : (Hom F G).Object)

/-- The diagrams of the 3-morphisms with given source and target agree at the places. -/
theorem eval_threeDiagram_eq (p : Fin 2) :
    Chains.eval p (threeDiagram j z) = Chains.eval p (threeDiagram j z') :=
  eval_eq_of_reindex p (reindex_pointDiagram_eq (map_threeIncl_eq z z' 2 (tripleMap _ _ _) rfl))

/-- The diagrams of the 3-morphisms with given source and target agree at the ends of the maps. -/
theorem comap_inclAt_threeDiagram_eq (p : Fin 2) :
    (threeDiagram j z).comap (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm p)) =
      (threeDiagram j z').comap (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm p)) :=
  comap_inclAt_eq p (reindex_pointDiagram_eq (map_threeIncl_eq z z' 1 (tripleMap _ _ _) rfl))

/-- The diagrams of the 3-morphisms with given source and target agree at the ends of the
algebras. -/
theorem comap_endMap_threeDiagram_eq (p : Fin 2) :
    (threeDiagram j z).comap (endMap p ▷ Δ[1]) = (threeDiagram j z').comap (endMap p ▷ Δ[1]) :=
  comap_endMap_eq p (reindex_pointDiagram_eq (map_threeIncl_eq z z' 0 (tripleMap _ _ _) rfl))

end Diagrams

variable {k : Type w} [Field k] {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (hι : IsAlgRowsEmbedding (rexProj k) ι)
  {X : MultiSimplicialSpace.{w + 2} 3} {j : X ⟶ Y.obj (1 : ℕ)} (hj : ∀ K, Mono (j.app K))
  {x y : X.Object} {f g : (Hom x y).Object} {F G : (Hom f g).Object}

include hι hj

/-- The space of 3-morphisms with given source and target is discrete. -/
theorem exists_threeMorphism_eq_const (p : ℕ)
    (σ : Δ[p] ⟶ (Hom F G).obj (op (MultiSimplex.zero 0))) : ∃ v, σ = SSet.const v := by
  have h (i : Fin 3) := ((hasConstantEnds_threeIncl F G i).comp σ).map j
  exact exists_eq_const_of_comp (mono_threeIncl F G) (exists_eq_const_of_comp (hj _)
    (exists_eq_const hι (z := (σ ≫ threeIncl F G) ≫ j.app _) rfl (fun w h' => h 2 w h')
      fun w h' => h 1 w h'))

/-- The 3-morphisms of one component are equal. -/
theorem threeMorphism_eq_of_π₀_eq {z z' : (Hom F G).Object} (h : SSet.π₀.mk z = SSet.π₀.mk z') :
    z = z' :=
  π₀_mk_injective (exists_threeMorphism_eq_const hι hj) h

/-- The components of the space of 3-morphisms with given source and target are contractible. -/
theorem isWeakEquivalence_threeMorphism (z : (Hom F G).Object) : Canon.IsWeakEquivalence
    (Limits.terminal.from (Canon.componentsSubcomplex _ {SSet.π₀.mk z} : SSet)) :=
  isWeakEquivalence_component (exists_threeMorphism_eq_const hι hj) z

/-- A 3-morphism is determined by its diagram. -/
theorem eq_of_threeDiagram_eq {z z' : (Hom F G).Object}
    (h : threeDiagram (j ≫ ι.app (1 : ℕ)) z = threeDiagram (j ≫ ι.app (1 : ℕ)) z') : z = z' := by
  let m := threeIncl F G ≫ j.app _
  have hm : Mono m := @mono_comp _ _ _ _ _ _ (mono_threeIncl F G) _ (hj _)
  have he (i : Fin 3) {K : MultiSimplex 3} (w : K ⟶ triple ⦋1⦌ ⦋1⦌ ⦋1⦌) (h : K i = ⦋0⦌) :
      ((SSet.const z : Δ[0] ⟶ _) ≫ m) ≫ (Y.obj (1 : ℕ)).map w.op =
        ((SSet.const z' : Δ[0] ⟶ _) ≫ m) ≫ (Y.obj (1 : ℕ)).map w.op := by
    obtain ⟨v, hv⟩ := (hasConstantEnds_threeIncl F G i).map j w h
    have h' (z : (Hom F G).Object) : ((SSet.const z : Δ[0] ⟶ _) ≫ m) ≫ (Y.obj (1 : ℕ)).map w.op =
        SSet.const v := (Category.assoc _ _ _).trans (congrArg (SSet.const z ≫ ·) hv)
    exact (h' z).trans (h' z').symm
  have hv : pointValue (((j ≫ ι.app (1 : ℕ)).app _).app _ ((threeIncl F G).app _ z)) =
      pointValue (((j ≫ ι.app (1 : ℕ)).app _).app _ ((threeIncl F G).app _ z')) :=
    (cancel_epi (cellIncl _).hom).1 (Diagram.homEquiv.symm.injective h)
  have hc (z : (Hom F G).Object) : ((SSet.const z : Δ[0] ⟶ _) ≫ m) ≫ (ι.app (1 : ℕ)).app _ =
      SSet.const (((j ≫ ι.app (1 : ℕ)).app _).app _ ((threeIncl F G).app _ z)) :=
    (congrArg (· ≫ _) (SSet.const_comp z m)).trans (SSet.const_comp _ _)
  have hc' (z : (Hom F G).Object) : levelValue (((SSet.const z : Δ[0] ⟶ _) ≫ m) ≫
      (ι.app (1 : ℕ)).app _) = CartesianMonoidalCategory.fst _ _ ≫
        pointValue (((j ≫ ι.app (1 : ℕ)).app _).app _ ((threeIncl F G).app _ z)) :=
    (congrArg levelValue (hc z)).trans (levelValue_const _)
  have hz : (SSet.const z : Δ[0] ⟶ _) = SSet.const z' := (cancel_mono m).1
    (eq_of_levelValue_eq hι rfl (he 2) (he 1)
      ((hc' z).trans ((congrArg (_ ≫ ·) hv).trans (hc' z').symm)))
  have hz' := congrArg (fun φ => φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) hz
  exact (SSet.const_app_vertex _ _).symm.trans (hz'.trans (SSet.const_app_vertex _ _))

end Supplements
