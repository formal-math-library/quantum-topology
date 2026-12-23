/-
The diagrams at the start of the values of strings and of 1-morphisms.
-/
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.TransformationPaths
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.WrittenStrings

/-!
# Diagrams at the start of values

The diagram of the values of the image of a string starts at that of its first level diagram, and
the ends of a 1-morphism have the diagrams of its source and target.

## Main definitions and results

* `Supplements.startDiagram`: the diagram at the start of the maps and of the chains.
* `Supplements.startDiagram_partDiagram`: the start of the image of a string.
* `Supplements.startDiagram_end`: the ends of a 1-morphism.
-/

universe w u v v' v''

noncomputable section

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (snd)
open Published2.DuskinNerve ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Diagrams

namespace Supplements

section Start

variable {B : Type v} [Bicategory.{v', v''} B]

/-- The diagram at a vertex of the second factor. -/
theorem curryObj_eq {A : SSet.{u}} {n : ℕ} (Z : Diagram (MonoidalCategoryStruct.tensorObj A Δ[n]) B)
    (i : Fin (n + 1)) : Curry.obj Z (SSet.stdSimplex.obj₀Equiv.symm i) =
      ⟨Z.comap (inclAt A (SSet.stdSimplex.obj₀Equiv.symm i))⟩ :=
  congrArg Diagrams.mk (Diagram.ext_heq (fun _ => rfl)
    (fun _ => Z.map_heq (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)))
    fun _ => Z.comp_heq (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)))

/-- Including at a vertex before a product of maps. -/
theorem inclAt_comp_map {A A' D D' : SSet.{u}} (f : A' ⟶ A) (d : D' ⟶ D) (v : D' _⦋0⦌) :
    inclAt A' v ≫ (f ⊗ₘ d) = f ≫ inclAt A (d.app _ v) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [inclAt]
  · have h₁ : inclAt A' v ≫ (f ⊗ₘ d) ≫ snd A D = SSet.const (d.app _ v) := by simp [inclAt]
    have h₂ : (f ≫ inclAt A (d.app _ v)) ≫ snd A D = SSet.const (d.app _ v) := by simp [inclAt]
    rw [Category.assoc, h₁, h₂]

variable {K K' : Fin (1 + 1 + 1) → SimplexCategory}

/-- The diagram at the start of the maps and of the chains. -/
abbrev startDiagram (D : Diagram (cellShape.{u} K) (Chains B (K 2))) :
    Diagrams (NDelta.over.{u} fun _ : Fin 1 => K 0) B :=
  ⟨Chains.eval 0 (D.comap (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm 0)))⟩

/-- The diagrams at the start are natural. -/
theorem startDiagram_map (w : K' ⟶ K) (h₁ : (w 1).toOrderHom 0 = 0) (h₂ : (w 2).toOrderHom 0 = 0)
    (D : Diagram (cellShape.{u} K) (Chains B (K 2))) :
    startDiagram (Chains.reindex (w 2) (D.comap (cellShapeMap w))) =
      restrictObj ((NDelta.overFunctor.{u} 1).map fun _ => w 0) (startDiagram D) := by
  have e : inclAt (NDelta.over.{u} fun _ : Fin 1 => K' 0) (SSet.stdSimplex.obj₀Equiv.symm 0) ≫
      cellShapeMap.{u} w = (NDelta.overFunctor.{u} 1).map (fun _ => w 0) ≫
        inclAt _ (SSet.stdSimplex.obj₀Equiv.symm 0) := by
    have h : (SSet.stdSimplex.{u}.map (w 1)).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) =
        SSet.stdSimplex.obj₀Equiv.symm 0 :=
      SSet.stdSimplex.ext _ _ fun _ => h₁
    exact (inclAt_comp_map _ _ _).trans (congrArg (fun v => _ ≫ inclAt _ v) h)
  have h : Chains.eval 0 (Chains.reindex (w 2) (D.comap (cellShapeMap w))) =
      Chains.eval 0 (D.comap (cellShapeMap w)) :=
    congrArg (fun i => Chains.eval i (D.comap (cellShapeMap w))) h₂
  refine congrArg Diagrams.mk ((congrArg (Diagram.comap (inclAt _
    (SSet.stdSimplex.obj₀Equiv.symm 0))) h).trans ?_)
  exact congrArg (fun φ => Diagram.comap φ (Chains.eval 0 D)) e

/-- Restricting along the map of an identity. -/
theorem restrictObj_map_eq {I : Fin 1 → SimplexCategory}
    {f : I ⟶ I} (hf : f = 𝟙 I) (D : Diagrams (NDelta.over.{u} I) B) :
    restrictObj ((NDelta.overFunctor.{u} 1).map f) D = D := by
  subst hf
  exact congrArg (fun φ => restrictObj φ D) ((NDelta.overFunctor.{u} 1).map_id I)

end Start

section Strings

open Canon.GammaSpace Canon.MultiSimplicialSpace
open BraidedDualizability.BrTensModel.Small (UTrans)
open ComparisonTheorems.TCPresentation.Points ComparisonTheorems.TCPresentation.StrongArrows

variable {k : Type w} [Field k] {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (hι : IsAlgRowsEmbedding (rexProj k) ι)
  {U : UTrans (normalMorita k).stringSpace.anchored (toGammaSpace Y)} (hU : WritesStrings ι U)

/-- The diagram at the start of the image of a string is that of the first level diagram. -/
theorem startDiagram_partDiagram {K : Fin (1 + 1 + 1) → SimplexCategory}
    (x : ((normalMorita k).stringSpace.anchored.obj (Canon.SegalGamma.mk 1, op K)) _⦋0⦌) :
    startDiagram (partDiagram ι (tensorPart.inclusion ι)
        (((tensorPartTrans hι hU.writesLevels).app (Canon.SegalGamma.mk 1, op K)).app _ x)) =
      levelDiagram (chainPlaces (K 0).len) (firstLevel x).1 := by
  obtain ⟨V, X, h⟩ := exists_comp_stringIncl_eq (stringChain x.1)
  have hX := isNormal_of_comp_eq h
  have hV : V 0 = firstLevel x :=
    congrFun (congrArg Sigma.fst (Functor.congr_obj h (0 : Fin ((K 2).len + 1)))) 0
  rw [hU.partDiagram_eq hι x h hX, ← hV]
  have key := (curryObj_eq _ 0).symm.trans (curry_obj (chainPlaces (K 0).len) X hX 0)
  exact congrArg (fun D : Diagrams _ (Chains (RexOp.{w} k) (K 2)) =>
    (⟨Chains.eval 0 D.as⟩ : Diagrams _ _)) key

/-- The diagrams at the start of the values are natural. -/
theorem startDiagram_partDiagram_map {T : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
    (i : T ⟶ Y) {K K' : Fin (1 + 1 + 1) → SimplexCategory} (w : K' ⟶ K)
    (h₁ : (w 1).toOrderHom 0 = 0) (h₂ : (w 2).toOrderHom 0 = 0)
    (y : ((T.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    startDiagram (partDiagram ι i (((T.obj (1 : ℕ)).map w.op).app _ y)) =
      restrictObj ((NDelta.overFunctor.{w + 2} 1).map fun _ => w 0)
        (startDiagram (partDiagram ι i y)) := by
  have h : (((i ≫ ι).app (1 : ℕ)).app (op K')).app _ (((T.obj (1 : ℕ)).map w.op).app _ y) =
      (((rowsAmbient (rows (RexOp.{w} k)) 1).obj (1 : ℕ)).map w.op).app _
        ((((i ≫ ι).app (1 : ℕ)).app (op K)).app _ y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (((i ≫ ι).app (1 : ℕ)).naturality w.op) _) y
  exact (congrArg (fun y => startDiagram (cellDiagram y)) h).trans
    ((congrArg startDiagram (cellDiagram_map w _)).trans (startDiagram_map w h₁ h₂ _))

/-- The diagrams at the start of degenerate values of objects are those of the objects. -/
theorem startDiagram_objectSimplex {T : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
    (i : T ⟶ Y) (x : ((toGammaSpace T).level 1).Object) :
    startDiagram (partDiagram ι i (K := (Canon.MultiSimplex.cons 2).obj
        (⦋0⦌, Canon.MultiSimplex.zero 2)) (objectSimplex x (Canon.MultiSimplex.zero 2))) =
      startDiagram (partDiagram ι i (K := Canon.MultiSimplex.zero 3) x) := by
  have hw : ((toGammaSpace T).level 1).map (Canon.MultiSimplex.toZero
      ((Canon.MultiSimplex.cons 2).obj (⦋0⦌, Canon.MultiSimplex.zero 2))).op =
      (T.obj (1 : ℕ)).map (Canon.MultiSimplex.toZero
        ((Canon.MultiSimplex.cons 2).obj (⦋0⦌, Canon.MultiSimplex.zero 2))).op :=
    toGammaSpace_level_map 1 _
  have h := startDiagram_partDiagram_map (ι := ι) i (Canon.MultiSimplex.toZero
      ((Canon.MultiSimplex.cons 2).obj (⦋0⦌, Canon.MultiSimplex.zero 2))) rfl rfl x
  rw [← hw] at h
  exact h.trans (restrictObj_map_eq (I := fun _ => ⦋0⦌) (f := fun _ =>
    Canon.MultiSimplex.toZero ((Canon.MultiSimplex.cons 2).obj
      (⦋0⦌, Canon.MultiSimplex.zero 2)) 0) (funext fun _ => SimplexCategory.hom_zero_zero _) _)

/-- The diagram at the start of an end of a 1-morphism. -/
theorem startDiagram_end {T : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
    (i : T ⟶ Y) {x y : ((toGammaSpace T).level 1).Object} (z : (Hom x y).Object) (p : Fin 2) :
    restrictObj (endMap p) (startDiagram (partDiagram ι i (K := oneIndex) z.1)) =
      startDiagram (partDiagram ι i (K := Canon.MultiSimplex.zero 3) (![y, x] p)) := by
  have hw : ((toGammaSpace T).level 1).map (endIndex p).op = (T.obj (1 : ℕ)).map (endIndex p).op :=
    toGammaSpace_level_map 1 (endIndex p).op
  have hz : ((T.obj (1 : ℕ)).map (endIndex p).op).app _ z.1 =
      objectSimplex (![y, x] p) (Canon.MultiSimplex.zero 2) := by
    rw [← hw]
    refine ((mem_homSubcomplex_iff_ends _).1 z.2 p).trans ?_
    rw [SimplexCategory.hom_zero_zero (SimplexCategory.const _ _ 0), op_id,
      CategoryTheory.Functor.map_id]
    rfl
  have h := startDiagram_partDiagram_map (ι := ι) i (endIndex p) rfl rfl z.1
  rw [hz] at h
  exact h.symm.trans (startDiagram_objectSimplex i _)

end Strings

end Supplements
