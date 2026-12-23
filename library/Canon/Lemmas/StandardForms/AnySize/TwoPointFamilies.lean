import Canon.Lemmas.CobordismProgram.CalabiYau.TwoPointTarget
import Canon.Lemmas.StandardForms.AnySize.CounitCells
import Canon.Lemmas.StandardForms.AnySize.CutPaths

/-!
# Families in the contractible 2-category with two objects

In the contractible 2-category with two objects all points of a level are joined by paths, so a
homotopy coherent family of 2-morphisms over the round discs may have any of the two labels at each
place of its shape and over each disc.  Where it starts at the value of a theory on the circle it
becomes the counit of an adjunction.  Such families show which of the conditions on Calabi–Yau
objects follow from the others and which do not.

## Main definitions

* `StandardForms.AnySize.constTwoPoint`: the theory with the first label everywhere.
* `StandardForms.AnySize.labelledTwoPoint g`: the family with the labels `g`.

## Main results

* `StandardForms.AnySize.exists_isCounitOver_cut_twoPoint`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle
open CobordismProgram hiding IsCounitArrow pairLevels cellFamilies pathHoArrow pathMap
open CobordismLurie (liftGamma liftSSet)
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace StandardForms.AnySize

/-- In the contractible 2-category every 2-morphism from the composite of a pair to the identity at
its end is a counit. -/
theorem exists_isCounitOver_twoPoint
    {t : ((pairLevels (twoPointGamma.obj (1 : ℕ)) _⦋2⦌) _⦋0⦌) _⦋0⦌}
    {e : HoArrow (pairLevels (twoPointGamma.obj (1 : ℕ)) _⦋1⦌)}
    (hs : e.src = (((pairLevels (twoPointGamma.obj (1 : ℕ))).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) t)
    (ht : e.tgt = edgeOf (pairLevels (twoPointGamma.obj (1 : ℕ))) t 2 2) :
    ∃ a : ULift.{0} (Fin 2) → (twoPointGamma.obj (1 : ℕ)).Obj,
      IsCounitOver (onObjects.forget _ a) t e := by
  let Y := twoPointGamma.obj (1 : ℕ)
  let o : Y.Obj := nerveEquiv.symm (Codiscrete.mk (ULift.up false))
  obtain ⟨-, ω, η, ε, W₀, v₀, hadj, -, hs₀, -, hc₁, hc₂⟩ := isCounitOver_degenerate Y o
  obtain ⟨W, hWs, hWt⟩ := exists_twoPointArrow (a := ⦋2⦌) W₀.src t
  obtain ⟨v, hvs, hvt⟩ := exists_twoPointArrow (a := ⦋1⦌) (W.map ((pairLevels Y).δ 1)).src e.tgt
  refine ⟨fun _ => o, ht, ω, η, ε, W, v, hadj, isIso_twoPoint W, hWs.trans hs₀, hWt,
    isComposite_twoPoint _ _ _ ?_ hvs.symm hvt.symm, isComposite_twoPoint _ _ _ ?_ ?_ ?_⟩
  · exact (HoArrow.tgt_map _ _).trans ((congrArg _ hWt).trans hs.symm)
  · exact hc₂.endpoints.1.trans ((HoArrow.src_map _ _).trans ((congrArg _ hWs.symm).trans
      (HoArrow.src_map _ _).symm))
  · exact (hc₂.endpoints.2.1.symm.trans hc₁.endpoints.2.1).trans ((HoArrow.src_map _ _).trans
      ((congrArg _ hWs.symm).trans ((HoArrow.src_map _ _).symm.trans hvs.symm)))
  · exact (HoArrow.tgt_map _ _).trans ((congrArg _ hWt).trans (ht.symm.trans hvt.symm))

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- At a disc whose 2-morphism starts at the value of a theory on the circle it becomes a counit. -/
theorem exists_isCounitOver_cut_twoPoint {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
    {T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌}
    {Z₀ : (symmMonoidalFun (liftGamma.{0} (oneDimensional E))
      (twoPointGamma ⋙ truncation 1 1)).core _⦋0⦌}
    {η : (cellFamilies twoPointGamma (liftSSet.{0} (roundDiscs E : SSet.{0}))) _⦋0⦌}
    (h : (sourceArrow E twoPointGamma k η).tgt = (cutArrow E twoPointGamma T Z₀).tgt) :
    ∃ u v q e : HoArrow (pairLevels (twoPointGamma.obj (1 : ℕ)) _⦋1⦌),
      HoArrow.IsComposite u (sourceArrow E twoPointGamma k η) (cutArrow E twoPointGamma T Z₀) ∧
      HoArrow.IsComposite u (discCell E twoPointGamma k η) v ∧ q.IsIso ∧
      HoArrow.IsComposite v q e ∧ ∃ a : ULift.{0} (Fin 2) → (twoPointGamma.obj (1 : ℕ)).Obj,
        IsCounitOver (onObjects.forget _ a) (cutTriangle E twoPointGamma T Z₀) e := by
  obtain ⟨u, v, hu, hv⟩ := exists_isComposite_paths isSymmetricMonoidalComplete_twoPointGamma h
  obtain ⟨q, hqs, hqt⟩ := exists_twoPointArrow (a := ⦋1⦌) v.tgt
    (edgeOf (pairLevels (twoPointGamma.obj (1 : ℕ))) (cutTriangle E twoPointGamma T Z₀) 2 2)
  obtain ⟨e, hes, het⟩ := exists_twoPointArrow (a := ⦋1⦌) v.src
    (edgeOf (pairLevels (twoPointGamma.obj (1 : ℕ))) (cutTriangle E twoPointGamma T Z₀) 2 2)
  exact ⟨u, v, q, e, hu, hv, isIso_twoPoint q,
    isComposite_twoPoint _ _ _ hqs.symm hes.symm (hqt.trans het.symm),
    exists_isCounitOver_twoPoint (hes.trans (hv.endpoints.2.1.trans (hu.endpoints.2.1.symm.trans
      (cutPath_source E twoPointGamma T Z₀).symm))) het⟩

/-- The point of the contractible 2-category with the given label. -/
abbrev labelPoint (b : Bool) : (nerve (Codiscrete (ULift.{0} Bool))) _⦋0⦌ :=
  nerveEquiv.symm (Codiscrete.mk (ULift.up b))

/-- The theory whose values are all the first point. -/
def constTwoPoint : (symmMonoidalFun (liftGamma.{0} (oneDimensional E))
    (twoPointGamma ⋙ truncation 1 1)).core _⦋0⦌ :=
  ⟨codiscreteFamily (objectsDiagram (liftGamma.{0} (oneDimensional E))) fun _ _ => ULift.up false,
    codiscreteFamily_isCoherent _ _⟩

/-- The family of 2-morphisms with given labels. -/
def labelledTwoPoint
    (g : Ends × UnitalArrowShape → (roundDiscs E : SSet.{0}) _⦋0⦌ → Bool) :
    (cellFamilies twoPointGamma (liftSSet.{0} (roundDiscs E : SSet.{0}))) _⦋0⦌ :=
  ⟨codiscreteFamily ((Functor.const _).obj (liftSSet.{0} (roundDiscs E : SSet.{0}))) fun u k =>
    ULift.up (g u k.down), codiscreteFamily_isCoherent _ _⟩

/-- A vertex is its own vertex. -/
theorem map_const_vertex {K : SSet.{0}} (k : K _⦋0⦌) (j : Fin 1) :
    K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ j).op k = k := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [SimplexCategory.const_eq_id, op_id, K.map_id]
  rfl

/-- The family has on each disc the given labels. -/
theorem discValue_labelledTwoPoint
    (g : Ends × UnitalArrowShape → (roundDiscs E : SSet.{0}) _⦋0⦌ → Bool)
    (u : Ends × UnitalArrowShape) (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    (discValue E twoPointGamma k u).app _ (labelledTwoPoint g) = labelPoint (g u k) := by
  refine (familyAt_app twoPointGamma u _ _).trans ?_
  refine CategoryTheory.Functor.ext (fun j => Codiscrete.ext ?_) fun _ _ _ => rfl
  exact congrArg (fun k : (liftSSet.{0} (roundDiscs E : SSet.{0})) _⦋0⦌ => ULift.up (g u k.down))
    (map_const_vertex (K := liftSSet.{0} (roundDiscs E : SSet.{0})) (ULift.up k) _)

/-- The theory has its first point on every 1-manifold. -/
theorem evalAt_constTwoPoint (d : (Fin 1 → SimplexCategory)ᵒᵖ)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj d) _⦋0⦌) :
    (symmMonoidalFun.evalAt (A := liftGamma.{0} (oneDimensional E)) (twoPointGamma ⋙ truncation 1 1)
      d (ULift.up T)).app _ constTwoPoint = labelPoint false :=
  CategoryTheory.Functor.ext (fun _ => Codiscrete.ext rfl) fun _ _ _ => rfl

/-- Where the labels are those of the first point the family has the ends that the theory gives. -/
theorem boundaryValues_constTwoPoint
    {g : Ends × UnitalArrowShape → (roundDiscs E : SSet.{0}) _⦋0⦌ → Bool} (j : Fin 2)
    (h : ∀ v k, g (some j, v) k = false) :
    (boundaryValues E twoPointGamma j).app _ constTwoPoint =
      (cellEnds twoPointGamma _ j).app _ (labelledTwoPoint g) := by
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  refine NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun a => ?_)
  refine CategoryTheory.Functor.ext (fun i => Codiscrete.ext ?_) fun _ _ _ => rfl
  exact congrArg ULift.up (h _ _).symm

end StandardForms.AnySize
