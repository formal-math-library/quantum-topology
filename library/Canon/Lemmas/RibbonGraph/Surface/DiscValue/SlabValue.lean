/-
The value of a combination of composites through slabs that agree with a combination of parts
of diagrams whose values cancel.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Structure
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedEvaluation

/-!
# Values of composites through slabs

Let each of finitely many diagrams between centred boundaries be, as a morphism of ribbon
diagrams, a composite of fixed morphisms with the juxtaposition of fixed vertical ribbons and a
part that deforms into the drawing of an expression in elementary graphs. If the drawings have
the values given by the functor of Reshetikhin and Turaev and a combination of these values
vanishes, then the combination of the values of the diagrams vanishes: the value is
multiplicative, and whiskering is linear.

## Main statements

* `RibbonGraphB.Diagram.sum_presentedVal_eq_zero_of_slab`
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB.Diagram

open Boundary

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {k : Type w} [CommRing k]
  [Linear k V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- A part deformable into a drawing has the value of the drawing. -/
theorem presentedVal_eq_of_drawing {X Y : FreeMonoidalCategory (V × Bool)}
    {D : RibbonDiagramB V X Y}
    (hD : RibbonDiagramB.HasValue θ (fun hA hB D => D.presentedVal hθ hA hB) D)
    {E E' : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)}
    (h : E.IsDeformableTo E') (h' : E'.figure = RibbonDiagramB.figure D) :
    E.presentedVal hθ (RibbonDiagramB.isCentred_boundary X) (RibbonDiagramB.isCentred_boundary Y) =
      (RibbonDiagramB.rowEval X).hom ≫ RibbonDiagramB.eval θ D ≫
        (RibbonDiagramB.rowEval Y).inv :=
  (h.presentedVal_eq hθ _ _).trans (hD E' h')

/-- **Composites through slabs.** The combination of the values of the diagrams vanishes when
each is a composite of fixed morphisms with a juxtaposition of fixed vertical ribbons and a part
deformable into a drawing, and the combination of the values of the drawings vanishes. -/
theorem sum_presentedVal_eq_zero_of_slab
    (hD1 : ∀ {X Y : FreeMonoidalCategory (V × Bool)} (D : RibbonDiagramB V X Y),
      RibbonDiagramB.HasValue θ (fun hA hB D => D.presentedVal hθ hA hB) D)
    {A B P : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred) (hP : P.IsCentred)
    {X Y : FreeMonoidalCategory (V × Bool)} {n : ℕ} (c : Fin n → k) (T : Fin n → Diagram A B)
    (D : Fin n → RibbonDiagramB V X Y)
    (E E' : Fin n → Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y))
    (hdef : ∀ i, (E i).IsDeformableTo (E' i))
    (hfig : ∀ i, (E' i).figure = RibbonDiagramB.figure (D i))
    {F : Diagram P P} (hF : F.IsVertical)
    (H : Fin n → Diagram (P.tensor (RibbonDiagramB.boundary X))
      (P.tensor (RibbonDiagramB.boundary Y)))
    (hH : ∀ i, F.IsTensor (E i) (H i))
    (a : RibbonCat.Hom k A (P.tensor (RibbonDiagramB.boundary X)))
    (b : RibbonCat.Hom k (P.tensor (RibbonDiagramB.boundary Y)) B)
    (hT : ∀ i, (T i).toHom k =
      RibbonCat.stackHom k a (RibbonCat.stackHom k ((H i).toHom k) b))
    (hsum : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    ∑ i, c i • (T i).presentedVal hθ hA hB = 0 := by
  have hev := isCentredEvaluation_presentedVal hθ
  have hX := RibbonDiagramB.isCentred_boundary X
  have hY := RibbonDiagramB.isCentred_boundary Y
  have key : ∀ i, (T i).presentedVal hθ hA hB =
      hev.evalHom k hA (hP.tensor hX) a ≫ ((evalObjTensor P _).inv ≫ P.evalObj ◁
        ((RibbonDiagramB.rowEval X).hom ≫ RibbonDiagramB.eval θ (D i) ≫
          (RibbonDiagramB.rowEval Y).inv) ≫ (evalObjTensor P _).hom) ≫
        hev.evalHom k (hP.tensor hY) hB b := by
    intro i
    rw [← hev.evalHom_toHom k hA hB (T i), hT i,
      hev.evalHom_stackHom k hA (hP.tensor hX) hB, hev.evalHom_stackHom k (hP.tensor hX)
        (hP.tensor hY) hB, hev.evalHom_toHom,
      hev.tensorLeft hP hX hY (hP.tensor hX) (hP.tensor hY) hF (hH i),
      presentedVal_eq_of_drawing hθ (hD1 (D i)) (hdef i) (hfig i)]
  let φ : (RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) →ₗ[k] (A.evalObj ⟶ B.evalObj) :=
    { toFun := fun g => hev.evalHom k hA (hP.tensor hX) a ≫ ((evalObjTensor P _).inv ≫
        P.evalObj ◁ ((RibbonDiagramB.rowEval X).hom ≫ g ≫ (RibbonDiagramB.rowEval Y).inv) ≫
          (evalObjTensor P _).hom) ≫ hev.evalHom k (hP.tensor hY) hB b
      map_add' := fun g g' => by simp
      map_smul' := fun r g => by simp }
  calc ∑ i, c i • (T i).presentedVal hθ hA hB = ∑ i, c i • φ (RibbonDiagramB.eval θ (D i)) :=
        Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (key i)
    _ = φ (∑ i, c i • RibbonDiagramB.eval θ (D i)) := by simp only [map_sum, map_smul]
    _ = 0 := by rw [hsum, map_zero]

end RibbonGraphB.Diagram

end
