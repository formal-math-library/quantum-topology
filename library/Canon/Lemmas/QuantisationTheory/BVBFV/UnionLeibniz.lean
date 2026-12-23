/-
A collapsing field on a product of functionals seen on two complementary unions of components.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionParts

/-!
# Collapsing fields on products

A collapsing field is additive over two complementary unions of components as soon as each of its
values splits into the values on the parts of its arguments.  The operator on a product is then
the sum of the two operators, each seen on its part, with the Koszul sign.

## Main definitions

* `QuantisationTheory.BVBFV.Union.pairValue`: the product after one collapse, on divided lists.
* `QuantisationTheory.BVBFV.Union.IsSplitKernel`: the hypothesis on the values of the field.

## Main results

* `QuantisationTheory.BVBFV.Union.collapseField_mul`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

/-- Dividing the image of a list is taking the images of the parts. -/
theorem splitSum_map {W W' : GradedSpace} {R : Type*} [CommRing R] (φ : W'.Point → W.Point)
    (hφ : ∀ x, W.degree (φ x).1 = W'.degree x.1) (Φ : List W.Point → List W.Point → R)
    (l : List W'.Point) :
    splitSum Φ (l.map φ) = splitSum (fun S T => Φ (S.map φ) (T.map φ)) l := by
  induction l generalizing Φ with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, splitSum_cons, splitSum_cons, ih, ih]
    simp only [List.map_cons, hφ, listDegree_map φ hφ]

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {aPart : Set N}
  {R : Type} [CommRing R] [Algebra ℝ R]

/-- The product of two functionals after a collapse to at most one field, on given divisions of
the remaining fields. -/
def pairValue (f g : List (boundarySpace n N ι aPart).Point → R)
    (T₁ T₂ : List (boundarySpace n N ι aPart).Point) :
    List (boundarySpace n N ι aPart).Point → R
  | [] => f T₁ * g T₂
  | [y] => f (y :: T₁) * g T₂ +
      koszulSign R ((boundarySpace n N ι aPart).degree y.1)
        ((boundarySpace n N ι aPart).listDegree T₁) * (f T₁ * g (y :: T₂))
  | _ :: _ :: _ => 0

/-- Each value of the field on a product splits into the values on the two parts. -/
def IsSplitKernel (s : TopologicalSpace.Clopens N)
    (κ : List (boundarySpace n N ι aPart).Point →
      List (R × List (boundarySpace n N ι aPart).Point))
    (f g : List (boundarySpace n N ι aPart).Point → R) : Prop :=
  ∀ S T₁ T₂, listKernelValue (κ S) (pairValue f g T₁ T₂) =
    listKernelValue (κ (S.map (fieldPart s))) (fun z => f (z ++ T₁)) * g T₂ +
      koszulSign R ((boundarySpace n N ι aPart).listDegree S + 1)
          ((boundarySpace n N ι aPart).listDegree T₁) *
        (f T₁ * listKernelValue (κ (S.map (fieldPart sᶜ))) (fun z => g (z ++ T₂)))

omit [Algebra ℝ R] in
/-- The value of a product after a collapse to at most one field. -/
theorem mul_append_eq_splitSum (f g : List (boundarySpace n N ι aPart).Point → R)
    {z : List (boundarySpace n N ι aPart).Point} (hz : z.length ≤ 1)
    (T : List (boundarySpace n N ι aPart).Point) :
    mul f g (z ++ T) = splitSum (fun T₁ T₂ => pairValue f g T₁ T₂ z) T := by
  rcases z with _ | ⟨y, _ | ⟨y', z⟩⟩
  · rfl
  · rw [List.singleton_append, mul_cons]
    simp only [pairValue, splitSum_add]
    refine congrArg₂ (· + ·) rfl ?_
    show splitSum (fun T₁ T₂ => twist _ f T₁ * insertion y g T₂) T = _
    refine splitSum_congr fun T₁ T₂ _ => ?_
    simp only [twist, insertion]
    ring
  · simp at hz

/-- **A split collapsing field is additive on products**, with the Koszul sign of the degree of
each argument of the first factor. -/
theorem collapseField_mul (s : TopologicalSpace.Clopens N)
    {κ : List (boundarySpace n N ι aPart).Point →
      List (R × List (boundarySpace n N ι aPart).Point)}
    (hlen : ∀ S, ∀ c ∈ κ S, c.2.length ≤ 1)
    {f g : List (boundarySpace n N ι aPart).Point → R}
    (hf : f ∈ formalFunctionals (boundarySpace n N ι aPart) R)
    (hg : g ∈ formalFunctionals (boundarySpace n N ι aPart) R)
    (hfs : IsSeenOn f (s : Set N)) (hgs : IsSeenOn g ((sᶜ : TopologicalSpace.Clopens N) : Set N))
    (hκ : IsSplitKernel s κ f g) :
    collapseField κ (mul f g) = mul (comap (partMap s) (collapseField κ f)) g +
      mul (twist 1 f) (comap (partMap sᶜ) (collapseField κ g)) := by
  funext l
  set Ψ : List (boundarySpace n N ι aPart).Point → List (boundarySpace n N ι aPart).Point →
      List (boundarySpace n N ι aPart).Point → R := fun T₁ S T₂ =>
    koszulSign R 1 ((boundarySpace n N ι aPart).listDegree T₁) *
      (f T₁ * listKernelValue (κ (S.map (fieldPart sᶜ))) fun z => g (z ++ T₂)) with hΨ
  have hlhs : collapseField κ (mul f g) l = tripleSum (fun S T₁ T₂ =>
      listKernelValue (κ (S.map (fieldPart s))) (fun z => f (z ++ T₁)) * g T₂ +
        koszulSign R ((boundarySpace n N ι aPart).listDegree S)
            ((boundarySpace n N ι aPart).listDegree T₁) * Ψ T₁ S T₂) l := by
    refine splitSum_congr fun S T _ => ?_
    rw [listKernelValue_congr (g := fun z => splitSum (fun T₁ T₂ => pairValue f g T₁ T₂ z) T)
        fun c hc => mul_append_eq_splitSum f g (hlen S c hc) T, listKernelValue_splitSum]
    refine splitSum_congr fun T₁ T₂ _ => (hκ S T₁ T₂).trans (congrArg₂ (· + ·) rfl ?_)
    rw [koszulSign_add_left, hΨ]
    ring
  have hadd : ∀ A B : List (boundarySpace n N ι aPart).Point →
      List (boundarySpace n N ι aPart).Point → List (boundarySpace n N ι aPart).Point → R,
      tripleSum (fun S S' T => A S S' T + B S S' T) l = tripleSum A l + tripleSum B l :=
    fun A B => by simp only [tripleSum, splitSum_add]
  rw [hlhs, hadd, ← splitSum_swap]
  rw [Pi.add_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [splitSum_assoc]
    show _ = splitSum (fun U T₂ => comap (partMap s) (collapseField κ f) U * g T₂) l
    refine splitSum_congr fun U T₂ _ => ?_
    show _ = comap (partMap s) (collapseField κ f) U * g T₂
    rw [comap_partMap, collapseField,
      splitSum_map (fieldPart s) (fun x => by rw [fieldPart_fst]), mul_comm, ← splitSum_const_mul]
    refine splitSum_congr fun S T₁ _ => ?_
    rw [mul_comm (g T₂)]
    refine congrArg (· * g T₂) (listKernelValue_congr fun c _ => ?_)
    exact (map_fieldPart_eq s hfs hf c.2 T₁).symm
  · show _ = splitSum (fun T₁ U => twist 1 f T₁ *
      comap (partMap sᶜ) (collapseField κ g) U) l
    refine splitSum_congr fun T₁ U _ => ?_
    rw [comap_partMap, collapseField,
      splitSum_map (fieldPart sᶜ) (fun x => by rw [fieldPart_fst]), ← splitSum_const_mul]
    refine splitSum_congr fun S T₂ _ => ?_
    rw [hΨ]
    rw [twist, mul_assoc]
    refine congrArg (fun a => koszulSign R 1 _ * (f T₁ * a)) (listKernelValue_congr fun c _ => ?_)
    exact (map_fieldPart_eq sᶜ hgs hg c.2 T₂).symm

end QuantisationTheory.BVBFV.Union
