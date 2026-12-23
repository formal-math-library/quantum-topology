/-
The values of coloured unknots and unlinks in a ribbon category.
-/
import Canon.Lemmas.Inertia.Diagonal
import Canon.Lemmas.Links3.Tangle.BraidValue
import Canon.Lemmas.ReshetikhinTuraev.CutTrace
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.RibbonSpherical
import Canon.Published3.Tangle.LinkingMatrix
import Canon.Published3.Tangle.StandardDiagrams

/-!
# Values of unknots and unlinks

The value of a circle with a curl is the trace of the twist of its colour, or of the inverse of the
twist.  The value of nested circles is the product of the dimensions of their colours.  In a
premodular category these values are given here as scalars.

## Main results

* `Published3.KnotValue.endScalar_curledCircle`: the value of a circle with a curl.
* `Published3.KnotValue.endScalar_circles`: the value of nested circles.
-/

universe u v w w'

namespace Published3.KnotValue

open CategoryTheory MonoidalCategory Diagram.Layered SlicedTangle ClosureValue BraidValue TensorCat

variable {I : Type w} {K : Type w'} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [BraidedCategory C] {bot top : K → List (TangleEnd I)} {θ : 𝟭 C ≅ 𝟭 C}
  (F : I → C) (G : ∀ k, endsObject F (bot k) ⟶ endsObject F (top k))

/-- The value of a circle with a curl is the trace of a braiding. -/
theorem evaluation_curledCircle (hθ : IsTwist θ) (i : I) (positive : Bool) :
    (curledCircle (i, true) positive : SlicedTangle bot top [] []).evaluation θ F G =
      ribbonTrace θ (if positive then (β_ (F i) (F i)).hom else (β_ (F i) (F i)).inv) := by
  have hg (g : F i ⊗ F i ⟶ F i ⊗ F i) :
      ribbonTrace θ (𝟙 _ ≫ endsWhisker F [] [] (s := [up i, up i]) (t := [up i, up i])
        ((endsObjectPair F (up i) (up i)).hom ≫ g ≫ (endsObjectPair F (up i) (up i)).inv) ≫ 𝟙 _) =
        ribbonTrace θ g := by
    refine (congrArg _ (((Category.id_comp _).trans (Category.comp_id _)).trans
      (endsWhisker_pair F i i i i [] g))).trans ?_
    refine (ribbonTrace_conj θ (α_ (F i) (F i) (𝟙_ C)) (g ▷ 𝟙_ C)).trans ?_
    rw [← ribbonTrace_conj θ (ρ_ (F i ⊗ F i)), rightUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [curledCircle, curl, ← rightClosure_append (s := [(i, true)]) [(i, true)]]
  refine (evaluation_rightClosure F θ G hθ (s := [(i, true), (i, true)])
    (fun a ha => by simp at ha; rw [ha]) (crossing (i, true) (i, true) positive)).trans ?_
  cases positive
  · exact hg _
  · exact hg _

/-- The signature of the linking matrix of a circle with a curl. -/
theorem signature_curledCircle (upward positive : Bool) :
    ((curledCircle ((), upward) positive : SlicedTangle (K := Empty) Empty.elim Empty.elim [] []
      ).linkingMatrix.map (Int.cast : ℤ → ℝ)).signature = if positive then 1 else -1 := by
  rw [Matrix.signature_map_intCast_of_subsingleton _ ()]
  cases upward <;> cases positive <;> decide

section Scalar

variable {k : Type*} [Field k] [Preadditive C] [Linear k C] (h : IsPremodular k θ)
include h

/-- The value of a circle with a curl that has a simple colour. -/
theorem endScalar_curledCircle [IsAlgClosed k] (i : I) [Simple (F i)] (positive : Bool) :
    endScalar k (X := 𝟙_ C)
        ((curledCircle (i, true) positive : SlicedTangle bot top [] []).evaluation θ F G) =
      twistScalar k θ (F i) ^ (if positive then 1 else -1 : ℤ) * ribbonScalarDim k θ (F i) := by
  have h₀ := h.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have h₁ : Function.Bijective (algebraMap k (End (F i))) :=
    IsLocallyFinite.bijective_algebraMap_end k (F i)
  have h₂ := twistScalar_smul_id k θ h₁
  rw [evaluation_curledCircle F G h.2.1]
  cases positive with
  | true =>
    rw [if_pos rfl, if_pos rfl, ReshetikhinTuraev.ribbonTrace_braiding_self θ h.2.1, ← h₂,
      ribbonTrace_smul, endScalar_smul IsFusion.unit_end, zpow_one]
    rfl
  | false =>
    have hinv : θ.inv.app (F i) = (twistScalar k θ (F i))⁻¹ • 𝟙 (F i) := by
      have := congrArg (· ≫ θ.inv.app (F i)) h₂
      simp only [Linear.smul_comp, Category.id_comp, Iso.hom_inv_id_app, Functor.id_obj] at this
      rw [← this, smul_smul, inv_mul_cancel₀ (twistScalar_ne_zero k θ h₁), one_smul]
    rw [if_neg (by decide), if_neg (by decide), h.2.ribbonTrace_braiding_inv_self, hinv,
      ribbonTrace_smul, endScalar_smul IsFusion.unit_end, zpow_neg_one]
    rfl

/-- The value of nested circles is the product of the dimensions of their colours. -/
theorem endScalar_circles (c : List I) :
    endScalar k (X := 𝟙_ C) ((rightClosure (SlicedTangle.id (c.map up)) :
        SlicedTangle bot top [] []).evaluation θ F G) =
      (c.map fun i => ribbonScalarDim k θ (F i)).prod := by
  have h₁ := h.1.unit_end
  rw [evaluation_rightClosure F θ G h.2.1 (fun a ha => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha; rfl)]
  change endScalar k (ribbonDim θ (endsObject F (c.map up))) = _
  induction c with
  | nil =>
    exact (congrArg _ (ribbonDim_unit θ h.2.1.app_unit)).trans
      (endScalar_id k (id_ne_zero_of_bijective_algebraMap h₁))
  | cons i c ih =>
    exact (congrArg _ (ribbonDim_tensor h.2.1 (F i) (endsObject F (c.map up)))).trans
      ((endScalar_comp h₁ _ _).trans (congrArg (_ * ·) ih))

end Scalar

end Published3.KnotValue
