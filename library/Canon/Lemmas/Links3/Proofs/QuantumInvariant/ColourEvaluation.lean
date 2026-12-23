/-
The two evaluations of framed links labelled by colours agree.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.EndScalar
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkColourValue
import Canon.Published2.LinkCombination
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Pair
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Value

/-!
# Framed links labelled by colours

The components of a framed link in the 3-sphere are labelled by colours, formal linear combinations
of objects of a ribbon category.  The official value `Published2.LinkCombination.IsValue` is read on a closed braid, whose strands
are directed against the order of composition; so it is the value of a diagram of the link with all
components reversed.  The calculus of handles evaluates loops in such colours beside a surgery link
in the Kirby colour.  This number is the official evaluation of the two links together.

## Main results

* `Published3.Links.ColourEvaluation.isValue_iff`: the official evaluation of a link in
  terms of its diagrams.
* `Published3.Links.ColourEvaluation.isValue_iff_eq_pairSum`: loops beside a surgery
  link.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open Canon.SlicedTangle (NoCoupon noCouponMap)
open Published2.LinkCombination (IsValue)
open scoped Manifold

namespace Published3.Links.ColourEvaluation

section Diagram

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {F : Canon.SpatialFramedLink} {a : Fin m ≃ Fin F.numComponents}

/-- **The evaluation of a link labelled by colours** is the sum, over the labellings of the
components by members of the family, of the product of the coefficients times the value of any
diagram, numbered by the components, of the link with all components reversed. -/
theorem isValue_iff (hF : HandleCalculus.SpatialModel L F a)
    {d : Canon.SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (hd : Canon.SlicedTangle.IsNumberedDiagram (F := F.reverseComponents fun _ => true) d)
    {J : Type*} [Fintype J] (V : J → C) [HasBiproduct V] (c : Fin m → J → k) (z : k) :
    IsValue k (TensorCat.otherTwist C) V L c z ↔
      z = ∑ col : Fin m → J, (∏ i, c i (col i)) * Canon.endScalar k (X := 𝟙_ C)
        (d.eval (fun i => V (col (a.symm i))) (noCouponMap fun i => V (col (a.symm i)))) := by
  have key : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin m → ReshetikhinTuraev.Component w},
      Braid.IsFramedClosure w L e →
      ∑ col : ReshetikhinTuraev.Component w → J, (∏ i, c i (col (e i))) *
        TensorCat.endScalar k (ReshetikhinTuraev.braidClosureValue.colouredTrace
          (TensorCat.otherTwist C) V w col) =
      ∑ col : Fin m → J, (∏ i, c i (col i)) * Canon.endScalar k (X := 𝟙_ C)
        (d.eval (fun i => V (col (a.symm i))) (noCouponMap fun i => V (col (a.symm i)))) := by
    intro n w e h
    obtain ⟨L₀, v, hv, g, hL₀, hg, heg, hnum⟩ := h.exists_isLabelledClosure
    let G : Canon.SpatialFramedLink := ⟨L₀.toPeriodOne, v, hv⟩
    have hG : HandleCalculus.SpatialModel L G (Equiv.refl (Fin m)) := by
      refine ⟨?_, fun i => (hnum i).symm⟩
      rw [show Knot.Link.ofPeriodOne G.toLink (Equiv.refl (Fin m)) = L₀ from
        Knot.Link.ofPeriodOne_toPeriodOne L₀]
      exact hL₀
    let E : Fin m ≃ ReshetikhinTuraev.Component w := Equiv.ofBijective e h.bijective
    refine Fintype.sum_equiv (E.symm.arrowCongr (Equiv.refl J)) _ _ fun col => ?_
    refine congrArg₂ (· * ·) rfl ?_
    rw [ReshetikhinTuraev.endScalar_eq_other]
    refine congrArg _ (HandleCalculus.colouredTrace_eq_eval _ (fun _ => rfl) V w col
      (hg.of_isIsotopicVia (hG.isIsotopicVia hF)) _ (fun p => eqToIso ?_) d hd)
    show V (col (e (a.symm (a (g p))))) = _
    rw [a.symm_apply_apply, heg]
  refine ⟨?_, ?_⟩
  · rintro ⟨-, n, w, e, hw, rfl⟩
    exact key hw
  · rintro rfl
    obtain ⟨n, w, e, hw⟩ := L.exists_isFramedClosure
    exact ⟨TensorCat.isRibbon_otherTwist C, n, w, e, hw, (key hw).symm⟩

end Diagram

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (Canon.SimpleClass C)]

/-- The weighted sum of a diagram as a sum over the labellings by classes of simple objects. -/
private theorem sum_eq_weightedSum {m : ℕ} (W : Fin m → Canon.SimpleClass C → k)
    (d : Canon.SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []) :
    ∑ f : Fin m → Canon.SimpleClass C, (∏ i, W i (f i)) * Canon.endScalar k (X := 𝟙_ C)
        (d.eval (fun i => (f i).rep) (noCouponMap fun i => (f i).rep)) =
      HandleCalculus.weightedSum W d :=
  Finset.sum_congr (Finset.ext fun f => by simp) fun _ _ => rfl

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- **Loops beside a surgery link.**  The number of the loops `K` in the colours `∑ s, W i s • s`
beside the surgery link `F` in the Kirby colour is the evaluation of the link of both in these
colours, all components being reversed. -/
theorem isValue_iff_eq_pairSum {F K : Canon.SpatialFramedLink} (h : K.IsApart F)
    (W : Fin K.numComponents → Canon.SimpleClass C → k) (z : k) :
    IsValue k (TensorCat.otherTwist C) (fun s : Canon.SimpleClass C => s.rep)
        (Knot.IntFramedLink.ofPeriodOne ((K.join F h).reverseComponents fun _ => true)
          (Equiv.refl _)).toSphere
        (Fin.append W fun (_ : Fin F.numComponents) s => Canon.qdim k s.rep) z ↔
      z = HandleCalculus.pairSum k F K W := by
  obtain ⟨d, hd⟩ := (K.join F h).exists_isNumberedDiagram
  have hd' := HandleCalculus.isNumberedDiagram_congr
    (((K.join F h).reverseComponents_reverseComponents (fun _ => true) fun _ => true).trans
      ((congrArg (K.join F h).reverseComponents (funext fun _ => Bool.xor_self true)).trans
        (K.join F h).reverseComponents_false)).symm HEq.rfl hd
  have hG : HandleCalculus.SpatialModel (Knot.IntFramedLink.ofPeriodOne
      ((K.join F h).reverseComponents fun _ => true) (Equiv.refl _)).toSphere
      ((K.join F h).reverseComponents fun _ => true) (Equiv.refl _) := ⟨.refl _, fun _ => rfl⟩
  exact (isValue_iff hG hd' _ _ z).trans (iff_of_eq (congrArg (z = ·)
    ((sum_eq_weightedSum _ d).trans (HandleCalculus.pairSum_eq_weightedSum W h hd).symm)))

end Published3.Links.ColourEvaluation
