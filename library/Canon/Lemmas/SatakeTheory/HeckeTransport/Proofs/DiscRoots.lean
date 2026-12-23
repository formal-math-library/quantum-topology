import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.LabelledCrossDisc
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.RunRoots

/-!
# The roots of a chain on the curve and on its disc

The root of a determinant line at the modified bundle is the product of that at the first with a
root of the relative determinant on the disc.  This is the root that the disc of a chain has.

## Main results

* `SatakeTheory.HeckeTransport.nonempty_discGerbe_hom`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open DerivedGeometry LanglandsTheory.Hecke LanglandsSpectral SSet
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence

namespace SatakeTheory.HeckeTransport

set_option backward.isDefEq.lazyProjDelta false

section Lift

variable {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D} {a b : C} {f : a ⟶ b} {R : D}

/-- Maps over an identity are identities of the base up to equality of objects. -/
theorem exists_map_eq_eqToHom (h : p.IsHomLift (𝟙 R) f) : ∃ h, p.map f = eqToHom h :=
  ⟨(IsHomLift.domain_eq p (𝟙 R) f).trans (IsHomLift.codomain_eq p (𝟙 R) f).symm,
    (IsHomLift.fac' p (𝟙 R) f).trans (by simp)⟩

theorem isHomLift_id_of_exists (ha : p.obj a = R) (hb : p.obj b = R)
    (h : ∃ h, p.map f = eqToHom h) : p.IsHomLift (𝟙 R) f :=
  have ⟨_, h⟩ := h
  IsHomLift.of_fac' _ _ _ ha hb (h.trans (by simp))

end Lift

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} {φ : HeckeLineIso hH L n}
  {e : Fin (n + 1) → Fin s}
  (hφ : IsRatioIso hH χ φ (isStep_colourAction.{u} e) (toColourPart.{u} e) id)

include hφ

theorem exists_labelsDiscRoot
    {P : (heckeRoots L (localHeckeLine hH X (Fin (n + 1))) heckeRestriction).obj}
    {c : (labelsActionFibre L e).obj}
    (m : (toEndRoots φ).obj P ⟶ (chainEnds L (isStep_colourAction e)).obj c) :
    ∃ N, IsRunRoot hH m (labelsCrossDisc hG c) (range_labelsDiscLabel hL hG c) N := by
  obtain ⟨ho, h, hm⟩ := labelsCrossDisc_operation hG c
  obtain ⟨j, hj, hj', hu⟩ := isUnder_labelsDiscRun hL hG c
  have hf : IsIso (labelsCrossDisc hG c).chain.map := by
    rw [hm]
    infer_instance
  exact exists_isRunRoot hH _ hφ
    (labelsDiscPoint_obj_operation hG ((labelsChainColour hG e).obj c)) hf ho hj hj' hu

/-- **The disc of a chain has the root of the relative determinant** by which the root at the
modified bundle is the product with that at the first. -/
theorem nonempty_discGerbe_hom
    {Φ : (labelsActionFibre L e).toBasedCategory ⥤ᵇ (heckeGerbe L (localHeckeLine hH X
      (Fin (n + 1))) heckeRestriction (stepTuple X (actionLabels e))).toBasedCategory}
    (τ : Φ.comp (gerbeEnds (actionLabels e) φ) ⟶ chainRoots L (isStep_colourAction e)) :
    Nonempty (Φ.comp (heckeGerbeLocal L (localHeckeLine hH X (Fin (n + 1))) heckeRestriction
      (stepTuple X (actionLabels e))) ⟶ (labelsChainDisc hL hG e).comp (discGerbe hH hL n)) := by
  choose N hN using fun c : (labelsActionFibre L e).obj =>
    exists_labelsDiscRoot hH hL hG hφ (P := (Φ.obj c).fst) (c := c) (τ.app c).fst
  refine ⟨{ app := N, naturality := fun c c' g => ?_, isHomLift' := fun c => ?_ }⟩
  · have e := congrArg ClassicalPrestack.FiberProductPoint.Hom.fst (τ.naturality g)
    have := (hN c).comp_eq hχ (hN c') (ψ := (Φ.map g).fst) (g := g) e
      (labelsCrossDisc_naturality hG g)
      (isComap_runAt (forgetMap ((labelsChainDisc hL hG _).map g)) _)
      (fun i => chainLabel_map (forgetMap ((labelsChainDisc hL hG _).map g)) i)
      (cutBefore_labelsDiscRun hL hG c) (cutAfter_labelsDiscRun hL hG c)
      (cutBefore_labelsDiscRun hL hG c') (cutAfter_labelsDiscRun hL hG c')
      (T := (discGerbe hH hL n).map ((labelsChainDisc hL hG _).map g)) rfl (fun _ => rfl)
    exact this
  · exact isHomLift_id_of_exists
      ((Φ.comp (heckeGerbeLocal L (localHeckeLine hH X (Fin (n + 1))) heckeRestriction
        (stepTuple X (actionLabels e)))).w_obj c)
      (((labelsChainDisc hL hG e).comp (discGerbe hH hL n)).w_obj c)
      ((hN c).exists_map_eq (exists_map_eq_eqToHom (τ.isHomLift' c))
        (labelsCrossDisc_operation hG c).2)

end SatakeTheory.HeckeTransport

end
