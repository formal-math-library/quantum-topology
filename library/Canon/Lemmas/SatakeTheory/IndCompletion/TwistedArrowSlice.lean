import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.LocalObjects.OpHomotopyLifting
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.InfinityCat.TwistedArrow.InitialVertex
import Canon.Lemmas.InfinityCat.TwistedArrow.Symmetry
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowNerve

/-!
# The twisted arrows out of an object

In a quasicategory `A` the twisted arrows with source `a` form a left fibration over `A` in which
the identity of `a` is initial.  So they are equivalent over `A` to the slice under `a`, and to
every other left fibration with an initial object over `a`.

Original citation: Cisinski, Higher Categories and Homotopical Algebra, Proposition 5.6.5.
See more: Lurie, Kerodon, Propositions 8.1.2.1, 8.1.2.9 (tags 03JW, 03K0); Riehl, Verity,
Recognizing quasi-categorical limits and colimits in homotopy coherent nerves, arXiv:1808.09834,
3.2.1.

## Main results

* `SatakeTheory.isStronglyInitial_sourceFibre`
* `SatakeTheory.exists_isEquivalence_sourceFibre`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

namespace SatakeTheory

variable {A : SSet.{u}} [Quasicategory A] {a : A _⦋0⦌} {Z : SSet.{u}}
  {i : Z ⟶ edgewiseSubdivision.obj A} {t : Z ⟶ A}

/-- An object `X` at a point of `Y` is the fibre of the projection of `Y ⊗ X` to `Y`. -/
theorem isPullback_lift_id {C : Type*} [Category* C] [CartesianMonoidalCategory C] {T Y : C}
    (hT : IsTerminal T) (g : T ⟶ Y) (X : C) :
    IsPullback (lift (hT.from X ≫ g) (𝟙 X)) (hT.from X) (fst Y X) g :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk (lift_fst _ _) (fun s => s.fst ≫ snd _ _)
    (fun s => CartesianMonoidalCategory.hom_ext _ _ (by
      rw [Category.assoc, lift_fst, s.condition, ← Category.assoc]
      exact congrArg (· ≫ g) (hT.hom_ext _ _)) (by rw [Category.assoc, lift_snd, Category.comp_id]))
    (fun s => hT.hom_ext _ _)
    fun s m h _ => by rw [← h, Category.assoc, lift_snd, Category.comp_id])

/-- Among the twisted arrows with a fixed source the identity is initial. -/
theorem isStronglyInitial_sourceFibre
    (h : IsPullback i t A.twistedDiagonal (lift (SSet.const (opObjEquiv.symm a)) (𝟙 A)))
    {v : Z _⦋0⦌} (hv : i.app _ v = TwistedArrow.idArrow a) : InfinityCat.IsStronglyInitial v := by
  have : Quasicategory A.op := JoyalHorn.quasicategory_op
  have h₁ : IsPullback (lift (SSet.const (opObjEquiv.symm a)) (𝟙 A))
      (stdSimplex.isTerminalObj₀.from A) (fst A.op A)
      (SSet.const (opObjEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ A.op) :=
    isPullback_lift_id stdSimplex.isTerminalObj₀ (SSet.const (opObjEquiv.symm a)) A
  have h₂ := h.flip.paste_horiz h₁.flip
  have h₃ : IsPullback (i ≫ (TwistedArrow.flipIso A).inv) (t ≫ stdSimplex.isTerminalObj₀.from A)
      (A.op.twistedDiagonal ≫ snd _ _) (SSet.const (opObjEquiv.symm a)) :=
    h₂.flip.of_iso (Iso.refl _) (TwistedArrow.flipIso A).symm (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by
        rw [← TwistedArrow.flipIso_hom_source]
        simp) (by simp)
  obtain ⟨x, hx, hxa⟩ := InfinityCat.underObjects.isStronglyInitial_id a
  have hf : InfinityCat.IsStronglyFinal (X := (InfinityCat.underObjects (𝟙 A) a).op)
      (opObjEquiv.symm x) := (InfinityCat.isStronglyFinal_iff_isStronglyInitial_op _).2
    ((InfinityCat.isStronglyInitial_app_iff_of_isIso (opFunctorCompOpFunctorIso.hom.app _) _).1 hx)
  have hr := InfinityCat.isRightFibration_op (InfinityCat.underObjects.leftFibrations_base (𝟙 A) a)
  have hxa' : (opFunctor.map (InfinityCat.underObjects.base (𝟙 A) a)).app _ (opObjEquiv.symm x) =
      opObjEquiv.symm a := congrArg opObjEquiv.symm hxa
  refine TwistedArrow.isStronglyInitial_idArrow hr hf (hxa'.symm ▸ h₃) ?_
  rw [hxa']
  change (TwistedArrow.flipIso A).inv.app _ (i.app _ v) = _
  rw [hv, ← opObjEquiv.apply_symm_apply a, ← TwistedArrow.flipIso_hom_idArrow]
  exact Iso.hom_inv_id_apply ((TwistedArrow.flipIso A).app (op ⦋0⦌)) _

/-- **The twisted arrows out of an object.**  A left fibration over `A` with an initial object over
`a`, such as the slice under `a`, is equivalent over `A` to the twisted arrows with source `a`, by a
map that takes the initial object to the identity of `a`. -/
theorem exists_isEquivalence_sourceFibre
    (h : IsPullback i t A.twistedDiagonal (lift (SSet.const (opObjEquiv.symm a)) (𝟙 A)))
    {B : SSet.{u}} {p : B ⟶ A} (hp : leftFibrations p) {b : B _⦋0⦌}
    (hb : InfinityCat.IsStronglyInitial b) (hpb : p.app _ b = a) :
    ∃ f : B ⟶ Z, f ≫ t = p ∧ InfinityCat.IsEquivalence f ∧
      i.app _ (f.app _ b) = TwistedArrow.idArrow a := by
  have ht : leftFibrations t := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) h
    (leftFibrations_twistedDiagonal A)
  obtain ⟨-, -, hex⟩ :=
    (Types.isPullback_iff _ _ _ _).1 (h.map ((evaluation _ _).obj (op ⦋0⦌)))
  have hs : (A.twistedDiagonal ≫ fst _ _).app _ (TwistedArrow.idArrow a) = opObjEquiv.symm a := by
    have h := congrArg (fun φ => φ.app (op ⦋0⦌) (TwistedArrow.idArrow (opObjEquiv.symm a)))
      (TwistedArrow.flipIso_hom_source A)
    refine Eq.trans ?_ (h.trans (TwistedArrow.target_idArrow (X := A.op) _))
    exact congrArg ((A.twistedDiagonal ≫ fst _ _).app (op ⦋0⦌))
      (TwistedArrow.flipIso_hom_idArrow (opObjEquiv.symm a)).symm
  have hc : (SSet.const (opObjEquiv.symm a) : A ⟶ A.op).app _ a = opObjEquiv.symm a :=
    (congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ => A.op.map g.op (opObjEquiv.symm a))
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans (Functor.map_id_apply A.op _ _)
  obtain ⟨v, hv, hvt⟩ := hex (TwistedArrow.idArrow a) a
    (Prod.ext (hs.trans hc.symm) (TwistedArrow.target_idArrow a))
  obtain ⟨f, hf, hfb⟩ := leftFibrations.exists_map_of_isStronglyInitial ht p hb v
    (hvt.trans hpb.symm)
  exact ⟨f, hf, leftFibrations.isEquivalence_of_isStronglyInitial hp ht f hf hb
    (hfb ▸ isStronglyInitial_sourceFibre h hv), hfb ▸ hv⟩

end SatakeTheory
