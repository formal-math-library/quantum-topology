import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.BasedSphere
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.Concat
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# The translations of an infinite loop space

Every vertex of an infinite loop space has an inverse up to homotopy under concatenation, the
reversed loop.  So the translations are homotopy equivalences and they exchange the components.

## Main results

* `StableMappingClass.exists_isWeakEquivalence_toBase`: a weak equivalence of the infinite loop
  space sends a given vertex into the component of the constant loop.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  CobordismProgram HigherCat StableMappingClass.RationalLoop
open scoped unitInterval Topology

noncomputable section

namespace StableMappingClass

/-- Homotopic maps have the same homotopy class. -/
theorem RationalLoop.Homotopic.mk_eq {X Y : SSet.{0}} {f g : X ⟶ Y} (h : Homotopic f g) :
    HomotopyClass.mk f = HomotopyClass.mk g := by
  induction h with
  | rel a b hab => exact Quot.sound hab
  | refl a => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A product with a vertex up to an edge and its inverse gives the identity up to homotopy. -/
theorem RationalLoop.HMonoid.homotopic_translate_translate {X : SSet.{0}} (A : HMonoid X)
    {v w : X _⦋0⦌} (e : SSet.Edge (A.mul.app (op ⦋0⦌) (v, w)) A.one) :
    Homotopic (A.prod (𝟙 X) (SSet.const v) ≫ A.prod (𝟙 X) (SSet.const w)) (𝟙 X) := by
  rw [A.comp_prod, Category.comp_id, SSet.comp_const]
  refine (A.prod_assoc _ _ _).trans ((A.prod_congr (Homotopic.refl _) ?_).trans (A.prod_unit _))
  exact Homotopic.trans (Homotopic.of_eq (by
    ext k x
    exact NatTrans.naturality_apply A.mul (SimplexCategory.const k.unop ⦋0⦌ 0).op
      ((v, w) : (X ⊗ X) _⦋0⦌))) (homotopic_const e)

variable (E : SequentialSpectrum.{0})

/-- A loop followed by its reverse gives a vertex joined to the constant loop. -/
theorem exists_edge_mul_baseVertex (v : (infiniteLoop.obj E) _⦋0⦌) :
    ∃ w, Nonempty (SSet.Edge ((infiniteLoopMonoid E).mul.app (op ⦋0⦌) (v, w)) (baseVertex E)) := by
  obtain ⟨q, f, rfl⟩ := exists_stageSimplex_eq v
  let i : Fin (q + 2) := lastCoordinate.index q
  let a : loopStage E (q + 2) := suspendTwice E q (f default)
  let b : loopStage E (q + 2) := GenLoop.symmAt i a
  refine ⟨stageSimplex (n := 0) (ContinuousMap.const _ b), ?_⟩
  have hv : stageSimplex f = stageSimplex (n := 0) (ContinuousMap.const _ a) := by
    rw [← stageSimplex_suspendTwice f]
    exact congrArg stageSimplex (ContinuousMap.ext fun t =>
      congrArg (fun t => suspendTwice E q (f t)) (Subsingleton.elim t default))
  have hmul : (infiniteLoopMonoid E).mul.app (op ⦋0⦌)
      (stageSimplex f, stageSimplex (n := 0) (ContinuousMap.const _ b)) =
        stageSimplex (n := 0) (ContinuousMap.const _ (GenLoop.transAt i a b)) := by
    show (concatMul lastCoordinate).app (op ⦋0⦌) _ = _
    rw [hv, concatMul_stageSimplex]
    refine Eq.trans ?_ (stageSimplex_suspendTwice
      (ContinuousMap.const _ (GenLoop.transAt i a b)))
    refine congrArg stageSimplex (ContinuousMap.ext fun t => ?_)
    show GenLoop.transAt (lastCoordinate.index (q + 2)) (suspendTwice E (q + 2) a)
      (suspendTwice E (q + 2) b) = suspendTwice E (q + 2) (GenLoop.transAt i a b)
    rw [suspendTwice_transAt, CoordinateChoice.index_add_two]
  have hh : GenLoop.Homotopic (GenLoop.transAt i a b) GenLoop.const := by
    let cl : loopStage E (q + 2) →
        HomotopyGroup (Fin (q + 2)) (E.space (q + 2)) (E.base (q + 2)) := fun g => Quotient.mk _ g
    have hb : cl b = (cl a)⁻¹ := (HomotopyGroup.inv_spec (i := i) (p := a)).symm
    have hm : cl b * cl a = cl (GenLoop.transAt i a b) :=
      HomotopyGroup.mul_spec (i := i) (p := b) (q := a)
    have h : cl (GenLoop.transAt i a b) = cl GenLoop.const := by
      rw [← hm, hb, inv_mul_cancel]
      rfl
    exact Quotient.exact h
  obtain ⟨H⟩ := hh
  let c : C(I, loopStage E (q + 2)) :=
    ⟨fun t => ⟨H.toContinuousMap.curry t, fun y hy => (H.eq_fst t hy).trans
      ((GenLoop.transAt i a b).2 y hy)⟩,
      Continuous.subtype_mk H.toContinuousMap.curry.continuous _⟩
  have ed := SSet.Edge.map (TopCat.toSSetObjEdgeEquiv.symm (TopCat.pathEquiv.symm
      ⟨c, GenLoop.ext _ _ fun y => ContinuousMap.HomotopyWith.apply_zero H y,
        GenLoop.ext _ _ fun y => ContinuousMap.HomotopyWith.apply_one H y⟩))
    (colimit.ι (loopSystem E) (q + 2))
  rw [hmul, show baseVertex E = stageSimplex (n := 0)
    (ContinuousMap.const _ (GenLoop.const : loopStage E (q + 2))) from
        (stageSimplex_const _ 0).symm]
  exact ⟨ed⟩

/-- **A translation moves a vertex to the component of the constant loop** by a weak
equivalence. -/
theorem exists_isWeakEquivalence_toBase (v : (infiniteLoop.obj E) _⦋0⦌) :
    ∃ φ : infiniteLoop.obj E ⟶ infiniteLoop.obj E, IsWeakEquivalence φ ∧
      SSet.π₀.mk (φ.app (op ⦋0⦌) v) = SSet.π₀.mk (baseVertex E) := by
  let A := infiniteLoopMonoid E
  obtain ⟨w, ⟨e⟩⟩ := exists_edge_mul_baseVertex E v
  obtain ⟨u, ⟨e'⟩⟩ := exists_edge_mul_baseVertex E w
  have h₁ := A.homotopic_translate_translate (v := w) (w := u) e'
  have h₂ := A.homotopic_translate_translate (v := v) (w := w) e
  let T := fun x => A.prod (𝟙 (infiniteLoop.obj E)) (SSet.const x)
  -- the two inverses of the translation agree up to homotopy
  have huv : Homotopic (T u) (T v) := by
    have := (h₂.comp_right (T u)).symm
    rw [Category.id_comp, Category.assoc] at this
    refine this.trans ?_
    simpa only [Category.comp_id] using h₁.comp_left (T v)
  refine ⟨T w, isWeakEquivalence_of_homotopyInverse _ (T v)
    (((huv.comp_left (T w)).symm.trans h₁).mk_eq) h₂.mk_eq, ?_⟩
  rw [show (T w).app (op ⦋0⦌) v = A.mul.app (op ⦋0⦌) (v, w) from congrArg
    (fun x => A.mul.app (op ⦋0⦌) (v, x)) ((basePoint_zero w))]
  exact SSet.π₀.sound e

end StableMappingClass
