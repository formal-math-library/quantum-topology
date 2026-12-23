import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.NaturalPhases
import Canon.Lemmas.StatementNotions.Supercohomology.TrianglePairing
import Canon.Lemmas.StatementNotions.Supercohomology.Square

/-!
# Classes of operations on cocycles

An operation on cocycles that vanishes if one of the two cocycles does gives on classes zero, or the
sign of the product of the Majorana layers.

## Main definitions

* `StatementNotions.signOperation`: the sign of the product of the Majorana layers.
* `StatementNotions.PairOperation.sub`: the difference of two operations.
* `StatementNotions.PairOperation.left`, `StatementNotions.PairOperation.right`: the operation with one
  of the two cocycles replaced by zero.

## Main results

* `StatementNotions.PairOperation.exists_mk_map_signOperation`: the classes of an operation that
  vanishes if one of the two cocycles does.
* `StatementNotions.PairOperation.isPointed_sub`: every operation has such a part.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat

namespace StatementNotions

open Supercocycle Supersimplex OverEdges FurtherProofs.EmergentFermions

/-- The operation whose value only has phases, powers of the sign of the product of the Majorana
layers. -/
noncomputable def signOperation (ε : ZMod 2) : PairOperation where
  val x y :=
    { parity := x.parity
      twistCocycle := _
      twist_coboundary := twist_closed _
      twistCocycle_eq := rfl
      majorana := 0
      fermion := 0
      phase := fun a b c d e => (-1) ^ (ε * (x.majorana a b c * y.majorana c d e)).val
      majorana_coboundary := fun _ _ _ _ => by simp
      fermion_coboundary := fun _ _ _ _ _ => by simp [fermionCoboundary]
      phase_coboundary := fun a b c d e f => by
        have h (u v : ZMod 2) : ((-1) ^ u.val / (-1) ^ v.val : ℂˣ) = (-1) ^ (u + v).val := by
          rw [neg_one_pow_val_add, div_eq_mul_inv, ← inv_pow, inv_neg_one]
        have h1 := x.majorana_coboundary a b c d
        have h2 := y.majorana_coboundary c d e f
        have h3 : (2 : ZMod 2) = 0 := rfl
        simp only [h, ← neg_one_pow_val_add]
        have h4 : ε * (x.majorana b c d * y.majorana d e f) +
            ε * (x.majorana a c d * y.majorana d e f) + ε * (x.majorana a b d * y.majorana d e f) +
            ε * (x.majorana a b c * y.majorana c e f) + ε * (x.majorana a b c * y.majorana c d f) +
            ε * (x.majorana a b c * y.majorana c d e) = 0 := by
          linear_combination ε * y.majorana d e f * h1 + ε * x.majorana a b c * h2 -
            ε * x.majorana a b c * y.majorana d e f * h3
        rw [h4]
        simp [phaseCoboundary, cupOneSelf, cupTwo, fermionCoboundary] }
  parity_val _ _ := rfl
  val_pullback _ _ _ := rfl
  val_translate p x _ := Supersimplex.ext rfl rfl rfl rfl

namespace PairOperation

variable {ι κ : Type} {D : PairOperation}

theorem fillFermion_pullback (φ : κ → ι) (x y : Supersimplex ι) (a b c : κ) :
    D.fillFermion (pullback φ x) (pullback φ y) a b c = D.fillFermion x y (φ a) (φ b) (φ c) := by
  rw [fillFermion, grid_pullback]
  rfl

theorem fillFermion_translate (p : ι → ZMod 2) (x y : Supersimplex ι) :
    D.fillFermion (translate p x) (translate p y) = D.fillFermion x y := by
  unfold fillFermion
  rw [grid_translate]
  rfl

theorem fillPhase_pullback (φ : κ → ι) (x y : Supersimplex ι) (a b c d : κ) :
    D.fillPhase (pullback φ x) (pullback φ y) a b c d =
      D.fillPhase x y (φ a) (φ b) (φ c) (φ d) := by
  unfold fillPhase gridPhase
  rw [grid_pullback]
  rfl

theorem fillPhase_translate (p : ι → ZMod 2) (x y : Supersimplex ι) :
    D.fillPhase (translate p x) (translate p y) = D.fillPhase x y := by
  unfold fillPhase gridPhase
  rw [grid_translate]
  rfl

variable {X : Superspace.{0}} (f g : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌)

/-- The change of the fermion layer keeps the class. -/
theorem mk_map_closed : SSet.π₀.mk (D.closed.map f g) = SSet.π₀.mk (D.map f g) := by
  refine (mk_eq_mk ![f, g] (fun w x => gauge (fun a b c => w a * D.fillFermion (x 0) (x 1) a b c) 0
    (D.val (x 0) (x 1))) (fun φ w x => ?_) (fun p w x => ?_) (fun p => ?_) fun p => ?_).symm
  · simp only [fillFermion_pullback, D.val_pullback]
    rfl
  · simp only [fillFermion_translate, D.val_translate]
    exact gauge_translate _ _ _ _
  · refine (gauge_zero _).symm.trans (congrArg (gauge · 0 _) ?_)
    exact funext fun a => funext fun b => funext fun c => (zero_mul _).symm
  · refine congrArg (gauge · 0 _) ?_
    exact funext fun a => funext fun b => funext fun c => (one_mul _).symm

section Reduced

variable {f g} (hf : ∀ {c : SimplexCategoryᵒᵖ}
    (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c), (value f p).IsReduced)
  (hg : ∀ {c : SimplexCategoryᵒᵖ}
    (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c), (value g p).IsReduced)
  (h : ∀ {c : SimplexCategoryᵒᵖ} (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c),
    (value g p).parity = (value f p).parity)

include hf hg h

/-- An operation on reduced cocycles that only has phases gives the class of their sign. -/
theorem mk_map_signOperation (hD : D.IsPointed) (hD' : D.HasPhases) {ε : ZMod 2}
    (hε : ∀ {ι : Type} {x y : Supersimplex ι}, x.IsReduced → y.IsReduced → y.parity = x.parity →
      ∀ a b c d e, D.onTriangles x y a b c d e =
        .ofMul ((-1) ^ (ε * (x.majorana a b c * y.majorana c d e)).val)) :
    SSet.π₀.mk (D.map f g) = SSet.π₀.mk ((signOperation ε).map f g) := by
  refine (mk_eq_mk ![f, g] (fun w x => rephase
    (fun a b c d => if w a = 0 then 1 else (D.fillPhase (x 0) (x 1) a b c d).toMul)
    ((signOperation ε).val (x 0) (x 1))) (fun φ w x => ?_) (fun p w x => ?_) (fun p => ?_)
    fun p => ?_).symm
  · simp only [fillPhase_pullback, PairOperation.val_pullback]
    rfl
  · simp only [fillPhase_translate, PairOperation.val_translate]
    rfl
  · exact (rephase_one _).symm
  · obtain ⟨h1, h2⟩ := hD' (hf p) (hg p) (h p)
    refine Supersimplex.ext (D.parity_val _ _) h1 h2 ?_
    funext a b c d e
    refine Additive.ofMul.injective ?_
    refine (phase_eq hD hD' (hf p) (hg p) (h p) a b c d e).trans ?_
    rw [hε (hf p) (hg p) (h p), add_comm]
    exact (ofMul_phase_rephase (D.fillPhase (value f p) (value g p))
      ((signOperation ε).val (value f p) (value g p)) a b c d e).symm

end Reduced

/-- An operation that vanishes if one of the two cocycles does gives the class of the sign of their
Majorana layers, or zero. -/
theorem exists_mk_map_signOperation (hD : D.IsPointed) : ∃ ε : ZMod 2, ∀ {X : Superspace.{0}}
    {f g : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌},
    (∀ {c : SimplexCategoryᵒᵖ} (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c),
      (value f p).IsReduced) →
    (∀ {c : SimplexCategoryᵒᵖ} (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c),
      (value g p).IsReduced) →
    (∀ {c : SimplexCategoryᵒᵖ} (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c),
      (value g p).parity = (value f p).parity) →
    SSet.π₀.mk (D.map f g) = SSet.π₀.mk ((signOperation ε).map f g) := by
  obtain ⟨ε, hε⟩ := exists_onTriangles_eq hD.closed fun hx hy h => hD.layers_closed hx hy h
  exact ⟨ε, fun {X f g} hf hg h => (mk_map_closed f g).symm.trans
    (mk_map_signOperation hf hg h hD.closed (fun hx hy h => hD.layers_closed hx hy h) hε)⟩

end PairOperation

section Classes

variable {X : Superspace.{0}}

theorem classSum_eq_add (a b : SSet.π₀ (Superspace.mapSpace X supercohomologySpace)) :
    classSum a b = a + b := by
  obtain ⟨f, g, h, rfl, rfl, H⟩ := exists_isStack a b
  exact (classSum_of_isStack H).trans ((existsUnique_addCommGroup X).choose_spec.1 f g h H).symm

theorem mk_mapSum (f g : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) :
    SSet.π₀.mk (mapSum f g) = SSet.π₀.mk f + SSet.π₀.mk g :=
  classSum_eq_add (SSet.π₀.mk f) (SSet.π₀.mk g)

theorem mk_mapInverse (f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) :
    SSet.π₀.mk (mapInverse f) = -SSet.π₀.mk f := by
  refine eq_neg_of_add_eq_zero_right ((mk_mapSum f (mapInverse f)).symm.trans ?_)
  exact NaturalCocycle.mk_eq_zero fun p =>
    (sum_eq_stack (value f p) (inverse (value f p)) rfl).trans (stack_inverse _)

end Classes

namespace PairOperation

variable (D E : PairOperation)

/-- The difference of two operations. -/
noncomputable def sub : PairOperation where
  val x y := sum (D.val x y) (inverse (E.val x y))
  parity_val := D.parity_val
  val_pullback φ x y := by
    rw [D.val_pullback, E.val_pullback]
    rfl
  val_translate p x y := by
    rw [D.val_translate, E.val_translate, inverse_translate, sum_translate]

/-- The operation with the second cocycle replaced by zero. -/
noncomputable def left : PairOperation where
  val x _ := D.val x (zeroWith x.parity)
  parity_val x _ := D.parity_val x _
  val_pullback φ x _ := D.val_pullback φ x (zeroWith x.parity)
  val_translate p x _ := by
    refine Eq.trans ?_ (D.val_translate p x (zeroWith x.parity))
    rw [translate_zeroWith]
    rfl

/-- The operation with the first cocycle replaced by zero. -/
noncomputable def right : PairOperation where
  val x y := D.val (zeroWith x.parity) y
  parity_val x y := D.parity_val _ y
  val_pullback φ x y := D.val_pullback φ (zeroWith x.parity) y
  val_translate p x y := by
    refine Eq.trans ?_ (D.val_translate p (zeroWith x.parity) y)
    rw [translate_zeroWith]
    rfl

theorem sum_inverse_self {ι : Type} (x : Supersimplex ι) : sum x (inverse x) = zeroWith x.parity :=
  (sum_eq_stack x (inverse x) rfl).trans (stack_inverse x)

/-- The part of an operation that vanishes if one of the two cocycles does. -/
theorem isPointed_sub : ((D.sub D.right).sub (D.left.sub D.left.right)).IsPointed where
  left y := by
    have h (x : Supersimplex _) (hx : x.parity = y.parity) :
        sum x (inverse x) = zeroWith y.parity := by
      rw [sum_inverse_self, hx]
    let z := zeroWith y.parity
    exact (congrArg₂ (fun u v => sum u (inverse v)) (h (D.val z y) (D.parity_val z y))
      (h (D.val z z) (D.parity_val z z))).trans (sum_inverse_self z)
  right x := (sum_inverse_self (sum (D.val x (zeroWith x.parity))
    (inverse (D.val (zeroWith x.parity) (zeroWith x.parity))))).trans
      (congrArg zeroWith (D.parity_val x _))

end PairOperation

end StatementNotions
