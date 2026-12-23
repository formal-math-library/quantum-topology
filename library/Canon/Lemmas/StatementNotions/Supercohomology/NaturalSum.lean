import Canon.Lemmas.StatementNotions.Supercohomology.NaturalOperation
import Canon.Lemmas.StatementNotions.Supercohomology.OperationClass

/-!
# The sum in supercohomology is unique

Every operation on pairs of supercohomology classes that is natural and has a unit is isomorphic to
the sum.  The isomorphism is a translation, possibly followed by the multiplication of the phases by
the Pontryagin square of the Majorana layer.

## Main results

* `StatementNotions.exists_equiv_sum`: the isomorphism with the sum.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat

namespace StatementNotions

open Supercocycle Supersimplex FurtherProofs.EmergentFermions

/-- A cocycle that only has phases changes a stack by these phases. -/
theorem Supersimplex.layers_stack {ι : Type} (x y : Supersimplex ι) (h : y.parity = x.parity)
    (hy : y.majorana = 0) (hy' : y.fermion = 0) : (stack x y h).majorana = x.majorana ∧
      (stack x y h).fermion = x.fermion ∧ ∀ a b c d e,
        (stack x y h).phase a b c d e = x.phase a b c d e * y.phase a b c d e := by
  refine ⟨?_, ?_, fun a b c d e => ?_⟩
  · simp [stack, hy]
  · simp [stack, hy, hy', cupOne]
  · simp [stack, stackRoot, stackExponent, stackSign, hy, hy', cross, cupOne, lift, root]

namespace PairOperation

variable (D E : PairOperation) {X : Superspace.{0}}
  (f g : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌)

theorem mk_map_sub : SSet.π₀.mk ((D.sub E).map f g) =
    SSet.π₀.mk (D.map f g) - SSet.π₀.mk (E.map f g) := by
  rw [sub_eq_add_neg, ← mk_mapInverse, ← mk_mapSum]
  rfl

theorem map_left : D.left.map f g = D.map f (matched f (zeroMap X)) :=
  map_ext fun _ => congrArg (D.val _) (withParity_zeroWith _ _).symm

theorem map_right : D.right.map f g = D.map (matched f (zeroMap X)) g :=
  map_ext fun _ => congrArg (D.val · _) (withParity_zeroWith _ _).symm

end PairOperation

variable {m : ∀ X : Superspace.{0}, SSet.π₀ (Superspace.mapSpace X supercohomologySpace) →
    SSet.π₀ (Superspace.mapSpace X supercohomologySpace) →
      SSet.π₀ (Superspace.mapSpace X supercohomologySpace)}
  (hm : ∀ {X Y : Superspace.{0}} (f : X ⟶ Y)
    (a b : SSet.π₀ (Superspace.mapSpace Y supercohomologySpace)),
    m X (SSet.mapπ₀ (Superspace.mapSpacePre f supercohomologySpace) a)
        (SSet.mapπ₀ (Superspace.mapSpacePre f supercohomologySpace) b) =
      SSet.mapπ₀ (Superspace.mapSpacePre f supercohomologySpace) (m Y a b))

include hm

/-- A natural operation with the unit zero is the sum up to the class of a sign. -/
theorem exists_eq_add_signOperation (h : ∀ X a, m X 0 a = a) (h' : ∀ X a, m X a 0 = a) :
    ∃ ε : ZMod 2, ∀ (X : Superspace.{0}) a b,
      ∃ f g : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌,
        SSet.π₀.mk f = a ∧ SSet.π₀.mk g = b ∧
        (∀ {c : SimplexCategoryᵒᵖ}
          (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c),
          (value g p).parity = (value f p).parity) ∧
        m X a b = a + b + SSet.π₀.mk ((signOperation ε).map f g) := by
  obtain ⟨D, hD⟩ := exists_pairOperation m hm
  obtain ⟨ε, hε⟩ := PairOperation.exists_mk_map_signOperation D.isPointed_sub
  refine ⟨ε, fun X a b => ?_⟩
  induction a with | mk f
  induction b with | mk g
  obtain ⟨f, hf, hf'⟩ := exists_isReduced f
  obtain ⟨g, hg, hg'⟩ := exists_isReduced g
  rw [← hf', ← hg', ← mk_matched f g]
  have h1 {c : SimplexCategoryᵒᵖ}
      (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c) :
      (value (matched f g) p).parity = (value f p).parity := parity_withParity _ _
  have h2 {c : SimplexCategoryᵒᵖ}
      (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c) :
      (value (matched f g) p).IsReduced := isReduced_withParity (hg p) _
  have h3 : SSet.π₀.mk (zeroMap X) = 0 := NaturalCocycle.mk_eq_zero fun _ => rfl
  refine ⟨f, matched f g, rfl, rfl, h1, ?_⟩
  rw [← hε hf h2 h1]
  simp only [PairOperation.mk_map_sub, PairOperation.map_left, PairOperation.map_right, ← hD,
    mk_matched, h3, h, h']
  abel

/-- A natural operation with the unit zero is isomorphic to the sum. -/
theorem exists_equiv_sum_of_zero (h : ∀ X a, m X 0 a = a) (h' : ∀ X a, m X a 0 = a) :
    ∃ θ : ∀ X : Superspace.{0}, SSet.π₀ (Superspace.mapSpace X supercohomologySpace) ≃
        SSet.π₀ (Superspace.mapSpace X supercohomologySpace),
      (∀ {X Y : Superspace.{0}} (f : X ⟶ Y)
        (a : SSet.π₀ (Superspace.mapSpace Y supercohomologySpace)),
        θ X (SSet.mapπ₀ (Superspace.mapSpacePre f supercohomologySpace) a) =
          SSet.mapπ₀ (Superspace.mapSpacePre f supercohomologySpace) (θ Y a)) ∧
      ∀ X a b, θ X (m X a b) = θ X a + θ X b := by
  obtain ⟨ε, hε⟩ := exists_eq_add_signOperation hm h h'
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h2 ε with rfl | rfl
  · refine ⟨fun X => Equiv.refl _, fun _ _ => rfl, fun X a b => ?_⟩
    obtain ⟨f, g, rfl, rfl, -, hfg⟩ := hε X a b
    refine hfg.trans (add_eq_left.2 (NaturalCocycle.mk_eq_zero fun p => ?_))
    refine Supersimplex.ext rfl rfl rfl (funext fun a => funext fun b => funext fun c =>
      funext fun d => funext fun e => ?_)
    exact congrArg (fun z : ZMod 2 => (-1 : ℂˣ) ^ z.val) (zero_mul _)
  · refine ⟨squareEquiv, fun f a => ?_, fun X a b => ?_⟩
    · induction a with | mk a
      rfl
    · obtain ⟨f, g, rfl, rfl, hp, hfg⟩ := hε X a b
      rw [hfg, ← mk_mapSum, ← mk_mapSum, ← classSum_eq_add]
      refine (classSum_squareEquiv (h := mapSum (mapSum f g) ((signOperation 1).map f g))
        fun p => ⟨hp p, rfl, ?_⟩).symm
      let s := (signOperation 1).val (value f p) (value g p)
      have h3 : value (mapSum (mapSum f g) ((signOperation 1).map f g)) p =
          stack (stack (value f p) (value g p) (hp p)) s rfl :=
        (congrArg (sum · s) (sum_eq_stack _ _ (hp p))).trans
          (sum_eq_stack (stack (value f p) (value g p) (hp p)) s rfl)
      obtain ⟨h4, h5, h6⟩ := layers_stack (stack (value f p) (value g p) (hp p)) s rfl rfl rfl
      rw [h3]
      refine ⟨h4, h5, fun a b c d e => (h6 a b c d e).trans (congrArg (_ * ·) ?_)⟩
      exact congrArg (fun z : ZMod 2 => (-1 : ℂˣ) ^ z.val) (one_mul _)

/-- **A natural operation on supercohomology classes with a unit is isomorphic to the sum.** -/
theorem exists_equiv_sum
    {u : ∀ X : Superspace.{0}, SSet.π₀ (Superspace.mapSpace X supercohomologySpace)}
    (hu : ∀ {X Y : Superspace.{0}} (f : X ⟶ Y),
      SSet.mapπ₀ (Superspace.mapSpacePre f supercohomologySpace) (u Y) = u X)
    (h : ∀ X a, m X (u X) a = a) (h' : ∀ X a, m X a (u X) = a) :
    ∃ θ : ∀ X : Superspace.{0}, SSet.π₀ (Superspace.mapSpace X supercohomologySpace) ≃
        SSet.π₀ (Superspace.mapSpace X supercohomologySpace),
      (∀ {X Y : Superspace.{0}} (f : X ⟶ Y)
        (a : SSet.π₀ (Superspace.mapSpace Y supercohomologySpace)),
        θ X (SSet.mapπ₀ (Superspace.mapSpacePre f supercohomologySpace) a) =
          SSet.mapπ₀ (Superspace.mapSpacePre f supercohomologySpace) (θ Y a)) ∧
      ∀ X a b, θ X (m X a b) = θ X a + θ X b := by
  have hadd {X Y : Superspace.{0}} (f : X ⟶ Y)
      (a b : SSet.π₀ (Superspace.mapSpace Y supercohomologySpace)) :
      SSet.mapπ₀ (Superspace.mapSpacePre f supercohomologySpace) (a + b) =
        SSet.mapπ₀ (Superspace.mapSpacePre f supercohomologySpace) a +
          SSet.mapπ₀ (Superspace.mapSpacePre f supercohomologySpace) b :=
    map_add (supercohomologyFour.map f.op).hom a b
  have hsub {X Y : Superspace.{0}} (f : X ⟶ Y)
      (a b : SSet.π₀ (Superspace.mapSpace Y supercohomologySpace)) :
      SSet.mapπ₀ (Superspace.mapSpacePre f supercohomologySpace) (a - b) =
        SSet.mapπ₀ (Superspace.mapSpacePre f supercohomologySpace) a -
          SSet.mapπ₀ (Superspace.mapSpacePre f supercohomologySpace) b :=
    map_sub (supercohomologyFour.map f.op).hom a b
  obtain ⟨θ, hθ, hθ'⟩ := exists_equiv_sum_of_zero (m := fun X a b => m X (a + u X) (b + u X) - u X)
    (fun f a b => by rw [hsub, ← hm, hadd, hadd, hu]) (fun X a => by simp [h])
    fun X a => by simp [h']
  refine ⟨fun X => (Equiv.subRight (u X)).trans (θ X), fun f a => ?_, fun X a b => ?_⟩
  · refine (congrArg (θ _) ?_).trans (hθ f (a - u _))
    exact (congrArg (_ - ·) (hu f).symm).trans (hsub f a (u _)).symm
  · refine Eq.trans (congrArg (θ X) ?_) (hθ' X (a - u X) (b - u X))
    simp

end StatementNotions
