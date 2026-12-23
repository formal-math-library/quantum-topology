/-
The twisted representation of the localised algebra of a quiver and its splitting.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Gauge
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Subquiver
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The twisted representation and the splitting of the algebra of a quiver

Let every arrow outside `p` be below every arrow in `p`.  Let a family for `p` be moved across
exchanged matrices `S` by `S_v,₁ P₂ = R P₂ R⁻¹ S_v,₁`, and let a family for the other arrows
commute with it and with `S`.  Then the first family and the gauge transform of the second satisfy
the relations of the whole quiver.

On `B ⊗ C`, the algebras of the two sets of arrows, this is a representation taking `1 ⊗ 1` along
`b c` to `b ⊗ c`, so that multiplication `B ⊗ C → D_q(Mat(Q, d))°` is injective.

* `QuantumGroup.QuiverFrobenius.Intertwines`: the rule to move a matrix across `S`.
* `QuantumGroup.QuiverFrobenius.IsLocalizedFamily.twist`: the twisted family.
* `QuantumGroup.QuiverFrobenius.twistRep`: the twisted representation.
* `QuantumGroup.QuiverFrobenius.splitMap_injective`: the splitting.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver
open scoped Kronecker TensorProduct

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ}

section Intertwines

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {B C : Type*} [Ring B] [Algebra k B] [Ring C]
  [Algebra k C]

variable (q) in
/-- The matrix `P` moves across `S` by `S_v,₁ P₂ = R P₂ R⁻¹ S_v,₁`. -/
def Intertwines (S : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B) {r c : V}
    (P : Matrix (Fin (d r)) (Fin (d c)) B) : Prop :=
  ∀ v, legOne (S v) (d r) * legTwo (d v) P =
    vertexRMatrix q d v r * legTwo (d v) P * vertexRMatrix q⁻¹ d v c * legOne (S v) (d c)

theorem Intertwines.map {S : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B} {r c : V}
    {P : Matrix (Fin (d r)) (Fin (d c)) B} (h : Intertwines q S P) (f : B →ₐ[k] C) :
    Intertwines q (fun w => (S w).map f) (P.map f) := fun v => by
  have e := congrArg (fun M => M.map f) (h v)
  simpa only [Matrix.map_mul, map_kronecker, map_one_matrix, map_vertexRMatrix] using e

theorem IsExchangeFamily.map {S S' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B}
    (h : IsExchangeFamily d q S S') (f : B →ₐ[k] C) :
    IsExchangeFamily d q (fun w => (S w).map f) (fun w => (S' w).map f) := by
  refine ⟨fun w => ?_, fun w => ?_, fun v w => ?_⟩
  · rw [← Matrix.map_mul, h.mul_inv, map_one_matrix]
  · rw [← Matrix.map_mul, h.inv_mul, map_one_matrix]
  · have e := congrArg (fun M => M.map f) (h.exch_eq v w)
    simpa only [Matrix.map_mul, map_kronecker, map_one_matrix, map_vertexRMatrix] using e

/-- A gauge transform of `X` is exchanged with a matrix that moves across the gauge. -/
theorem isBraidPair_of_intertwines {S S' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B}
    (hS : IsExchangeFamily d q S S') {r c r' c' : V} {X : Matrix (Fin (d r)) (Fin (d c)) B}
    {P : Matrix (Fin (d r')) (Fin (d c')) B} (hP : Intertwines q S P)
    (hXP : ∀ i j a b, Commute (X i j) (P a b)) : IsBraidPair q d (S r * X * S' c) P := by
  have hc : legTwo (d c) P * legOne (S' c) (d c') = legOne (S' c) (d r') *
      (vertexRMatrix q d c r' * legTwo (d c) P * vertexRMatrix q⁻¹ d c c') := by
    calc legTwo (d c) P * legOne (S' c) (d c')
        = legOne (S' c) (d r') * (legOne (S c) (d r') * legTwo (d c) P) *
            legOne (S' c) (d c') := by
          rw [← Matrix.mul_assoc (legOne (S' c) (d r')) (legOne (S c) (d r')), kronecker_one_mul,
            hS.inv_mul, one_kronecker_one, Matrix.one_mul]
      _ = _ := by
          rw [hP c, Matrix.mul_assoc, Matrix.mul_assoc _ (legOne (S c) (d c')),
            kronecker_one_mul, hS.mul_inv, one_kronecker_one, Matrix.mul_one]
  have hr : ∀ {n : Type} (Z : Matrix (Fin (d r) × Fin (d c')) n B),
      vertexRMatrix q d r r' * (legTwo (d r) P * (vertexRMatrix q⁻¹ d r c' *
        (legOne (S r) (d c') * Z))) = legOne (S r) (d r') * (legTwo (d r) P * Z) := fun Z => by
    simp only [← Matrix.mul_assoc]
    rw [hP r]
  unfold IsBraidPair
  simp only [legOne, legTwo] at hc hr ⊢
  simp only [← kronecker_one_mul, Matrix.mul_assoc]
  rw [hr, reassoc (leg_comm X P hXP), hc]
  simp only [Matrix.mul_assoc]

end Intertwines

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}
  {p p' : Q.I₁ → Prop} [DecidablePred p] (hc : ∀ e, p' e ↔ ¬ p e)
  (hord : ∀ e f, p' e → p f → e < f)

section Family

variable {B : Type*} [Ring B] [Algebra k B] {G : (subquiver Q p).MatrixFamily d B}
  {H : (subquiver Q p').MatrixFamily d B}
  {Gs : ∀ e : {e // p e}, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt : ∀ e : {e // p e}, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}
  {Hs : ∀ e : {e // p' e}, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Ht : ∀ e : {e // p' e}, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}

omit [LinearOrder Q.I₁] in
theorem sourceFactor_combineFamily (c : k) (e : Q.I₁) :
    sourceFactor c (combineFamily hc G H) e = combineEnd hc Q.s
      (sourceFactor (Q := subquiver Q p) c G) (sourceFactor (Q := subquiver Q p') c H) e := by
  unfold combineEnd
  split_ifs with h <;> unfold sourceFactor <;> split_ifs with he <;>
    simp only [combineFamily_inl_pos hc, combineFamily_inr_pos hc, combineFamily_inl_neg hc,
      combineFamily_inr_neg hc, h, not_false_eq_true] <;> rfl

omit [LinearOrder Q.I₁] in
theorem targetFactor_combineFamily (c : k) (e : Q.I₁) :
    targetFactor c (combineFamily hc G H) e = combineEnd hc Q.t
      (targetFactor (Q := subquiver Q p) c G) (targetFactor (Q := subquiver Q p') c H) e := by
  unfold combineEnd
  split_ifs with h <;> unfold targetFactor <;> split_ifs with he <;>
    simp only [combineFamily_inl_pos hc, combineFamily_inr_pos hc, combineFamily_inl_neg hc,
      combineFamily_inr_neg hc, h, not_false_eq_true] <;> rfl

include hord in
/-- **The twisted family satisfies the relations of the whole quiver.** -/
theorem IsLocalizedFamily.twist (hG : IsLocalizedFamily q (Q := subquiver Q p) G Gs Gt)
    (hH : IsLocalizedFamily q (Q := subquiver Q p') H Hs Ht)
    {S S' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B} (hS : IsExchangeFamily d q S S')
    (hHS : ∀ x w i j a b, Commute (H x i j) (S w a b))
    (hHG : ∀ x y i j a b, Commute (H x i j) (G y a b)) (hGS : ∀ y, Intertwines q S (G y)) :
    IsLocalizedFamily q (combineFamily hc G (gaugeFamily (Q := subquiver Q p') S S' H))
      (combineEnd hc Q.s Gs fun e => S (Q.s e) * Hs e * S' (Q.s e))
      (combineEnd hc Q.t Gt fun e => S (Q.t e) * Ht e * S' (Q.t e)) := by
  have hH' := hH.gauge (Q := subquiver Q p') hS hHS
  have hmix : ∀ (x : (subquiver Q p').I₁ ⊕ (subquiver Q p').I₁) y,
      IsBraidPair q d (gaugeFamily (Q := subquiver Q p') S S' H x) (G y) := fun x y =>
    isBraidPair_of_intertwines hS (hGS y) (hHG x y)
  refine ⟨⟨fun e he => ?_, fun e he => ?_, fun x y hxy => ?_⟩, fun e => ?_, fun e => ?_,
    fun e => ?_, fun e => ?_⟩
  · by_cases h : p e
    · rw [combineFamily_inl_pos hc h, combineFamily_inr_pos hc h]
      exact hG.loop ⟨e, h⟩ he
    · rw [combineFamily_inl_neg hc h, combineFamily_inr_neg hc h]
      exact hH'.loop ⟨e, (hc e).2 h⟩ he
  · by_cases h : p e
    · rw [combineFamily_inl_pos hc h, combineFamily_inr_pos hc h]
      exact hG.edge ⟨e, h⟩ he
    · rw [combineFamily_inl_neg hc h, combineFamily_inr_neg hc h]
      exact hH'.edge ⟨e, (hc e).2 h⟩ he
  · have hbad : ∀ e f, e < f → p e → ¬ p f → False := fun e f hef h h' =>
      lt_asymm hef (hord f e ((hc f).2 h') h)
    rcases x with e | e <;> rcases y with f | f <;> by_cases h : p e <;> by_cases h' : p f <;>
      simp only [combineFamily_inl_pos hc, combineFamily_inr_pos hc, combineFamily_inl_neg hc,
        combineFamily_inr_neg hc, h, h', not_false_eq_true] <;>
      first
        | exact (hbad e f hxy h h').elim
        | exact hmix _ _
        | exact hG.braid _ _ hxy
        | exact hH'.braid _ _ hxy
  all_goals
    simp only [sourceFactor_combineFamily, targetFactor_combineFamily, combineEnd]
    split_ifs with h
  · exact hG.source_mul _
  · exact hH'.source_mul _
  · exact hG.mul_source _
  · exact hH'.mul_source _
  · exact hG.target_mul _
  · exact hH'.target_mul _
  · exact hG.mul_target _
  · exact hH'.mul_target _

end Family

-- The ring of endomorphisms of a quotient needs its two additive structures unfolded.
set_option backward.isDefEq.respectTransparency false

variable (q Q d p) in
/-- The algebra of the arrows in `p`. -/
abbrev ArrowsAlgebra := LocalizedQuantumQuiverAlgebra q (subquiver Q p) d

variable {S S' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) (Module.End k (ArrowsAlgebra q Q d p))}
  (hS : IsExchangeFamily d q S S')
  (hint : ∀ x, Intertwines q S
    ((LocalizedQuantumQuiverAlgebra.gen q (subquiver Q p) d x).map
      (Algebra.lmul k (ArrowsAlgebra q Q d p))))

variable (q Q d p p') in
/-- An operator on the first factor. -/
def firstFactor : Module.End k (ArrowsAlgebra q Q d p) →ₐ[k]
    Module.End k (ArrowsAlgebra q Q d p ⊗[k] ArrowsAlgebra q Q d p') :=
  Module.End.rTensorAlgHom k (ArrowsAlgebra q Q d p) (ArrowsAlgebra q Q d p')

variable (q Q d p p') in
/-- Left multiplication on the first factor. -/
def leftAct : ArrowsAlgebra q Q d p →ₐ[k]
    Module.End k (ArrowsAlgebra q Q d p ⊗[k] ArrowsAlgebra q Q d p') :=
  (firstFactor q Q d p p').comp
    (Algebra.lmul k (ArrowsAlgebra q Q d p))

variable (q Q d p p') in
/-- Left multiplication on the second factor. -/
def rightAct : ArrowsAlgebra q Q d p' →ₐ[k]
    Module.End k (ArrowsAlgebra q Q d p ⊗[k] ArrowsAlgebra q Q d p') :=
  (Module.End.lTensorAlgHom k (ArrowsAlgebra q Q d p') (ArrowsAlgebra q Q d p)).comp
    (Algebra.lmul k (ArrowsAlgebra q Q d p'))

omit [DecidablePred p] in
theorem rTensorAct_tmul (f : Module.End k (ArrowsAlgebra q Q d p)) (a : ArrowsAlgebra q Q d p)
    (b : ArrowsAlgebra q Q d p') :
    firstFactor q Q d p p' f (a ⊗ₜ b) =
      f a ⊗ₜ b := rfl

omit [DecidablePred p] in
theorem leftAct_tmul (f a : ArrowsAlgebra q Q d p) (b : ArrowsAlgebra q Q d p') :
    leftAct q Q d p p' f (a ⊗ₜ b) = (f * a) ⊗ₜ b := rfl

omit [DecidablePred p] in
theorem rightAct_tmul (g : ArrowsAlgebra q Q d p') (a : ArrowsAlgebra q Q d p)
    (b : ArrowsAlgebra q Q d p') :
    rightAct q Q d p p' g (a ⊗ₜ b) = a ⊗ₜ (g * b) := rfl

omit [DecidablePred p] in
theorem commute_rightAct (f : Module.End k (ArrowsAlgebra q Q d p)) (c : (ArrowsAlgebra q Q d p')) :
    Commute (rightAct q Q d p p' c) (firstFactor q Q d p p' f) :=
  TensorProduct.ext' fun a b => by
    rw [Module.End.mul_apply, Module.End.mul_apply, rTensorAct_tmul, rightAct_tmul,
      rightAct_tmul, rTensorAct_tmul]

include hord hS hint in
theorem isLocalizedFamily_twist :
    IsLocalizedFamily q
      (combineFamily hc
        (fun x => (LocalizedQuantumQuiverAlgebra.gen q (subquiver Q p) d x).map
          (leftAct q Q d p p'))
        (gaugeFamily (Q := subquiver Q p')
          (fun w => (S w).map (firstFactor q Q d p p'))
          (fun w => (S' w).map (firstFactor q Q d p p'))
          fun x => (LocalizedQuantumQuiverAlgebra.gen q (subquiver Q p') d x).map
            (rightAct q Q d p p')))
      (combineEnd hc Q.s (fun e => (genSourceInv q (subquiver Q p) d e).map (leftAct q Q d p p'))
        fun e => (S (Q.s e)).map (firstFactor q Q d p p') *
          (genSourceInv q (subquiver Q p') d e).map (rightAct q Q d p p') *
          (S' (Q.s e)).map (firstFactor q Q d p p'))
      (combineEnd hc Q.t (fun e => (genTargetInv q (subquiver Q p) d e).map (leftAct q Q d p p'))
        fun e => (S (Q.t e)).map (firstFactor q Q d p p') *
          (genTargetInv q (subquiver Q p') d e).map (rightAct q Q d p p') *
          (S' (Q.t e)).map (firstFactor q Q d p p')) := by
  refine (isLocalizedFamily_gen.map (leftAct q Q d p p')).twist hc hord
    (isLocalizedFamily_gen.map (rightAct q Q d p p')) (hS.map _)
    (fun x w i j a b => commute_rightAct _ _) (fun x y i j a b => commute_rightAct _ _)
    fun y => ?_
  simpa only [Matrix.map_map, leftAct, AlgHom.coe_comp] using
    (hint y).map (firstFactor q Q d p p')

/-- The twisted representation of `D_q(Mat(Q, d))°` on `B ⊗ C`. -/
def twistRep : LocalizedQuantumQuiverAlgebra q Q d →ₐ[k]
    Module.End k (ArrowsAlgebra q Q d p ⊗[k] ArrowsAlgebra q Q d p') :=
  localizedLift _ _ _ (isLocalizedFamily_twist hc hord hS hint)

include hord hS hint in
theorem twistRep_subquiverMap :
    (twistRep hc hord hS hint).comp (subquiverMap q Q d p) = leftAct q Q d p p' := by
  refine localizedAlgHom_ext fun x i j => ?_
  rcases x with e | e <;>
    simp [twistRep, restrictFamily, combineFamily, e.2]

variable (h1 : ∀ w a b, S w a b 1 = if a = b then 1 else 0)
  (h1' : ∀ w a b, S' w a b 1 = if a = b then 1 else 0)

omit [DecidablePred p] in
include h1 h1' in
theorem twisted_apply_one_tmul {r c : Q.I₀}
    (M : Matrix (Fin (d r)) (Fin (d c)) (ArrowsAlgebra q Q d p')) (i j)
    (y : (ArrowsAlgebra q Q d p')) :
    ((S r).map (firstFactor q Q d p p') * M.map (rightAct q Q d p p') *
        (S' c).map (firstFactor q Q d p p')) i j (1 ⊗ₜ y) =
      1 ⊗ₜ (M i j * y) := by
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, LinearMap.sum_apply,
    Module.End.mul_apply, rTensorAct_tmul, rightAct_tmul, h1, h1', TensorProduct.ite_tmul,
    apply_ite, map_zero]
  rw [Finset.sum_comm]
  simp

include hord hS hint h1 h1' in
/-- The other arrows act on `1 ⊗ C` by multiplication. -/
theorem twistRep_apply_one_tmul (c y : (ArrowsAlgebra q Q d p')) :
    twistRep hc hord hS hint (subquiverMap q Q d p' c) (1 ⊗ₜ y) = 1 ⊗ₜ (c * y) := by
  have hx : ∀ e : {e // p' e}, ¬ p e.1 := fun e => (hc e.1).1 e.2
  induction c using localizedInduction generalizing y with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, ← Algebra.smul_def,
      TensorProduct.tmul_smul]
  | gen x i j =>
    rcases x with e | e <;>
      simp only [twistRep, subquiverMap_gen, restrictFamily, localizedLift_gen,
        combineFamily_inl_neg hc (hx e), combineFamily_inr_neg hc (hx e)] <;>
      exact twisted_apply_one_tmul h1 h1' _ i j y
  | sourceInv e i j =>
    simp only [twistRep, subquiverMap, localizedLift_genSourceInv, combineEnd, dif_neg (hx e)]
    exact twisted_apply_one_tmul h1 h1' _ i j y
  | targetInv e i j =>
    simp only [twistRep, subquiverMap, localizedLift_genTargetInv, combineEnd, dif_neg (hx e)]
    exact twisted_apply_one_tmul h1 h1' _ i j y
  | add a b ha hb => simp [ha, hb, add_mul, TensorProduct.tmul_add]
  | mul a b ha hb => simp [Module.End.mul_apply, ha, hb, mul_assoc]

variable (q Q d p p') in
/-- The multiplication `b ⊗ c ↦ b c`. -/
def splitMap : ArrowsAlgebra q Q d p ⊗[k] ArrowsAlgebra q Q d p' →ₗ[k]
    LocalizedQuantumQuiverAlgebra q Q d :=
  TensorProduct.lift ((LinearMap.mul k (LocalizedQuantumQuiverAlgebra q Q d)).compl₁₂
    (subquiverMap q Q d p).toLinearMap (subquiverMap q Q d p').toLinearMap)

omit [DecidablePred p] in
@[simp]
theorem splitMap_tmul (b : (ArrowsAlgebra q Q d p)) (c : (ArrowsAlgebra q Q d p')) :
    splitMap q Q d p p' (b ⊗ₜ c) = subquiverMap q Q d p b * subquiverMap q Q d p' c := rfl

include hc hord hS hint h1 h1' in
/-- **Multiplication of the two algebras of arrows is injective.** -/
theorem splitMap_injective : Function.Injective (splitMap q Q d p p') := by
  refine Function.LeftInverse.injective
    (g := fun a => twistRep hc hord hS hint a (1 ⊗ₜ 1)) fun z => ?_
  show twistRep hc hord hS hint (splitMap q Q d p p' z) (1 ⊗ₜ 1) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    rw [splitMap_tmul, map_mul, Module.End.mul_apply,
      twistRep_apply_one_tmul hc hord hS hint h1 h1', mul_one,
      ← AlgHom.comp_apply, twistRep_subquiverMap]
    simp only [leftAct_tmul, mul_one]
  | add z w hz hw => simp [hz, hw]

end QuantumGroup.QuiverFrobenius

end
