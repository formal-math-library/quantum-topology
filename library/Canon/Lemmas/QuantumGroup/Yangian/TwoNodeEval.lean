/-
Evaluation modules of the Yangian of sl(2) × sl(2), one for each factor.
-/
import Canon.Lemmas.QuantumGroup.Yangian.EvalSlTwoModule
import Canon.Lemmas.RootSystem.SimplyLacedExamples

/-!
# Evaluation modules of `𝔰𝔩₂ × 𝔰𝔩₂`

The Yangian of `𝔰𝔩₂ × 𝔰𝔩₂` maps onto the Yangian of each factor.  So each factor has its evaluation
modules, on which the other factor acts by zero.

## Main definitions and results

* `YangianTwoNodes.NodeEval`: the evaluation module at a point of one factor.
* `YangianTwoNodes.x_smul`: the action of `x^±_{i,r}` on a sum of these modules.
-/

noncomputable section

namespace YangianTwoNodes

open QuantumGroup QuantumGroup.Yangian YangianEvalSlTwo
open QuantumGroup.CartanDatum.SimplyLacedExamples (twoNodes)

/-- The generators of the node `k` as those of the Yangian of `𝔰𝔩₂`, and zero for the other node. -/
def nodeVal (h : ℂ) (k : Fin 2) : Gen (Fin 2) → Yangian CartanDatum.slTwo h
  | .x s i r => if i = k then x CartanDatum.slTwo h s 0 r else 0
  | .xi i r => if i = k then xi CartanDatum.slTwo h 0 r else 0

/-- These values respect the relations. -/
theorem nodeVal_rel (h : ℂ) (k : Fin 2) ⦃p q : FreeAlgebra ℂ (Gen (Fin 2))⦄
    (hpq : Rel twoNodes h p q) :
    FreeAlgebra.lift ℂ (nodeVal h k) p = FreeAlgebra.lift ℂ (nodeVal h k) q := by
  have hp : ∀ i j : Fin 2, twoNodes.pairing i j = if i = j then 2 else 0 := by decide
  have hs : ∀ i j : Fin 2, i ≠ j → 0 < twoNodes.serreExp i j := by decide
  have hp' : CartanDatum.slTwo.pairing 0 0 = 2 := by decide
  have rel {p q} (hpq : Rel CartanDatum.slTwo h p q) := RingQuot.mkAlgHom_rel ℂ hpq
  cases hpq with
  | xi_xi i j r s =>
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [free, Ring.lie_def, nodeVal, hi, hj]
    simpa [Ring.lie_def] using! rel (.xi_xi 0 0 r s)
  | xi_zero_x e i j s =>
    rw [map_smul]
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [free, Ring.lie_def, nodeVal, hi, hj, hp]
    simpa [Ring.lie_def, hp'] using! rel (.xi_zero_x e 0 0 s)
  | xi_x e i j r s =>
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [free, Ring.lie_def, nodeVal, hi, hj, hp]
    simpa [Ring.lie_def, hp'] using! rel (.xi_x e 0 0 r s)
  | x_x e i j r s =>
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [free, Ring.lie_def, nodeVal, hi, hj, hp]
    simpa [Ring.lie_def, hp'] using! rel (.x_x e 0 0 r s)
  | xPlus_xMinus i r s =>
    by_cases hi : i = k <;> simp [free, Ring.lie_def, nodeVal, hi]
    simpa [Ring.lie_def] using! rel (.xPlus_xMinus 0 r s)
  | xPlus_xMinus_of_ne i j hij r s =>
    by_cases hi : i = k
    · have hj : j ≠ k := fun hj => hij (hi.trans hj.symm)
      simp [free, Ring.lie_def, nodeVal, hj]
    · simp [free, Ring.lie_def, nodeVal, hi]
  | serre e i j hij rs s =>
    have hn : 0 < twoNodes.serreExp i j := hs i j hij
    generalize twoNodes.serreExp i j = n at rs hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hn
    rw [map_sum, map_zero]
    refine Finset.sum_eq_zero fun π _ => ?_
    by_cases hj : j = k
    · have hi : i ≠ k := fun hi => hij (hi.trans hj.symm)
      simp [free, Ring.lie_def, nodeVal, hi]
    · generalize List.ofFn _ = l
      induction l with
      | nil => simp [free, nodeVal, hj]
      | cons a l ih => rw [List.foldr_cons, Ring.lie_def, map_sub, map_mul, map_mul, ih]; simp

/-- The action of the factor `k` on its evaluation module at `a`. -/
def nodeEnd (h a : ℂ) (k : Fin 2) : Yangian twoNodes h →ₐ[ℂ] Module.End ℂ (Eval h a) :=
  (evalHom h a).comp (RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (nodeVal h k), nodeVal_rel h k⟩)

/-- The generators `x^±_{i,r}` of the factor `k` act by `a^r` times matrix units, those of the other
factor by zero. -/
theorem nodeEnd_x (h a : ℂ) (k : Fin 2) (s : Bool) (i : Fin 2) (r : ℕ) :
    nodeEnd h a k (x twoNodes h s i r) =
      if i = k then a ^ r • evalEnd h a (if s then !![0, 1; 0, 0] else !![0, 0; 1, 0]) else 0 := by
  simp only [nodeEnd, x, AlgHom.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply, nodeVal, apply_ite (evalHom h a), map_zero, ← map_smul]
  refine congrArg (ite _ · 0) ?_
  simp only [evalHom, AlgHom.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]
  refine congrArg (evalEnd h a) ?_
  cases s <;> ext m n <;> fin_cases m <;> fin_cases n <;> simp [evalVal]

/-- The evaluation module at `a` of the factor `k`. -/
def NodeEval (h a : ℂ) (_k : Fin 2) : Type :=
  Eval h a

instance (h a : ℂ) (k : Fin 2) : AddCommGroup (NodeEval h a k) :=
  inferInstanceAs (AddCommGroup (Eval h a))

instance (h a : ℂ) (k : Fin 2) : Module ℂ (NodeEval h a k) :=
  inferInstanceAs (Module ℂ (Eval h a))

instance (h a : ℂ) (k : Fin 2) : Module.Finite ℂ (NodeEval h a k) :=
  inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))

instance (h a : ℂ) (k : Fin 2) : Module (Yangian twoNodes h) (NodeEval h a k) :=
  Module.compHom (Eval h a) (nodeEnd h a k).toRingHom

instance (h a : ℂ) (k : Fin 2) : IsScalarTower ℂ (Yangian twoNodes h) (NodeEval h a k) where
  smul_assoc r y v := LinearMap.congr_fun (map_smul (nodeEnd h a k) r y) v

variable {h : ℂ}

/-- On the sum of an evaluation module at `a 0` of the first factor and one at `a 1` of the second
the generators `x^±_{i,r}` act by powers of `a i`. -/
theorem x_smul (a : Fin 2 → ℂ) (s : Bool) (i : Fin 2) (r : ℕ) (v : ∀ k, NodeEval h (a k) k) :
    x twoNodes h s i r • v = a i ^ r • x twoNodes h s i 0 • v := by
  funext k
  refine LinearMap.congr_fun (f := nodeEnd h (a k) k (x twoNodes h s i r))
    (g := a i ^ r • nodeEnd h (a k) k (x twoNodes h s i 0)) ?_ (v k)
  rw [nodeEnd_x, nodeEnd_x]
  by_cases hik : i = k
  · rw [if_pos hik, if_pos hik, hik, pow_zero, one_smul]
  · rw [if_neg hik, if_neg hik, smul_zero]

/-- These operators are not zero. -/
theorem exists_x_smul_ne_zero (a : Fin 2 → ℂ) (s : Bool) (i : Fin 2) :
    ∃ v : ∀ k, NodeEval h (a k) k, x twoNodes h s i 0 • v ≠ 0 := by
  refine ⟨fun k => (fun _ => 1 : Fin 2 → ℂ), fun H => ?_⟩
  have H' : nodeEnd h (a i) i (x twoNodes h s i 0) (fun _ => 1 : Fin 2 → ℂ) = 0 := congrFun H i
  rw [nodeEnd_x, if_pos rfl, pow_zero, one_smul] at H'
  cases s
  · have := congrFun (show Matrix.mulVec !![(0 : ℂ), 0; 1, 0] (fun _ => 1) = 0 from H') 1
    simp [Matrix.mulVec, dotProduct] at this
  · have := congrFun (show Matrix.mulVec !![(0 : ℂ), 1; 0, 0] (fun _ => 1) = 0 from H') 0
    simp [Matrix.mulVec, dotProduct] at this

end YangianTwoNodes

end
