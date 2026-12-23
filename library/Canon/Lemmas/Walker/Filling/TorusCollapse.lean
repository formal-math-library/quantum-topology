/-
Surfaces that collapse to the torus, and the intersection form of a basis.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.PuncturedTorus
import Canon.Lemmas.Walker.Marking.FormInvariance

/-!
# The collapse to the torus

Let `c` be a family of loops of a punctured surface whose boundary is the product of the
commutators of consecutive members.  If the surface is mapped to the torus minus a disc, boundary to
boundary, then the pair of coordinates of the map has the value `1` under the intersection form
of `c`: the product of the commutators goes to the commutator of the two coordinate circles.

## Main definitions

* `ComparisonTheorems.Walker.Filling.turns r x`: how often a map to the circle turns along a loop.

## Main results

* `ComparisonTheorems.Walker.Filling.intersectionForm_turns_eq_one`
-/

open FundamentalGroup Casson.IsCassonOrientation SU2Rep

noncomputable section

namespace ComparisonTheorems.Walker.Filling

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] {x : P} {g : ℕ}

/-- The number of times that the map `r` to the circle turns along a loop at `x`. -/
def turns (r : C(X, Circle)) (x : X) : Additive (FundamentalGroup X x) →+ ℝ :=
  (Int.castAddHom ℝ).comp (MonoidHom.toAdditiveLeft
    ((Circle.fundamentalGroupEquiv (r x)).toMonoidHom.comp (FundamentalGroup.map r x)))

/-- The number of turns is the degree along every closed curve that the loop represents. -/
theorem turns_eq_degree (r : C(X, Circle)) {x : X} {w : FundamentalGroup X x} {γ : C(Circle, X)}
    (h : RepresentsLoop w γ) : turns r x (Additive.ofMul w) = Circle.degree (r.comp γ) := by
  show ((Circle.fundamentalGroupEquiv (r x) (FundamentalGroup.map r x w)).toAdd : ℝ) = _
  rw [(Circle.representsLoop_iff (r.comp γ) _).1 (h.map r), toAdd_ofAdd]

/-- The number of turns of a composite. -/
theorem turns_comp (r : C(X, Circle)) (f : C(P, X)) (w : FundamentalGroup P x) :
    turns (r.comp f) x (Additive.ofMul w) =
      turns r (f x) (Additive.ofMul (FundamentalGroup.map f x w)) :=
  congrArg (fun z => ((Circle.fundamentalGroupEquiv (r (f x)) z).toAdd : ℝ))
    (FundamentalGroup.map_comp_apply r f x w)

/-- The first coordinate of the torus minus a disc. -/
def torusFst : C(puncturedTorus, Circle) := ⟨fun p => p.1.1, by fun_prop⟩

/-- The second coordinate of the torus minus a disc. -/
def torusSnd : C(puncturedTorus, Circle) := ⟨fun p => p.1.2, by fun_prop⟩

/-- The fundamental group of the torus minus a disc is free on two loops with the turns `(0, -1)`
and `(1, 0)` whose commutator is the boundary. -/
theorem exists_basis_puncturedTorus {y : puncturedTorus}
    (hy : Nonempty (Path (puncturedTorusBoundary 1) y)) :
    ∃ d : FreeGroupBasis (Fin 2) (FundamentalGroup puncturedTorus y),
      turns torusFst y (Additive.ofMul (d 0)) = 0 ∧ turns torusSnd y (Additive.ofMul (d 0)) = -1 ∧
      turns torusFst y (Additive.ofMul (d 1)) = 1 ∧ turns torusSnd y (Additive.ofMul (d 1)) = 0 ∧
      RepresentsLoop (d 0 * d 1 * (d 0)⁻¹ * (d 1)⁻¹) puncturedTorusBoundary := by
  obtain ⟨c, h0, h1, hb⟩ := exists_freeGroupBasis_puncturedTorus
  obtain ⟨q', -⟩ := id hb
  obtain ⟨q⟩ := hy
  let e := fundamentalGroupMulEquivOfPath (q'.trans q)
  have hfst : RepresentsLoop (e (c 1)) (holedTorusLoopFst mem_puncturedTorus_left) :=
    (representsLoop_mulEquivOfPath_iff _).2 (h1 ▸ representsLoop_circleClass _)
  have hsnd : RepresentsLoop (e (c 0))⁻¹ (holedTorusLoopSnd mem_puncturedTorus_right) := by
    rw [← map_inv, h0, inv_inv]
    exact (representsLoop_mulEquivOfPath_iff _).2 (representsLoop_holedTorusClassSnd _ _)
  have hone : Circle.degree ⟨fun z => Circle.exp Real.pi * z, by fun_prop⟩ = 1 :=
    Circle.degree_eq_of_lift (F := fun t => Real.pi + t) (by fun_prop)
      (fun t => Circle.exp_add _ _) (t := 0) (by push_cast; ring)
  have hzero := Circle.degree_const (Circle.exp Real.pi * 1)
  have hneg : ∀ r : C(puncturedTorus, Circle), turns r y (Additive.ofMul (e (c 0))) =
      -Circle.degree (r.comp (holedTorusLoopSnd mem_puncturedTorus_right)) := fun r => by
    rw [← turns_eq_degree r hsnd, ofMul_inv, map_neg, neg_neg]
  refine ⟨c.map e, (hneg _).trans ?_, (hneg _).trans ?_, (turns_eq_degree _ hfst).trans ?_,
    (turns_eq_degree _ hfst).trans ?_, ?_⟩
  · exact neg_eq_zero.2 (congrArg Int.cast hzero |>.trans Int.cast_zero)
  · exact congrArg Neg.neg (congrArg Int.cast hone |>.trans Int.cast_one)
  · exact congrArg Int.cast hone |>.trans Int.cast_one
  · exact congrArg Int.cast hzero |>.trans Int.cast_zero
  · have h := (representsLoop_mulEquivOfPath_iff (q'.trans q)).2 hb
    rwa [map_mul, map_mul, map_mul, map_inv, map_inv] at h

/-- **The collapse to the torus.**  If a space is mapped to the torus minus a disc, a loop `ℓ` to
the boundary circle, and the product of the commutators of the pairs of `c` represents `ℓ`, then the
intersection form of `c` is `1` on the turns of the two coordinates. -/
theorem intersectionForm_turns_eq_one (hg : 0 < g) (f : C(P, puncturedTorus)) {ℓ : C(Circle, P)}
    (hℓ : f.comp ℓ = puncturedTorusBoundary) {c : Fin (2 * g) → FundamentalGroup P x}
    (hc : RepresentsLoop (commutatorWord c) ℓ) :
    intersectionForm (evenTerms c) (oddTerms c) (turns (torusFst.comp f) x)
      (turns (torusSnd.comp f) x) = 1 := by
  have hb : RepresentsLoop (FundamentalGroup.map f x (commutatorWord c)) puncturedTorusBoundary :=
    hℓ ▸ hc.map f
  obtain ⟨q, -⟩ := id hb
  obtain ⟨d, h1, h2, h3, h4, hd⟩ := exists_basis_puncturedTorus ⟨q.symm⟩
  obtain ⟨k, hk⟩ := isConj_iff.1 (hd.isConj hb)
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  let a : Fin (n + 1) → FundamentalGroup puncturedTorus (f x) := Fin.cons (k * d 0 * k⁻¹) 1
  let b : Fin (n + 1) → FundamentalGroup puncturedTorus (f x) := Fin.cons (k * d 1 * k⁻¹) 1
  have hab : commutatorProd (fun i => FundamentalGroup.map f x (evenTerms c i))
      (fun i => FundamentalGroup.map f x (oddTerms c i)) (n + 1) = commutatorProd a b (n + 1) := by
    have h₁ : commutatorProd a b (n + 1) = k * (d 0 * d 1 * (d 0)⁻¹ * (d 1)⁻¹) * k⁻¹ := by
      rw [commutatorProd, List.take_of_length_le (by simp), List.ofFn_succ, List.prod_cons]
      have h₂ : (List.ofFn fun i : Fin n =>
          a i.succ * b i.succ * (a i.succ)⁻¹ * (b i.succ)⁻¹).prod = 1 :=
        List.prod_eq_one fun z hz => by
          obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hz
          simp only [a, b, Fin.cons_succ, Pi.one_apply, mul_one, inv_one]
      rw [h₂]
      simp only [a, b, Fin.cons_zero]
      group
    rw [h₁, hk, Casson.commutatorWord_eq, commutatorProd, commutatorProd, map_list_prod,
      List.map_take, List.map_ofFn]
    simp only [Function.comp_def, map_mul, map_inv]
  have hconj : ∀ (t : Additive (FundamentalGroup puncturedTorus (f x)) →+ ℝ) z,
      t (Additive.ofMul (k * z * k⁻¹)) = t (Additive.ofMul z) := fun t z => by
    rw [ofMul_mul, ofMul_mul, ofMul_inv, map_add, map_add, map_neg, add_neg_cancel_comm]
  have h := intersectionForm_eq_of_commutatorProd_eq d hab (turns torusFst (f x))
    (turns torusSnd (f x))
  calc _ = intersectionForm (fun i => FundamentalGroup.map f x (evenTerms c i))
        (fun i => FundamentalGroup.map f x (oddTerms c i)) (turns torusFst (f x))
        (turns torusSnd (f x)) := by
          simp only [intersectionForm, turns_comp]
    _ = 1 := by
          rw [h, intersectionForm, Fin.sum_univ_succ]
          simp only [a, b, Fin.cons_zero, Fin.cons_succ, Pi.one_apply, ofMul_one, map_zero, hconj,
            h1, h2, h3, h4, mul_zero, sub_zero, Finset.sum_const_zero]
          norm_num

end ComparisonTheorems.Walker.Filling

end
