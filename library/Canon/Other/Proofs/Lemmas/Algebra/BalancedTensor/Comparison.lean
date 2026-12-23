import Canon.Other.Proofs.Lemmas.Algebra.BalancedTensor.Parts
import Mathlib.Algebra.Module.BigOperators

/-!
# A bimodule comparison on modules

Let `f : B → A` and `g : A → C`. Suppose that, on chosen idempotent parts, the tensors
`A ⊗_B A` with some elements of `A` and the part of `C` with some elements of `A` correspond one
to one, by the multiplication around an element `τ` and by contractions. Then the same maps between
two composites of induction and restriction of any module of the chosen part are bijective.

## Main statements

* `Canon.InductionPart.ComparisonData.bijective_comparison`: the comparison on modules.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.InductionPart

universe u w

variable {k : Type u} [CommRing k] {B A C : Type w} [Ring B] [Algebra k B] [Ring A] [Algebra k A]
  [Ring C] [Algebra k C]

/-- The idempotents, the crossing `τ` with its part `s` between the idempotents, the contractions
`x` and the elements `y` of a comparison. -/
structure ComparisonData (f : B →ₐ[k] A) (g : A →ₐ[k] C) (d₁ d₂ : ℕ) where
  /-- The idempotent of the inner strand on the right. -/
  p : A
  /-- The idempotent of the inner strand on the left. -/
  q : A
  /-- The idempotent of the outer strand on the right. -/
  p' : C
  /-- The idempotent of the outer strand on the left. -/
  q' : C
  /-- The central idempotent of the chosen part. -/
  e : A
  /-- The element of `B` that is `e` on the inner idempotents. -/
  b : B
  /-- The element around which tensors multiply. -/
  τ : C
  /-- The part of `τ` between the idempotents. -/
  s : C
  /-- The elements by which tensors contract. -/
  x : Fin d₁ → A
  /-- The elements outside the tensors. -/
  y : Fin d₂ → C
  commute_p : ∀ r, Commute (f r) p
  commute_q : ∀ r, Commute (f r) q
  commute_p' : ∀ r, Commute (g r) p'
  commute_q' : ∀ r, Commute (g r) q'
  p_mul_p : p * p = p
  q_mul_q : q * q = q
  p'_mul_p' : p' * p' = p'
  q'_mul_q' : q' * q' = q'
  commute_e : ∀ r, Commute e r
  e_mul_e : e * e = e
  b_mul_p : f b * p = e * p
  b_mul_q : f b * q = e * q
  commute_τ : ∀ r, Commute (g (f r)) τ
  commute_s : ∀ r, Commute (g (f r)) s
  q'_mul_s : q' * s = s
  s_mul_p' : s * p' = s
  s_eq : g p * s * g q = g p * τ * g q
  commute_x : ∀ l r, Commute (f r) (x l)
  commute_y : ∀ l r, Commute (g r) (y l)
  q'_mul_y : ∀ l, q' * y l = y l
  y_mul_p' : ∀ l, y l * p' = y l
  commute_part : ∀ Y, Commute (g e) (q' * Y * p')
  part_mul_τ : ∀ u v, g e * (q' * (g u * τ * g v) * p') = g (e * (u * p)) * τ * g (q * v)

namespace ComparisonData

variable {f : B →ₐ[k] A} {g : A →ₐ[k] C} {d₁ d₂ : ℕ} (D : ComparisonData f g d₁ d₂)

/-- `A ⊗_B A`. -/
abbrev Tensor : Type w := BalancedTensor f ((Algebra.lmul k A).comp f)

variable (f) in
/-- Its pure tensors. -/
def pure : A →ₗ[k] A →ₗ[k] Tensor (f := f) := BalancedTensor.tmul _ _

lemma pure_mul (u : A) (r : B) (v : A) : pure f (u * f r) v = pure f u (f r * v) :=
  BalancedTensor.tmul_mul _ _ u r v

/-- Multiplication around `τ`. -/
def multiply : Tensor (f := f) →ₗ[k] C :=
  BalancedTensor.lift
    (((LinearMap.mul k C).comp (LinearMap.mulRight k D.τ ∘ₗ g.toLinearMap)).compl₂ g.toLinearMap)
    fun u r v => by
      show g (u * f r) * D.τ * g v = g u * D.τ * g (f r * v)
      rw [map_mul, map_mul, mul_assoc _ _ D.τ, (D.commute_τ r).eq]
      simp only [mul_assoc]

lemma multiply_pure (u v : A) : D.multiply (pure f u v) = g u * D.τ * g v := rfl

/-- Contraction by `x l`. -/
def contract (l : Fin d₁) : Tensor (f := f) →ₗ[k] A :=
  BalancedTensor.lift ((LinearMap.mul k A).comp (LinearMap.mulRight k (D.x l))) fun u r v => by
    show u * f r * D.x l * v = u * D.x l * (f r * v)
    rw [mul_assoc u, (D.commute_x l r).eq]
    simp only [mul_assoc]

lemma contract_pure (l : Fin d₁) (u v : A) : D.contract l (pure f u v) = u * D.x l * v := rfl

/-- The chosen part of the tensors. -/
def project : Tensor (f := f) →ₗ[k] Tensor (f := f) :=
  BalancedTensor.lift
    ((pure f).compl₁₂ (LinearMap.mulLeft k D.e ∘ₗ LinearMap.mulRight k D.p)
      (LinearMap.mulLeft k D.q))
    fun u r v => by
      show pure f (D.e * (u * f r * D.p)) (D.q * v) = pure f (D.e * (u * D.p)) (D.q * (f r * v))
      rw [mul_assoc u, (D.commute_p r).eq, ← mul_assoc u, ← mul_assoc D.e, pure_mul,
        ← mul_assoc (f r), (D.commute_q r).eq, mul_assoc D.q]

lemma project_pure (u v : A) :
    D.project (pure f u v) = pure f (D.e * (u * D.p)) (D.q * v) := rfl

/-- The chosen part of `C`. -/
def part (Y : C) : C := g D.e * (D.q' * Y * D.p')

/-- Right multiplication of a tensor. -/
def mulRightTensor (r : A) : Tensor (f := f) →ₗ[k] Tensor (f := f) :=
  BalancedTensor.lift ((pure f).compl₂ (LinearMap.mulRight k r)) fun u c v => by
    show pure f (u * f c) (v * r) = pure f u (f c * v * r)
    rw [pure_mul, mul_assoc]

lemma multiply_mulRightTensor (r : A) (t : Tensor (f := f)) :
    D.multiply (mulRightTensor r t) = D.multiply t * g r := by
  induction t using BalancedTensor.induction with
  | zero => simp
  | pure u v =>
    show g u * D.τ * g (v * r) = g u * D.τ * g v * g r
    rw [map_mul, mul_assoc _ (g v)]
  | add s t hs ht => simp only [map_add, add_mul, hs, ht]

lemma contract_mulRightTensor (l : Fin d₁) (r : A) (t : Tensor (f := f)) :
    D.contract l (mulRightTensor r t) = D.contract l t * r := by
  induction t using BalancedTensor.induction with
  | zero => simp
  | pure u v =>
    show u * D.x l * (v * r) = u * D.x l * v * r
    rw [mul_assoc _ v]
  | add s t hs ht => simp only [map_add, add_mul, hs, ht]

lemma project_mulRightTensor (r : A) (t : Tensor (f := f)) :
    D.project (mulRightTensor r t) = mulRightTensor r (D.project t) := by
  induction t using BalancedTensor.induction with
  | zero => simp
  | pure u v =>
    show pure f _ (D.q * (v * r)) = pure f _ (D.q * v * r)
    rw [mul_assoc]
  | add s t hs ht => simp only [map_add, hs, ht]

lemma part_part (Y : C) : D.part (D.part Y) = D.part Y := by
  simp only [part]
  rw [← mul_assoc D.q', ← (D.commute_q' D.e).eq, mul_assoc (g D.e), mul_assoc (g D.e),
    ← mul_assoc, ← map_mul, D.e_mul_e]
  congr 1
  simp only [mul_assoc, D.p'_mul_p']
  rw [← mul_assoc D.q' D.q', D.q'_mul_q']

lemma part_mul (Y : C) (r : A) : D.part (Y * g r) = D.part Y * g r := by
  simp only [part, mul_assoc, (D.commute_p' r).eq]

lemma multiply_project (t : Tensor (f := f)) :
    D.multiply (D.project t) = D.part (D.multiply t) := by
  induction t using BalancedTensor.induction with
  | zero => simp [part]
  | pure u v => exact (D.part_mul_τ u v).symm
  | add s t hs ht => simp only [map_add, hs, ht, part, mul_add, add_mul]

/-- A tensor and elements of `A` correspond to an element of `C` and elements of `A`. -/
def Corresponds (Y : C) (v : Fin d₁ → A) (tc : Tensor (f := f) × (Fin d₂ → A)) : Prop :=
  D.project tc.1 = tc.1 ∧ (∀ l, tc.2 l * D.e = tc.2 l) ∧
    D.multiply tc.1 + (∑ l, g (tc.2 l) * D.y l) = Y ∧ ∀ l, D.contract l tc.1 = v l

/-- The comparison of bimodules is bijective. -/
def IsBijective : Prop :=
  ∀ Y, D.part Y = Y → ∀ v : Fin d₁ → A, (∀ l, v l * D.e = v l) → ∃! tc, D.Corresponds Y v tc

variable {D} (h : D.IsBijective)

/-- The solution for the chosen part of any data. -/
def solve (Y : C) (v : Fin d₁ → A) : Tensor (f := f) × (Fin d₂ → A) :=
  (h (D.part Y) (D.part_part Y) (fun l => v l * D.e)
    fun l => by rw [mul_assoc, D.e_mul_e]).choose

lemma solve_spec (Y : C) (v : Fin d₁ → A) :
    D.Corresponds (D.part Y) (fun l => v l * D.e) (solve h Y v) :=
  (h (D.part Y) (D.part_part Y) (fun l => v l * D.e)
    fun l => by rw [mul_assoc, D.e_mul_e]).choose_spec.1

lemma solve_eq {Y : C} {v : Fin d₁ → A} {tc : Tensor (f := f) × (Fin d₂ → A)}
    (htc : D.Corresponds (D.part Y) (fun l => v l * D.e) tc) : solve h Y v = tc :=
  ((h (D.part Y) (D.part_part Y) (fun l => v l * D.e)
    fun l => by rw [mul_assoc, D.e_mul_e]).choose_spec.2 tc htc).symm

lemma solve_add (Y Y' : C) (v v' : Fin d₁ → A) :
    solve h (Y + Y') (v + v') = solve h Y v + solve h Y' v' := by
  obtain ⟨a1, a2, a3, a4⟩ := solve_spec h Y v
  obtain ⟨b1, b2, b3, b4⟩ := solve_spec h Y' v'
  refine solve_eq h ⟨?_, fun l => ?_, ?_, fun l => ?_⟩
  · rw [Prod.fst_add, map_add, a1, b1]
  · rw [Prod.snd_add, Pi.add_apply, add_mul, a2, b2]
  · rw [show D.part (Y + Y') = D.part Y + D.part Y' by simp only [part, mul_add, add_mul], ← a3,
      ← b3]
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    abel
  · show D.contract l (Prod.fst _) = (v l + v' l) * D.e
    rw [Prod.fst_add, map_add, a4, b4, add_mul]

/-- Solutions as a map of the data. -/
def solveHom : C × (Fin d₁ → A) →+ Tensor (f := f) × (Fin d₂ → A) :=
  AddMonoidHom.mk' (fun Yv => solve h Yv.1 Yv.2) fun a b => solve_add h a.1 b.1 a.2 b.2

lemma solveHom_apply (Y : C) (v : Fin d₁ → A) : solveHom h (Y, v) = solve h Y v := rfl

lemma solve_mul (Y : C) (v : Fin d₁ → A) (r : A) :
    solve h (Y * g r) (fun l => v l * r) =
      (mulRightTensor r (solve h Y v).1, fun l => (solve h Y v).2 l * r) := by
  obtain ⟨a1, a2, a3, a4⟩ := solve_spec h Y v
  refine solve_eq h ⟨?_, fun l => ?_, ?_, fun l => ?_⟩
  · show D.project _ = _
    rw [project_mulRightTensor, a1]
  · show (solve h Y v).2 l * r * D.e = _
    rw [mul_assoc, ← (D.commute_e r).eq, ← mul_assoc, a2]
  · show D.multiply _ + (∑ l, g ((solve h Y v).2 l * r) * D.y l) = _
    rw [multiply_mulRightTensor, part_mul, ← a3, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, mul_assoc, mul_assoc, (D.commute_y l r).eq]
  · show D.contract l _ = v l * r * D.e
    rw [contract_mulRightTensor, a4, mul_assoc, (D.commute_e r).eq, mul_assoc]

/-! ### The maps on a module -/

variable (D) (M : ModuleCat.{w} A)

/-- The composite of induction after restriction. -/
abbrev source : ModuleCat.{w} A :=
  inducedObj (restrictedObj D.commute_q M) D.commute_p

/-- The composite of restriction after induction. -/
abbrev target : ModuleCat.{w} A :=
  restrictedObj D.commute_q' (inducedObj M D.commute_p')

/-- An element of the target, in the induced module. -/
def outVal : target D M →+ induced g M where
  toFun z := z.1.1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- An element of the restricted part, in the module. -/
def val : restrictedObj D.commute_q M →+ M where
  toFun m := m.1
  map_zero' := rfl
  map_add' _ _ := rfl

lemma q_smul_val (m : restrictedObj D.commute_q M) : D.q • val D M m = val D M m := m.2

lemma val_smul (r : B) (m : restrictedObj D.commute_q M) : val D M (r • m) = f r • val D M m :=
  rfl

lemma val_injective : Function.Injective (val D M) := fun _ _ e => Subtype.ext e

/-- An element moved into the restricted part by a diagram. -/
def qPart : A →+ M →+ restrictedObj D.commute_q M where
  toFun v :=
    { toFun := fun m => ⟨(D.q * v) • m, by
        show D.q • ((D.q * v) • m) = (D.q * v) • m
        rw [smul_smul, ← mul_assoc, D.q_mul_q]⟩
      map_zero' := Subtype.ext (smul_zero (A := M) _)
      map_add' := fun m m' => Subtype.ext (smul_add (A := M) _ m m') }
  map_zero' := AddMonoidHom.ext fun m => val_injective D M <| by
    show (D.q * 0) • m = (0 : M)
    rw [mul_zero, zero_smul]
  map_add' v v' := AddMonoidHom.ext fun m => val_injective D M <| by
    show (D.q * (v + v')) • m = (D.q * v) • m + (D.q * v') • m
    rw [mul_add, add_smul]

@[simp] lemma val_qPart (v : A) (m : M) : val D M (qPart D M v m) = (D.q * v) • m := rfl

/-- An element of the source from a tensor and an element. -/
def toSourceHom : A →+ A →+ M →+ source D M :=
  AddMonoidHom.mk' (fun u =>
    AddMonoidHom.mk' (fun v => (DistribSMul.toAddMonoidHom (source D M) u).comp
      ((unitElem (restrictedObj D.commute_q M) D.commute_p D.p_mul_p).comp (qPart D M v)))
      fun v v' => by rw [map_add, AddMonoidHom.comp_add, AddMonoidHom.comp_add])
    fun u u' => AddMonoidHom.ext fun v => AddMonoidHom.ext fun m => add_smul u u' _

/-- An element of the source from a tensor and an element. -/
def toSource : Tensor (f := f) →+ M →+ source D M :=
  ((BalancedTensor.Induced.lift (f := f) (g := (Algebra.lmul k A).comp f) (RingHom.id A)
      (toSourceHom D M 1) fun r v => AddMonoidHom.ext fun m => by
        show (1 : A) • unitElem _ D.commute_p D.p_mul_p (qPart D M (f r * v) m) =
          f r • ((1 : A) • unitElem _ D.commute_p D.p_mul_p (qPart D M v m))
        rw [one_smul, one_smul, ← unitElem_smul]
        refine congrArg _ (val_injective D M ?_)
        rw [val_qPart, val_smul, val_qPart, smul_smul, ← mul_assoc, ← mul_assoc,
          (D.commute_q r).eq]).toAddMonoidHom)

lemma toSource_pure (u v : A) (m : M) :
    toSource D M (pure f u v) m = toSourceHom D M u v m := by
  show u • ((1 : A) • unitElem _ D.commute_p D.p_mul_p (qPart D M v m)) = _
  rw [one_smul]
  rfl

lemma toSource_mulRightTensor (r : A) (t : Tensor (f := f)) (m : M) :
    toSource D M (mulRightTensor r t) m = toSource D M t (r • m) := by
  induction t using BalancedTensor.induction with
  | zero => rw [map_zero, map_zero]; rfl
  | pure u v =>
    show toSource D M (pure f u (v * r)) m = toSource D M (pure f u v) (r • m)
    rw [toSource_pure, toSource_pure]
    refine congrArg (fun z : source D M => u • z)
      (congrArg (unitElem (restrictedObj D.commute_q M) D.commute_p D.p_mul_p)
        (val_injective D M ?_))
    rw [val_qPart, val_qPart, smul_smul, mul_assoc]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, ha, hb]

/-- The crossing part of the comparison, over an element. -/
def crossHomElem : restrictedObj D.commute_q M →+ inducedPart M D.commute_p' where
  toFun m := ⟨tmul g M D.s (val D M m), tmul_mem_inducedPart M D.commute_p' D.s D.s_mul_p' _⟩
  map_zero' := Subtype.ext ((congrArg _ (map_zero (val D M))).trans (map_zero _))
  map_add' m m' := Subtype.ext ((congrArg _ (map_add (val D M) m m')).trans (map_add _ _ _))

/-- The crossing part of the comparison. -/
def cross : induced f (restrictedObj D.commute_q M) →ₛₗ[g.toRingHom] inducedPart M D.commute_p' :=
  BalancedTensor.Induced.lift g.toRingHom (crossHomElem D M) fun r m => by
    refine Subtype.ext ?_
    show tmul g M D.s (val D M (r • m)) = g (f r) • tmul g M D.s (val D M m)
    rw [val_smul]
    rw [smul_tmul, (D.commute_s r).eq, tmul_mul]

lemma coe_cross_tmul (u : A) (m : restrictedObj D.commute_q M) :
    (cross D M (tmul f _ u m)).1 = tmul g M (g u * D.s) (val D M m) := by
  show g u • tmul g M D.s (val D M m) = _
  rw [smul_tmul]

lemma q'_smul_cross (a : induced f (restrictedObj D.commute_q M)) :
    D.q' • (cross D M a).1 = (cross D M a).1 := by
  induction a using induced_induction with
  | zero => rw [map_zero]; exact smul_zero _
  | pure u m =>
    rw [coe_cross_tmul, smul_tmul, ← mul_assoc, ← (D.commute_q' u).eq, mul_assoc, D.q'_mul_s]
  | add a b ha hb => rw [map_add, Submodule.coe_add, smul_add, ha, hb]

/-- The outer elements over an element. -/
def dotted (l : Fin d₂) : M →+ inducedPart M D.commute_p' where
  toFun m := ⟨tmul g M (D.y l) m, tmul_mem_inducedPart M D.commute_p' _ (D.y_mul_p' l) m⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' m m' := Subtype.ext (map_add _ m m')

/-- The contractions on the source. -/
def contractSource (l : Fin d₁) : induced f (restrictedObj D.commute_q M) →ₗ[A] M :=
  InductionPart.lift
    ((DistribSMul.toAddMonoidHom M (D.x l)).comp (val D M))
    fun r m => by
      show D.x l • val D M (r • m) = f r • D.x l • val D M m
      rw [val_smul, smul_smul, smul_smul, (D.commute_x l r).eq]

lemma contractSource_tmul (l : Fin d₁) (u : A) (m : restrictedObj D.commute_q M) :
    contractSource D M l (tmul f _ u m) = u • D.x l • val D M m :=
  InductionPart.lift_tmul _ _ u m

/-- The comparison on a module. -/
def comparison (ac : source D M × (Fin d₂ → M)) : target D M × (Fin d₁ → M) :=
  (⟨cross D M ac.1.1 + ∑ l, dotted D M l (ac.2 l), by
      show D.q' • (cross D M ac.1.1 + ∑ l, dotted D M l (ac.2 l)) = _
      refine Subtype.ext ?_
      rw [Submodule.coe_smul, Submodule.coe_add, smul_add, q'_smul_cross,
        AddSubmonoidClass.coe_finsetSum,
        Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      show D.q' • tmul g M (D.y l) (ac.2 l) = tmul g M (D.y l) (ac.2 l)
      rw [smul_tmul, D.q'_mul_y]⟩,
    fun l => contractSource D M l ac.1.1)

/-- The image of a chosen tensor is the multiplication. -/
lemma cross_toSource_project (t : Tensor (f := f)) (m : M) :
    (cross D M (toSource D M (D.project t) m).1).1 = tmul g M (D.multiply (D.project t)) m := by
  induction t using BalancedTensor.induction with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, AddMonoidHom.zero_apply,
      AddMonoidHom.zero_apply, Submodule.coe_zero, map_zero, Submodule.coe_zero]
  | pure u v =>
    show (cross D M (toSource D M (pure f (D.e * (u * D.p)) (D.q * v)) m).1).1 =
      tmul g M (g (D.e * (u * D.p)) * D.τ * g (D.q * v)) m
    rw [toSource_pure]
    show (cross D M ((D.e * (u * D.p)) • tmul f _ D.p (qPart D M (D.q * v) m))).1 = _
    rw [smul_tmul, coe_cross_tmul, val_qPart, ← tmul_mul, ← mul_assoc D.q, D.q_mul_q,
      mul_assoc D.e, mul_assoc u, D.p_mul_p]
    refine congrArg (fun z : C => tmul g M z m) ?_
    simp only [map_mul, mul_assoc]
    rw [← mul_assoc D.s, ← mul_assoc (g D.p), ← mul_assoc (g D.p), D.s_eq]
    simp only [mul_assoc]
  | add a b ha hb =>
    simp only [map_add, AddMonoidHom.add_apply, Submodule.coe_add, ha, hb]

/-- The contraction of a chosen tensor. -/
lemma contractSource_toSource_project (l : Fin d₁) (t : Tensor (f := f)) (m : M) :
    contractSource D M l (toSource D M (D.project t) m).1 = D.contract l (D.project t) • m := by
  induction t using BalancedTensor.induction with
  | zero => rw [map_zero, map_zero, map_zero, AddMonoidHom.zero_apply, Submodule.coe_zero, map_zero,
      zero_smul]
  | pure u v =>
    show contractSource D M l (toSource D M (pure f (D.e * (u * D.p)) (D.q * v)) m).1 =
      (D.e * (u * D.p) * D.x l * (D.q * v)) • m
    rw [toSource_pure]
    show contractSource D M l ((D.e * (u * D.p)) • tmul f _ D.p (qPart D M (D.q * v) m)) = _
    rw [smul_tmul, contractSource, InductionPart.lift_tmul]
    show (D.e * (u * D.p) * D.p) • D.x l • val D M (qPart D M (D.q * v) m) = _
    rw [val_qPart]
    rw [smul_smul, smul_smul, ← mul_assoc D.q, D.q_mul_q, mul_assoc D.e (u * D.p) D.p,
      mul_assoc u, D.p_mul_p]
  | add a b ha hb =>
    simp only [map_add, AddMonoidHom.add_apply, Submodule.coe_add, add_smul, ha, hb]

variable {M} (hM : ∀ m : M, D.e • m = m)

include hM in
/-- The central idempotent fixes the source. -/
lemma e_smul_source (a : source D M) : D.e • a = a := by
  have key : ∀ r : induced f (restrictedObj D.commute_q M),
      D.e • mulRight _ D.p D.commute_p r = mulRight _ D.p D.commute_p r := by
    intro r
    induction r using induced_induction with
    | zero => rw [map_zero, smul_zero]
    | pure u m =>
      rw [mulRight_tmul, smul_tmul, ← mul_assoc, (D.commute_e u).eq, mul_assoc, ← D.b_mul_p,
        (D.commute_p D.b).eq, ← mul_assoc, tmul_mul]
      refine congrArg _ (val_injective D M ?_)
      rw [val_smul]
      conv_lhs => rw [← q_smul_val]
      rw [smul_smul, D.b_mul_q, mul_smul, hM, q_smul_val]
    | add a b ha hb => rw [map_add, smul_add, ha, hb]
  refine Subtype.ext ?_
  rw [Submodule.coe_smul]
  have := key a.1
  rwa [(mem_inducedPart D.commute_p).1 a.2] at this

include hM in
/-- Every element of the source is a sum of elements of chosen tensors. -/
lemma source_induction {motive : source D M → Prop} (a : source D M) (zero : motive 0)
    (tensor : ∀ t m, motive (toSource D M (D.project t) m))
    (add : ∀ a b, motive a → motive b → motive (a + b)) : motive a := by
  have key : ∀ r : induced f (restrictedObj D.commute_q M),
      ∀ h, motive (D.e • (⟨mulRight _ D.p D.commute_p r, h⟩ : source D M)) := by
    intro r
    induction r using induced_induction with
    | zero =>
      intro h
      rw [show (⟨_, h⟩ : source D M) = 0 from Subtype.ext (map_zero _), smul_zero]
      exact zero
    | pure u m =>
      intro h
      convert tensor (pure f u 1) (val D M m) using 1
      rw [project_pure, mul_one, toSource_pure]
      refine Subtype.ext ?_
      show D.e • mulRight _ D.p D.commute_p (tmul f _ u m) =
        (D.e * (u * D.p)) • tmul f _ D.p (qPart D M D.q (val D M m))
      rw [mulRight_tmul, smul_tmul, smul_tmul, mul_assoc D.e, mul_assoc u, D.p_mul_p]
      refine congrArg _ (val_injective D M ?_)
      rw [val_qPart, D.q_mul_q, q_smul_val]
    | add a b ha hb =>
      intro h
      have hm (r : induced f (restrictedObj D.commute_q M)) :
          mulRight _ D.p D.commute_p r ∈ inducedPart _ D.commute_p := by
        rw [mem_inducedPart]
        induction r using induced_induction with
        | zero => rw [map_zero, map_zero]
        | pure u x => rw [mulRight_tmul, mulRight_tmul, mul_assoc, D.p_mul_p]
        | add s t hs ht => simp only [map_add, hs, ht]
      rw [show (⟨_, h⟩ : source D M) = ⟨_, hm a⟩ + ⟨_, hm b⟩ from Subtype.ext (map_add _ _ _),
        smul_add]
      exact add _ _ (ha (hm a)) (hb (hm b))
  have h1 := key a.1 (by rw [(mem_inducedPart D.commute_p).1 a.2]; exact a.2)
  rwa [show (⟨mulRight _ D.p D.commute_p a.1, _⟩ : source D M) = a from
    Subtype.ext ((mem_inducedPart D.commute_p).1 a.2), e_smul_source D hM] at h1

include hM in
/-- The chosen part of an element of the target is the element. -/
lemma part_smul_target (z : target D M) :
    g D.e • D.q' • mulRight M D.p' D.commute_p' (outVal D M z) = outVal D M z := by
  have key : ∀ r : induced g M, g D.e • D.q' • mulRight M D.p' D.commute_p' r =
      D.q' • mulRight M D.p' D.commute_p' r := by
    intro r
    induction r using induced_induction with
    | zero => simp
    | pure Y m =>
      rw [mulRight_tmul, smul_tmul, smul_tmul, ← mul_assoc D.q', (D.commute_part Y).eq, tmul_mul,
        hM]
    | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  rw [key]
  show D.q' • mulRight M D.p' D.commute_p' z.1.1 = z.1.1
  rw [(mem_inducedPart D.commute_p').1 z.1.2]
  exact congrArg Subtype.val z.2

variable {D}

variable (M) in
/-- The inverse comparison, on one pure tensor. -/
def inverseElem : C →+ M →+ source D M × (Fin d₂ → M) where
  toFun Y :=
    { toFun := fun m => (toSource D M (solve h Y 0).1 m, fun l => (solve h Y 0).2 l • m)
      map_zero' := by
        refine Prod.ext (map_zero _) (funext fun l => ?_)
        exact smul_zero _
      map_add' := fun m m' => Prod.ext (map_add _ m m') (funext fun l => smul_add _ m m') }
  map_zero' := AddMonoidHom.ext fun m => by
    show (toSource D M (solve h 0 0).1 m, _) = (0 : source D M × (Fin d₂ → M))
    rw [show solve h (0 : C) 0 = 0 from map_zero (solveHom h), Prod.fst_zero, map_zero,
      Prod.snd_zero]
    exact Prod.ext rfl (funext fun l => zero_smul A m)
  map_add' Y Y' := AddMonoidHom.ext fun m => by
    show (toSource D M (solve h (Y + Y') 0).1 m, fun l => (solve h (Y + Y') 0).2 l • m) =
      (toSource D M (solve h Y 0).1 m, fun l => (solve h Y 0).2 l • m) +
        (toSource D M (solve h Y' 0).1 m, fun l => (solve h Y' 0).2 l • m)
    have h2 := solve_add h Y Y' (0 : Fin d₁ → A) 0
    rw [zero_add] at h2
    rw [h2, Prod.fst_add, map_add, Prod.snd_add]
    exact Prod.ext rfl (funext fun l => add_smul _ _ m)

lemma inverseElem_mul (Y : C) (r : A) (m : M) :
    inverseElem h M (Y * g r) m = inverseElem h M Y (r • m) := by
  have h2 := solve_mul h Y (0 : Fin d₁ → A) r
  rw [show (fun l => (0 : Fin d₁ → A) l * r) = 0 from funext fun l => zero_mul r] at h2
  show (toSource D M (solve h (Y * g r) 0).1 m, fun l => (solve h (Y * g r) 0).2 l • m) = _
  rw [h2]
  refine Prod.ext (toSource_mulRightTensor D M r _ m) (funext fun l => ?_)
  exact mul_smul _ r m

variable (M) in
/-- The inverse comparison, on the outer induced module. -/
def inverseOuter : induced g M →+ source D M × (Fin d₂ → M) :=
  BalancedTensor.Induced.liftAdd (inverseElem h M) fun Y r m => inverseElem_mul h Y r m

lemma inverseOuter_tmul (Y : C) (m : M) :
    inverseOuter h M (tmul g M Y m) = inverseElem h M Y m :=
  BalancedTensor.Induced.liftAdd_tmul _ _ Y m

variable (M) in
/-- The inverse comparison, on prescribed contractions. -/
def inverseValues : (Fin d₁ → M) →+ source D M × (Fin d₂ → M) where
  toFun t := ∑ l, (toSource D M (solve h 0 (Pi.single l 1)).1 (t l),
    fun j => (solve h 0 (Pi.single l 1)).2 j • t l)
  map_zero' := Finset.sum_eq_zero fun l _ =>
    Prod.ext (map_zero _) (funext fun j => smul_zero _)
  map_add' t t' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => Prod.ext (map_add _ _ _) (funext fun j => smul_add _ _ _)

variable (M) in
/-- The inverse comparison. -/
def inverse (zt : target D M × (Fin d₁ → M)) : source D M × (Fin d₂ → M) :=
  inverseOuter h M (outVal D M zt.1) + inverseValues h M zt.2

lemma part_g_mul (r : A) (l : Fin d₂) :
    D.part (g r * D.y l) = g (D.e * r) * D.y l := by
  simp only [part]
  rw [← mul_assoc D.q', ← (D.commute_q' r).eq, mul_assoc (g r), D.q'_mul_y, mul_assoc (g r),
    D.y_mul_p', ← mul_assoc, ← map_mul]

/-- The solution of a single outer element. -/
lemma solve_y (l : Fin d₂) :
    solve h (D.y l) 0 = (0, fun j => if j = l then D.e else 0) := by
  refine solve_eq h ⟨map_zero _, fun j => ?_, ?_, fun j => ?_⟩
  · show (if j = l then D.e else 0) * D.e = if j = l then D.e else 0
    split_ifs with hj
    · rw [D.e_mul_e]
    · rw [zero_mul]
  · show D.multiply 0 + _ = _
    rw [map_zero, zero_add, Finset.sum_eq_single l (fun j _ hj => by simp [hj]) (by simp)]
    simp only [if_pos]
    have := part_g_mul (D := D) 1 l
    rw [map_one, one_mul, mul_one] at this
    exact this.symm
  · show D.contract j 0 = (0 : Fin d₁ → A) j * D.e
    rw [map_zero, Pi.zero_apply, zero_mul]

include hM in
/-- The inverse of an outer element is that element. -/
lemma inverseOuter_dotted (l : Fin d₂) (m : M) :
    inverseOuter h M (dotted D M l m).1 = (0, Pi.single l m) := by
  show inverseOuter h M (tmul g M (D.y l) m) = _
  rw [inverseOuter_tmul]
  show (toSource D M (solve h (D.y l) 0).1 m, fun j => (solve h (D.y l) 0).2 j • m) = _
  rw [solve_y, map_zero]
  refine Prod.ext rfl (funext fun j => ?_)
  show (if j = l then D.e else 0) • m = (Pi.single l m : Fin d₂ → M) j
  rcases eq_or_ne j l with rfl | hj
  · rw [if_pos rfl, Pi.single_eq_same, hM]
  · rw [if_neg hj, Pi.single_eq_of_ne hj, zero_smul]

/-- The inverse undoes the comparison on a chosen tensor. -/
lemma inverse_comparison_tensor (t : Tensor (f := f)) (m : M) :
    inverse h M (comparison D M (toSource D M (D.project t) m, 0)) =
      (toSource D M (D.project t) m, 0) := by
  have hpp : ∀ t : Tensor (f := f), D.project (D.project t) = D.project t := by
    intro t
    induction t using BalancedTensor.induction with
    | zero => simp
    | pure u v =>
      show pure f (D.e * (D.e * (u * D.p) * D.p)) (D.q * (D.q * v)) = _
      rw [← mul_assoc D.q, D.q_mul_q, mul_assoc D.e (u * D.p), mul_assoc u, D.p_mul_p, ← mul_assoc,
        D.e_mul_e]
      rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  have hsol : solve h (D.multiply (D.project t)) (fun l => D.contract l (D.project t)) =
      (D.project t, 0) := by
    refine solve_eq h ⟨hpp t, fun l => ?_, ?_, fun l => ?_⟩
    · show (0 : A) * D.e = 0
      exact zero_mul _
    · show D.multiply (D.project t) + _ = _
      rw [← multiply_project, hpp]
      simp
    · show D.contract l (D.project t) = D.contract l (D.project t) * D.e
      induction t using BalancedTensor.induction with
      | zero => simp
      | pure u v =>
        show D.e * (u * D.p) * D.x l * (D.q * v) = D.e * (u * D.p) * D.x l * (D.q * v) * D.e
        rw [← (D.commute_e _).eq]
        simp only [← mul_assoc, D.e_mul_e]
      | add a b ha hb => simp only [map_add, add_mul, ← ha, ← hb]
  have hout : inverseOuter h M (outVal D M (comparison D M
      (toSource D M (D.project t) m, (0 : Fin d₂ → M))).1) =
      inverseElem h M (D.multiply (D.project t)) m := by
    show inverseOuter h M ((cross D M (toSource D M (D.project t) m).1 +
      ∑ l, dotted D M l ((0 : Fin d₂ → M) l) : inducedPart M D.commute_p').1) = _
    simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero]
    rw [cross_toSource_project, inverseOuter_tmul]
  have hcon : (fun l => contractSource D M l (toSource D M (D.project t) m).1) =
      fun l => D.contract l (D.project t) • m :=
    funext fun l => contractSource_toSource_project D M l t m
  show inverseOuter h M (outVal D M (comparison D M (toSource D M (D.project t) m, 0)).1) +
    inverseValues h M (fun l => contractSource D M l (toSource D M (D.project t) m).1) = _
  rw [hout, hcon]
  show (toSource D M (solve h (D.multiply (D.project t)) 0).1 m,
      fun j => (solve h (D.multiply (D.project t)) 0).2 j • m) +
    ∑ l, (toSource D M (solve h 0 (Pi.single l 1)).1 (D.contract l (D.project t) • m),
      fun j => (solve h 0 (Pi.single l 1)).2 j • D.contract l (D.project t) • m) = _
  have hsplit : solve h (D.multiply (D.project t)) (fun l => D.contract l (D.project t)) =
      solve h (D.multiply (D.project t)) 0 +
        ∑ l, solve h (0 * g (D.contract l (D.project t)))
          (fun j => (Pi.single l 1 : Fin d₁ → A) j * D.contract l (D.project t)) := by
    simp only [← solveHom_apply h, ← map_sum, ← map_add]
    refine congrArg (solveHom h) (Prod.ext ?_ (funext fun j => ?_))
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Pi.single_apply]
  rw [hsol] at hsplit
  simp only [solve_mul] at hsplit
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hsplit
  refine Prod.ext ?_ (funext fun j => ?_)
  · simp only [Prod.fst_add, Prod.fst_sum] at h1 ⊢
    conv_rhs => rw [h1]
    rw [map_add, map_sum, AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply]
    exact congrArg _ (Finset.sum_congr rfl fun l _ => (toSource_mulRightTensor D M _ _ m).symm)
  · have h3 := congrFun h2 j
    simp only [Pi.zero_apply, Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply] at h3
    simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, smul_smul,
      ← Finset.sum_smul, ← add_smul, ← h3, zero_smul, Pi.zero_apply]

include h hM in
/-- The comparison on a module of the chosen part is bijective. -/
theorem bijective_comparison : Function.Bijective (comparison D M) := by
  let Φ : source D M × (Fin d₂ → M) →+ target D M × (Fin d₁ → M) :=
    AddMonoidHom.mk' (comparison D M) fun a b => by
      refine Prod.ext (Subtype.ext ?_) (funext fun l => map_add (contractSource D M l) a.1.1 b.1.1)
      show cross D M (a.1.1 + b.1.1) + ∑ l, dotted D M l (a.2 l + b.2 l) =
        (cross D M a.1.1 + ∑ l, dotted D M l (a.2 l)) +
          (cross D M b.1.1 + ∑ l, dotted D M l (b.2 l))
      simp only [map_add, Finset.sum_add_distrib]
      abel
  let Ψ : target D M × (Fin d₁ → M) →+ source D M × (Fin d₂ → M) :=
    AddMonoidHom.mk' (inverse h M) fun a b => by
      show inverseOuter h M (outVal D M (a.1 + b.1)) + inverseValues h M (a.2 + b.2) = _
      rw [map_add, map_add, map_add]
      show _ = inverse h M a + inverse h M b
      unfold inverse
      abel
  have hl : ∀ ac, Ψ (Φ ac) = ac := by
    rintro ⟨a, c⟩
    have hc : ∀ l (m : M), Ψ (Φ (0, Pi.single l m)) = (0, Pi.single l m) := fun l m => by
      show inverseOuter h M ((cross D M (0 : source D M).1).1 +
          (∑ j, dotted D M j ((Pi.single l m : Fin d₂ → M) j) : inducedPart M D.commute_p').1) +
        inverseValues h M (fun j => contractSource D M j (0 : source D M).1) = _
      simp only [Submodule.coe_zero, map_zero]
      rw [show (fun _ : Fin d₁ => (0 : M)) = 0 from rfl, map_zero, add_zero, zero_add,
        Finset.sum_eq_single l (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]) (by simp),
        Pi.single_eq_same, inverseOuter_dotted (hM := hM)]
    have ha : ∀ a : source D M, Ψ (Φ (a, 0)) = (a, 0) := by
      intro a
      induction a using source_induction D hM with
      | zero => exact (congrArg Ψ (map_zero Φ)).trans (map_zero Ψ)
      | tensor t m => exact inverse_comparison_tensor (h := h) t m
      | add a b ha hb =>
        rw [show (a + b, (0 : Fin d₂ → M)) = (a, 0) + (b, 0) from Prod.ext rfl (add_zero 0).symm,
          map_add, map_add, ha, hb]
    have hdec : (a, c) = (a, (0 : Fin d₂ → M)) + ∑ l, ((0 : source D M), Pi.single l (c l)) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_add, Prod.fst_sum, Finset.sum_const_zero, add_zero]
      · rw [Prod.snd_add, Prod.snd_sum, Finset.univ_sum_single, zero_add]
    rw [hdec]
    simp only [map_add, map_sum, ha, hc]
  have hr : ∀ zt, Φ (Ψ zt) = zt := by
    rintro ⟨z, t⟩
    have hpart : ∀ (Y : C) (v : Fin d₁ → A) (m : M),
        outVal D M (Φ (toSource D M (solve h Y v).1 m, fun l => (solve h Y v).2 l • m)).1 =
            tmul g M (D.part Y) m ∧
          ∀ l, (Φ (toSource D M (solve h Y v).1 m, fun l => (solve h Y v).2 l • m)).2 l =
            (v l * D.e) • m := by
      intro Y v m
      obtain ⟨a1, a2, a3, a4⟩ := solve_spec h Y v
      refine ⟨?_, fun l => ?_⟩
      · show (cross D M (toSource D M (solve h Y v).1 m).1).1 +
          (∑ l, dotted D M l ((solve h Y v).2 l • m) : inducedPart M D.commute_p').1 = _
        conv_lhs => arg 1; rw [← a1, cross_toSource_project, a1]
        rw [AddSubmonoidClass.coe_finsetSum, ← a3, map_add, AddMonoidHom.add_apply, map_sum,
          AddMonoidHom.finsetSum_apply]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        show tmul g M (D.y l) _ = _
        rw [(D.commute_y l _).eq, tmul_mul]
      · show contractSource D M l (toSource D M (solve h Y v).1 m).1 = _
        rw [← a1, contractSource_toSource_project, a1, a4]
    have hout : ∀ r : induced g M,
        outVal D M (Φ (inverseOuter h M r)).1 = g D.e • D.q' • mulRight M D.p' D.commute_p' r ∧
          (Φ (inverseOuter h M r)).2 = 0 := by
      intro r
      induction r using induced_induction with
      | zero =>
        rw [map_zero, map_zero]
        exact ⟨by rw [Prod.fst_zero, map_zero, map_zero, smul_zero, smul_zero], rfl⟩
      | pure Y m =>
        rw [inverseOuter_tmul]
        refine ⟨(hpart Y 0 m).1.trans ?_, funext fun l => ((hpart Y 0 m).2 l).trans ?_⟩
        · rw [mulRight_tmul, smul_tmul, smul_tmul, part, mul_assoc D.q']
        · rw [Pi.zero_apply, zero_mul, zero_smul]; rfl
      | add a b ha hb =>
        rw [map_add, map_add]
        refine ⟨?_, ?_⟩
        · rw [Prod.fst_add, map_add, ha.1, hb.1, map_add, smul_add, smul_add]
        · simp only [Prod.snd_add, ha.2, hb.2, add_zero]
    have hval : outVal D M (Φ (inverseValues h M t)).1 = 0 ∧ (Φ (inverseValues h M t)).2 = t := by
      show outVal D M (Φ (∑ l, _)).1 = 0 ∧ (Φ (∑ l, _)).2 = t
      rw [map_sum, Prod.fst_sum, Prod.snd_sum, map_sum]
      refine ⟨Finset.sum_eq_zero fun l _ => (hpart 0 _ _).1.trans ?_, funext fun j => ?_⟩
      · simp [part]
      · rw [Finset.sum_apply, Finset.sum_eq_single j
          (fun l _ hl => ((hpart 0 _ _).2 j).trans (by rw [Pi.single_eq_of_ne hl.symm, zero_mul,
            zero_smul])) (by simp)]
        exact ((hpart 0 _ _).2 j).trans (by rw [Pi.single_eq_same, one_mul, hM])
    show Φ (inverseOuter h M (outVal D M z) + inverseValues h M t) = _
    rw [map_add]
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_
    · show outVal D M (_ + _) = outVal D M z
      rw [map_add, (hout (outVal D M z)).1, hval.1, add_zero]
      exact part_smul_target D hM z
    · rw [Prod.snd_add, (hout (outVal D M z)).2, hval.2, zero_add]
  exact ⟨Function.LeftInverse.injective hl, Function.RightInverse.surjective hr⟩

end ComparisonData

end Canon.InductionPart

end
