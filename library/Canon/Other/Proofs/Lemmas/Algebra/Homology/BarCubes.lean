import Canon.Other.Proofs.Lemmas.Algebra.Homology.BarResolution
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Cycles of lattices and products of their elements

The cubical decomposition of the real space of a lattice gives a small contractible complex with a
free action. Comparing it with the bar resolution shows that every cycle of coinvariant bar chains
of a finitely generated free abelian group is, up to a boundary, a combination of products of
degree one classes.

## Main statements

* `Canon.BarResolution.bdBar_product`: products of elements are cycles.
* `Canon.BarResolution.mem_span_product_of_bdBar_eq_zero`: cycles of a lattice come from products.
-/

noncomputable section

namespace Canon.BarResolution

open Finsupp

variable {F : Type*} [AddCommGroup F]

/-! ### Coinvariants -/

/-- The projection to coinvariant chains forgets the translate. -/
def forget : ((F × List F) →₀ ℤ) →ₗ[ℤ] List F →₀ ℤ :=
  lmapDomain ℤ ℤ Prod.snd

/-- Coinvariant chains, with translate zero. -/
def liftBar : (List F →₀ ℤ) →ₗ[ℤ] (F × List F) →₀ ℤ :=
  lmapDomain ℤ ℤ (Prod.mk 0)

/-- The boundary of coinvariant chains. -/
def bdBar : (List F →₀ ℤ) →ₗ[ℤ] List F →₀ ℤ :=
  forget.comp (bd.comp liftBar)

omit [AddCommGroup F] in
@[simp] theorem forget_single (g : F) (l : List F) (n : ℤ) :
    forget (single (g, l) n) = single l n :=
  mapDomain_single

@[simp] theorem liftBar_single (l : List F) (n : ℤ) : liftBar (single l n) = single (0, l) n :=
  mapDomain_single

@[simp] theorem forget_liftBar (x : List F →₀ ℤ) : forget (liftBar x) = x := by
  refine DFunLike.congr_fun (f := forget.comp liftBar) (g := LinearMap.id)
    (lhom_ext_single fun l => ?_) x
  simp

@[simp] theorem forget_shift (g : F) (x : (F × List F) →₀ ℤ) : forget (shift g x) = forget x := by
  refine DFunLike.congr_fun (f := forget.comp (shift g)) (lhom_ext_single fun ⟨k, l⟩ => ?_) x
  simp

/-- A map that commutes with translations has the same projection on chains with the same
projection. -/
theorem forget_map_liftBar (u : ((F × List F) →₀ ℤ) →ₗ[ℤ] (F × List F) →₀ ℤ)
    (h : ∀ g x, u (shift g x) = shift g (u x)) (x : (F × List F) →₀ ℤ) :
    forget (u (liftBar (forget x))) = forget (u x) := by
  refine DFunLike.congr_fun (f := forget.comp (u.comp (liftBar.comp forget)))
    (g := forget.comp u) (lhom_ext_single fun ⟨k, l⟩ => ?_) x
  rw [show (single (k, l) 1 : (F × List F) →₀ ℤ) = shift k (single (0, l) 1) by simp]
  simp only [LinearMap.comp_apply, h, forget_shift]
  simp

theorem bdBar_forget (x : (F × List F) →₀ ℤ) : bdBar (forget x) = forget (bd x) :=
  forget_map_liftBar bd bd_shift x

omit [AddCommGroup F] in
theorem insertBar_forget (a : F) (x : (F × List F) →₀ ℤ) :
    insertBar a (forget x) = forget (insertion a x) := by
  refine DFunLike.congr_fun (f := (insertBar a).comp forget) (g := forget.comp (insertion a))
    (lhom_ext_single fun ⟨k, l⟩ => ?_) x
  simp [insertion_single, forget, ← mapDomain_comp, Function.comp_def]
  exact mapDomain_id.symm

theorem bdBar_bdBar (x : List F →₀ ℤ) : bdBar (bdBar x) = 0 := by
  rw [← forget_liftBar x, bdBar_forget, bdBar_forget, bd_comp_bd, map_zero]

/-- On coinvariants insertion anticommutes with the boundary. -/
theorem bdBar_insertBar (a : F) (x : List F →₀ ℤ) :
    bdBar (insertBar a x) = -insertBar a (bdBar x) := by
  rw [← forget_liftBar x, insertBar_forget, bdBar_forget, bdBar_forget, insertBar_forget,
    eq_sub_of_add_eq (bd_insertion a (liftBar x)), map_sub, map_sub, forget_shift, sub_self,
    zero_sub]

/-- The product of the degree one classes of the entries of a list. -/
def product : List F → List F →₀ ℤ
  | [] => single [] 1
  | a :: l => insertBar a (product l)

/-- Products of elements are cycles. -/
theorem bdBar_product : ∀ l : List F, bdBar (product l) = 0
  | [] => by simp [product, bdBar, bd_single, bdList]
  | a :: l => by rw [product, bdBar_insertBar, bdBar_product l, map_zero, neg_zero]

/-! ### The cubes of a lattice -/

variable {r : ℕ}

/-- A new first coordinate for cubes. -/
def cubeCons (p : ℤ × Bool) :
    ((Fin r → ℤ × Bool) →₀ ℤ) →ₗ[ℤ] (Fin (r + 1) → ℤ × Bool) →₀ ℤ :=
  lmapDomain ℤ ℤ fun t => (Fin.cons p t : Fin (r + 1) → ℤ × Bool)

@[simp] theorem cubeCons_single (p : ℤ × Bool) (t : Fin r → ℤ × Bool) (n : ℤ) :
    cubeCons p (single t n) = single (Fin.cons p t : Fin (r + 1) → ℤ × Bool) n :=
  mapDomain_single

/-- The origin has vanishing coordinates. -/
theorem cubeCons_origin : cubeCons (0, false) (single (fun _ : Fin r => ((0 : ℤ), false)) 1) =
    (single (fun _ : Fin (r + 1) => ((0 : ℤ), false)) 1 : (Fin (r + 1) → ℤ × Bool) →₀ ℤ) := by
  rw [cubeCons_single]
  exact congrArg (single · 1) (Fin.cons_self_tail (fun _ : Fin (r + 1) => ((0 : ℤ), false)))

/-- The boundary of the cubes: a cube is given in each coordinate by its lower end and whether it
extends there. -/
def cubeBd : ∀ r : ℕ, ((Fin r → ℤ × Bool) →₀ ℤ) →ₗ[ℤ] (Fin r → ℤ × Bool) →₀ ℤ
  | 0 => 0
  | r + 1 => linearCombination ℤ fun c : Fin (r + 1) → ℤ × Bool =>
      if (c 0).2 then
        single (Fin.cons ((c 0).1 + 1, false) (Fin.tail c) : Fin (r + 1) → ℤ × Bool) 1 -
          single (Fin.cons ((c 0).1, false) (Fin.tail c) : Fin (r + 1) → ℤ × Bool) 1 -
            cubeCons (c 0) (cubeBd r (single (Fin.tail c) 1))
      else cubeCons (c 0) (cubeBd r (single (Fin.tail c) 1))

/-- The segment from zero to `n` in a new first coordinate. -/
def segment (n : ℤ) : ((Fin r → ℤ × Bool) →₀ ℤ) →ₗ[ℤ] (Fin (r + 1) → ℤ × Bool) →₀ ℤ :=
  (∑ m ∈ Finset.Ico 0 n, cubeCons (m, true)) - ∑ m ∈ Finset.Ico n 0, cubeCons (m, true)

/-- The contraction of the cubes onto the origin. -/
def cubeCone : ∀ r : ℕ, ((Fin r → ℤ × Bool) →₀ ℤ) →ₗ[ℤ] (Fin r → ℤ × Bool) →₀ ℤ
  | 0 => 0
  | r + 1 => linearCombination ℤ fun c : Fin (r + 1) → ℤ × Bool =>
      if (c 0).2 then 0
      else segment (c 0).1 (single (Fin.tail c) 1) +
        cubeCons (0, false) (cubeCone r (single (Fin.tail c) 1))

/-- The sum of the coefficients of the vertices. -/
def cubeAug : ((Fin r → ℤ × Bool) →₀ ℤ) →ₗ[ℤ] ℤ :=
  linearCombination ℤ fun c => if ∀ i, (c i).2 = false then 1 else 0

theorem lhom_ext_cons {M : Type*} [AddCommGroup M]
    {u v : ((Fin (r + 1) → ℤ × Bool) →₀ ℤ) →ₗ[ℤ] M}
    (h : ∀ (n : ℤ) (b : Bool) t, u (cubeCons (n, b) (single t 1)) =
      v (cubeCons (n, b) (single t 1))) : u = v :=
  lhom_ext_single fun c => by
    simpa [Fin.cons_self_tail] using h (c 0).1 (c 0).2 (Fin.tail c)

theorem cubeBd_cons_false (n : ℤ) (x : (Fin r → ℤ × Bool) →₀ ℤ) :
    cubeBd (r + 1) (cubeCons (n, false) x) = cubeCons (n, false) (cubeBd r x) := by
  refine DFunLike.congr_fun (f := (cubeBd (r + 1)).comp (cubeCons (n, false)))
    (g := (cubeCons (n, false)).comp (cubeBd r)) (lhom_ext_single fun t => ?_) x
  simp [cubeBd]

theorem cubeBd_cons_true (n : ℤ) (x : (Fin r → ℤ × Bool) →₀ ℤ) :
    cubeBd (r + 1) (cubeCons (n, true) x) =
      cubeCons (n + 1, false) x - cubeCons (n, false) x - cubeCons (n, true) (cubeBd r x) := by
  refine DFunLike.congr_fun (f := (cubeBd (r + 1)).comp (cubeCons (n, true)))
    (g := cubeCons (n + 1, false) - cubeCons (n, false) - (cubeCons (n, true)).comp (cubeBd r))
    (lhom_ext_single fun t => ?_) x
  simp [cubeBd]

theorem cubeCone_cons_false (n : ℤ) (x : (Fin r → ℤ × Bool) →₀ ℤ) :
    cubeCone (r + 1) (cubeCons (n, false) x) =
      segment n x + cubeCons (0, false) (cubeCone r x) := by
  refine DFunLike.congr_fun (f := (cubeCone (r + 1)).comp (cubeCons (n, false)))
    (g := segment n + (cubeCons (0, false)).comp (cubeCone r)) (lhom_ext_single fun t => ?_) x
  simp [cubeCone]

theorem cubeCone_cons_true (n : ℤ) (x : (Fin r → ℤ × Bool) →₀ ℤ) :
    cubeCone (r + 1) (cubeCons (n, true) x) = 0 := by
  refine DFunLike.congr_fun (f := (cubeCone (r + 1)).comp (cubeCons (n, true)))
    (g := (0 : _ →ₗ[ℤ] (Fin (r + 1) → ℤ × Bool) →₀ ℤ)) (lhom_ext_single fun t => ?_) x
  simp [cubeCone]

@[simp] theorem segment_zero : segment (r := r) 0 = 0 := by simp [segment]

theorem segment_add_one (n : ℤ) :
    segment (r := r) (n + 1) = segment n + cubeCons (n, true) := by
  unfold segment
  rcases le_or_gt 0 n with h | h
  · rw [Finset.Ico_eq_empty_of_le h, Finset.Ico_eq_empty_of_le (by omega : (0 : ℤ) ≤ n + 1),
      show Finset.Ico 0 (n + 1) = insert n (Finset.Ico 0 n) by ext; simp; omega,
      Finset.sum_insert (by simp)]
    simp [add_comm]
  · rw [Finset.Ico_eq_empty_of_le h.le, Finset.Ico_eq_empty_of_le (by omega : n + 1 ≤ 0),
      show Finset.Ico n 0 = insert n (Finset.Ico (n + 1) 0) by ext; simp; omega,
      Finset.sum_insert (by simp)]
    simp

theorem cubeBd_segment (n : ℤ) : ∀ x : (Fin r → ℤ × Bool) →₀ ℤ,
    cubeBd (r + 1) (segment n x) =
      cubeCons (n, false) x - cubeCons (0, false) x - segment n (cubeBd r x) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    intro x
    rw [segment_add_one, LinearMap.add_apply, map_add, ih, cubeBd_cons_true, LinearMap.add_apply]
    abel
  | pred m ih =>
    intro x
    have h := ih x
    rw [show (-(m : ℤ)) = (-(m : ℤ) - 1) + 1 by ring, segment_add_one, LinearMap.add_apply,
      map_add, cubeBd_cons_true, LinearMap.add_apply] at h
    rw [eq_sub_of_add_eq h]
    abel

theorem cubeAug_cons_false (n : ℤ) (x : (Fin r → ℤ × Bool) →₀ ℤ) :
    cubeAug (cubeCons (n, false) x) = cubeAug x := by
  refine DFunLike.congr_fun (f := cubeAug.comp (cubeCons (n, false))) (g := cubeAug)
    (lhom_ext_single fun t => ?_) x
  simp [cubeAug, Fin.forall_fin_succ]

theorem cubeAug_cons_true (n : ℤ) (x : (Fin r → ℤ × Bool) →₀ ℤ) :
    cubeAug (cubeCons (n, true) x) = 0 := by
  refine DFunLike.congr_fun (f := cubeAug.comp (cubeCons (n, true)))
    (g := (0 : _ →ₗ[ℤ] ℤ)) (lhom_ext_single fun t => ?_) x
  simp [cubeAug, Fin.forall_fin_succ]

theorem cubeAug_cubeCone : ∀ (r : ℕ) (x : (Fin r → ℤ × Bool) →₀ ℤ), cubeAug (cubeCone r x) = 0
  | 0, x => by simp [cubeCone]
  | r + 1, x => by
    refine DFunLike.congr_fun (f := cubeAug.comp (cubeCone (r + 1)))
      (g := (0 : _ →ₗ[ℤ] ℤ)) (lhom_ext_cons fun n b t => ?_) x
    cases b
    · simp only [LinearMap.comp_apply, cubeCone_cons_false, map_add, cubeAug_cons_false,
        cubeAug_cubeCone r, LinearMap.zero_apply, add_zero]
      simp only [segment, LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply, map_sub,
        map_sum, cubeAug_cons_true, Finset.sum_const_zero, sub_zero]
    · simp only [LinearMap.comp_apply, cubeCone_cons_true, map_zero, LinearMap.zero_apply]

/-- The cubes are contractible. -/
theorem cube_contraction : ∀ (r : ℕ) (x : (Fin r → ℤ × Bool) →₀ ℤ),
    cubeBd r (cubeCone r x) + cubeCone r (cubeBd r x) =
      x - cubeAug x • single (fun _ : Fin r => ((0 : ℤ), false)) 1
  | 0, x => by
    refine DFunLike.congr_fun (f := (cubeBd 0).comp (cubeCone 0) + (cubeCone 0).comp (cubeBd 0))
      (g := LinearMap.id - cubeAug.smulRight (single (fun _ : Fin 0 => ((0 : ℤ), false)) 1))
      (lhom_ext_single fun t => ?_) x
    simp [cubeBd, cubeAug, Subsingleton.elim t (fun _ => ((0 : ℤ), false))]
  | r + 1, x => by
    refine DFunLike.congr_fun
      (f := (cubeBd (r + 1)).comp (cubeCone (r + 1)) + (cubeCone (r + 1)).comp (cubeBd (r + 1)))
      (g := LinearMap.id -
        cubeAug.smulRight (single (fun _ : Fin (r + 1) => ((0 : ℤ), false)) 1))
      (lhom_ext_cons fun n b t => ?_) x
    have ho := (cubeCons_origin (r := r)).symm
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.smulRight_apply, LinearMap.id_apply]
    cases b
    · rw [cubeCone_cons_false, map_add, cubeBd_segment, cubeBd_cons_false, cubeBd_cons_false,
        cubeCone_cons_false, cubeAug_cons_false, ho, eq_sub_of_add_eq (cube_contraction r _)]
      simp only [map_sub, map_smul]
      abel
    · rw [cubeCone_cons_true, map_zero, cubeBd_cons_true, map_sub, map_sub, cubeCone_cons_false,
        cubeCone_cons_false, cubeCone_cons_true, segment_add_one, cubeAug_cons_true,
        LinearMap.add_apply, zero_smul]
      abel

/-- Translation of cubes. -/
def cubeShift (v : Fin r → ℤ) :
    ((Fin r → ℤ × Bool) →₀ ℤ) →ₗ[ℤ] (Fin r → ℤ × Bool) →₀ ℤ :=
  lmapDomain ℤ ℤ fun c i => (v i + (c i).1, (c i).2)

theorem cubeShift_cons (v : Fin (r + 1) → ℤ) (n : ℤ) (b : Bool)
    (x : (Fin r → ℤ × Bool) →₀ ℤ) : cubeShift v (cubeCons (n, b) x) =
      cubeCons (v 0 + n, b) (cubeShift (Fin.tail v) x) := by
  simp only [cubeShift, cubeCons, lmapDomain_apply, ← mapDomain_comp]
  congr 1
  funext t i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.tail]

theorem cubeAug_cubeShift (v : Fin r → ℤ) (x : (Fin r → ℤ × Bool) →₀ ℤ) :
    cubeAug (cubeShift v x) = cubeAug x := by
  refine DFunLike.congr_fun (f := cubeAug.comp (cubeShift v)) (lhom_ext_single fun t => ?_) x
  simp [cubeAug, cubeShift]

theorem cubeBd_cubeShift : ∀ (r : ℕ) (v : Fin r → ℤ) (x : (Fin r → ℤ × Bool) →₀ ℤ),
    cubeBd r (cubeShift v x) = cubeShift v (cubeBd r x)
  | 0, v, x => by simp [cubeBd]
  | r + 1, v, x => by
    refine DFunLike.congr_fun (f := (cubeBd (r + 1)).comp (cubeShift v))
      (g := (cubeShift v).comp (cubeBd (r + 1))) (lhom_ext_cons fun n b t => ?_) x
    cases b <;>
      simp only [LinearMap.comp_apply, cubeShift_cons, cubeBd_cons_false, cubeBd_cons_true,
        map_sub, cubeBd_cubeShift r, add_assoc]

/-- The bar chain of a cube. -/
def cubeChain : ∀ r : ℕ, (Fin r → F) → ((Fin r → ℤ × Bool) →₀ ℤ) →ₗ[ℤ] (F × List F) →₀ ℤ
  | 0, _ => linearCombination ℤ fun _ => origin
  | r + 1, e => linearCombination ℤ fun c : Fin (r + 1) → ℤ × Bool =>
      shift ((c 0).1 • e 0)
        (if (c 0).2 then insertion (e 0) (cubeChain r (Fin.tail e) (single (Fin.tail c) 1))
          else cubeChain r (Fin.tail e) (single (Fin.tail c) 1))

theorem cubeChain_cons_false (e : Fin (r + 1) → F) (n : ℤ) (x : (Fin r → ℤ × Bool) →₀ ℤ) :
    cubeChain (r + 1) e (cubeCons (n, false) x) =
      shift (n • e 0) (cubeChain r (Fin.tail e) x) := by
  refine DFunLike.congr_fun (f := (cubeChain (r + 1) e).comp (cubeCons (n, false)))
    (g := (shift (n • e 0)).comp (cubeChain r (Fin.tail e))) (lhom_ext_single fun t => ?_) x
  simp [cubeChain]

theorem cubeChain_cons_true (e : Fin (r + 1) → F) (n : ℤ) (x : (Fin r → ℤ × Bool) →₀ ℤ) :
    cubeChain (r + 1) e (cubeCons (n, true) x) =
      shift (n • e 0) (insertion (e 0) (cubeChain r (Fin.tail e) x)) := by
  refine DFunLike.congr_fun (f := (cubeChain (r + 1) e).comp (cubeCons (n, true)))
    (g := (shift (n • e 0)).comp ((insertion (e 0)).comp (cubeChain r (Fin.tail e))))
    (lhom_ext_single fun t => ?_) x
  simp [cubeChain]

theorem bd_cubeChain : ∀ (r : ℕ) (e : Fin r → F) (x : (Fin r → ℤ × Bool) →₀ ℤ),
    bd (cubeChain r e x) = cubeChain r e (cubeBd r x)
  | 0, e, x => by
    refine DFunLike.congr_fun (f := bd.comp (cubeChain 0 e))
      (g := (cubeChain 0 e).comp (cubeBd 0)) (lhom_ext_single fun t => ?_) x
    simp [cubeChain, cubeBd]
  | r + 1, e, x => by
    refine DFunLike.congr_fun (f := bd.comp (cubeChain (r + 1) e))
      (g := (cubeChain (r + 1) e).comp (cubeBd (r + 1))) (lhom_ext_cons fun n b t => ?_) x
    simp only [LinearMap.comp_apply]
    cases b
    · rw [cubeChain_cons_false, bd_shift, bd_cubeChain r, cubeBd_cons_false, cubeChain_cons_false]
    · rw [cubeChain_cons_true, bd_shift, cubeBd_cons_true, map_sub, map_sub, cubeChain_cons_false,
        cubeChain_cons_false, cubeChain_cons_true, eq_sub_of_add_eq (bd_insertion _ _),
        bd_cubeChain r]
      simp only [map_sub, shift_shift, add_smul, one_smul]

theorem cubeChain_cubeShift : ∀ (r : ℕ) (e : Fin r → F) (v : Fin r → ℤ)
    (x : (Fin r → ℤ × Bool) →₀ ℤ),
    cubeChain r e (cubeShift v x) = shift (∑ i, v i • e i) (cubeChain r e x)
  | 0, e, v, x => by
    refine DFunLike.congr_fun (f := (cubeChain 0 e).comp (cubeShift v))
      (g := (shift (∑ i, v i • e i)).comp (cubeChain 0 e)) (lhom_ext_single fun t => ?_) x
    simp [cubeChain, cubeShift, shift_zero]
  | r + 1, e, v, x => by
    refine DFunLike.congr_fun (f := (cubeChain (r + 1) e).comp (cubeShift v))
      (g := (shift (∑ i, v i • e i)).comp (cubeChain (r + 1) e))
      (lhom_ext_cons fun n b t => ?_) x
    simp only [LinearMap.comp_apply]
    cases b <;>
    · simp only [cubeShift_cons, cubeChain_cons_false, cubeChain_cons_true, cubeChain_cubeShift r,
        ← shift_insertion, shift_shift, Fin.sum_univ_succ, add_smul, Fin.tail]
      abel_nf

theorem aug_cubeChain : ∀ (r : ℕ) (e : Fin r → F) (x : (Fin r → ℤ × Bool) →₀ ℤ),
    aug (cubeChain r e x) = cubeAug x
  | 0, e, x => by
    refine DFunLike.congr_fun (f := aug.comp (cubeChain 0 e)) (g := cubeAug)
      (lhom_ext_single fun t => ?_) x
    simp [cubeChain, cubeAug, origin]
  | r + 1, e, x => by
    refine DFunLike.congr_fun (f := aug.comp (cubeChain (r + 1) e)) (g := cubeAug)
      (lhom_ext_cons fun n b t => ?_) x
    cases b <;> simp only [LinearMap.comp_apply, cubeChain_cons_false, cubeChain_cons_true,
      aug_shift, aug_cubeChain r, aug_insertion, cubeAug_cons_false, cubeAug_cons_true]

/-- The chains of cubes project to products. -/
theorem forget_cubeChain_mem : ∀ (r : ℕ) (e : Fin r → F) (x : (Fin r → ℤ × Bool) →₀ ℤ),
    forget (cubeChain r e x) ∈ Submodule.span ℤ (Set.range (product (F := F))) := by
  suffices h : ∀ (r : ℕ) (e : Fin r → F) (t : Fin r → ℤ × Bool),
      ∃ l, forget (cubeChain r e (single t 1)) = product l by
    intro r e x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | single t n =>
      obtain ⟨l, hl⟩ := h r e t
      rw [← smul_single_one, map_smul, map_smul, hl]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  intro r
  induction r with
  | zero => exact fun e t => ⟨[], by simp [cubeChain, origin, product]⟩
  | succ r ih =>
    intro e t
    obtain ⟨l, hl⟩ := ih (Fin.tail e) (Fin.tail t)
    rw [show (single t 1 : (Fin (r + 1) → ℤ × Bool) →₀ ℤ) =
      cubeCons ((t 0).1, (t 0).2) (single (Fin.tail t) 1) by simp [Fin.cons_self_tail]]
    rcases (t 0).2
    · exact ⟨l, by rw [cubeChain_cons_false, forget_shift, hl]⟩
    · exact ⟨e 0 :: l, by
        rw [cubeChain_cons_true, forget_shift, ← insertBar_forget, hl, product]⟩

/-- Every cycle of a lattice is a combination of products up to a boundary. -/
theorem mem_span_product_of_bdBar_eq_zero [Module.Free ℤ F] [Module.Finite ℤ F]
    {z : List F →₀ ℤ} (hz : bdBar z = 0) :
    z ∈ Submodule.span ℤ (Set.range (product (F := F))) ⊔ LinearMap.range bdBar := by
  let b := Module.finBasis ℤ F
  let r := Module.finrank ℤ F
  let ρ : F →+ (Fin r → ℤ) := b.equivFun.toAddMonoidHom
  let o : (Fin r → ℤ × Bool) →₀ ℤ := single (fun _ => (0, false)) 1
  obtain ⟨Φ, hΦ₀, hΦs, hΦe, hΦd⟩ := exists_equivariant_homotopy
    (fun g => cubeShift (ρ g))
    (fun g h x => by
      simp only [cubeShift, lmapDomain_apply, ← mapDomain_comp]
      congr 1
      funext t i
      simp [map_add, add_assoc])
    (cubeBd r) (cubeCone r) o cubeAug (fun g x => cubeBd_cubeShift r _ x)
    (fun g x => cubeAug_cubeShift _ x) (cubeAug_cubeCone r) (cube_contraction r)
    (fun x => by simp [cubeShift]; exact mapDomain_id) 0 (-1) (by simp) (by simp) (by simp) o
    (by
      have hd : ∀ r : ℕ, cubeBd r (single (fun _ => ((0 : ℤ), false)) 1) = 0 := fun r => by
        induction r with
        | zero => simp [cubeBd]
        | succ r ih =>
          rw [← cubeCons_origin, cubeBd_cons_false, ih, map_zero]
      simpa using hd r)
  let P := (cubeChain r b).comp Φ
  have hPs : ∀ g x, P (shift g x) = shift g (P x) := fun g x => by
    have hg : ∑ i, ρ g i • b i = g := b.sum_equivFun g
    simp [P, hΦs, cubeChain_cubeShift, hg]
  have hΦd' : ∀ x, cubeBd r (Φ x) = Φ (bd x) := fun x => by
    simpa [add_neg_eq_zero] using hΦd x
  have hP₀ : P (single (0, []) 1) = origin := by
    have h : ∀ (r : ℕ) (e : Fin r → F),
        cubeChain r e (single (fun _ => ((0 : ℤ), false)) 1) = origin := fun r => by
      induction r with
      | zero => exact fun e => by simp [cubeChain]
      | succ r ih =>
        intro e
        rw [← cubeCons_origin, cubeChain_cons_false, ih, zero_smul, shift_zero, LinearMap.id_apply]
    simp [P, hΦ₀, o, h]
  obtain ⟨H, -, hHs, -, hHd⟩ := exists_equivariant_homotopy shift
    (fun g h x => (shift_shift g h x).symm) bd cone origin aug bd_shift aug_shift aug_cone
    (fun x => by rw [bd_cone]; abel) (fun x => by rw [shift_zero]; rfl) (P - LinearMap.id) 1
    (fun g x => by simp [hPs]) (fun x => by simp [P, bd_cubeChain, hΦd'])
    (fun a l => by simp [P, aug_cubeChain, hΦe]) 0
    (by simp [hP₀, origin])
  have key := congrArg forget (hHd (liftBar z))
  rw [map_add, one_smul, LinearMap.sub_apply, map_sub, LinearMap.id_apply, forget_liftBar,
    ← forget_map_liftBar H hHs (bd (liftBar z)), ← bdBar_forget (H _),
    show forget (bd (liftBar z)) = 0 from hz, map_zero, map_zero, map_zero, add_zero] at key
  rw [show z = forget (P (liftBar z)) + -bdBar (forget (H (liftBar z))) by rw [key]; abel]
  exact Submodule.add_mem_sup (forget_cubeChain_mem r _ _) (neg_mem ⟨_, rfl⟩)

end Canon.BarResolution

end
