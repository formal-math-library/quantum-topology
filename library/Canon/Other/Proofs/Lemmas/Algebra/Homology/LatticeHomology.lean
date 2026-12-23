import Canon.Other.Proofs.Lemmas.Algebra.Homology.BarCubes
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Homology of free abelian groups by bar chains

Inhomogeneous bar chains of an abelian group `F` in degree `j` map to the `j`th tensor power of
`F`, killing boundaries; products of degree one classes map back to classes of cycles. For a
finitely generated free abelian group the composite on the class of a cycle is multiplication by
`j!`, so homology in degree `j` is, up to `j!`, a natural retract of the tensor power.

## Main definitions

* `Canon.LatticeBar.barBoundary`: the boundary of inhomogeneous bar chains of an abelian group.
* `Canon.LatticeBar.barTensor`: the map to the tensor power.
* `Canon.LatticeBar.barProduct`: the product of degree one classes.

## Main statements

* `Canon.LatticeBar.barProduct_barTensor`: on cycles the composite is multiplication by the
  factorial.
-/

noncomputable section

namespace Canon.LatticeBar

open Finsupp BarResolution
open scoped TensorProduct

variable {F F' : Type} [AddCommGroup F] [AddCommGroup F'] {j : ℕ}

/-! ### Bar chains -/

/-- The faces of a bar simplex: drop the first entry, or contract two neighbours, or drop the
last entry. -/
def barFace (i : Fin (j + 2)) (v : Fin (j + 1) → F) : Fin j → F :=
  Fin.cases (Fin.tail v) (fun k => Fin.contractNth k (· + ·) v) i

@[simp] theorem barFace_zero (v : Fin (j + 1) → F) : barFace 0 v = Fin.tail v := rfl

@[simp] theorem barFace_succ (k : Fin (j + 1)) (v : Fin (j + 1) → F) :
    barFace k.succ v = Fin.contractNth k (· + ·) v := rfl

/-- The boundary of inhomogeneous bar chains. -/
def barBoundary (F : Type) [AddCommGroup F] (j : ℕ) :
    ((Fin (j + 1) → F) →₀ ℤ) →+ ((Fin j → F) →₀ ℤ) :=
  ∑ i : Fin (j + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.mapDomain.addMonoidHom (barFace i)

theorem barBoundary_single (v : Fin (j + 1) → F) :
    barBoundary F j (single v 1) =
      ∑ i : Fin (j + 2), ((-1 : ℤ) ^ (i : ℕ)) • single (barFace i v) 1 := by
  simp [barBoundary, AddMonoidHom.finsetSum_apply]

theorem barFace_one_cons (a : F) (t : Fin (j + 1) → F) :
    Fin.contractNth 0 (· + ·) (Fin.cons a t : Fin (j + 2) → F) =
      Fin.cons (a + t 0) (Fin.tail t) := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]; simp
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]; simp [Fin.tail]

theorem barFace_succ_succ_cons (m : Fin (j + 1)) (a : F) (t : Fin (j + 1) → F) :
    Fin.contractNth m.succ (· + ·) (Fin.cons a t : Fin (j + 2) → F) =
      Fin.cons a (Fin.contractNth m (· + ·) t) := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [Fin.contractNth]
  · simp only [Fin.contractNth, Fin.val_succ, Fin.cons_succ, Fin.castSucc_succ]
    split_ifs <;> first | rfl | omega

/-- Additive maps of chains agree when they agree on generators. -/
theorem chains_ext {α M : Type*} [AddCommGroup M] {u v : (α →₀ ℤ) →+ M}
    (h : ∀ a, u (single a 1) = v (single a 1)) : u = v :=
  Finsupp.addHom_ext' fun a => AddMonoidHom.ext_int (h a)

/-- The boundary of a bar simplex of the resolution. -/
theorem bdList_ofFn (v : Fin (j + 1) → F) :
    bdList (List.ofFn v) = single (v 0, List.ofFn (Fin.tail v)) 1 +
      ∑ k : Fin (j + 1), ((-1 : ℤ) ^ ((k : ℕ) + 1)) •
        single ((0 : F), List.ofFn (Fin.contractNth k (· + ·) v)) 1 := by
  induction j with
  | zero => simp [bdList, origin, List.ofFn_succ, sub_eq_add_neg]
  | succ j ih =>
    obtain ⟨a, t, rfl⟩ : ∃ (a : F) (t : Fin (j + 1) → F), Fin.cons a t = v :=
      ⟨v 0, Fin.tail v, Fin.cons_self_tail v⟩
    rw [List.ofFn_cons, bdList, ih t, Fin.sum_univ_succ (n := j + 1), barFace_one_cons,
      List.ofFn_cons]
    simp only [barFace_succ_succ_cons, List.ofFn_cons, map_add, map_sum, map_zsmul, shift_single,
      cone_single, Fin.val_succ, Fin.val_zero, Fin.cons_zero, Fin.tail_cons, add_zero]
    simp [pow_succ, sub_eq_add_neg, add_assoc]
    abel

/-- Bar chains as chains on lists. -/
def listChain (j : ℕ) : ((Fin j → F) →₀ ℤ) →+ (List F →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom List.ofFn

omit [AddCommGroup F] in
theorem listChain_injective : Function.Injective (listChain (F := F) j) :=
  Finsupp.mapDomain_injective List.ofFn_injective

omit [AddCommGroup F] in
@[simp] theorem listChain_single (v : Fin j → F) (n : ℤ) :
    listChain j (single v n) = single (List.ofFn v) n :=
  mapDomain_single

/-- The part of chains on lists in degree `j`. -/
def chainPart (j : ℕ) : (List F →₀ ℤ) →+ ((Fin j → F) →₀ ℤ) :=
  (linearCombination ℤ fun l : List F =>
    if h : l.length = j then single (fun i => l.get (i.cast h.symm)) (1 : ℤ) else 0).toAddMonoidHom

omit [AddCommGroup F] in
theorem chainPart_ofFn {m : ℕ} (v : Fin m → F) (h : m ≠ j) :
    chainPart j (single (List.ofFn v) 1) = 0 := by
  simp [chainPart, h]

omit [AddCommGroup F] in
@[simp] theorem chainPart_listChain (x : (Fin j → F) →₀ ℤ) : chainPart j (listChain j x) = x := by
  refine DFunLike.congr_fun (f := (chainPart j).comp (listChain j))
    (g := AddMonoidHom.id _) (chains_ext fun v => ?_) x
  simp [chainPart]

omit [AddCommGroup F] in
theorem chainPart_listChain_of_ne {m : ℕ} (h : m ≠ j) (x : (Fin m → F) →₀ ℤ) :
    chainPart j (listChain m x) = 0 := by
  refine DFunLike.congr_fun (f := (chainPart j).comp (listChain m)) (g := 0)
    (chains_ext fun v => ?_) x
  simpa using chainPart_ofFn v h

theorem bdBar_listChain (x : (Fin (j + 1) → F) →₀ ℤ) :
    bdBar (listChain (j + 1) x) = listChain j (barBoundary F j x) := by
  refine DFunLike.congr_fun (f := bdBar.toAddMonoidHom.comp (listChain (j + 1)))
    (g := (listChain j).comp (barBoundary F j)) (chains_ext fun v => ?_) x
  simp [bdBar, bd_single, bdList_ofFn, barBoundary_single, Fin.sum_univ_succ (n := j + 1),
    shift_zero, -List.ofFn_succ]

@[simp] theorem bdBar_listChain_zero (x : (Fin 0 → F) →₀ ℤ) : bdBar (listChain 0 x) = 0 := by
  refine DFunLike.congr_fun (f := bdBar.toAddMonoidHom.comp (listChain 0)) (g := 0)
    (chains_ext fun v => ?_) x
  simp [bdBar, bd_single, bdList]

theorem chainPart_bdBar (w : List F →₀ ℤ) :
    chainPart j (bdBar w) = barBoundary F j (chainPart (j + 1) w) := by
  refine DFunLike.congr_fun (f := (chainPart j).comp bdBar.toAddMonoidHom)
    (g := (barBoundary F j).comp (chainPart (j + 1))) (chains_ext fun l => ?_) w
  obtain ⟨m, v, rfl⟩ : ∃ (m : ℕ) (v : Fin m → F), List.ofFn v = l := ⟨_, _, List.ofFn_get l⟩
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, ← listChain_single]
  rcases m with _ | i
  · rw [bdBar_listChain_zero, map_zero, chainPart_listChain_of_ne (Nat.succ_ne_zero j).symm,
      map_zero]
  · rw [bdBar_listChain]
    rcases eq_or_ne i j with rfl | h
    · rw [chainPart_listChain, chainPart_listChain]
    · rw [chainPart_listChain_of_ne h, chainPart_listChain_of_ne (by omega), map_zero]

/-- The boundary of bar chains squares to zero. -/
theorem barBoundary_comp_barBoundary :
    (barBoundary F j).comp (barBoundary F (j + 1)) = 0 := by
  refine AddMonoidHom.ext fun x => listChain_injective ?_
  rw [AddMonoidHom.comp_apply, ← bdBar_listChain, ← bdBar_listChain, bdBar_bdBar,
    AddMonoidHom.zero_apply, map_zero]

/-- The boundary of bar chains is natural. -/
theorem barBoundary_mapDomain (f : F →+ F') (x : (Fin (j + 1) → F) →₀ ℤ) :
    barBoundary F' j (mapDomain (f ∘ ·) x) = mapDomain (f ∘ ·) (barBoundary F j x) := by
  refine DFunLike.congr_fun (f := (barBoundary F' j).comp (Finsupp.mapDomain.addMonoidHom (f ∘ ·)))
    (g := (Finsupp.mapDomain.addMonoidHom (f ∘ ·)).comp (barBoundary F j))
    (chains_ext fun v => ?_) x
  simp only [AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply, mapDomain_single,
    barBoundary_single, mapDomain_finsetSum, mapDomain_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  refine Fin.cases ?_ (fun k => ?_) i
  · rfl
  · funext q
    simp only [barFace_succ, Fin.contractNth, Function.comp_apply]
    split_ifs <;> simp [map_add]

/-! ### Products -/

/-- The product with the class of an element. -/
def barInsert (a : F) (j : ℕ) : ((Fin j → F) →₀ ℤ) →+ ((Fin (j + 1) → F) →₀ ℤ) :=
  ∑ i : Fin (j + 1),
    ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.mapDomain.addMonoidHom (Fin.insertNth (α := fun _ => F) i a)

omit [AddCommGroup F] in
theorem barInsert_single (a : F) (v : Fin j → F) :
    barInsert a j (single v 1) =
      ∑ i : Fin (j + 1), ((-1 : ℤ) ^ (i : ℕ)) • single (Fin.insertNth i a v) 1 := by
  simp [barInsert, AddMonoidHom.finsetSum_apply]

omit [AddCommGroup F] in
theorem barInsert_cons (a c : F) (t : Fin j → F) :
    barInsert a (j + 1) (single (Fin.cons c t) 1) =
      single (Fin.cons a (Fin.cons c t)) 1 -
        mapDomain (Fin.cons c) (barInsert a j (single t 1)) := by
  simp [barInsert_single, Fin.sum_univ_succ (n := j + 1), Fin.insertNth_succ_cons,
    mapDomain_finsetSum, pow_succ, sub_eq_add_neg]

omit [AddCommGroup F] in
theorem insertList_ofFn (a : F) (v : Fin j → F) :
    insertList a (List.ofFn v) = listChain (j + 1) (barInsert a j (single v 1)) := by
  induction j with
  | zero => simp [insertList, barInsert_single, List.ofFn_succ, Fin.insertNth_zero']
  | succ j ih =>
    obtain ⟨c, t, rfl⟩ : ∃ (c : F) (t : Fin j → F), Fin.cons c t = v :=
      ⟨v 0, Fin.tail v, Fin.cons_self_tail v⟩
    rw [List.ofFn_cons, insertList, ih, barInsert_cons, map_sub, listChain_single, List.ofFn_cons,
      List.ofFn_cons]
    simp only [listChain, Finsupp.mapDomain.addMonoidHom_apply, ← mapDomain_comp,
      Function.comp_def, List.ofFn_cons]

omit [AddCommGroup F] in
theorem insertBar_listChain (a : F) (x : (Fin j → F) →₀ ℤ) :
    insertBar a (listChain j x) = listChain (j + 1) (barInsert a j x) := by
  refine DFunLike.congr_fun (f := (insertBar a).toAddMonoidHom.comp (listChain j))
    (g := (listChain (j + 1)).comp (barInsert a j)) (chains_ext fun v => ?_) x
  simp [insertList_ofFn]

theorem barBoundary_barInsert (a : F) (x : (Fin (j + 1) → F) →₀ ℤ) :
    barBoundary F (j + 1) (barInsert a (j + 1) x) = -barInsert a j (barBoundary F j x) := by
  apply listChain_injective
  rw [← bdBar_listChain, ← insertBar_listChain, bdBar_insertBar, bdBar_listChain,
    insertBar_listChain, map_neg]

theorem barInsert_anticomm (a b : F) (x : (Fin j → F) →₀ ℤ) :
    barInsert a (j + 1) (barInsert b j x) = -barInsert b (j + 1) (barInsert a j x) := by
  apply listChain_injective
  rw [← insertBar_listChain, ← insertBar_listChain, insertBar_anticomm, insertBar_listChain,
    insertBar_listChain, map_neg]

theorem barInsert_mapDomain (f : F →+ F') (a : F) (x : (Fin j → F) →₀ ℤ) :
    barInsert (f a) j (mapDomain (f ∘ ·) x) = mapDomain (f ∘ ·) (barInsert a j x) := by
  refine DFunLike.congr_fun
    (f := (barInsert (f a) j).comp (Finsupp.mapDomain.addMonoidHom (f ∘ ·)))
    (g := (Finsupp.mapDomain.addMonoidHom (f ∘ ·)).comp (barInsert a j))
    (chains_ext fun v => ?_) x
  simp only [AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply, mapDomain_single,
    barInsert_single, mapDomain_finsetSum, mapDomain_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  funext q
  refine Fin.succAboveCases i ?_ (fun p => ?_) q <;> simp

/-- Adding elements adds products with a cycle, up to a boundary. -/
theorem barInsert_add_mem (a b : F) {x : (Fin j → F) →₀ ℤ} (hx : bdBar (listChain j x) = 0) :
    barInsert (a + b) j x - barInsert a j x - barInsert b j x ∈ (barBoundary F (j + 1)).range := by
  let W : ((F × List F) →₀ ℤ) →ₗ[ℤ] (F × List F) →₀ ℤ :=
    (shift a).comp (insertion b) - insertion (a + b) + insertion a
  obtain ⟨T, -, hTs, -, hT⟩ := exists_equivariant_homotopy shift
    (fun g h y => (shift_shift g h y).symm) bd cone origin aug bd_shift aug_shift aug_cone
    (fun y => by rw [bd_cone]; abel) (fun y => by rw [shift_zero]; rfl) W (-1)
    (fun g y => by
      simp only [W, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add,
        map_sub, shift_insertion, shift_shift, add_comm g a])
    (fun y => by
      simp only [W, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add,
        map_sub, bd_shift, eq_sub_of_add_eq (bd_insertion _ _), shift_shift]
      module)
    (fun c l => by simp [W]) (single (0, [a, b]) 1)
    (by simp [W, bd_single, bdList, origin, shift_zero, insertion_single, insertList]; abel)
  have key := congrArg forget (hT (liftBar (listChain j x)))
  rw [map_add, map_smul, ← forget_map_liftBar T hTs (bd (liftBar (listChain j x))),
    show forget (bd (liftBar (listChain j x))) = 0 from hx, map_zero, map_zero, map_zero,
    smul_zero, add_zero, ← bdBar_forget] at key
  have key' : bdBar (forget (T (liftBar (listChain j x)))) =
      listChain (j + 1) (barInsert b j x - barInsert (a + b) j x + barInsert a j x) := by
    simp only [key, W, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add,
      map_sub, forget_shift, ← insertBar_forget, forget_liftBar, insertBar_listChain]
  have := congrArg (chainPart (j + 1)) key'
  rw [chainPart_bdBar, chainPart_listChain] at this
  rw [show barInsert (a + b) j x - barInsert a j x - barInsert b j x =
    -(barInsert b j x - barInsert (a + b) j x + barInsert a j x) by abel, ← this]
  exact neg_mem ⟨_, rfl⟩

/-- The product of the degree one classes of the entries. -/
def prodChain : ∀ j : ℕ, (Fin j → F) → (Fin j → F) →₀ ℤ
  | 0, v => single v 1
  | j + 1, v => barInsert (v 0) j (prodChain j (Fin.tail v))

omit [AddCommGroup F] in
theorem listChain_prodChain : ∀ (j : ℕ) (v : Fin j → F),
    listChain j (prodChain j v) = product (List.ofFn v)
  | 0, v => by simp [prodChain, product]
  | j + 1, v => by
    rw [prodChain, ← insertBar_listChain, listChain_prodChain j, List.ofFn_succ, product]
    rfl

theorem bdBar_prodChain (v : Fin j → F) : bdBar (listChain j (prodChain j v)) = 0 := by
  rw [listChain_prodChain, bdBar_product]

/-- A product is a cycle. -/
theorem barBoundary_prodChain (v : Fin (j + 1) → F) :
    barBoundary F j (prodChain (j + 1) v) = 0 := by
  apply listChain_injective
  rw [← bdBar_listChain, bdBar_prodChain, map_zero]

theorem mk_prodChain_update_add : ∀ (v : Fin j → F) (i : Fin j) (x y : F),
    QuotientAddGroup.mk (s := (barBoundary F j).range) (prodChain j (Function.update v i (x + y))) =
      QuotientAddGroup.mk (prodChain j (Function.update v i x)) +
        QuotientAddGroup.mk (prodChain j (Function.update v i y)) := by
  induction j with
  | zero => exact fun v i => i.elim0
  | succ j ih =>
    intro v i x y
    rw [← QuotientAddGroup.mk_add, eq_comm, QuotientAddGroup.eq]
    refine Fin.cases ?_ (fun k => ?_) i
    · have h := barInsert_add_mem x y (bdBar_prodChain (Fin.tail v))
      simp only [prodChain, Function.update_self, Fin.tail_update_zero]
      convert h using 1
      abel
    · have h := ih (Fin.tail v) k x y
      rw [← QuotientAddGroup.mk_add, eq_comm, QuotientAddGroup.eq] at h
      obtain ⟨w, hw⟩ := h
      simp only [prodChain, Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero k).symm]
      refine ⟨-barInsert (v 0) (j + 1) w, ?_⟩
      rw [map_neg, barBoundary_barInsert, neg_neg, hw, map_add, map_neg, map_add]

/-- The product of degree one classes, as a multilinear map. -/
def prodMultilinear (F : Type) [AddCommGroup F] (j : ℕ) :
    MultilinearMap ℤ (fun _ : Fin j => F)
      (((Fin j → F) →₀ ℤ) ⧸ (barBoundary F j).range) where
  toFun v := QuotientAddGroup.mk (prodChain j v)
  map_update_add' {inst} v i x y := by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin j)
    exact mk_prodChain_update_add v i x y
  map_update_smul' {inst} v i c x := by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin j)
    exact map_zsmul (AddMonoidHom.mk' (fun z => QuotientAddGroup.mk (s := (barBoundary F j).range)
      (prodChain j (Function.update v i z))) (mk_prodChain_update_add v i)) c x

/-- The product of degree one classes, from the tensor power to classes of bar chains. -/
def barProduct (F : Type) [AddCommGroup F] (j : ℕ) :
    (⨂[ℤ]^j F) →+ ((Fin j → F) →₀ ℤ) ⧸ (barBoundary F j).range :=
  (PiTensorProduct.lift (prodMultilinear F j)).toAddMonoidHom

theorem barProduct_tprod (v : Fin j → F) :
    barProduct F j (PiTensorProduct.tprod ℤ v) = QuotientAddGroup.mk (prodChain j v) :=
  PiTensorProduct.lift.tprod v

/-- Every value of the product is the class of a cycle. -/
theorem exists_cycle_barProduct (t : ⨂[ℤ]^(j + 1) F) :
    ∃ z, barBoundary F j z = 0 ∧ QuotientAddGroup.mk z = barProduct F (j + 1) t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    exact ⟨r • prodChain (j + 1) v, by simp [barBoundary_prodChain],
      by rw [map_zsmul, barProduct_tprod, QuotientAddGroup.mk_zsmul]⟩
  | add s t hs ht =>
    obtain ⟨z, hz, ez⟩ := hs
    obtain ⟨z', hz', ez'⟩ := ht
    exact ⟨z + z', by rw [map_add, hz, hz', add_zero],
      by rw [QuotientAddGroup.mk_add, ez, ez', map_add]⟩

/-- A map of groups, on classes of bar chains. -/
theorem barBoundary_range_le (f : F →+ F') :
    (barBoundary F j).range ≤
      (barBoundary F' j).range.comap (Finsupp.mapDomain.addMonoidHom (f ∘ ·)) := by
  rintro _ ⟨w, rfl⟩
  exact ⟨_, barBoundary_mapDomain f w⟩

theorem prodChain_mapDomain (f : F →+ F') : ∀ (j : ℕ) (v : Fin j → F),
    mapDomain (f ∘ ·) (prodChain j v) = prodChain j (f ∘ v)
  | 0, v => by simp [prodChain]
  | j + 1, v => by
    rw [prodChain, ← barInsert_mapDomain, prodChain_mapDomain f j]
    rfl

/-- The product is natural. -/
theorem barProduct_map (f : F →+ F') (t : ⨂[ℤ]^j F) :
    barProduct F' j (PiTensorProduct.map (fun _ => f.toIntLinearMap) t) =
      QuotientAddGroup.map _ _ (Finsupp.mapDomain.addMonoidHom (f ∘ ·)) (barBoundary_range_le f)
        (barProduct F j t) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [map_smul, map_zsmul, PiTensorProduct.map_tprod, barProduct_tprod]
    congr 1
    exact congrArg QuotientAddGroup.mk (prodChain_mapDomain f j v).symm
  | add s t hs ht => simp only [map_add, hs, ht]

/-! ### The map to tensors -/

/-- Bar simplices as elementary tensors. -/
def barTensor (F : Type) [AddCommGroup F] (j : ℕ) : ((Fin j → F) →₀ ℤ) →+ ⨂[ℤ]^j F :=
  (linearCombination ℤ fun v => PiTensorProduct.tprod ℤ v).toAddMonoidHom

@[simp] theorem barTensor_single (v : Fin j → F) (n : ℤ) :
    barTensor F j (single v n) = n • PiTensorProduct.tprod ℤ v :=
  linearCombination_single ℤ n v

theorem sum_tprod_barFace : ∀ (j : ℕ) (v : Fin (j + 1) → F),
    PiTensorProduct.tprod ℤ (Fin.tail v) + ∑ k : Fin (j + 1), ((-1 : ℤ) ^ ((k : ℕ) + 1)) •
      PiTensorProduct.tprod ℤ (Fin.contractNth k (· + ·) v) = 0
  | 0, v => by
    simp [Subsingleton.elim (Fin.contractNth (0 : Fin 1) (· + ·) v) (Fin.tail v)]
  | j + 1, v => by
    obtain ⟨a, t, rfl⟩ : ∃ (a : F) (t : Fin (j + 1) → F), Fin.cons a t = v :=
      ⟨v 0, Fin.tail v, Fin.cons_self_tail v⟩
    let L := PiTensorProduct.lift
      ((PiTensorProduct.tprod ℤ : MultilinearMap ℤ (fun _ : Fin (j + 1) => F) _).curryLeft a)
    have hL : ∀ w : Fin j → F, L (PiTensorProduct.tprod ℤ w) =
        PiTensorProduct.tprod ℤ (Fin.cons a w : Fin (j + 1) → F) :=
      fun w => PiTensorProduct.lift.tprod w
    have ih := congrArg L (sum_tprod_barFace j t)
    simp only [map_add, map_sum, map_smul, map_zero, hL] at ih
    rw [Fin.tail_cons, Fin.sum_univ_succ (n := j + 1), barFace_one_cons,
      MultilinearMap.cons_add, Fin.cons_self_tail]
    simp only [barFace_succ_succ_cons, Fin.val_succ, Fin.val_zero, zero_add, pow_one,
      pow_succ _ ((_ : ℕ) + 1), mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
    rw [eq_neg_of_add_eq_zero_right ih]
    module

/-- The map to tensors kills boundaries. -/
theorem barTensor_comp_barBoundary : (barTensor F j).comp (barBoundary F j) = 0 := by
  refine chains_ext fun v => ?_
  simpa [barBoundary_single, Fin.sum_univ_succ (n := j + 1)] using sum_tprod_barFace j v

/-- The map to tensors is natural. -/
theorem barTensor_mapDomain (f : F →+ F') (x : (Fin j → F) →₀ ℤ) :
    barTensor F' j (mapDomain (f ∘ ·) x) =
      PiTensorProduct.map (fun _ => f.toIntLinearMap) (barTensor F j x) := by
  refine DFunLike.congr_fun
    (f := (barTensor F' j).comp (Finsupp.mapDomain.addMonoidHom (f ∘ ·)))
    (g := (PiTensorProduct.map fun _ => f.toIntLinearMap).toAddMonoidHom.comp (barTensor F j))
    (chains_ext fun v => ?_) x
  simp [Function.comp_def]

/-! ### The composite -/

/-- Replacing every bar simplex by the product of its entries. -/
def prodHom (j : ℕ) : ((Fin j → F) →₀ ℤ) →+ ((Fin j → F) →₀ ℤ) :=
  (linearCombination ℤ (prodChain j)).toAddMonoidHom

theorem prodHom_barInsert (a : F) : ∀ (j : ℕ) (v : Fin j → F),
    prodHom (j + 1) (barInsert a j (single v 1)) = (j + 1) • barInsert a j (prodChain j v)
  | 0, v => by simp [prodHom, barInsert_single, prodChain, Fin.insertNth_zero']
  | j + 1, v => by
    obtain ⟨c, t, rfl⟩ : ∃ (c : F) (t : Fin j → F), Fin.cons c t = v :=
      ⟨v 0, Fin.tail v, Fin.cons_self_tail v⟩
    have hc : ∀ y : (Fin (j + 1) → F) →₀ ℤ, prodHom (j + 2) (mapDomain (Fin.cons c) y) =
        barInsert c (j + 1) (prodHom (j + 1) y) := fun y => by
      refine DFunLike.congr_fun
        (f := (prodHom (j + 2)).comp (Finsupp.mapDomain.addMonoidHom (Fin.cons c)))
        (g := (barInsert c (j + 1)).comp (prodHom (j + 1))) (chains_ext fun w => ?_) y
      simp [prodHom, prodChain]
    rw [barInsert_cons, map_sub, hc, prodHom_barInsert a j t, map_nsmul]
    simp only [prodHom, LinearMap.toAddMonoidHom_coe, linearCombination_single, one_smul,
      prodChain, Fin.cons_zero, Fin.tail_cons]
    rw [barInsert_anticomm c a, succ_nsmul' _ (j + 1), smul_neg, sub_neg_eq_add]

theorem prodHom_prodChain : ∀ (j : ℕ) (v : Fin j → F),
    prodHom j (prodChain j v) = j.factorial • prodChain j v
  | 0, v => by simp [prodHom, prodChain]
  | j + 1, v => by
    have h : ∀ x : (Fin j → F) →₀ ℤ, prodHom (j + 1) (barInsert (v 0) j x) =
        (j + 1) • barInsert (v 0) j (prodHom j x) := fun x => by
      refine DFunLike.congr_fun (f := (prodHom (j + 1)).comp (barInsert (v 0) j))
        (g := (j + 1) • (barInsert (v 0) j).comp (prodHom j)) (chains_ext fun w => ?_) x
      simp [prodHom_barInsert]
      simp [prodHom]
    rw [prodChain, h, prodHom_prodChain j, map_nsmul, smul_smul, Nat.factorial_succ]

theorem mk_prodHom (x : (Fin j → F) →₀ ℤ) :
    QuotientAddGroup.mk (s := (barBoundary F j).range) (prodHom j x) =
      barProduct F j (barTensor F j x) := by
  refine DFunLike.congr_fun (f := (QuotientAddGroup.mk' _).comp (prodHom j))
    (g := (barProduct F j).comp (barTensor F j)) (chains_ext fun v => ?_) x
  simp [prodHom, barProduct_tprod]

/-- In degree zero the composite is the identity on classes. -/
theorem barProduct_barTensor_zero (z : (Fin 0 → F) →₀ ℤ) :
    barProduct F 0 (barTensor F 0 z) = QuotientAddGroup.mk z := by
  rw [← mk_prodHom]
  congr 1
  refine DFunLike.congr_fun (f := prodHom 0) (g := AddMonoidHom.id _) (chains_ext fun v => ?_) z
  simp [prodHom, prodChain]

/-- On the class of a cycle of a lattice the composite is multiplication by the factorial. -/
theorem barProduct_barTensor [Module.Free ℤ F] [Module.Finite ℤ F] (z : (Fin (j + 1) → F) →₀ ℤ)
    (hz : barBoundary F j z = 0) :
    barProduct F (j + 1) (barTensor F (j + 1) z) = (j + 1).factorial • QuotientAddGroup.mk z := by
  have hmem := mem_span_product_of_bdBar_eq_zero
    (show bdBar (listChain (j + 1) z) = 0 by rw [bdBar_listChain, hz, map_zero])
  obtain ⟨y, hy, w, ⟨u, rfl⟩, e⟩ := Submodule.mem_sup.1 hmem
  have e' := congrArg (chainPart (j + 1)) e
  rw [map_add, chainPart_bdBar, chainPart_listChain] at e'
  rw [← e', map_add, map_add, QuotientAddGroup.mk_add, nsmul_add]
  congr 1
  · clear e e'
    induction hy using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨l, rfl⟩ := hp
      obtain ⟨m, v, rfl⟩ : ∃ (m : ℕ) (v : Fin m → F), List.ofFn v = l := ⟨_, _, List.ofFn_get l⟩
      rw [← listChain_prodChain]
      rcases eq_or_ne m (j + 1) with rfl | h
      · rw [chainPart_listChain, ← mk_prodHom, prodHom_prodChain, QuotientAddGroup.mk_nsmul]
      · rw [chainPart_listChain_of_ne h, map_zero, map_zero, QuotientAddGroup.mk_zero, smul_zero]
    | zero => rw [map_zero, map_zero, map_zero, QuotientAddGroup.mk_zero, smul_zero]
    | add p q _ _ hp hq =>
      rw [map_add, map_add, map_add, hp, hq, QuotientAddGroup.mk_add, nsmul_add]
    | smul r p _ hp =>
      rw [map_zsmul, map_zsmul, map_zsmul, hp, QuotientAddGroup.mk_zsmul, ← natCast_zsmul,
        ← natCast_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm]
  · rw [show barTensor F (j + 1) (barBoundary F (j + 1) (chainPart (j + 2) u)) = 0 from
      DFunLike.congr_fun barTensor_comp_barBoundary _, map_zero,
      (QuotientAddGroup.eq_zero_iff (N := (barBoundary F (j + 1)).range)
        (barBoundary F (j + 1) (chainPart (j + 2) u))).2 (AddMonoidHom.mem_range.2 ⟨_, rfl⟩),
      smul_zero]

end Canon.LatticeBar

end
