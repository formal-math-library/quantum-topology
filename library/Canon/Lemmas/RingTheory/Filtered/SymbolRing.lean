import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Filtered rings with commutative symbols

A `SymbolRing D S` is a filtration of a ring `D` by additive subgroups, zero in negative degrees,
together with maps sending the pieces onto the homogeneous parts of a commutative graded ring `S`,
the kernel in degree `p` being the piece in degree `p - 1`. Equivalently `S` is the associated
graded ring of `D` and is commutative. The opposite ring has the same symbols.

The file extends filtration, symbols and homogeneous components to vectors with shifts of degree.
-/

namespace FilteredAlgebra

open MulOpposite

/-- A filtered ring whose associated graded ring is identified with a commutative graded ring by
its symbol maps. The value of a symbol outside its piece is of no importance. -/
structure SymbolRing (D S : Type*) [Ring D] [CommRing S] where
  /-- The elements of order at most `p`. -/
  piece : ℤ → AddSubgroup D
  /-- The homogeneous elements of degree `p`. -/
  comp : ℤ → AddSubgroup S
  /-- The symbol in degree `p`. -/
  symbol : ℤ → D → S
  mono : Monotone piece
  piece_neg : ∀ p < 0, piece p = ⊥
  one_mem : (1 : D) ∈ piece 0
  mul_mem : ∀ {p q x y}, x ∈ piece p → y ∈ piece q → x * y ∈ piece (p + q)
  exhaustive : ∀ x, ∃ p, x ∈ piece p
  symbol_mem : ∀ {p x}, x ∈ piece p → symbol p x ∈ comp p
  exists_symbol : ∀ {p s}, s ∈ comp p → ∃ x ∈ piece p, symbol p x = s
  symbol_add : ∀ {p x y}, x ∈ piece p → y ∈ piece p →
    symbol p (x + y) = symbol p x + symbol p y
  symbol_eq_zero : ∀ {p x}, x ∈ piece p → (symbol p x = 0 ↔ x ∈ piece (p - 1))
  symbol_mul : ∀ {p q x y}, x ∈ piece p → y ∈ piece q →
    symbol (p + q) (x * y) = symbol p x * symbol q y
  isInternal : DirectSum.IsInternal comp

namespace SymbolRing

variable {D S : Type*} [Ring D] [CommRing S] (F : SymbolRing D S)

/-- The opposite filtered ring, with the same symbols. -/
def op : SymbolRing Dᵐᵒᵖ S where
  piece p := (F.piece p).comap (opAddEquiv (α := D)).symm.toAddMonoidHom
  comp := F.comp
  symbol p x := F.symbol p x.unop
  mono _ _ h _ hx := F.mono h hx
  piece_neg p hp := by
    ext x
    simp [F.piece_neg p hp, AddSubgroup.mem_bot]
  one_mem := F.one_mem
  mul_mem {p q x y} hx hy := show (x * y).unop ∈ F.piece (p + q) by
    simpa [add_comm p q] using F.mul_mem hy hx
  exhaustive x := F.exhaustive x.unop
  symbol_mem hx := F.symbol_mem hx
  exists_symbol hs := by
    obtain ⟨x, hx, h⟩ := F.exists_symbol hs
    exact ⟨MulOpposite.op x, hx, h⟩
  symbol_add hx hy := F.symbol_add hx hy
  symbol_eq_zero hx := F.symbol_eq_zero hx
  symbol_mul {p q x y} hx hy := by
    simpa [add_comm p q, mul_comm] using F.symbol_mul hy hx
  isInternal := F.isInternal

theorem mem_op_piece {p : ℤ} {x : Dᵐᵒᵖ} : x ∈ F.op.piece p ↔ x.unop ∈ F.piece p := Iff.rfl

theorem op_symbol (p : ℤ) (x : Dᵐᵒᵖ) : F.op.symbol p x = F.symbol p x.unop := rfl

theorem symbol_zero (p : ℤ) : F.symbol p 0 = 0 :=
  (F.symbol_eq_zero (zero_mem _)).2 (zero_mem _)

theorem symbol_sum {α : Type*} (t : Finset α) {f : α → D} {p : ℤ}
    (hf : ∀ a ∈ t, f a ∈ F.piece p) :
    F.symbol p (∑ a ∈ t, f a) = ∑ a ∈ t, F.symbol p (f a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [F.symbol_zero]
  | insert a t ha ih =>
    simp only [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      F.symbol_add hf.1 (sum_mem hf.2), ih hf.2]

theorem symbol_sub {p : ℤ} {x y : D} (hx : x ∈ F.piece p) (hy : y ∈ F.piece p) :
    F.symbol p (x - y) = F.symbol p x - F.symbol p y := by
  have := F.symbol_add (sub_mem hx hy) hy
  simp only [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm

theorem comp_mul_mem {p q : ℤ} {s t : S} (hs : s ∈ F.comp p) (ht : t ∈ F.comp q) :
    s * t ∈ F.comp (p + q) := by
  obtain ⟨x, hx, rfl⟩ := F.exists_symbol hs
  obtain ⟨y, hy, rfl⟩ := F.exists_symbol ht
  rw [← F.symbol_mul hx hy]
  exact F.symbol_mem (F.mul_mem hx hy)

/-- An additive property holds for all of `S` once it holds for homogeneous elements. -/
theorem induction_comp {P : S → Prop} (h0 : P 0) (hadd : ∀ s t, P s → P t → P (s + t))
    (hcomp : ∀ p, ∀ s ∈ F.comp p, P s) (s : S) : P s := by
  classical
  obtain ⟨t, rfl⟩ := F.isInternal.2 s
  induction t using DirectSum.induction_on with
  | zero => simpa using h0
  | of p x => simpa using hcomp p x x.2
  | add a b ha hb => simpa using hadd _ _ ha hb

/-- The homogeneous component of degree `p`. -/
noncomputable def component (p : ℤ) : S →+ S :=
  (F.comp p).subtype.comp ((DFinsupp.evalAddMonoidHom p).comp
    (AddEquiv.ofBijective (DirectSum.coeAddMonoidHom F.comp) F.isInternal).symm.toAddMonoidHom)

theorem component_mem (p : ℤ) (s : S) : F.component p s ∈ F.comp p :=
  SetLike.coe_mem _

theorem component_of_mem {p : ℤ} {s : S} (hs : s ∈ F.comp p) (q : ℤ) :
    F.component q s = if q = p then s else 0 := by
  classical
  let e := AddEquiv.ofBijective (DirectSum.coeAddMonoidHom F.comp) F.isInternal
  have he : e.symm s = DirectSum.of (fun i => F.comp i) p ⟨s, hs⟩ := by
    rw [AddEquiv.symm_apply_eq]
    exact (DirectSum.coeAddMonoidHom_of F.comp p ⟨s, hs⟩).symm
  show ((e.symm s q : F.comp q) : S) = _
  rw [he]
  split_ifs with h
  · subst h
    simp
  · rw [DirectSum.of_eq_of_ne _ _ _ h]
    simp

theorem component_eq_self {p : ℤ} {s : S} (hs : s ∈ F.comp p) : F.component p s = s := by
  rw [F.component_of_mem hs, if_pos rfl]

theorem component_mul_of_mem {q : ℤ} {x : S} (hx : x ∈ F.comp q) (s : S) (p : ℤ) :
    F.component (p + q) (s * x) = F.component p s * x := by
  induction s using F.induction_comp with
  | h0 => simp
  | hadd s t hs ht => simp [add_mul, hs, ht]
  | hcomp r s hs =>
    rw [F.component_of_mem hs, F.component_of_mem (F.comp_mul_mem hs hx)]
    by_cases h : p = r <;> simp [h]

theorem exists_support (s : S) : ∃ T : Finset ℤ, ∀ p ∉ T, F.component p s = 0 := by
  induction s using F.induction_comp with
  | h0 => exact ⟨∅, fun p _ => map_zero _⟩
  | hadd s t hs ht =>
    obtain ⟨T, hT⟩ := hs
    obtain ⟨U, hU⟩ := ht
    exact ⟨T ∪ U, fun p hp => by
      rw [map_add, hT p (fun h => hp (Finset.mem_union_left _ h)),
        hU p (fun h => hp (Finset.mem_union_right _ h)), add_zero]⟩
  | hcomp r s hs =>
    exact ⟨{r}, fun p hp => by rw [F.component_of_mem hs, if_neg (by simpa using hp)]⟩

theorem eq_of_component_eq {s t : S} (h : ∀ p, F.component p s = F.component p t) : s = t := by
  refine (AddEquiv.ofBijective (DirectSum.coeAddMonoidHom F.comp) F.isInternal).symm.injective ?_
  exact DFinsupp.ext fun p => Subtype.ext (h p)

/-- The one of `S` is the symbol of the one of `D`. -/
theorem symbol_one : F.symbol 0 1 = 1 := by
  have h : ∀ s : S, F.symbol 0 1 * s = s := fun s => by
    induction s using F.induction_comp with
    | h0 => simp
    | hadd s t hs ht => simp [mul_add, hs, ht]
    | hcomp r s hs =>
      obtain ⟨x, hx, rfl⟩ := F.exists_symbol hs
      simpa using (F.symbol_mul F.one_mem hx).symm
  simpa using h 1

variable {ι κ μ : Type*}

/-- The vectors of order at most `p` when the `i`th coordinate is shifted by `d i`. -/
def piecePi (d : ι → ℤ) (p : ℤ) : AddSubgroup (ι → D) :=
  AddSubgroup.pi Set.univ fun i => F.piece (p - d i)

theorem mem_piecePi {d : ι → ℤ} {p : ℤ} {x : ι → D} :
    x ∈ F.piecePi d p ↔ ∀ i, x i ∈ F.piece (p - d i) := by
  simp [piecePi, AddSubgroup.mem_pi]

theorem piecePi_mono (d : ι → ℤ) {p q : ℤ} (h : p ≤ q) : F.piecePi d p ≤ F.piecePi d q :=
  fun _ hx => F.mem_piecePi.2 fun i => F.mono (by omega) (F.mem_piecePi.1 hx i)

theorem exists_mem_piecePi [Fintype ι] (d : ι → ℤ) (x : ι → D) : ∃ p, x ∈ F.piecePi d p := by
  choose q hq using fun i => F.exhaustive (x i)
  obtain ⟨m, hm⟩ := Finite.exists_le fun i => q i + d i
  exact ⟨m, F.mem_piecePi.2 fun i => F.mono (by have := hm i; omega) (hq i)⟩

theorem exists_piecePi_eq_bot [Finite ι] (d : ι → ℤ) : ∃ p₀, ∀ p < p₀, F.piecePi d p = ⊥ := by
  obtain ⟨m, hm⟩ := Finite.exists_le fun i => -d i
  refine ⟨-m, fun p hp => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => funext fun i => ?_⟩
  have h := F.mem_piecePi.1 hx i
  rwa [F.piece_neg _ (by have := hm i; omega), AddSubgroup.mem_bot] at h

/-- Induction on the order of a vector. -/
theorem piecePi_induction [Finite ι] (d : ι → ℤ) {P : ℤ → (ι → D) → Prop}
    (h0 : ∀ p, P p 0)
    (hstep : ∀ p, (∀ y ∈ F.piecePi d (p - 1), P (p - 1) y) → ∀ x ∈ F.piecePi d p, P p x)
    (p : ℤ) : ∀ x ∈ F.piecePi d p, P p x := by
  obtain ⟨p₀, hp₀⟩ := F.exists_piecePi_eq_bot d
  by_cases hp : p < p₀
  · intro x hx
    rw [hp₀ p hp, AddSubgroup.mem_bot] at hx
    exact hx ▸ h0 p
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = p₀ - 1 + n := ⟨(p - p₀ + 1).toNat, by omega⟩
  clear hp
  induction n with
  | zero =>
    intro x hx
    rw [Nat.cast_zero, add_zero, hp₀ _ (by omega), AddSubgroup.mem_bot] at hx
    exact hx ▸ h0 _
  | succ n ih =>
    refine hstep _ ?_
    rwa [show p₀ - 1 + ((n + 1 : ℕ) : ℤ) - 1 = p₀ - 1 + n by push_cast; ring]

/-- The symbol of a vector in degree `p`. -/
def symbolPi (d : ι → ℤ) (p : ℤ) (x : ι → D) : ι → S := fun i => F.symbol (p - d i) (x i)

/-- The homogeneous vectors of degree `p`. -/
def compPi (d : ι → ℤ) (p : ℤ) : AddSubgroup (ι → S) :=
  AddSubgroup.pi Set.univ fun i => F.comp (p - d i)

theorem mem_compPi {d : ι → ℤ} {p : ℤ} {v : ι → S} :
    v ∈ F.compPi d p ↔ ∀ i, v i ∈ F.comp (p - d i) := by
  simp [compPi, AddSubgroup.mem_pi]

theorem symbolPi_mem {d : ι → ℤ} {p : ℤ} {x : ι → D} (hx : x ∈ F.piecePi d p) :
    F.symbolPi d p x ∈ F.compPi d p :=
  F.mem_compPi.2 fun i => F.symbol_mem (F.mem_piecePi.1 hx i)

theorem exists_symbolPi {d : ι → ℤ} {p : ℤ} {v : ι → S} (hv : v ∈ F.compPi d p) :
    ∃ x ∈ F.piecePi d p, F.symbolPi d p x = v := by
  choose x hx hxv using fun i => F.exists_symbol (F.mem_compPi.1 hv i)
  exact ⟨x, F.mem_piecePi.2 hx, funext hxv⟩

theorem symbolPi_zero (d : ι → ℤ) (p : ℤ) : F.symbolPi d p 0 = 0 :=
  funext fun _ => F.symbol_zero _

theorem symbolPi_add {d : ι → ℤ} {p : ℤ} {x y : ι → D} (hx : x ∈ F.piecePi d p)
    (hy : y ∈ F.piecePi d p) :
    F.symbolPi d p (x + y) = F.symbolPi d p x + F.symbolPi d p y :=
  funext fun i => F.symbol_add (F.mem_piecePi.1 hx i) (F.mem_piecePi.1 hy i)

theorem symbolPi_sub {d : ι → ℤ} {p : ℤ} {x y : ι → D} (hx : x ∈ F.piecePi d p)
    (hy : y ∈ F.piecePi d p) :
    F.symbolPi d p (x - y) = F.symbolPi d p x - F.symbolPi d p y :=
  funext fun i => F.symbol_sub (F.mem_piecePi.1 hx i) (F.mem_piecePi.1 hy i)

theorem symbolPi_eq_zero {d : ι → ℤ} {p : ℤ} {x : ι → D} (hx : x ∈ F.piecePi d p) :
    F.symbolPi d p x = 0 ↔ x ∈ F.piecePi d (p - 1) := by
  simp only [funext_iff, symbolPi, Pi.zero_apply, F.mem_piecePi]
  refine forall_congr' fun i => ?_
  rw [F.symbol_eq_zero (F.mem_piecePi.1 hx i), sub_right_comm]

theorem sub_mem_piecePi_of_symbolPi_eq {d : ι → ℤ} {p : ℤ} {x y : ι → D}
    (hx : x ∈ F.piecePi d p) (hy : y ∈ F.piecePi d p)
    (h : F.symbolPi d p x = F.symbolPi d p y) : x - y ∈ F.piecePi d (p - 1) := by
  rw [← F.symbolPi_eq_zero (sub_mem hx hy), F.symbolPi_sub hx hy, h, sub_self]

theorem smul_mem_piecePi {d : ι → ℤ} {p q : ℤ} {a : D} {x : ι → D} (ha : a ∈ F.piece q)
    (hx : x ∈ F.piecePi d p) : a • x ∈ F.piecePi d (q + p) := by
  refine F.mem_piecePi.2 fun i => ?_
  rw [add_sub_assoc]
  exact F.mul_mem ha (F.mem_piecePi.1 hx i)

theorem symbolPi_smul {d : ι → ℤ} {p q : ℤ} {a : D} {x : ι → D} (ha : a ∈ F.piece q)
    (hx : x ∈ F.piecePi d p) :
    F.symbolPi d (q + p) (a • x) = F.symbol q a • F.symbolPi d p x := by
  funext i
  simp only [symbolPi, Pi.smul_apply, smul_eq_mul]
  rw [add_sub_assoc, F.symbol_mul ha (F.mem_piecePi.1 hx i)]

/-- The homogeneous component of degree `p` of a vector. -/
noncomputable def componentPi (d : ι → ℤ) (p : ℤ) : (ι → S) →+ (ι → S) where
  toFun v i := F.component (p - d i) (v i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

@[simp]
theorem componentPi_apply (d : ι → ℤ) (p : ℤ) (v : ι → S) (i : ι) :
    F.componentPi d p v i = F.component (p - d i) (v i) := rfl

theorem componentPi_mem (d : ι → ℤ) (p : ℤ) (v : ι → S) : F.componentPi d p v ∈ F.compPi d p :=
  F.mem_compPi.2 fun _ => F.component_mem _ _

theorem componentPi_of_mem {d : ι → ℤ} {p : ℤ} {v : ι → S} (hv : v ∈ F.compPi d p) (q : ℤ) :
    F.componentPi d q v = if q = p then v else 0 := by
  funext i
  rw [componentPi_apply, F.component_of_mem (F.mem_compPi.1 hv i)]
  by_cases h : q = p <;> simp [h]

theorem componentPi_eq_self {d : ι → ℤ} {p : ℤ} {v : ι → S} (hv : v ∈ F.compPi d p) :
    F.componentPi d p v = v := by
  rw [F.componentPi_of_mem hv, if_pos rfl]

theorem componentPi_smul_of_mem {d : ι → ℤ} {q : ℤ} {v : ι → S} (hv : v ∈ F.compPi d q) (s : S)
    (p : ℤ) : F.componentPi d (p + q) (s • v) = F.component p s • v := by
  funext i
  simp only [componentPi_apply, Pi.smul_apply, smul_eq_mul]
  rw [add_sub_assoc, F.component_mul_of_mem (F.mem_compPi.1 hv i)]

theorem componentPi_smul {d : ι → ℤ} {p : ℤ} {t : S} (ht : t ∈ F.comp p) (v : ι → S) (q : ℤ) :
    F.componentPi d (p + q) (t • v) = t • F.componentPi d q v := by
  funext i
  simp only [componentPi_apply, Pi.smul_apply, smul_eq_mul]
  rw [show p + q - d i = q - d i + p by ring, mul_comm t, F.component_mul_of_mem ht, mul_comm]

/-- A vector is the sum of finitely many of its components. -/
theorem exists_sum_componentPi [Fintype ι] (d : ι → ℤ) (v : ι → S) :
    ∃ T : Finset ℤ, ∑ p ∈ T, F.componentPi d p v = v := by
  classical
  choose T hT using fun i => F.exists_support (v i)
  refine ⟨Finset.univ.biUnion fun i => (T i).image (· + d i), funext fun i => ?_⟩
  refine F.eq_of_component_eq fun r => ?_
  simp only [Finset.sum_apply, map_sum, componentPi_apply]
  rw [Finset.sum_eq_single (r + d i)]
  · rw [add_sub_cancel_right, F.component_eq_self (F.component_mem _ _)]
  · intro p _ hp
    rw [F.component_of_mem (F.component_mem _ _), if_neg (by omega)]
  · intro h
    have : r ∉ T i := fun hr => h (Finset.mem_biUnion.2
      ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hr⟩)
    rw [add_sub_cancel_right, hT i r this, map_zero]

end SymbolRing

end FilteredAlgebra
