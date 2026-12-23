/-
The central lattice of the specialised form at a root of unity.
-/
import Canon.Lemmas.QuantumGroup.DCK.Finite
import Canon.Lemmas.QuantumGroup.DCK.Radical
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationLeading
import Canon.Lemmas.RingTheory.LeadingExponent.Lattice
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The central lattice of the specialised form

At a primitive `l`-th root of unity, `l > 1` odd and prime to every `d_i`, the monomials of a
longest word with all exponents divisible by `l` are central and multiply the monomials exactly.

## Main definitions

* `Uq.dckClass`, `Uq.dckRep`, `Uq.dckDiv`: the class modulo `l` of an index, the representative
  of a class and the quotient by `l`.

## Main results

* `Uq.isCentralLattice_specMonomial`: the central lattice.
* `Uq.dckClass_mem_iff`: the classes at which the leading coefficients are symmetric.
-/

noncomputable section

open Finsupp LeadingExponent

namespace QuantumGroup

/-- In an ordered product of powers of elements with central `l`-th powers the powers at
multiples of `l` form a central factor. -/
theorem prod_pow_mul_add_eq_mul {A : Type*} [Ring A] (l : ℕ) :
    ∀ {t : ℕ} (f : Fin t → A), (∀ r, f r ^ l ∈ Subring.center A) → ∀ c a : Fin t → ℕ,
      (List.ofFn fun r => f r ^ (l * c r + a r)).prod =
        (List.ofFn fun r => f r ^ (l * c r)).prod * (List.ofFn fun r => f r ^ a r).prod
  | 0, _, _, _, _ => by simp
  | t + 1, f, hf, c, a => by
    have hc : (List.ofFn fun r : Fin t => f r.succ ^ (l * c r.succ)).prod ∈ Subring.center A :=
      Subring.list_prod_mem _ fun y hy => by
        obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hy
        rw [pow_mul]
        exact pow_mem (hf r.succ) _
    simp only [List.ofFn_succ, List.prod_cons]
    rw [prod_pow_mul_add_eq_mul l (fun r => f r.succ) (fun r => hf r.succ), pow_add, mul_assoc,
      ← mul_assoc (f 0 ^ a 0), Subring.mem_center_iff.mp hc (f 0 ^ a 0)]
    simp only [mul_assoc]

/-- An ordered product of powers with exponents divisible by `l` is central. -/
theorem prod_pow_mul_mem_center {A : Type*} [Ring A] (l : ℕ) {t : ℕ} (f : Fin t → A)
    (hf : ∀ r, f r ^ l ∈ Subring.center A) (c : Fin t → ℕ) :
    (List.ofFn fun r => f r ^ (l * c r)).prod ∈ Subring.center A :=
  Subring.list_prod_mem _ fun y hy => by
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hy
    rw [pow_mul]
    exact pow_mem (hf r) _

namespace Uq

universe u v

variable {I : Type u}

section Index

variable (l : ℕ) (w : List I)

/-- The class modulo `l` of an index. -/
def dckClass : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) →+
    (Fin w.length → ZMod l) × (I → ZMod l) × (Fin w.length → ZMod l) :=
  (CartanDatum.modReduce l w).comp (intIndex w)

/-- The class, componentwise. -/
theorem dckClass_apply (p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
    dckClass l w p =
      (fun r => (p.1 r : ZMod l), fun i => (p.2.1 i : ZMod l), fun r => (p.2.2 r : ZMod l)) := by
  simp only [dckClass, AddMonoidHom.comp_apply, intIndex, CartanDatum.modReduce,
    CartanDatum.modLattice, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_natCast]

/-- The quotient of an index by `l`. -/
def dckDiv (p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
    (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) :=
  (fun r => p.1 r / l, p.2.1.mapRange (· / (l : ℤ)) (Int.zero_ediv _), fun r => p.2.2 r / l)

variable [Fintype I]

/-- The representative with coordinates below `l` of a class. -/
def dckRep (g : (Fin w.length → ZMod l) × (I → ZMod l) × (Fin w.length → ZMod l)) :
    (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) :=
  (fun r => (g.1 r).val, equivFunOnFinite.symm fun i => ((g.2.1 i).val : ℤ),
    fun r => (g.2.2 r).val)

variable [NeZero l]

/-- A class is the class of its representative. -/
theorem dckClass_dckRep (g : (Fin w.length → ZMod l) × (I → ZMod l) × (Fin w.length → ZMod l)) :
    dckClass l w (dckRep l w g) = g := by
  rw [dckClass_apply]
  ext <;> simp [dckRep]

/-- An index is `l` times its quotient plus the representative of its class. -/
theorem nsmul_dckDiv_add (p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
    l • dckDiv l w p + dckRep l w (dckClass l w p) = p := by
  rw [dckClass_apply]
  ext i
  · simp [dckDiv, dckRep, ZMod.val_natCast, Nat.div_add_mod]
  · simp [dckDiv, dckRep, ZMod.val_intCast, Int.mul_ediv_add_emod, -ZMod.natCast_val]
  · simp [dckDiv, dckRep, ZMod.val_natCast, Nat.div_add_mod]

/-- The quotient of a decomposed index. -/
theorem dckDiv_nsmul_add (s : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))
    (g : (Fin w.length → ZMod l) × (I → ZMod l) × (Fin w.length → ZMod l)) :
    dckDiv l w (l • s + dckRep l w g) = s := by
  have h : ∀ (n : ℕ) (x : ZMod l), (l * n + x.val) / l = n := fun n x => by
    rw [Nat.mul_add_div (NeZero.pos l), Nat.div_eq_of_lt (ZMod.val_lt x), add_zero]
  have h' : ∀ (n : ℤ) (x : ZMod l), ((l : ℤ) * n + (x.val : ℤ)) / (l : ℤ) = n := fun n x => by
    have hl : (0 : ℤ) < l := by exact_mod_cast NeZero.pos l
    rw [add_comm, Int.add_mul_ediv_left _ _ hl.ne', Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _)
      (by exact_mod_cast ZMod.val_lt x), zero_add]
  ext i
  · simp [dckDiv, dckRep, h]
  · simp [dckDiv, dckRep, h', -ZMod.natCast_val]
  · simp [dckDiv, dckRep, h]

end Index

variable [Fintype I] [DecidableEq I] {k : Type v} [Field k] {C : CartanDatum I} {ζ : kˣ} {l : ℕ}
  (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : k) l)
include hl hodd hd hζ

/-- **The monomials with exponents divisible by `l` form a central lattice.** -/
theorem isCentralLattice_specMonomial [NeZero l] (hgood : IsGoodValue C ζ) {w : List I}
    (hw : C.IsLongestWord w)
    (b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) k
      (deConciniKacSpecialization k C ζ))
    (hb : ⇑b = specMonomial hC hgood hw) :
    IsCentralLattice b l (dckClass l w) (dckRep l w) (dckDiv l w) := by
  obtain ⟨f, x, hfx, hmono⟩ := exists_specMonomial_eq_prod hC hgood hw
  have hZ : ∀ y, y ∈ deConciniKacSpecialization.lCenter k C ζ w l →
      y ∈ Subring.center (deConciniKacSpecialization k C ζ) := fun y hy =>
    Subring.mem_center_iff.mpr
      (Subalgebra.mem_center_iff.mp (lCenter_le_center hC hl hodd hd hζ w hy))
  have hK : ∀ μ μ', deConciniKacSpecialization.K k C ζ (μ + μ') =
      deConciniKacSpecialization.K k C ζ μ *
        deConciniKacSpecialization.K k C ζ μ' := fun μ μ' => by
    rw [← specHom_K hgood, ← specHom_K hgood, ← specHom_K hgood, ← map_mul, K_mul_K]
  have hKl : ∀ ν : I →₀ ℤ, deConciniKacSpecialization.K k C ζ (l • ν) ∈
      Subring.center (deConciniKacSpecialization k C ζ) := fun ν => by
    rw [← natCast_zsmul]
    exact hZ _ (K_smul_mem_lCenter hgood w ν)
  have hf := fun r => hZ _ (hfx r l).1
  have hx := fun r => hZ _ (hfx r l).2
  have hmul : ∀ s p, b (l • s) * b p = b (l • s + p) ∧ ∀ y, y * b (l • s) = b (l • s) * y := by
    rintro ⟨c, ν, d⟩ ⟨a, μ, a'⟩
    have hA := prod_pow_mul_mem_center l f hf c
    have hB := prod_pow_mul_mem_center l x hx d
    constructor
    · simp only [hb, Prod.smul_mk, Prod.mk_add_mk, hmono, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, prod_pow_mul_add_eq_mul l f hf, prod_pow_mul_add_eq_mul l x hx, hK]
      generalize (List.ofFn fun r => f r ^ (l * c r)).prod = A at hA ⊢
      generalize (List.ofFn fun r => x r ^ (l * d r)).prod = B at hB ⊢
      generalize (List.ofFn fun r => f r ^ a r).prod = A'
      generalize (List.ofFn fun r => x r ^ a' r).prod = B'
      have hB' : ∀ y, y * B = B * y := Subring.mem_center_iff.mp hB
      have hK' : ∀ y, y * _ = _ * y := Subring.mem_center_iff.mp (hKl ν)
      simp only [mul_assoc]
      congr 1
      rw [← hB' (A' * _), mul_assoc, mul_assoc, hB' B', ← mul_assoc _ A', ← hK' A',
        mul_assoc]
    · intro y
      rw [hb, Prod.smul_mk, Prod.smul_mk, hmono]
      exact Subring.mem_center_iff.mp (mul_mem (mul_mem hA (hKl ν)) hB) y
  refine
    { cl_nsmul := fun s => ?_
      cl_rep := dckClass_dckRep l w
      nsmul_div_add := nsmul_dckDiv_add l w
      div_nsmul_add := dckDiv_nsmul_add l w
      basis_zero := ?_
      nsmul_mul := fun s p => (hmul s p).1
      mul_nsmul := fun s p => ((hmul s p).2 _).trans (hmul s p).1 }
  · rw [dckClass_apply]
    ext <;> simp
  · rw [hb, ← Prod.mk_zero_zero, ← Prod.mk_zero_zero, hmono, ← specHom_K hgood, K_zero, map_one]
    simp [List.prod_eq_one]

omit [Fintype I] [DecidableEq I] hl hodd hd in
/-- **The classes at which the leading coefficients are symmetric** are those of the radical. -/
theorem dckClass_mem_iff (w : List I)
    (p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
    dckClass l w p ∈ (C.dckRadical l w).map (CartanDatum.modReduce l w) ↔
      ∀ p', ((ζ ^ dckTwist C w p p' : kˣ) : k) = ((ζ ^ dckTwist C w p' p : kˣ) : k) := by
  have hmem : dckClass l w p ∈ (C.dckRadical l w).map (CartanDatum.modReduce l w) ↔
      intIndex w p ∈ C.dckRadical l w := by
    constructor
    · rintro ⟨q, hq, e⟩
      exact (C.mem_dckRadical_iff_of_modReduce_eq e).mp hq
    · exact fun h => ⟨_, h, rfl⟩
  rw [hmem, mem_dckRadical_iff]
  refine forall_congr' fun p' => ?_
  rw [← (IsPrimitiveRoot.coe_units_iff.mp hζ).zpow_eq_one_iff_dvd, Units.val_inj, zpow_sub,
    mul_inv_eq_one]

end Uq

end QuantumGroup
