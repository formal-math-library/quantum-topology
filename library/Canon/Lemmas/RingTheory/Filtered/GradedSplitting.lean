import Canon.Lemmas.RingTheory.Filtered.FreeResolution
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Idempotents

/-!
# Projectivity from a splitting of the symbols

If the symbols of filtered generators of a submodule split, the splitting can be made homogeneous,
its matrix lifts to an idempotent of the filtered ring of matrices of order zero, and the
submodule is isomorphic to the image of that idempotent, so it is projective.
-/

namespace FilteredAlgebra.SymbolRing

open Matrix

variable {D S : Type*} [Ring D] [CommRing S] (F : SymbolRing D S)
  {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ℤ)

/-- The matrices that do not raise the order for given shifts. -/
def orderZeroMatrices : Subring (Matrix κ κ D) where
  carrier := {A | F.IsFilteredMatrix e e A}
  zero_mem' := fun _ _ => zero_mem _
  one_mem' := fun i j => by
    rcases eq_or_ne i j with rfl | h
    · rw [Matrix.one_apply_eq, sub_self]
      exact F.one_mem
    · rw [Matrix.one_apply_ne h]
      exact zero_mem _
  add_mem' hA hB := fun i j => add_mem (hA i j) (hB i j)
  neg_mem' hA := fun i j => neg_mem (hA i j)
  mul_mem' {A B} hA hB := fun i j => sum_mem fun l _ => by
    rw [show e i - e j = (e i - e l) + (e l - e j) by ring]
    exact F.mul_mem (hA i l) (hB l j)

theorem mem_orderZeroMatrices {A : Matrix κ κ D} :
    A ∈ F.orderZeroMatrices e ↔ F.IsFilteredMatrix e e A := Iff.rfl

/-- Symbols of matrices of order zero, as a ring map. -/
def orderZeroSymbol : F.orderZeroMatrices e →+* Matrix κ κ S where
  toFun A := F.symbolMatrix e e A
  map_zero' := by
    ext i j
    exact F.symbol_zero _
  map_one' := by
    ext i j
    show F.symbol (e i - e j) ((1 : Matrix κ κ D) i j) = (1 : Matrix κ κ S) i j
    rcases eq_or_ne i j with rfl | h
    · rw [Matrix.one_apply_eq, Matrix.one_apply_eq, sub_self, F.symbol_one]
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h, F.symbol_zero]
  map_add' A B := by
    ext i j
    exact F.symbol_add (A.2 i j) (B.2 i j)
  map_mul' A B := by
    ext i j
    show F.symbol (e i - e j) (∑ l, (A : Matrix κ κ D) i l * (B : Matrix κ κ D) l j) = _
    rw [F.symbol_sum _ fun l _ => by
      rw [show e i - e j = (e i - e l) + (e l - e j) by ring]
      exact F.mul_mem (A.2 i l) (B.2 l j)]
    refine Finset.sum_congr rfl fun l _ => ?_
    show _ = F.symbol (e i - e l) _ * F.symbol (e l - e j) _
    rw [← F.symbol_mul (A.2 i l) (B.2 l j)]
    ring_nf

@[simp]
theorem orderZeroSymbol_apply (A : F.orderZeroMatrices e) :
    F.orderZeroSymbol e A = F.symbolMatrix e e A := rfl

theorem isNilpotent_of_mem_ker_orderZeroSymbol :
    ∀ A ∈ RingHom.ker (F.orderZeroSymbol e), IsNilpotent A := by
  intro A hA
  have hlow : ∀ i j, (A : Matrix κ κ D) i j ∈ F.piece (e i - e j - 1) := fun i j =>
    (F.symbol_eq_zero (A.2 i j)).1 (congrArg (fun M : Matrix κ κ S => M i j) (RingHom.mem_ker.1 hA))
  obtain ⟨b, hb⟩ := Finite.exists_le fun x : κ × κ => (e x.1 - e x.2 + 1).toNat
  refine ⟨b, Subtype.ext (Matrix.ext fun i j => ?_)⟩
  have key : ∀ (k : ℕ) (i j : κ),
      ((A : Matrix κ κ D) ^ k) i j ∈ F.piece (e i - e j - k) := by
    intro k
    induction k with
    | zero =>
      intro i j
      rw [pow_zero, Nat.cast_zero, sub_zero]
      exact (F.orderZeroMatrices e).one_mem' i j
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      refine sum_mem fun l _ => ?_
      rw [show e i - e j - ((k + 1 : ℕ) : ℤ) = (e i - e l - k) + (e l - e j - 1) by
        push_cast; ring]
      exact F.mul_mem (ih i l) (hlow l j)
  have h := key b i j
  rw [F.piece_neg _ (by have := hb (i, j); simp only at this; omega), AddSubgroup.mem_bot] at h
  exact h

omit [DecidableEq κ] in
theorem componentPi_vecMul_eq_of_mem {μ : Type*} (f : μ → ℤ) (P : Matrix κ μ S)
    {p : ℤ} {v : κ → S} (hv : v ∈ F.compPi e p) :
    v ᵥ* Matrix.of (fun j => F.componentPi f (e j) (P j)) = F.componentPi f p (v ᵥ* P) := by
  funext i
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, componentPi_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show p - f i = (e j - f i) + (p - e j) by ring, mul_comm (v j) (P j i),
    F.component_mul_of_mem (F.mem_compPi.1 hv j), mul_comm]

variable {F e}

/-- A splitting of the symbols of filtered generators makes the submodule projective. -/
theorem IsSymbolBasis.projective {ι : Type*} [Finite ι] {d : ι → ℤ}
    {K : Submodule D (ι → D)} {A : Matrix κ ι D} (h : F.IsSymbolBasis d K e A)
    {P : Matrix κ κ S}
    (hker : ∀ v, v ᵥ* F.symbolMatrix e d A = 0 → v ᵥ* P = 0)
    (hsec : P * F.symbolMatrix e d A = F.symbolMatrix e d A) : Module.Projective D K := by
  set a := F.symbolMatrix e d A with ha
  -- the homogeneous part of the splitting
  let P₀ : Matrix κ κ S := Matrix.of fun j => F.componentPi e (e j) (P j)
  have hhom : ∀ {p v}, v ∈ F.compPi e p → v ᵥ* P₀ = F.componentPi e p (v ᵥ* P) := fun hv =>
    F.componentPi_vecMul_eq_of_mem e e P hv
  have hker₀ : ∀ v, v ᵥ* a = 0 → v ᵥ* P₀ = 0 := by
    intro v hv
    obtain ⟨T, hT⟩ := F.exists_sum_componentPi e v
    rw [← hT, Matrix.sum_vecMul]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [hhom (F.componentPi_mem e p v), hker _ (by rw [← h.filtered.componentPi_vecMul, ← ha, hv,
      map_zero]), map_zero]
  have hsec₀ : P₀ * a = a := by
    refine funext fun j => ?_
    have hrow : a j = F.symbolPi d (e j) (A j) := rfl
    calc (P₀ * a) j = F.componentPi e (e j) (P j) ᵥ* a := rfl
      _ = F.componentPi d (e j) (P j ᵥ* a) := (h.filtered.componentPi_vecMul _ _).symm
      _ = F.componentPi d (e j) (a j) := by rw [show P j ᵥ* a = a j from congrFun hsec j]
      _ = a j := by
        rw [hrow, F.componentPi_eq_self (F.symbolPi_mem (F.mem_piecePi.2 (h.filtered j)))]
  have hidem : IsIdempotentElem P₀ := by
    refine funext fun j => ?_
    have h0 := hker₀ (P₀ j - Pi.single j 1) (by
      rw [Matrix.sub_vecMul, Matrix.single_one_vecMul, show P₀ j ᵥ* a = a j from congrFun hsec₀ j]
      exact sub_self _)
    rw [Matrix.sub_vecMul, Matrix.single_one_vecMul, sub_eq_zero] at h0
    exact h0
  -- lift it to an idempotent
  have hrange : P₀ ∈ (F.orderZeroSymbol e).range := by
    choose x hx hxv using fun j => F.exists_symbolPi (F.componentPi_mem e (e j) (P j))
    exact ⟨⟨Matrix.of x, fun j i => F.mem_piecePi.1 (hx j) i⟩, funext fun j => hxv j⟩
  obtain ⟨E, hE, hEP⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent (F.orderZeroSymbol e)
    (F.isNilpotent_of_mem_ker_orderZeroSymbol e) P₀ hrange hidem
  have hEf : F.IsFilteredMatrix e e (E : Matrix κ κ D) := E.2
  have hEE : (E : Matrix κ κ D) * (E : Matrix κ κ D) = E := congrArg Subtype.val hE
  have hEsymb : ∀ {p : ℤ} {y : κ → D}, y ∈ F.piecePi e p →
      F.symbolPi e p (y ᵥ* (E : Matrix κ κ D)) = F.symbolPi e p y ᵥ* P₀ := fun hy => by
    rw [hEf.symbolPi_vecMul hy, ← hEP, orderZeroSymbol_apply]
  let Q := LinearMap.range (E : Matrix κ κ D).vecMulLinear
  have hQ : Module.Projective D Q := Module.Projective.of_split Q.subtype
    (E : Matrix κ κ D).vecMulLinear.rangeRestrict (LinearMap.ext fun x => Subtype.ext (by
      obtain ⟨_, y, rfl⟩ := x
      show y ᵥ* (E : Matrix κ κ D) ᵥ* (E : Matrix κ κ D) = _
      rw [Matrix.vecMul_vecMul, hEE]
      rfl))
  let f : Q →ₗ[D] K := (A.vecMulLinear.codRestrict K h.vecMul_mem_submodule).comp Q.subtype
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx => Subtype.ext (by
    obtain ⟨x, y, rfl⟩ := x
    show y ᵥ* (E : Matrix κ κ D) = 0
    have hxA : y ᵥ* (E : Matrix κ κ D) ᵥ* A = 0 := congrArg Subtype.val hx
    have hfix : y ᵥ* (E : Matrix κ κ D) ᵥ* (E : Matrix κ κ D) = y ᵥ* (E : Matrix κ κ D) := by
      rw [Matrix.vecMul_vecMul, hEE]
    obtain ⟨p, hp⟩ := F.exists_mem_piecePi e (y ᵥ* (E : Matrix κ κ D))
    refine F.piecePi_induction e (P := fun _ x => x ᵥ* (E : Matrix κ κ D) = x → x ᵥ* A = 0 → x = 0)
      (fun _ _ _ => rfl) (fun p ih x hx hxE hxA => ?_) p _ hp hfix hxA
    refine ih x ((F.symbolPi_eq_zero hx).1 ?_) hxE hxA
    rw [← hxE, hEsymb hx]
    refine hker₀ _ ?_
    rw [← h.filtered.symbolPi_vecMul hx, hxA, F.symbolPi_zero])
  have hsurj : Function.Surjective f := fun x => by
    have key : ∀ (p : ℤ), ∀ x ∈ F.piecePi d p, x ∈ K →
        ∃ y : κ → D, y ᵥ* (E : Matrix κ κ D) ᵥ* A = x := by
      intro p x hx
      refine F.piecePi_induction d
        (P := fun _ x => x ∈ K → ∃ y : κ → D, y ᵥ* (E : Matrix κ κ D) ᵥ* A = x)
        (fun _ _ => ⟨0, by simp⟩) (fun p ih x hx hK => ?_) p x hx
      obtain ⟨y, hy, hyA⟩ := h.exists_vecMul_eq hx hK
      have hyE : y ᵥ* (E : Matrix κ κ D) ∈ F.piecePi e p := hEf.vecMul_mem hy
      have hs : F.symbolPi d p (y ᵥ* (E : Matrix κ κ D) ᵥ* A) = F.symbolPi d p x := by
        rw [h.filtered.symbolPi_vecMul hyE, hEsymb hy, Matrix.vecMul_vecMul, hsec₀,
          ← h.filtered.symbolPi_vecMul hy, hyA]
      obtain ⟨z, hz⟩ := ih (x - y ᵥ* (E : Matrix κ κ D) ᵥ* A)
        (F.sub_mem_piecePi_of_symbolPi_eq hx (h.filtered.vecMul_mem hyE) hs.symm)
        (K.sub_mem hK (h.vecMul_mem_submodule _))
      exact ⟨y + z, by rw [Matrix.add_vecMul, Matrix.add_vecMul, hz, add_sub_cancel]⟩
    have := Fintype.ofFinite ι
    obtain ⟨p, hp⟩ := F.exists_mem_piecePi d (x : ι → D)
    obtain ⟨y, hy⟩ := key p x hp x.2
    exact ⟨⟨_, y, rfl⟩, Subtype.ext hy⟩
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩)

end FilteredAlgebra.SymbolRing
