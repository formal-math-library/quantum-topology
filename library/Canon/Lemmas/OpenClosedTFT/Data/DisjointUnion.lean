/-
The disjoint union of surface data and the pieces which two data share in a gluing.
-/
import Canon.Lemmas.OpenClosedTFT.Data.Euler
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Disjoint unions of surface data

The numbers of the components of a disjoint union are those of the summands.  When a surface with
pieces `A ⊕ B` is glued to one with pieces `B ⊕ C` along `B`, the pieces paired are exchanged by
`OpenClosedTFT.SurfaceDatum.middleSwap`, whose fixed points are the outer pieces
`Sum.map Sum.inl Sum.inr`.

## Main definitions and results

* `OpenClosedTFT.SurfaceDatum.middleSwap`.
* `OpenClosedTFT.SurfaceDatum.eulerChar_disjointUnion_inl`,
  `OpenClosedTFT.SurfaceDatum.eulerChar_disjointUnion_inr`.
-/

open Set Equiv Function

universe u v w

namespace OpenClosedTFT.SurfaceDatum

section MiddleSwap

variable {A B C : Type*}

/-- The exchange of the two copies of the middle summand. -/
def middleSwap (A B C : Type*) : Perm ((A ⊕ B) ⊕ (B ⊕ C)) where
  toFun := Sum.elim (Sum.elim (fun a => .inl (.inl a)) fun b => .inr (.inl b))
    (Sum.elim (fun b => .inl (.inr b)) fun c => .inr (.inr c))
  invFun := Sum.elim (Sum.elim (fun a => .inl (.inl a)) fun b => .inr (.inl b))
    (Sum.elim (fun b => .inl (.inr b)) fun c => .inr (.inr c))
  left_inv := by rintro ((_ | _) | (_ | _)) <;> rfl
  right_inv := by rintro ((_ | _) | (_ | _)) <;> rfl

/-- The exchange of the middle summands is an involution. -/
theorem involutive_middleSwap : Involutive (middleSwap A B C) :=
  (middleSwap A B C).left_inv

/-- The fixed points of the exchange are the outer summands. -/
theorem middleSwap_eq_self_iff (x : (A ⊕ B) ⊕ (B ⊕ C)) :
    middleSwap A B C x = x ↔ x ∈ range (Sum.map Sum.inl Sum.inr : A ⊕ C → _) := by
  rcases x with (a | b) | (b | c) <;> simp [middleSwap]

end MiddleSwap

variable {γ γ' : Type u} {α α' : Type v}

/-- The cycles of a permutation in the image of an injection which intertwines it with another
correspond. -/
theorem cycleCount_image {β δ : Type*} [Finite β] [Finite δ] {σ : Perm β} {τ : Perm δ} {f : β → δ}
    (hf : Injective f) (h : ∀ x, τ (f x) = f (σ x)) (S : Set β) :
    cycleCount τ (f '' S) = cycleCount σ S := by
  have hn : ∀ (n : ℕ) x, (τ ^ n) (f x) = f ((σ ^ n) x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro x; rw [pow_succ, Perm.mul_apply, pow_succ, Perm.mul_apply, h, ih]
  let g : Quotient (Perm.SameCycle.setoid σ) → Quotient (Perm.SameCycle.setoid τ) :=
    Quotient.map f fun x y hxy => by
      obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hxy
      exact ⟨n, by rw [zpow_natCast, hn]⟩
  have hg : Injective g := by
    intro p q
    induction p using Quotient.inductionOn with
    | _ x =>
      induction q using Quotient.inductionOn with
      | _ y =>
        intro hxy
        have hxy' : τ.SameCycle (f x) (f y) := Quotient.exact (by simpa [g] using hxy)
        obtain ⟨k, hk⟩ := hxy'.exists_nat_pow_eq
        exact Quotient.sound ⟨k, hf (by rw [zpow_natCast, ← hn, hk])⟩
  rw [cycleCount, cycleCount, ← ncard_image_of_injective _ hg, image_image, image_image]
  rfl

section DisjointUnion

variable [Finite α] [Finite α'] (d : SurfaceDatum.{u, v, w} γ α) (e : SurfaceDatum.{u, v, w} γ' α')

/-- A component of the first summand keeps its Euler characteristic. -/
theorem eulerChar_disjointUnion_inl (p : d.Comp) :
    (d.disjointUnion e).eulerChar (Sum.inl p) = d.eulerChar p := by
  have hc : Sum.map d.circ e.circ ⁻¹' {Sum.inl p} = Sum.inl '' (d.circ ⁻¹' {p}) := by
    ext (x | x) <;> simp
  have hi : Sum.map d.intv e.intv ⁻¹' {Sum.inl p} = Sum.inl '' (d.intv ⁻¹' {p}) := by
    ext (x | x) <;> simp
  change (2 : ℤ) - 2 * (d.genus p : ℤ) - ((Sum.map d.circ e.circ ⁻¹' {Sum.inl p}).ncard +
    d.windows p + cycleCount (Perm.sumCongr d.succ e.succ)
      (Sum.map d.intv e.intv ⁻¹' {Sum.inl p}) : ℕ) = _
  rw [hc, hi, ncard_image_of_injective _ Sum.inl_injective,
    cycleCount_image Sum.inl_injective (σ := d.succ) fun _ => rfl]
  rfl

/-- A component of the second summand keeps its Euler characteristic. -/
theorem eulerChar_disjointUnion_inr (p : e.Comp) :
    (d.disjointUnion e).eulerChar (Sum.inr p) = e.eulerChar p := by
  have hc : Sum.map d.circ e.circ ⁻¹' {Sum.inr p} = Sum.inr '' (e.circ ⁻¹' {p}) := by
    ext (x | x) <;> simp
  have hi : Sum.map d.intv e.intv ⁻¹' {Sum.inr p} = Sum.inr '' (e.intv ⁻¹' {p}) := by
    ext (x | x) <;> simp
  change (2 : ℤ) - 2 * (e.genus p : ℤ) - ((Sum.map d.circ e.circ ⁻¹' {Sum.inr p}).ncard +
    e.windows p + cycleCount (Perm.sumCongr d.succ e.succ)
      (Sum.map d.intv e.intv ⁻¹' {Sum.inr p}) : ℕ) = _
  rw [hc, hi, ncard_image_of_injective _ Sum.inr_injective,
    cycleCount_image Sum.inr_injective (σ := e.succ) fun _ => rfl]
  rfl

end DisjointUnion

end OpenClosedTFT.SurfaceDatum
