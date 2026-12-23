/-
The weights of the transparent objects through the bicharacter.
-/
import Canon.ChainFactorization.RootOfUnityAssumption
import Canon.Lemmas.Checks.ChainFactorization.TwistValue
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The lattice `X^M` and the double braiding

For data `D` of a braiding the lattice `X^M` of the weights of the transparent objects consists of the
weights with trivial double braiding with every weight.  Let `q` have the order `ℓ` and let `q^B` be
trivial between `ℓ Λ` and `Λ`, as it is if the root of `q` has `ℓ`-th power one.  Then the lattice
contains `ℓ Λ`.  If it is `ℓ Λ` then the weights modulo `ℓ` embed by their double braidings in the
characters of the weights of `ℓ`-th power one, and as there are as many of these, every such
character is the double braiding with a weight.

## Main results

* `ShortProofs.mem_mugerLattice_iff_doubleBraiding`: `X^M` through double braidings.
* `ShortProofs.exists_doubleBraiding_eq`: the characters of `ℓ`-th power one are double braidings.
-/

open QuantumGroup ChainFactorization Checks.TwistValue

namespace ShortProofs

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- A root of `q` with trivial `ℓ`-th power has order `ℓ`. -/
theorem orderOf_qRoot_eq (hr : D.qRoot ^ orderOf q = 1) : orderOf D.qRoot = orderOf q := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hr) (orderOf_dvd_of_pow_eq_one ?_)
  calc q ^ orderOf D.qRoot = (D.qRoot ^ D.denom) ^ orderOf D.qRoot :=
        congrArg (fun z : ℂˣ => z ^ orderOf D.qRoot) D.qRoot_zpow.symm
    _ = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
          pow_orderOf_eq_one, one_zpow]

/-- The weights of the transparent objects are those with trivial double braiding with every
weight. -/
theorem mem_mugerLattice_iff_doubleBraiding (x : Λ) :
    x ∈ mugerLattice D ↔ ∀ y : Λ, D.bicharacter x y * D.bicharacter y x = 1 :=
  forall_congr' fun y => by
    rw [RibbonDatum.bicharacter, RibbonDatum.bicharacter, D.form_symm y x, ← zpow_add, ← two_mul,
      ← orderOf_dvd_iff_zpow_eq_one]

/-- For a root of `q` of `ℓ`-th power one, the weights of the transparent objects are the `x` with
`2 d B(x, y)` divisible by `ℓ` for every `y`. -/
theorem mem_mugerLattice_iff (hr : D.qRoot ^ orderOf q = 1) (x : Λ) :
    x ∈ mugerLattice D ↔ ∀ y : Λ, (orderOf q : ℤ) ∣ 2 * D.form x y := by
  rw [← orderOf_qRoot_eq hr]
  rfl

/-- If `q^B` is trivial between `ℓ Λ` and `Λ`, the multiples of `ℓ` are weights of transparent
objects. -/
theorem nsmul_mem_mugerLattice (hb : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (z : Λ) :
    orderOf q • z ∈ mugerLattice D :=
  (mem_mugerLattice_iff_doubleBraiding _).2 fun y => by
    have h := hb z y
    rw [h, one_mul, ← h, RibbonDatum.bicharacter, RibbonDatum.bicharacter, D.form_symm]

/-- If `q^B` is trivial between `ℓ Λ` and `Λ` and all weights of transparent objects are multiples of
`ℓ`, then every character of the weights with trivial `ℓ`-th power is a double braiding. -/
theorem exists_doubleBraiding_eq (hr : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hX : ∀ x ∈ mugerLattice D, ∃ z : Λ, x = orderOf q • z) (hq : orderOf q ≠ 0)
    {c : Multiplicative Λ →* ℂˣ} (hc : ∀ x, c x ^ orderOf q = 1) :
    ∃ y : Λ, ∀ x, D.bicharacter x y * D.bicharacter y x = c (.ofAdd x) := by
  have : NeZero (orderOf q) := ⟨hq⟩
  have hb := isBraidingForm_bicharacter D
  let χ (y : Λ) : Λ →+ Additive ℂˣ := AddMonoidHom.mk'
    (fun x => .ofMul (D.bicharacter x y * D.bicharacter y x)) fun x x' => by
      rw [hb.add_left, hb.add_right, mul_mul_mul_comm, ofMul_mul]
  have hχ (y x : Λ) : orderOf q • χ y x = 0 := by
    rw [← map_nsmul]
    exact congrArg Additive.ofMul
      ((mem_mugerLattice_iff_doubleBraiding _).1 (nsmul_mem_mugerLattice hr x) y)
  let ψ (m : ModN Λ (orderOf q)) : ModN Λ (orderOf q) →+ Additive ℂˣ :=
    ModN.liftEquiv.symm ⟨χ m.out, hχ _⟩
  have hinj : Function.Injective ψ := fun m m' h => by
    have h1 : χ m.out = χ m'.out := congrArg Subtype.val (ModN.liftEquiv.symm.injective h)
    obtain ⟨z, hz⟩ := hX (m.out - m'.out) <| (mem_mugerLattice_iff_doubleBraiding _).2 fun y => by
      have h2 : D.bicharacter y m.out * D.bicharacter m.out y =
          D.bicharacter y m'.out * D.bicharacter m'.out y :=
        congrArg Additive.toMul (DFunLike.congr_fun h1 y)
      rw [hb.sub_left, hb.sub_right, mul_mul_mul_comm, mul_comm (D.bicharacter m.out y), h2,
        ← mul_inv, mul_comm (D.bicharacter y m'.out), mul_inv_cancel]
    rw [← m.out_eq, ← m'.out_eq]
    exact (Submodule.Quotient.eq _).2 ⟨z, by rw [hz]; simp⟩
  have hcard : Nat.card (ModN Λ (orderOf q) →+ Additive ℂˣ) = Nat.card (ModN Λ (orderOf q)) :=
    (Nat.card_congr AddMonoidHom.toMultiplicativeLeft).trans
      (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative (ModN Λ (orderOf q))) ℂ)
  have hfin : Finite (ModN Λ (orderOf q) →+ Additive ℂˣ) :=
    Nat.finite_of_card_ne_zero (hcard ▸ Nat.card_pos.ne')
  have hsurj : Function.Surjective ψ :=
    ((Nat.bijective_iff_injective_and_card ψ).2 ⟨hinj, hcard.symm⟩).2
  obtain ⟨m, hm⟩ := hsurj (ModN.liftEquiv.symm ⟨MonoidHom.toAdditiveRight c, fun x =>
    congrArg Additive.ofMul (hc _)⟩)
  exact ⟨m.out, fun x => congrArg Additive.toMul (DFunLike.congr_fun (congrArg Subtype.val
    (ModN.liftEquiv.symm.injective hm)) x)⟩

end ShortProofs
