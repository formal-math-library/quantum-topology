import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.PositivePart.Basis
import Canon.Published3.Nichols.RootOfUnityType

/-!
# Braidings of finite Cartan type at a root of unity, with a longest word

A proof in the library works with one component of a braiding of finite Cartan type at a root of
unity, bundled with a longest word of the Weyl group
(`GarsideBaxter.FiniteGeneration.Pointed.PositiveDatum`).  This is the same as a braiding matrix of
official Cartan type `Published3.Nichols.IsCartanTypeAt` at a root of unity, together with a longest
word.  Only for a root of unity of order three the proof asks for more: the two ends of a double
bond of the Dynkin diagram have no further neighbour.

## Main results

In the namespace `Published3.Links.RootOfUnityType`:

* `isCartanTypeAt`: the braiding of a datum of the proof is of the official type.
* `exists_positiveDatum_equiv`: the two kinds of data correspond.
-/

open QuantumGroup GarsideBaxter.FiniteGeneration.Pointed Published3.Nichols

noncomputable section

namespace Published3.Links.RootOfUnityType

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

/-- The order of the root of unity of a datum. -/
theorem l_eq_orderOf (P : PositiveDatum k ι) : P.l = orderOf P.ζ :=
  (IsPrimitiveRoot.coe_units_iff.1 P.primitive).eq_orderOf

/-- The entries of the braiding of a datum, as units. -/
def entry (P : PositiveDatum k ι) (i j : ι) : kˣ :=
  Units.mk0 (P.q i j) (P.q_ne_zero i j)

/-- The braiding of a datum is of the official Cartan type at its root of unity. -/
theorem isCartanTypeAt (P : PositiveDatum k ι) : IsCartanTypeAt P.C P.ζ (entry P) where
  isFiniteType := P.finite
  one_lt_orderOf := l_eq_orderOf P ▸ P.one_lt
  odd_orderOf := l_eq_orderOf P ▸ P.odd
  coprime := l_eq_orderOf P ▸ P.coprime
  diag i := Units.ext ((P.diag i).trans (Units.val_pow_eq_pow_val _ _).symm)
  mul_swap i j := Units.ext ((P.edge i j).trans (Units.val_zpow_eq_zpow_val (entry P i i) _).symm)

/-- The two ends of a double bond of the Dynkin diagram have no further neighbour. -/
def HasIsolatedDoubleBonds (C : CartanDatum ι) : Prop :=
  ∀ i j, C.cartan i j = -2 → ∀ m, m ≠ i → m ≠ j → C.cartan i m = 0 ∧ C.cartan j m = 0

/-- A datum of the proof is a Cartan datum, a root of unity, a braiding matrix of the official
Cartan type and a longest word, where for the order three the double bonds are isolated. -/
def positiveDatumEquiv :
    PositiveDatum k ι ≃ {p : CartanDatum ι × kˣ × (ι → ι → kˣ) × List ι //
      IsCartanTypeAt p.1 p.2.1 p.2.2.1 ∧ (orderOf p.2.1 = 3 → HasIsolatedDoubleBonds p.1) ∧
        p.1.IsLongestWord p.2.2.2} where
  toFun P := ⟨(P.C, P.ζ, entry P, P.w), isCartanTypeAt P, l_eq_orderOf P ▸ P.isolated, P.longest⟩
  invFun p :=
    { C := p.1.1
      finite := p.2.1.isFiniteType
      l := orderOf p.1.2.1
      one_lt := p.2.1.one_lt_orderOf
      odd := p.2.1.odd_orderOf
      coprime := p.2.1.coprime
      ζ := p.1.2.1
      primitive := IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf _)
      isolated := p.2.2.1
      w := p.1.2.2.2
      longest := p.2.2.2
      q := fun i j => p.1.2.2.1 i j
      diag := fun i => by rw [p.2.1.diag, Units.val_pow_eq_pow_val]
      edge := fun i j => by rw [← Units.val_mul, p.2.1.mul_swap, Units.val_zpow_eq_zpow_val] }
  left_inv P := by
    have h := l_eq_orderOf P
    obtain ⟨C, hC, l, h1, ho, hc, ζ, hζ, h3, w, hw, q, hd, he⟩ := P
    obtain rfl : l = orderOf ζ := h
    rfl
  right_inv p := Subtype.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext
    (funext fun _ => funext fun _ => Units.ext rfl) rfl)))

/-- **The data correspond**: the data of the proof are the Cartan data, roots of unity, braiding
matrices and longest words for which the matrix is of the official Cartan type at the root of unity
and, if its order is three, the double bonds of the Dynkin diagram are isolated. -/
theorem exists_positiveDatum_equiv (k ι : Type*) [Field k] [Fintype ι] [DecidableEq ι] :
    ∃ e : PositiveDatum k ι ≃ {p : CartanDatum ι × kˣ × (ι → ι → kˣ) × List ι //
        IsCartanTypeAt p.1 p.2.1 p.2.2.1 ∧ (orderOf p.2.1 = 3 → HasIsolatedDoubleBonds p.1) ∧
          p.1.IsLongestWord p.2.2.2},
      ∀ P, (e P).1.1 = P.C ∧ (e P).1.2.1 = P.ζ ∧ (∀ i j, ((e P).1.2.2.1 i j : k) = P.q i j) ∧
        (e P).1.2.2.2 = P.w :=
  ⟨positiveDatumEquiv, fun _ => ⟨rfl, rfl, fun _ _ => rfl, rfl⟩⟩

end Published3.Links.RootOfUnityType
