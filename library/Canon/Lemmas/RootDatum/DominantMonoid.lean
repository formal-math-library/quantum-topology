/-
The monoid cut out by finitely many integral forms is finitely generated.
-/
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.WellQuasiOrder

/-!
# Gordan's lemma for a cone in a lattice

The points of a lattice on which finitely many integral forms are non-negative form a finitely
generated monoid, the case that matters being the dominant characters of a torus.

## Main results

* `RootDatum.dominantMonoid`: the monoid.
* `RootDatum.fg_dominantMonoid`: it is finitely generated.
-/

noncomputable section

namespace RootDatum

variable {X : Type*} [AddCommGroup X] {I : Type*}

/-- The monoid of points on which all the forms `c i` are non-negative. -/
def dominantMonoid (c : I → Module.Dual ℤ X) : AddSubmonoid X where
  carrier := {x | ∀ i, 0 ≤ c i x}
  add_mem' hx hy i := by rw [map_add]; exact add_nonneg (hx i) (hy i)
  zero_mem' i := by rw [map_zero]

/-- Membership in the monoid. -/
theorem mem_dominantMonoid {c : I → Module.Dual ℤ X} {x : X} :
    x ∈ dominantMonoid c ↔ ∀ i, 0 ≤ c i x :=
  Iff.rfl

/-- Gordan's lemma. -/
theorem fg_dominantMonoid [Module.Free ℤ X] [Module.Finite ℤ X] [Finite I]
    (c : I → Module.Dual ℤ X) : (dominantMonoid c).FG := by
  have := Fintype.ofFinite I
  let J := Module.Free.ChooseBasisIndex ℤ X
  let B : Module.Basis J ℤ X := Module.Free.chooseBasis ℤ X
  let h : ((J ⊕ J) ⊕ I → ℕ) →+ X := AddMonoidHom.mk'
    (fun p => ∑ j, ((p (.inl (.inl j)) : ℤ) - p (.inl (.inr j))) • B j) fun p q => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; push_cast; module
  let f : ((J ⊕ J) ⊕ I → ℕ) →+ I → ℤ :=
    (AddMonoidHom.pi fun i => (c i).toAddMonoidHom).comp h
  let g : ((J ⊕ J) ⊕ I → ℕ) →+ I → ℤ :=
    AddMonoidHom.mk' (fun p i => (p (.inr i) : ℤ)) fun p q => funext fun i => by simp
  have heq : dominantMonoid c = (AddMonoidHom.eqLocusM f g).map h := by
    ext x
    rw [mem_dominantMonoid, AddSubmonoid.mem_map]
    constructor
    · intro hx
      let p : (J ⊕ J) ⊕ I → ℕ := Sum.elim
        (Sum.elim (fun j => (B.repr x j).toNat) fun j => (-(B.repr x j)).toNat)
        fun i => (c i x).toNat
      have hp : h p = x := by
        refine Eq.trans ?_ (B.sum_repr x)
        exact Finset.sum_congr rfl fun j _ => by
          simp only [p, Sum.elim_inl, Sum.elim_inr, Int.toNat_sub_toNat_neg]
      refine ⟨p, funext fun i => ?_, hp⟩
      change c i (h p) = ((c i x).toNat : ℤ)
      rw [hp, Int.toNat_of_nonneg (hx i)]
    · rintro ⟨p, hp, rfl⟩ i
      have hi : c i (h p) = (p (.inr i) : ℤ) := congrFun hp i
      rw [hi]
      exact Int.natCast_nonneg _
  rw [heq]
  exact (AddSubmonoid.fg_eqLocusM f g).map h

end RootDatum
