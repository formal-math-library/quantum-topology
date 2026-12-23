/-
Simple Cartan data with lacing number one.
-/
import Canon.Lemmas.RootSystem.HighestRoot
import Canon.QuantumInvariant.WeightForm

/-!
# Simple Cartan data with lacing number one

In a simple Cartan datum some symmetrizer is `1`, so the lacing number is the greatest
symmetrizer.  If the lacing number is `1`, all symmetrizers are `1`
(`IsSimple.d_eq_one_of_lacingNumber_eq_one`), all roots have the square length `2`
(`IsSimple.rootNorm_eq_two_of_lacingNumber_eq_one`), every root is short, the highest short
root is the highest root (`IsSimple.highestShortRoot_eq_highestRoot`), and the Coxeter number
is the dual Coxeter number (`IsSimple.dualCoxeterNumber_eq_coxeterNumber`).
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The lacing number of a simple Cartan datum is its greatest symmetrizer. -/
theorem IsSimple.lacingNumber_eq_d (hC : C.IsSimple) {i₀ : I} (hmax : ∀ i, C.d i ≤ C.d i₀) :
    C.lacingNumber = C.d i₀ := by
  obtain ⟨-, hind, j₀, hj₀⟩ := hC
  have hmin : ∀ i, C.d j₀ ≤ C.d i := fun i => hj₀ ▸ C.d_pos i
  rw [lacingNumber, if_pos hind, C.sSup_div_sInf_rootNorm_roots hmax hmin, hj₀, Nat.div_one]

/-- In a simple Cartan datum with lacing number `1` all symmetrizers are `1`. -/
theorem IsSimple.d_eq_one_of_lacingNumber_eq_one (hC : C.IsSimple) (h : C.lacingNumber = 1)
    (i : I) : C.d i = 1 := by
  have : Nonempty I := hC.2.1.1
  obtain ⟨i₀, hmax⟩ := Finite.exists_max C.d
  have h1 : C.d i₀ = 1 := (hC.lacingNumber_eq_d C hmax).symm.trans h
  exact le_antisymm (h1 ▸ hmax i) (C.d_pos i)

/-- In a simple Cartan datum with lacing number `1` all roots have the square length `2`. -/
theorem IsSimple.rootNorm_eq_two_of_lacingNumber_eq_one (hC : C.IsSimple)
    (h : C.lacingNumber = 1) {β : I → ℤ} (hβ : β ∈ C.roots) : C.rootNorm β = 2 := by
  obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
  rw [hi, hC.d_eq_one_of_lacingNumber_eq_one C h i]
  rfl

/-- In a simple Cartan datum with lacing number `1` the highest short root is the highest
root. -/
theorem IsSimple.highestShortRoot_eq_highestRoot (hC : C.IsSimple) (h : C.lacingNumber = 1) :
    C.highestShortRoot = C.highestRoot :=
  C.highestShortRoot_eq_highestRoot fun β hβ γ hγ => by
    rw [hC.rootNorm_eq_two_of_lacingNumber_eq_one C h hβ,
      hC.rootNorm_eq_two_of_lacingNumber_eq_one C h hγ]

/-- In a simple Cartan datum with lacing number `1` the highest short root is the highest root,
and the Coxeter number is the dual Coxeter number. -/
theorem IsSimple.dualCoxeterNumber_eq_coxeterNumber (hC : C.IsSimple)
    (h : C.lacingNumber = 1) : C.dualCoxeterNumber = C.coxeterNumber := by
  rw [dualCoxeterNumber, coxeterNumber, hC.highestShortRoot_eq_highestRoot C h]

end CartanDatum

end QuantumGroup
