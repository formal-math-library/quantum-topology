import Canon.Lemmas.Soergel.Symmetrizer.GrowthRule
import Canon.Published3.Soergel.Parity

/-!
# Parity complexes with free homology

The growth of the symmetrizers is followed through complexes whose triply graded homology is free
of finite rank and lies in homological degrees of one parity.

## Main results

* `Published3.Links.isFreeOfParity_iff_isParityComplex`
-/

namespace Published3.Links

open _root_.Soergel

/-- **The homology of a complex is free of parity `p` exactly if the complex is parity**, with the
parity of `p`, and its homology is free of finite rank in every degree. -/
theorem isFreeOfParity_iff_isParityComplex {k : Type} [CommRing k] {n : ℕ}
    {M : BimoduleComplex k n} {p : ℤ} :
    HHH.IsFreeOfParity M p ↔ IsParityComplex M p ∧
      ∀ a j b : ℤ, Module.Free k (HHH M a j b) ∧ Module.Finite k (HHH M a j b) := by
  have h : ∀ b : ℤ, Odd (b + p) ↔ (b : ZMod 2) ≠ p := fun b => by
    rw [ne_eq, ZMod.intCast_eq_intCast_iff_dvd_sub, ← Int.not_even_iff_odd, Int.even_add,
      ← Int.even_sub, even_iff_two_dvd, ← neg_sub, dvd_neg]
    rfl
  simp only [HHH.IsFreeOfParity, IsParityComplex, h]
  exact ⟨fun h => ⟨fun a j b => (h a j b).2.2, fun a j b => ⟨(h a j b).1, (h a j b).2.1⟩⟩,
    fun h a j b => ⟨(h.2 a j b).1, (h.2 a j b).2, h.1 a j b⟩⟩

end Published3.Links
