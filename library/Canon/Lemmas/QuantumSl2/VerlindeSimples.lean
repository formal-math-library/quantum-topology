/-
The simple objects of the Verlinde category of quantum `sl₂`.
-/
import Canon.Lemmas.QuantumSl2.TiltingWeylSeq
import Canon.QuantumSl2.WeylObject

/-!
# The simple objects of the Verlinde category

If `q ^ 2 = s ^ 4` is a primitive root of unity of order `ℓ ≥ 2`, then the simple objects of the
Verlinde category are labelled by the highest weights `0, …, ℓ - 2`.

* `QuantumSl2.VerlindeCat.simple_iff_existsUnique_weyl`
-/

open CategoryTheory

namespace QuantumSl2.VerlindeCat

variable {k : Type*} [Field k] {s : kˣ} {ℓ : ℕ}

/-- **The simple objects of the Verlinde category** are the objects isomorphic to one of
`V_0, …, V_{ℓ-2}`, and these are pairwise not isomorphic. -/
theorem simple_iff_existsUnique_weyl (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)
    (X : VerlindeCat s) : Simple X ↔ ∃! n : ℕ, n + 1 < ℓ ∧ ∃ h, Nonempty (X ≅ weyl s n h) := by
  have e : ∀ n h, n + 1 < ℓ → weyl s n h = weylSeq hℓ hs n := fun n h hn =>
    (weylSeq_eq hℓ hs (by omega) (isTilting_weyl_of_qInt_ne_zero h)).symm
  constructor
  · intro hX
    obtain ⟨n, hn, ⟨i⟩⟩ := exists_weylSeq_iso_of_simple hℓ hs X hX
    have h := qInt_sq_ne_zero_of_lt hℓ hs (n := n) (by omega)
    refine ⟨n, ⟨hn, h, ⟨i ≪≫ eqToIso (e n h hn).symm⟩⟩, ?_⟩
    rintro m ⟨hm, h, ⟨j⟩⟩
    exact eq_of_nonempty_weylSeq_iso hℓ hs m n hm hn ⟨eqToIso (e m h hm).symm ≪≫ j.symm ≪≫ i⟩
  · rintro ⟨n, ⟨hn, h, ⟨i⟩⟩, -⟩
    have := simple_weylSeq hℓ hs n hn
    exact Simple.of_iso (i ≪≫ eqToIso (e n h hn))

end QuantumSl2.VerlindeCat
