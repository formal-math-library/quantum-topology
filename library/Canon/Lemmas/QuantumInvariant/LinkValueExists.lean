/-
Every framed link with dominant colours has exactly one value of the quantum invariant.
-/
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.HighestWeightSumExists
import Canon.Lemmas.QuantumInvariant.WordTrace
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# Existence of the quantum invariant of a coloured framed link

For a Cartan datum of finite type and a unit `s` that is not a root of unity, every framed link
in the 3-sphere whose components carry dominant weights has a value of the quantum invariant in
the sense of `QuantumInvariant.IsLinkValue`: the link is the framed closure of a braid word
(`Knot.IntFramedLink.exists_isFramedClosure`), a sum of highest weight modules contains the
modules of the colours (`QuantumInvariant.exists_isHighestWeightSum_of_isDominant`), and the Weyl
group has a longest element.  With `QuantumInvariant.IsLinkValue.unique` the value is unique.
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ)

/-- **The quantum invariant exists.**  For a Cartan datum of finite type and a unit `s` that is
not a root of unity, every framed link in the 3-sphere whose components are coloured by dominant
weights has a value of the quantum invariant. -/
theorem exists_isLinkValue (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (wt : Fin m → I → ℤ) (hwt : ∀ c, C.IsDominant (wt c)) : ∃ x : K, IsLinkValue C s L wt x := by
  classical
  obtain ⟨n, w, e, hfc⟩ := L.exists_isFramedClosure
  obtain ⟨N, ρ, col, hρ, hcol⟩ :=
    exists_isHighestWeightSum_of_isDominant C s hC (pow_index_pow_ne_one C s hC hs) wt hwt
  obtain ⟨w₀, hw₀⟩ := (CartanDatum.exists_isLongestWord_iff C).2 hC
  exact ⟨_, hs, n, w, e, hfc, N, ρ, col, hρ, hcol, w₀, hw₀, rfl⟩

/-- **The quantum invariant is well defined.**  For a Cartan datum of finite type and a unit
`s` that is not a root of unity, a framed link in the 3-sphere whose components are coloured by
dominant weights has exactly one value of the quantum invariant. -/
theorem existsUnique_isLinkValue (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (wt : Fin m → I → ℤ) (hwt : ∀ c, C.IsDominant (wt c)) : ∃! x : K, IsLinkValue C s L wt x := by
  obtain ⟨x, hx⟩ := exists_isLinkValue C s hC hs L wt hwt
  exact ⟨x, hx, fun y hy => IsLinkValue.unique hy hx⟩

end QuantumInvariant
