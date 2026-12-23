/-
Every knot has a value of the quantum invariant of a dominant weight.
-/
import Canon.Lemmas.QuantumInvariant.KnotValueUnique
import Canon.Lemmas.QuantumInvariant.HighestWeightSumExists

/-!
# Existence of the values of the quantum invariant of a knot

For a Cartan datum of finite type, a dominant weight and a unit `s` of a field that is not a root
of unity, every knot in `ℝ³` has a value of the quantum invariant
`QuantumInvariant.IsKnotValue`: the irreducible module of the highest weight has finite
dimension, the Weyl group has a longest element, and by Alexander's theorem the knot is isotopic
to a closed braid, on whose word the state sum of the module is a value.
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)

/-- **Existence of values.** For a Cartan datum of finite type, a dominant weight and a unit
that is not a root of unity, every knot has a value of the quantum invariant. -/
theorem IsKnotValue.exists_of_isDominant (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s)
    {wt : I → ℤ} (hwt : C.IsDominant wt)
    (κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : ∃ x : K, IsKnotValue C s wt κ x := by
  have hq := pow_index_pow_ne_one C s hC hs
  obtain ⟨N, ρ, col, hρ, hcol⟩ :=
    exists_isHighestWeightSum_of_isDominant C s hC hq (fun _ : Fin 1 => wt) fun _ => hwt
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  obtain ⟨κ₁, h01, hbr⟩ := κ.exists_isotopic_braided
  obtain ⟨n, β, w, L₀, -, ⟨f, hf⟩, hiso⟩ := Braid.IsBraided.exists_isClosure hbr
  exact ⟨_, ⟨κ.toSphere, fun c => ReshetikhinTuraev.linkingMatrix w
      (ReshetikhinTuraev.Component.mk w (f c)) (ReshetikhinTuraev.Component.mk w (f c))⟩, _,
    Knot.Link.IsotopicB.refl _,
    ⟨hs, n, w, fun c => ReshetikhinTuraev.Component.mk w (f c),
      ⟨f, L₀, hf, ((hiso.trans h01.symm).toSphere).symm, fun _ => rfl, fun _ => rfl⟩, N, ρ, col,
      hρ, hcol, w₀, hw₀, rfl⟩, rfl⟩

end QuantumInvariant
