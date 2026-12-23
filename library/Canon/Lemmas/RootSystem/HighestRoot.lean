/-
The highest root and the lacing number.
-/
import Canon.Lemmas.RootSystem.RootNorm
import Canon.RootSystem.Highest

/-!
# The highest root and the lacing number
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*}

/-- The greatest element of a set of root lattice elements, if there is one, is the value of
`greatestRoot`. -/
theorem greatestRoot_eq_of_isGreatest {S : Set (I → ℤ)} {θ : I → ℤ} (h : IsGreatest S θ) :
    greatestRoot S = θ := by
  classical
  exact dite_choose_eq_of_isGreatest h

/-- If a set of root lattice elements has no greatest element, the value of `greatestRoot` is
`0`. -/
theorem greatestRoot_eq_zero {S : Set (I → ℤ)} (h : ¬ ∃ θ, IsGreatest S θ) :
    greatestRoot S = 0 := by
  rw [greatestRoot, dif_neg]
  rintro ⟨θ, h1, h2⟩
  exact h ⟨θ, h1, fun β hβ => h2 β hβ⟩

/-- If a set of root lattice elements has a greatest element, `greatestRoot` is that element. -/
theorem isGreatest_greatestRoot {S : Set (I → ℤ)} (h : ∃ θ, IsGreatest S θ) :
    IsGreatest S (greatestRoot S) := by
  obtain ⟨θ, hθ⟩ := h
  rw [greatestRoot_eq_of_isGreatest hθ]
  exact hθ

variable [Fintype I] (C : CartanDatum I)

/-- The highest root is the greatest root, if there is one. -/
theorem highestRoot_eq_of_isGreatest {θ : I → ℤ} (h : IsGreatest C.roots θ) :
    C.highestRoot = θ :=
  greatestRoot_eq_of_isGreatest h

/-- If all roots have the same square length, every root is short. -/
theorem shortRoots_eq_roots (h : ∀ β ∈ C.roots, ∀ γ ∈ C.roots, C.rootNorm β = C.rootNorm γ) :
    C.shortRoots = C.roots :=
  Set.ext fun β => ⟨fun hβ => hβ.1, fun hβ => ⟨hβ, fun γ hγ => (h β hβ γ hγ).le⟩⟩

/-- If all roots have the same square length, the highest short root is the highest root. -/
theorem highestShortRoot_eq_highestRoot
    (h : ∀ β ∈ C.roots, ∀ γ ∈ C.roots, C.rootNorm β = C.rootNorm γ) :
    C.highestShortRoot = C.highestRoot := by
  rw [highestShortRoot, C.shortRoots_eq_roots h, highestRoot]

/-! ### The lacing number -/

section Lacing

variable {C}

/-- The lacing number of an indecomposable Cartan datum is the integer part of the quotient of
the greatest by the least square length of a root. -/
theorem IsIndecomposable.lacingNumber_eq (hC : C.IsIndecomposable) :
    C.lacingNumber = (sSup (C.rootNorm '' C.roots) / sInf (C.rootNorm '' C.roots)).toNat :=
  if_pos hC

/-- The lacing number of an indecomposable Cartan datum can be read off any positive family `D`
with `D i * a i j = D j * a j i`: it is the integer part of the quotient of the greatest member
`D i₀` by the least member `D j₀`. -/
theorem IsIndecomposable.lacingNumber_eq_div_of_symmetrizer (hC : C.IsIndecomposable)
    (D : I → ℕ) (hD0 : ∀ i, 0 < D i)
    (hD : ∀ i j, (D i : ℤ) * C.cartan i j = D j * C.cartan j i) {i₀ j₀ : I}
    (hmax : ∀ i, D i ≤ D i₀) (hmin : ∀ i, D j₀ ≤ D i) : C.lacingNumber = D i₀ / D j₀ := by
  rw [hC.lacingNumber_eq, hC.sSup_div_sInf_rootNorm_roots D hD0 hD hmax hmin]

end Lacing

end CartanDatum

end QuantumGroup
