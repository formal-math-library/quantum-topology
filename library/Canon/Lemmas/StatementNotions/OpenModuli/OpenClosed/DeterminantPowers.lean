/-
Determinant lines as lines of maps between exterior powers of cohomology.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.DetValues

/-!
# Determinant lines and the cohomology of surfaces

The sections of the determinant lines over a family of surfaces `Σ` with `O` outgoing open
boundaries are the maps from the determinant of `H¹(Σ)` to that of `H⁰(Σ) ⊕ ℤ^O`, with coefficients
in `K`.

## Main result

* `StatementNotions.OpenModuli.exists_determinantEquiv`
-/

open AlgebraicTopology CategoryTheory ChainFactorization Function Module Opposite Set
open scoped TensorProduct

universe u

namespace StatementNotions.OpenModuli

variable {L : Type u} {α β : OpenClosedBoundary L}

/-- The integral cohomology of the surfaces in a family. -/
abbrev ModuliSimplex.cohomology (X : ModuliSimplex α β) (i : ℕ) : Type :=
  relativeCohomology ℤ (ExtendedSimplex X.1 × X.2.carrier) ℤ ∅ i

/-- The pullback of integral cohomology along a map of families of surfaces. -/
noncomputable abbrev ModuliSimplex.pullback {X Y : ModuliSimplex α β} (f : X ⟶ Y) (i : ℕ) :
    Y.cohomology i →ₗ[ℤ] X.cohomology i :=
  relativeCohomology.map ℤ ℤ i (ModuliSimplex.total f) (mapsTo_empty _ ∅)

/-- **The fibres of the local system** over surfaces `Σ` with the Betti numbers `m` and `n` and `O`
outgoing open boundaries: in degree `χ(Σ) - O` they are the lines
`det (H⁰(Σ) ⊕ K^O) ⊗ (det H¹(Σ))⁻¹`, whose elements are maps between top exterior powers.  Maps of
families of surfaces act by pullback of cohomology. -/
theorem exists_determinantEquiv (K : Type u) [CommRing K] (m n : ℕ) :
    ∃ Θ : ∀ X : ModuliSimplex α β,
        finrank ℤ (X.cohomology 0) = m ∧ finrank ℤ (X.cohomology 1) = n →
          ((detSystem K 1 α β).obj (op X) (m - n - β.numOpen) ≃ₗ[K] (⋀[ℤ]^n (X.cohomology 1) →ₗ[ℤ]
            K ⊗[ℤ] ⋀[ℤ]^(m + β.numOpen) (X.cohomology 0 × (Fin β.numOpen → ℤ)))),
      ∀ {X Y : ModuliSimplex α β} (f : X ⟶ Y) (hX) (hY) s w,
        Θ X hX ((detSystem K 1 α β).map f.op _ s)
            (exteriorPower.map n (ModuliSimplex.pullback f 1) w) =
          (exteriorPower.map (m + β.numOpen)
            ((ModuliSimplex.pullback f 0).prodMap .id)).baseChange K (Θ Y hY s w) := by
  refine (OpenClosedFamily.exists_outgoingEquiv α β).elim fun o ho => ?_
  have hB (X : ModuliSimplex α β)
      (h : finrank ℤ (X.cohomology 0) = m ∧ finrank ℤ (X.cohomology 1) = n) :
      Nonempty (Basis (Fin m) ℤ (X.cohomology 0)) ∧
        Nonempty (Basis (Fin n) ℤ (X.cohomology 1)) := by
    obtain ⟨k, l, ⟨b⟩, ⟨c⟩⟩ := X.2.nonempty_res_empty.elim OpenModuli.exists_bases
    rw [finrank_eq_card_basis b, finrank_eq_card_basis c, Fintype.card_fin, Fintype.card_fin] at h
    exact ⟨⟨b.reindex (finCongr h.1)⟩, ⟨c.reindex (finCongr h.2)⟩⟩
  let B (X : ModuliSimplex α β) (b : Basis (Fin m) ℤ (X.cohomology 0)) :=
    (b.prod (Basis.ofEquivFun (o X.2))).reindex finSumFinEquiv
  choose Φ hΦ using fun (X : ModuliSimplex α β) h =>
    exists_isExterior (K := K) ((LinearEquiv.refl ℤ (X.cohomology 0)).prodCongr (o X.2))
      (B X (hB X h).1.some) (hB X h).2.some
  refine ⟨fun X h => (ModuliSimplex.valueEquiv (by
    rw [one_mul, OpenClosedFamily.degree, h.1, h.2])).trans (Φ X h), fun {X Y} f hX hY s w => ?_⟩
  have hf := ModuliSimplex.isLineIso_total f
  exact (hΦ Y hY).map (hΦ X hX) (B Y (hB Y hY).1.some) (hB Y hY).2.some
    ((LinearEquiv.ofBijective _ (hf.1 0 two_pos)).prodCongr (LinearEquiv.ofBijective _ hf.2))
    (LinearEquiv.ofBijective _ (hf.1 1 one_lt_two)) _ (fun v => Prod.ext rfl
      (ho _ (ModuliSimplex.mapsTo_total f) (ModuliSimplex.exists_total_outgoingMap f) v.2).symm)
    (ModuliSimplex.valueEquiv (by rw [one_mul, OpenClosedFamily.degree, hY.1, hY.2]) s) w

end StatementNotions.OpenModuli
