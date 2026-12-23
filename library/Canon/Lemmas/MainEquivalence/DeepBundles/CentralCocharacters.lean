import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Basic
import Canon.Lemmas.MainEquivalence.DeepBundles.LeviCentre

/-!
# Cocharacters that are central in a Levi subgroup

Let `M` be the centraliser of a cocharacter `l` of a maximal torus. A cocharacter that vanishes on
the roots of `M` is central in `M`.

## Main result

* `HopfAlgebra.CellDatum.isCentralPoint_torusPoint`
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra LanglandsSpectral

namespace SatakeTheory.Parabolic

/-- The points of a cocharacter are central in every subgroup of its centraliser. -/
theorem isCentralPoint_torusPoint_of_le {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] (φ : H →ₐc[k] AddMonoidAlgebra k X) {l ν : X →+ ℤ}
    (h : fixedIdeal (innerAction φ) ν ≤ fixedIdeal (innerAction φ) l) (R : Type u) [CommRing R]
    [Algebra k R] : IsCentralPoint (torusPoint (leviTorus φ l :
      H ⧸ fixedIdeal (innerAction φ) l →ₐ[k] _) (cocharacterPoint ν R)) := by
  intro B _ _ ψ t
  obtain ⟨t', ht⟩ := exists_subgroupPoints_eq (fixedIdeal (innerAction φ) ν)
    (g := subgroupPoints _ t) fun a ha ↦ subgroupPoints_vanish _ t (h ha)
  have e (m : X →+ ℤ) (χ : Multiplicative X →* B) : subgroupPoints _ (torusPoint (leviTorus φ m :
      H ⧸ fixedIdeal (innerAction φ) m →ₐ[k] _) χ) = torusPoint (φ : H →ₐ[k] _) χ := rfl
  have := congrArg (subgroupPoints _) (isCentralPoint_torusPoint φ ν R B ψ t').eq
  rw [pointsMap_torusPoint, map_mul, map_mul, ht, e] at this
  refine subgroupPoints_injective _ ?_
  rw [pointsMap_torusPoint, map_mul, map_mul, e]
  exact this

end SatakeTheory.Parabolic

open SatakeTheory.Parabolic

variable {k H Λ : Type u} {ι Y : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [AddCommGroup Y] [Finite ι] [Module.Free ℤ Λ] {D : CellDatum k H ι Λ Y} {l ν : Λ →+ ℤ}

/-- **A cocharacter that vanishes on the roots of a Levi subgroup is central in it.** -/
theorem HopfAlgebra.CellDatum.isCentralPoint_torusPoint (R : RootDecomposition D.torus D.P)
    (h : ∀ i, l (D.P.root i) = 0 → ν (D.P.root i) = 0) (A : Type u) [CommRing A] [Algebra k A] :
    IsCentralPoint (torusPoint (leviTorus D.torus l :
      H ⧸ fixedIdeal (innerAction D.torus) l →ₐ[k] _)
        (SatakeTheory.Parabolic.cocharacterPoint ν A)) := by
  refine isCentralPoint_torusPoint_of_le D.torus ((le_generatedIdeal_idealLie _).trans
    ((generatedIdeal_anti ?_).trans (eq_generatedIdeal_idealLie (k := k) _).ge)) A
  rw [toSubmodule_idealLie_fixed R l, toSubmodule_idealLie_fixed R ν]
  exact sup_le_sup le_rfl (Submodule.span_mono (Set.image_mono h))
