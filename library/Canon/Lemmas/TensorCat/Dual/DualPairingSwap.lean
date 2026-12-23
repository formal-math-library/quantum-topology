/-
A dual pairing of finite semisimple bimodule categories gives adjunctions in both directions.
-/
import Canon.Lemmas.TensorCat.Dual.AdjunctionSwap
import Canon.Lemmas.TensorCat.Dual.DualPairingAdjunction

/-!
# The adjunction of a dual pairing, turned around

A dual pairing between finite bimodule categories `M`, from `A` to `B`, and `N`, from `B` to
`A`, exhibits `N` as a left adjoint of `M` (`TensorCat.FinBimodCat.DualPairing.exists_adjunction`).
Among semisimple bimodule categories an adjunction can be turned around
(`TensorCat.FinBimodCat.Adjunction.exists_swap`), so `N` is then also a right adjoint of `M`.

* `TensorCat.FinBimodCat.DualPairing.nonempty_adjunction`: a dual pairing between `M` and `N`
  gives an adjunction `N ⊣ M`, when `B` is semisimple.
* `TensorCat.FinBimodCat.DualPairing.nonempty_adjunction_swap`: it gives an adjunction
  `M ⊣ N`, when `A`, `B`, `M`, `N`, the composites `N ⊠ M` and the composites of these with
  `N` and with `M` are semisimple.
-/

namespace TensorCat

open CategoryTheory

universe u

namespace FinBimodCat

variable {k : Type u} [Field k] {A B : FinTensorCat.{u, u, u + 1} k}
  {M : FinBimodCat k A B} {N : FinBimodCat k B A}

/-- A dual pairing between finite bimodule categories `M`, from `A` to `B`, and `N`, from `B`
to `A`, where `B` is semisimple, gives an adjunction `N ⊣ M` of 1-morphisms of the 3-category
of finite tensor categories. -/
theorem DualPairing.nonempty_adjunction (D : DualPairing M N) [IsSemisimple B.carrier] :
    Nonempty (Adjunction N M) := by
  obtain ⟨GF, ⟨cGF⟩⟩ := FinBimodCat.exists_composite N M
  obtain ⟨FG, ⟨cFG⟩⟩ := FinBimodCat.exists_composite M N
  obtain ⟨adj, -, -⟩ := D.exists_adjunction cGF cFG
  exact ⟨adj⟩

/-- A dual pairing between finite semisimple bimodule categories `M`, from `A` to `B`, and
`N`, from `B` to `A`, over semisimple finite tensor categories, gives an adjunction `M ⊣ N`
of 1-morphisms of the 3-category of finite tensor categories, provided that every composite
`GF` of `N` and `M` is semisimple and so is every composite of such a `GF` with `N` and of `M`
with such a `GF`: the adjunction `N ⊣ M` of the pairing is turned around. -/
theorem DualPairing.nonempty_adjunction_swap (D : DualPairing M N) [IsSemisimple A.carrier]
    [IsSemisimple B.carrier] [IsSemisimple M.carrier] [IsSemisimple N.carrier]
    (hGF : ∀ GF : FinBimodCat k B B, Nonempty (Composite N M GF) → IsSemisimple GF.carrier)
    (hX : ∀ (GF : FinBimodCat k B B) (X : FinBimodCat k B A), Nonempty (Composite N M GF) →
      Nonempty (Composite GF N X) → IsSemisimple X.carrier)
    (hY : ∀ (GF : FinBimodCat k B B) (X : FinBimodCat k A B), Nonempty (Composite N M GF) →
      Nonempty (Composite M GF X) → IsSemisimple X.carrier) :
    Nonempty (Adjunction M N) := by
  obtain ⟨adj⟩ := D.nonempty_adjunction
  have := hGF adj.GF ⟨adj.compGF⟩
  obtain ⟨adj', -, -⟩ := adj.exists_swap (fun X h => hX adj.GF X ⟨adj.compGF⟩ h)
    (fun X h => hY adj.GF X ⟨adj.compGF⟩ h)
  exact ⟨adj'⟩

end FinBimodCat

end TensorCat
