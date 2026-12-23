import Canon.Bridge.Proofs.QuantumGroup.LevelAlcove

/-!
# The highest root of a Cartan datum

A highest root of the proofs is a positive root above every positive root, with finitely supported
coefficients. The official highest root is the greatest root, or `0` if there is none. For a datum
of finite type, read in the proofs through `CartanDatum.toOther`, the two agree.

## Main results

* `Published3.Links.HighestRoot.isHighestRoot_iff_isGreatest`: the highest root is the greatest one.
* `Published3.Links.HighestRoot.isHighestRoot_iff`: it is `CartanDatum.highestRoot`.
-/

open QuantumGroup

namespace Published3.Links.HighestRoot

variable {I : Type*} [Fintype I] {C : CartanDatum I} {θ : I →₀ ℤ}

/-- For a datum of finite type, a root is highest in the proofs exactly when it is the greatest root
in the order by coefficients. -/
theorem isHighestRoot_iff_isGreatest (hC : C.IsFiniteType) :
    C.toOther.IsHighestRoot θ ↔ IsGreatest C.roots ⇑θ := by
  simp only [Canon.CartanDatum.IsHighestRoot, C.mem_positiveRoots_toOther]
  constructor
  · rintro ⟨⟨h, h0⟩, hθ⟩
    refine ⟨h, fun γ hγ => ?_⟩
    rcases hC.nonneg_or_nonpos_of_mem_roots hγ with hγ0 | hγ0
    · exact hθ (Finsupp.equivFunOnFinite.symm γ) ⟨hγ, hγ0⟩
    · exact hγ0.trans h0
  · rintro ⟨h, hθ⟩
    refine ⟨⟨h, ?_⟩, fun γ hγ => hθ hγ.1⟩
    refine (hC.nonneg_or_nonpos_of_mem_roots h).elim id fun h0 => ?_
    have h1 : -⇑θ ≤ ⇑θ := hθ (CartanDatum.neg_mem_roots h)
    exact (neg_nonneg.2 h0).trans h1

/-- For an indecomposable datum of finite type, a root is highest in the proofs exactly when it is
the official highest root. -/
theorem isHighestRoot_iff (hC : C.IsFiniteType) (hI : C.IsIndecomposable) :
    C.toOther.IsHighestRoot θ ↔ ⇑θ = C.highestRoot := by
  rw [isHighestRoot_iff_isGreatest hC]
  have h := hC.isGreatest_highestRoot hI
  exact ⟨fun hθ => hθ.unique h, fun e => e ▸ h⟩

end Published3.Links.HighestRoot
