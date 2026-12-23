import Canon.Lemmas.VonNeumann.ConnesFusion.Form

/-!
# The inner product of bounded vectors with values in a von Neumann algebra

* `VonNeumannAlgebra.StandardForm.eq_innerN_iff`: the element `⟨ξ, ξ'⟩_N` of `N` is determined by
  its action on `L²(N)`.
-/

universe u

open scoped InnerProductSpace

namespace VonNeumannAlgebra.StandardForm

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {M : VonNeumannAlgebra H}
  {N : VonNeumannAlgebra K} {S : StandardForm N} {X : Bimodule M N}

/-- **The inner product** `⟨ξ, ξ'⟩_N` (`VonNeumannAlgebra.StandardForm.innerN`) of two bounded
vectors is the only element `y` of `N` with `⟪v, y v'⟫ = ⟪ξ v, ξ' v'⟫` for all `v`, `v'` in
`L²(N)`. -/
theorem eq_innerN_iff {ξ ξ' : S.boundedVectors X} {y : N.toStarSubalgebra} :
    y = innerN ξ ξ' ↔ ∀ v v' : S.space, ⟪v, S.rep y v'⟫_ℂ =
      ⟪(ξ : S.space →L[ℂ] X.space) v, (ξ' : S.space →L[ℂ] X.space) v'⟫_ℂ :=
  ⟨fun h => h ▸ inner_rep_innerN ξ ξ', fun h => S.rep_injective <| ContinuousLinearMap.ext fun v' =>
    ext_inner_left ℂ fun v => (h v v').trans (inner_rep_innerN ξ ξ' v v').symm⟩

end VonNeumannAlgebra.StandardForm
