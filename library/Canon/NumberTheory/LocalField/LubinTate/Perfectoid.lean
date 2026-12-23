import Canon.NumberTheory.LocalField.LubinTate
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.InfiniteSum.Defs

noncomputable section

open scoped NNReal

namespace FormalAModule

variable {A : Type*} [CommRing A] (M : FormalAModule A A) (K : Type*) [Field K] [Algebra A K]

/-- The coefficients `ℓₙ` of the logarithm `log_G` of the formal `A`-module `G = M`: `ℓ₀ = 0`,
`ℓ₁ = 1`, and for `n ≥ 2`, `ℓₙ = (∑_{k < n} ℓ_k · coeff_n([ϖ]_G(X)^k)) / (ϖ - ϖⁿ)` in `K`, the
coefficient of `Xⁿ` in `ℓ([ϖ]_G(X)) = ϖ ℓ(X)` solved for `ℓₙ` (`coeff_n([ϖ]_G^n) = ϖⁿ`).
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, p. 58, prose,
unnumbered.
Catalogue: nt-con-logarithm-of-a-lubin-tate-formal-group. -/
def logarithmCoeff (ϖ : A) : ℕ → K
  | 0 => 0
  | 1 => 1
  | n + 2 => (∑ k : Fin (n + 2), logarithmCoeff ϖ k *
      algebraMap A K (PowerSeries.coeff (n + 2) (M.smul ϖ ^ (k : ℕ)))) /
      (algebraMap A K ϖ - algebraMap A K ϖ ^ (n + 2))
decreasing_by exact k.isLt

/-- The logarithm `log_G(X) = ∑ ℓₙ Xⁿ ∈ E⟦X⟧` of a Lubin–Tate formal group `G` (a formal
`A`-module `M`, `A = O_E`, `E = K`): the unique series with `log_G(X) ≡ X` modulo degree `2` and
`log_G([ϖ]_G(X)) = ϖ log_G(X)`, the isomorphism `G_E ≅ 𝔾_{a,E}` compatible with the
`O_E`-action. For the source's coordinate it is `X + X^q/π + X^{q²}/π² + ⋯` (a statement).
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, p. 58, prose,
unnumbered.
Catalogue: nt-con-logarithm-of-a-lubin-tate-formal-group. -/
def logarithm (ϖ : A) : PowerSeries K :=
  PowerSeries.mk (M.logarithmCoeff K ϖ)

variable (L : Type*) [Field L] [Valued L ℝ≥0]

/-- The logarithm on points, `log_G : G(L) → L`, `x ↦ ∑ₙ ℓₙ xⁿ` (`tsum` in the valued field
`L`, a `K`-algebra): the map `log_G : G^ad_E ≅ D_E → 𝔾^ad_{a,E}` of rigid-analytic varieties on
`L`-points, `x ∈ 𝓂[L]` the open unit disc. Where the series diverges the value is `0`.
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, p. 58, prose,
unnumbered.
Catalogue: nt-con-logarithm-of-a-lubin-tate-formal-group. -/
def logMap [Algebra K L] (ϖ : A) (x : M.law.toFormalGroup.Points L) : L :=
  ∑' n, algebraMap K L (PowerSeries.coeff n (M.logarithm K ϖ)) * (x.val : L) ^ n

/-- The universal cover `G̃(R) = lim_{×ϖ} G(R)` of the formal `A`-module `G = M` on points in a
topological `A`-algebra `R`: the sequences `(xₙ)` of topologically nilpotent `xₙ ∈ R` with
`[ϖ]_G(x_{n+1}) = xₙ` (`[ϖ]_G` with coefficients mapped to `R`, evaluated by `PowerSeries.eval₂`),
the inverse limit along multiplication by `ϖ`. Unlike the Tate module `T_π G` there is no
condition `x₀ = 0`. At `R = 𝒪[L]` these are the sequences in `G(L) = 𝓂[L]`. For the source
`G̃ ≅ Spf O_E⟦X̃^{1/p^∞}⟧`, `X̃ = lim xₙ^{qⁿ}` (a statement).
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, p. 59, prose,
unnumbered.
Catalogue: nt-con-universal-cover-of-a-lubin-tate-formal-group. -/
def universalCover (R : Type*) [CommRing R] [UniformSpace R] [Algebra A R] (ϖ : A) :
    Set (ℕ → R) :=
  {x | (∀ n, IsTopologicallyNilpotent (x n)) ∧ ∀ n, PowerSeries.eval₂ (RingHom.id R) (x (n + 1))
    (PowerSeries.map (algebraMap A R) (M.smul ϖ)) = x n}

variable [Algebra A (Valued.integer L)]

/-- The logarithm on the universal cover, `log_G : G̃_E → G_E → 𝔾_{a,E}`, `(xₙ) ↦ log_G(x₀)`, on
`L`-points `G̃(𝒪[L])` (`x₀` is topologically nilpotent, so lies in `𝓂[L]`); it equals
`lim πⁿ log_G(xₙ) = ∑_{i ∈ ℤ} πⁱ X̃^{q^{-i}}` (a statement).
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, p. 59, prose,
unnumbered.
Catalogue: nt-con-universal-cover-of-a-lubin-tate-formal-group. -/
def universalCoverLog [Algebra K L] (ϖ : A) (x : M.universalCover (Valued.integer L) ϖ) : L :=
  M.logMap K L ϖ ⟨x.1 0, by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    obtain ⟨n, hn⟩ := (x.2.1 0).exists_pow_mem_of_mem_nhds
      (((Valued.isOpen_ball L 1).preimage continuous_subtype_val).mem_nhds
        (show Valued.v.restrict ((0 : Valued.integer L) : L) < 1 by
          rw [Valuation.restrict_lt_one_iff, ZeroMemClass.coe_zero, map_zero]
          exact zero_lt_one))
    have hn : Valued.v ((x.1 0 : L) ^ n) < 1 := (Valuation.restrict_lt_one_iff _).1 hn
    refine lt_of_le_of_ne (x.1 0).2 fun h ↦ ?_
    rw [map_pow, h, one_pow] at hn
    exact lt_irrefl _ hn⟩

variable [Algebra K L]

omit [Algebra A K] in
/-- The field `E_∞ ⊆ L`: the closure in `L` of `E(Λ) = ⋃ₙ Eₙ`, `Eₙ = E(G[πⁿ])` the Lubin–Tate
extensions (`adjoinPiTorsion`); for `L` complete (`C` in the source) it is the completion of
`⋃ₙ Eₙ`. It is perfectoid, with tilt `F_q((X^{1/p^∞}))` (statements).
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, p. 60, prose,
unnumbered.
Catalogue: nt-con-the-perfectoid-field-e-from-lubin-tate-torsion-and-a-section. -/
def lubinTateCompletion (ϖ : A) : Subfield L :=
  (M.adjoinPiTorsion L K ϖ).toSubfield.topologicalClosure

/-- `t` is a generator of `T_π G`, i.e. gives `O_E ≅ T_π G(O_{E_∞})`: `t ∈ T_π G` with
`t₁ ≠ 0`. That `t₁ ≠ 0` characterises generators holds only in the source's scope: `G`
Lubin–Tate (`LubinTateModule A ϖ`), `A = O_E` a DVR with uniformizer `ϖ`, and `L` containing
`G[ϖ^∞]` (`L = C`); there `T_π G` is free of rank `1` over `O_E`, and `t ∈ π T_π G` iff
`t₁ = 0`. Outside that scope (any formal `A`-module, `A`, `ϖ` and `L`, as declared here) it is
only the condition `t ∈ T_π G` and `t₁ ≠ 0`: for a formal `A`-module of `A`-height `2`,
`T_π G` has rank `2` and `t₁ ≠ 0` does not make `t` a generator. Such `t` is a point of
`G̃(O_{E_∞})`, the closed immersion `Spf O_{E_∞} ↪ G̃`, from which the section of `O_{X_S}(1)`
vanishing at `S♯` is made.
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, p. 60, prose,
unnumbered.
Catalogue: nt-con-the-perfectoid-field-e-from-lubin-tate-torsion-and-a-section. -/
def IsTateGenerator (ϖ : A) (t : ℕ → M.law.toFormalGroup.Points L) : Prop :=
  t ∈ M.piTateModule L ϖ ∧ (t 1).val ≠ 0

end FormalAModule
