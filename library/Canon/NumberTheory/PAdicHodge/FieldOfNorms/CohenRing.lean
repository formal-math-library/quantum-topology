import Canon.RingTheory.Perfectoid.Tilt.Fontaine
import Canon.RingTheory.WittVector.Cohen
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Topology.Instances.Matrix

universe u v

open PowerSeries

section Admissible

variable (p : ℕ) [Fact p.Prime] {K Kbar : Type*} [Field K] [NormedField Kbar] [Algebra K Kbar]

/-- An extension `K∞/K` inside `K̄` admissible for the theory of norm fields: it is infinitely
ramified, i.e. the absolute values `|x| < 1` of elements of `K∞` accumulate at `1` (the value group
of `K∞` is not discrete), and the Galois group of its Galois closure `K∞'/K` is a `p`-adic Lie
group, i.e. (Lazard) isomorphic as a topological group to a closed subgroup of some `GL_n(ℤ_p)`:
it has a continuous injective homomorphism to `GL_n(ℤ_p)`, a closed embedding since the Galois
group is compact. Examples: `K(μ_{p^∞})`, `K(π^{1/p^∞})`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Example 1.3.3, p. 8.
Catalogue: nt-def-extensions-admissible-for-the-theory-of-norm-fields. -/
structure IntermediateField.IsNormFieldAdmissible (L : IntermediateField K Kbar) : Prop where
  /-- `L/K` is infinitely ramified: there are `x ∈ L` with `|x| < 1` arbitrarily close to `1`. -/
  infinitelyRamified : ∀ r : ℝ, r < 1 → ∃ x ∈ L, r < ‖x‖ ∧ ‖x‖ < 1
  /-- The Galois group of the normal closure of `L/K` embeds continuously into `GL_n(ℤ_p)`
for some `n`. -/
  isPAdicLie : ∃ (n : ℕ) (f : (normalClosure K L Kbar ≃ₐ[K] normalClosure K L Kbar) →*
    Matrix.GeneralLinearGroup (Fin n) ℤ_[p]), Continuous f ∧ Function.Injective f

end Admissible

namespace PreTilt

variable (p : ℕ) [Fact p.Prime] {O : Type u} [CommRing O] [Fact (¬IsUnit (p : O))]
  {k : Type v} [Field k] [CharP k p] [PerfectRing k p]

/-- `x ∈ R` is a canonical uniformiser `π_L` for the tower `O_{L_n}` (`L_n = LK_n`, totally
ramified over `L_{n_L}` from `n_L` on) and the ideal `a_L ∋ p` of Lemma 13.3.1: for `n ≥ n_L` the
coordinate `x_n ∈ O/(p)` reduces modulo `a_L` to a uniformiser `π_{L_n}` of `O_{L_n}` (an
irreducible element). Then `π_{L_{n+1}}ᵖ ≡ π_{L_n} mod a_L`, and for `n < n_L` the coordinate is
`π_{L_{n_L}}^{p^{n_L - n}}`. The source writes `π_L` for any one such choice.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, §13.3, unnumbered
(construction following Lemma 13.3.6), p. 212.
Catalogue: nt-con-the-canonical-uniformizer-l-of-e-l. -/
def IsNormFieldUniformizer (a : Ideal O) (ha : Ideal.span {(p : O)} ≤ a) (OL : ℕ → Subring O)
    (nL : ℕ) (x : PreTilt O p) : Prop :=
  ∀ n, nL ≤ n → ∃ π : OL n, Irreducible π ∧
    Ideal.Quotient.factor ha (coeff n x) = Ideal.Quotient.mk a (π : O)

/-- The continuous `k_{L∞}`-algebra map `θ_L : k_{L∞}⟦X⟧ → E_L^+ ⊆ R`, `X ↦ π_L`, where `R` is a
`k_{L∞}`-algebra by the embedding `k_{L∞} → R` of the perfect residue field through `j`
(`c ↦ (j(c^{1/pⁿ}))_n`); it is defined for any `π ∈ R` with nilpotent coordinate `π_0` (so
`π` is topologically nilpotent), and is `θ_L` for `π = π_L`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, §13.3, unnumbered
(preceding Proposition 13.3.8), p. 213.
Catalogue: nt-con-the-map-l-k-l-x-e-l. -/
noncomputable def normFieldTheta (j : k →+* ModP O p) (π : PreTilt O p)
    (hπ : IsNilpotent (coeff 0 π)) : k⟦X⟧ →+* PreTilt O p :=
  powerSeriesEval p (residueFieldEmbedding p j) π hπ

/-- The embedding `j_{K∞} : W(k)⟦X⟧{X⁻¹} → Ã_{K∞} = W(Frac(R))` of the `p`-adic completion of
`W(k)⟦X⟧[X⁻¹] = W(k)⸨X⸩`, for a lift `π̂ ∈ A^+ = W(R)` of `π_K` (e.g. the Teichmüller lift
`[π_K]`): a ring map that is a `W(k)`-algebra map (for `W(k) → W(R) → W(Frac R)`), sends `X` to
`π̂`, and maps `W(k)⟦X⟧` into `W(R)`. These laws determine it (`W(R)` is `(p, π̂)`-adically
separated and the target is `p`-adically separated); its existence, injectivity and locality are
the content of the source's construction.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 223, unnumbered
(construction preceding Definition 13.5.5).
Catalogue: nt-con-the-embedding-j-k-of-a-completed-laurent-series-ring-into-w. -/
structure LaurentSeriesEmbedding (j : k →+* ModP O p) (π : PreTilt O p)
    (πhat : WittVector p (PreTilt O p)) where
  /-- The ring map `j_{K∞}`. -/
  toRingHom : AdicCompletion (Ideal.span {(p : LaurentSeries (WittVector p k))})
      (LaurentSeries (WittVector p k)) →+* WittVector p (FractionRing (PreTilt O p))
  /-- `π̂` lifts `π`: its reduction `W(R) → R` is `π`. -/
  constantCoeff_lift : WittVector.constantCoeff πhat = π
  /-- `j_{K∞}` is `W(k)`-linear. -/
  map_C : ∀ c : WittVector p k,
    toRingHom (algebraMap (LaurentSeries (WittVector p k)) _ (HahnSeries.C c)) =
    WittVector.map ((algebraMap (PreTilt O p) (FractionRing (PreTilt O p))).comp
      (residueFieldEmbedding p j)) c
  /-- `j_{K∞}(X) = π̂`. -/
  map_X : toRingHom (algebraMap (LaurentSeries (WittVector p k)) _ (HahnSeries.single 1 1)) =
    WittVector.map (algebraMap (PreTilt O p) (FractionRing (PreTilt O p))) πhat
  /-- `j_{K∞}` maps `W(k)⟦X⟧` into `A^+ = W(R)`. -/
  mem_range : ∀ F : (WittVector p k)⟦X⟧,
    toRingHom (algebraMap (LaurentSeries (WittVector p k)) _ (HahnSeries.ofPowerSeries ℤ _ F)) ∈
      (WittVector.map (algebraMap (PreTilt O p) (FractionRing (PreTilt O p)))).range

end PreTilt

section CohenRing

variable (p : ℕ) [Fact p.Prime]

/-- The Cohen ring `A_L` of the norm field `E_L` with its embedding into `Ã_{L∞} = W(F)`,
`F = Frac(R_{L∞})`: `A_L` is a finite unramified extension of the Cohen ring `A_K` of `E_K`
inducing `E_L/E_K` on residue fields (a Cohen ring lift, unique up to unique isomorphism), and
`ι : A_L → W(F)` is an `A_K`-algebra map (over `ι_K : A_K → W(F)`) lifting the inclusion
`E_L → F` on residue fields (it is unique and local, Hensel's Lemma).
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 223-224, unnumbered.
Catalogue: nt-con-the-cohen-ring-a-l-for-a-finite-extension-l-k. -/
structure IsNormFieldCohenRing (AK EK AL EL F : Type*) [CommRing AK] [Field EK] [CommRing AL]
    [Field EL] [Field F] [Algebra AK EK] [Algebra AK AL] [Algebra AL EL] [Algebra EK EL]
    [Algebra AK EL] [IsScalarTower AK AL EL] [IsScalarTower AK EK EL] [Algebra EL F]
    (ιK : AK →+* WittVector p F) (ι : AL →+* WittVector p F) : Prop where
  /-- `A_L` is a Cohen ring lift of `E_L/E_K` over `A_K`. -/
  isCohenRingLift : IsCohenRingLift p AK EK AL EL
  /-- `ι` is an `A_K`-algebra map. -/
  comp_algebraMap : ι.comp (algebraMap AK AL) = ιK
  /-- `ι` lifts `E_L → F`: `ι(x)_0` is the image of the residue of `x`. -/
  constantCoeff_comp :
    WittVector.constantCoeff.comp ι = (algebraMap EL F).comp (algebraMap AL EL)

end CohenRing
