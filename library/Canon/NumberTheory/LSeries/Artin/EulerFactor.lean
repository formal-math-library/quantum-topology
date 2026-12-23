import Canon.NumberTheory.Automorphic.Functoriality

noncomputable section

open ValuativeRel IsDedekindDomain

namespace IsNonarchimedeanLocalField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ks : Type*) [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]

/-- The local L-series `L(s, ρ) = det(1 - ρ(Fr) N(π)^{-s} | V^I)⁻¹` of a representation `ρ` of
the Weil group `W_K` of a nonarchimedean local field `K` on a finite-dimensional complex vector
space `V`: `I = I_K ∩ W_K` is the inertia group (the `σ` fixing `K^un` pointwise), `V^I` its
invariants, `Fr ∈ W_K` maps to `1` under `W_K → ℤ` (it acts on `K^un` as the arithmetic
Frobenius `Frob_K`; here the extension of `Frob_K` to `K^s`), and `N(π)` is the number of
elements of the residue field.
See more: Milne, Arithmetic duality theorems, §8, p. 114 (pdf p. 122), prose (L-series).
Catalogue: nt-def-artin-l-function-local-euler-factor. -/
def artinLFactor {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (weilGroup K Ks) V) (s : ℂ) : ℂ :=
  ρ.inertiaLFactor
    ((IntermediateField.maxUnramified 𝒪[K] K Ks).fixingSubgroup.comap (weilGroup K Ks).subtype)
    ⟨(frobeniusMaxUnramified K Ks).liftNormal Ks, 1, fun x => by
      rw [zpow_one]
      exact AlgEquiv.liftNormal_commutes _ Ks x⟩
    (Nat.card 𝓀[K]) s

end IsNonarchimedeanLocalField

namespace NumberField

open IsNonarchimedeanLocalField

attribute [local instance] HeightOneSpectrum.adicCompletionValuativeRel

variable {K : Type*} [Field K] [NumberField K]
  [∀ v : HeightOneSpectrum (𝓞 K), IsNonarchimedeanLocalField (v.adicCompletion K)]
  {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The Artin–Hecke L-series `L(s, ρ) = ∏_v L(s, ρ_v)` of a representation `ρ : W → GL(V)` of
a global Weil-type group `W` (the Weil group `W_K`, a relative Weil group `W_{K/F}`, or a
similar group) attached to a number field `K`: the product over the finite places `v` of `K` of
the local L-series of `ρ_v = ρ ∘ ι_v`, `ι_v : W_{K_v} → W` the local map; archimedean factors
are omitted. This is also Jacquet–Langlands' `L_0(s, σ) = ∏_p L(s, σ_p)`, the product over the
non-archimedean places only.
See more: Milne, Arithmetic duality theorems, §8, p. 114-115 (pdf p. 122), prose (L-series).
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered (p. 208, within the
proof of Lemma 12.3).
Catalogue: nt-def-artin-hecke-l-function,
nt-not-the-partial-l-function-l0-s-restricted-to-non-archimedean-pl. -/
def artinHeckeLSeries (ρ : Representation ℂ W V)
    (ι : ∀ v : HeightOneSpectrum (𝓞 K),
      weilGroup (v.adicCompletion K) (SeparableClosure (v.adicCompletion K)) →* W)
    (s : ℂ) : ℂ :=
  ∏' v : HeightOneSpectrum (𝓞 K),
    artinLFactor (v.adicCompletion K) (SeparableClosure (v.adicCompletion K)) (ρ.comp (ι v)) s

/-- The partial Artin–Hecke L-series `L^S(s, ρ) = ∏_{v ∉ S} L(s, ρ_v)` of a representation
`ρ : W → GL(V)` of a global Weil-type group, for `S` a finite set of finite places of the number
field `K`: the product of the local L-series of `ρ_v = ρ ∘ ι_v` over the finite places not in `S`.
See more: Milne, Arithmetic duality theorems, §8, p. 114-115 (pdf p. 122), prose (L-series).
Catalogue: nt-def-artin-hecke-l-function. -/
def artinHeckePartialLSeries (ρ : Representation ℂ W V)
    (ι : ∀ v : HeightOneSpectrum (𝓞 K),
      weilGroup (v.adicCompletion K) (SeparableClosure (v.adicCompletion K)) →* W)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) : ℂ :=
  ∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
    artinLFactor (v.1.adicCompletion K) (SeparableClosure (v.1.adicCompletion K))
      (ρ.comp (ι v.1)) s

end NumberField

end
