import Canon.NumberTheory.Automorphic.TraceFormula.TruncatedKernel
import Canon.NumberTheory.Automorphic.TraceFormula.InnerFormMatching

universe u

noncomputable section

open CategoryTheory MeasureTheory Set

namespace ComplementaryLemmas.ModifiedKernel

/-- The inner sum of `K̃_{P,o}` is defined: for `γ ∈ M_P(ℚ) ∩ o` the integral of
`f(x⁻¹η⁻¹γnηy)` over `N_P(𝔸)_{γ_s}` depends only on the class of `η` in `N_P(ℚ)_{γ_s}\N_P(ℚ)`.
It holds for every `f` if each `γ ∈ M_P(ℚ) ∩ o` normalises `N_P(𝔸)` and commutes with `γ_s`, and
the measure on `N_P(𝔸)_{γ_s}` is invariant under translations from both sides. -/
def HasInvariantSummand {G : Type*} [Group G] [MeasurableSpace G] (Nu Γ Nℚ : Subgroup G)
    (s : G → G) (dn : G → Measure Nu) (o : Set G) (f : G → ℂ) : Prop :=
  ∀ γ ∈ Γ, γ ∈ o → ∀ x y : G, ∀ c η : Nℚ, Commute (c : G) (s γ) →
    ∫ n : Nu, f (x⁻¹ * ((c * η : Nℚ) : G)⁻¹ * γ * n * (c * η : Nℚ) * y)
        ∂(dn (s γ)).restrict {n | Commute (n : G) (s γ)} =
      ∫ n : Nu, f (x⁻¹ * (η : G)⁻¹ * γ * n * η * y)
        ∂(dn (s γ)).restrict {n | Commute (n : G) (s γ)}

end ComplementaryLemmas.ModifiedKernel

open ComplementaryLemmas.ModifiedKernel

namespace AutomorphicForm

variable {G : Type*} [Group G] {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
  [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base)

/-- Anisotropic rational data: classes of pairs `(P, α)`, `α ∈ anis Θ` an anisotropic class of
`M_P(ℚ)` (`Θ = Δ₀^P`), `(P, α) ~ (P', α')` if one `t ∈ W₀` maps `𝔞_P` onto `𝔞_{P'}` (its restriction
is `s ∈ W(𝔞_P, 𝔞_{P'})`) and `α = w_t⁻¹ α' w_t`. The element `t` acts on `𝔞₀` by the inverse of its
coweight map, which is the transpose of its action on `𝔞₀^*`; `w t ∈ G(ℚ)` represents `t`.
See more: arthur-intro-trace-formula, §10, unnumbered, p. 54.
See more: clay-harmonic-analysis-trace-formula, section 10, p. 54, prose.
Catalogue: nt-def-anisotropic-rational-datum. -/
def AnisotropicRationalDatum (Mℚ : Set b.support → Subgroup G) (w : P.weylGroup → G)
    (anis : ∀ Θ, Set (ConjClasses (Mℚ Θ))) : Type _ :=
  Quot fun p q : {p : Σ Θ, ConjClasses (Mℚ Θ) // p.2 ∈ anis p.1} =>
    ∃ t : P.weylGroup, (P.rootVanishingSubspace (Subtype.val '' p.1.1)).map
        (RootPairing.Equiv.coweightEquiv P P t.1).symm.toLinearMap =
          P.rootVanishingSubspace (Subtype.val '' q.1.1) ∧
      ∃ m ∈ p.1.2.carrier, ∃ m' ∈ q.1.2.carrier, (m' : G) = w t * m * (w t)⁻¹

/-- A semisimple class `o` of `G(ℚ)` is unramified: it is the class of some `γ₁ ∈ α₁`, `(P₁, α₁)`
an anisotropic pair, and for every such `(P₁, α₁)` and `γ₁` the centraliser `G(ℚ)_{γ₁}` lies in
`M_{P₁}(ℚ)`.
See more: arthur-intro-trace-formula, §11, unnumbered, p. 59.
See more: clay-harmonic-analysis-trace-formula, §11, unnumbered, p. 59-60.
Catalogue: nt-def-unramified-o-class. -/
def IsUnramifiedClass (Mℚ : Set b.support → Subgroup G) (anis : ∀ Θ, Set (ConjClasses (Mℚ Θ)))
    (o : ConjClasses G) : Prop :=
  (∃ Θ, ∃ α ∈ anis Θ, ∃ m ∈ α.carrier, ConjClasses.mk (m : G) = o) ∧
    ∀ Θ, ∀ α ∈ anis Θ, ∀ m ∈ α.carrier, ConjClasses.mk (m : G) = o →
      Subgroup.centralizer {(m : G)} ≤ Mℚ Θ

variable [MeasurableSpace G]

/-- Harish-Chandra's descent `f_Q(m) = δ_Q(m)^{1/2} ∫_K ∫_{N_Q(𝔸)} f(k⁻¹ m n k) dn dk` on
`M_Q(𝔸) = MQ` (`Nu = N_Q(𝔸)`), `δ_Q(m)^{1/2} = e^{ρ_Q(H_Q(m))}`.
See more: arthur-intro-trace-formula, p. 50, unnumbered.
See more: clay-harmonic-analysis-trace-formula, p. 50, prose, between (9.2) and (9.3).
Catalogue: nt-def-harish-chandra-s-descent-map. -/
def parabolicDescent {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞] (HQ : G → 𝔞)
    (ρ : Module.Dual ℝ 𝔞) (K Nu MQ : Subgroup G) (dk : Measure K) (dn : Measure Nu) (f : G → ℂ)
    (m : MQ) : ℂ :=
  (∫ k : K, ∫ n : Nu, f ((k : G)⁻¹ * m * n * k) ∂dn ∂dk) * (Real.exp (ρ (HQ m)) : ℂ)

/-- `f_{Q,y}(m) = δ_Q(m)^{1/2} ∫_K ∫_{N_Q(𝔸)} f(k⁻¹ m n k) u'_Q(k,y) dn dk` (`Q = Θ`), with
`u'_Q(k,y) = ∫_{𝔞_Q^G} Γ'_Q(H, −H_Q(ky)) dH`, `H_Q = parabolicProjection Θ ∘ H₀`,
`δ_Q(m)^{1/2} = e^{ρ_Q(H_Q(m))}`.
See more: arthur-intro-trace-formula, §9, unnumbered, pp. 52-53.
See more: clay-harmonic-analysis-trace-formula, p. 53, prose, preceding (9.5).
Catalogue: nt-con-the-transform-f-fq-y-on-cc-mq-a. -/
def weightedParabolicDescent [MeasurableSpace N] (H₀ : G → N) (ρ : M) (Θ : Set b.support)
    (dH : Measure N) (K Nu MQ : Subgroup G) (dk : Measure K) (dn : Measure Nu) (y : G)
    (f : G → ℂ) (m : MQ) : ℂ :=
  (∫ k : K, ∫ n : Nu, f ((k : G)⁻¹ * m * n * k) *
      ((∫ H, b.arthurGammaPrime Θ H (-b.parabolicProjection Θ (H₀ (k * y))) ∂dH : ℝ) : ℂ)
        ∂dn ∂dk) * (Real.exp (P.toLinearMap ρ (b.parabolicProjection Θ (H₀ m))) : ℂ)

/-- `K_{P,o}(x,y) = Σ_{γ ∈ M_P(ℚ) ∩ o} ∫_{N_P(𝔸)} f(x⁻¹γny) dn` (`Nu = N_P(𝔸)`, `Γ = M_P(ℚ)`,
`o ⊆ G(ℚ)` an O-class); `K_o(x,y)` is the case `Nu = 1`.
See more: arthur-intro-trace-formula, equations (10.1)-(10.2), §10, pp. 54-55.
See more: clay-harmonic-analysis-trace-formula, equation (10.1), p. 54.
See more: clay-harmonic-analysis-trace-formula, equation (10.2), pp. 54-55.
Catalogue: nt-def-o-indexed-decomposition-of-the-kernel-and-truncated-kernel. -/
def parabolicClassKernel (Nu Γ : Subgroup G) (dn : Measure Nu) (o : Set G) (f : G → ℂ)
    (x y : G) : ℂ :=
  ∑' γ : {γ : Γ // (γ : G) ∈ o}, ∫ n : Nu, f (x⁻¹ * γ.1 * n * y) ∂dn

/-- `K̃_{P,o}(x,y) = Σ_{γ ∈ M_P(ℚ) ∩ o} Σ_{η ∈ N_P(ℚ)_{γ_s}\N_P(ℚ)} ∫_{N_P(𝔸)_{γ_s}}
f(x⁻¹η⁻¹γnηy) dn` (`Nu = N_P(𝔸)`, `Γ = M_P(ℚ)`, `Nℚ = N_P(ℚ)`, `s γ = γ_s`; `dn σ` restricted to
the centraliser of `σ`); `hf`: the summand does not depend on the representative `η`.
See more: arthur-intro-trace-formula, equation (11.1) and surrounding text, §11, p. 57.
See more: clay-harmonic-analysis-trace-formula, equation (11.1), p. 57.
Catalogue: nt-con-the-modified-kernel-k-p-o-and-modified-truncated-kernel-k-ot. -/
def modifiedParabolicClassKernel (Nu Γ Nℚ : Subgroup G) (s : G → G) (dn : G → Measure Nu)
    (o : Set G) (f : G → ℂ) (hf : HasInvariantSummand Nu Γ Nℚ s dn o f) (x y : G) : ℂ :=
  ∑' γ : {γ : Γ // (γ : G) ∈ o},
    ∑' η : Quotient (QuotientGroup.rightRel ((Subgroup.centralizer {s γ.1}).subgroupOf Nℚ)),
      Quotient.lift (fun η : Nℚ => ∫ n : Nu, f (x⁻¹ * (η : G)⁻¹ * γ.1 * n * η * y)
          ∂(dn (s γ.1)).restrict {n | Commute (n : G) (s γ.1)})
        (fun a c hac => by
          have hc := Subgroup.mem_subgroupOf.1 (QuotientGroup.rightRel_apply.1 hac)
          have h := hf γ.1 γ.1.2 γ.2 x y (c * a⁻¹) a (Subgroup.mem_centralizer_singleton_iff.1 hc)
          simpa only [inv_mul_cancel_right] using h.symm) η

variable (H₀ : G → N) (Pℚ Mℚ Nu : Set b.support → Subgroup G) (o : Set G) (f : G → ℂ)

/-- `k_o^T(x) = Σ_P (−1)^{dim(A_P/A_G)} Σ_{δ ∈ P(ℚ)\G(ℚ)} K_{P,o}(δx,δx) τ̂_P(H_P(δx) − T)`:
`truncatedKernel` of the kernels `K_{P,o}`; `hK`, `hH` make the summand left `P(ℚ)`-invariant.
See more: arthur-intro-trace-formula, equations (10.1)-(10.2), §10, pp. 54-55.
See more: clay-harmonic-analysis-trace-formula, equation (10.1), p. 54.
See more: clay-harmonic-analysis-trace-formula, equation (10.2), pp. 54-55.
Catalogue: nt-def-o-indexed-decomposition-of-the-kernel-and-truncated-kernel. -/
def classTruncatedKernel (dn : ∀ Θ, Measure (Nu Θ))
    (hK : ∀ Θ, ∀ p ∈ Pℚ Θ, ∀ y, parabolicClassKernel (Nu Θ) (Mℚ Θ) (dn Θ) o f (p * y) (p * y) =
      parabolicClassKernel (Nu Θ) (Mℚ Θ) (dn Θ) o f y y)
    (hH : ∀ Θ, ∀ p ∈ Pℚ Θ, ∀ y,
      b.parabolicProjection Θ (H₀ (p * y)) = b.parabolicProjection Θ (H₀ y)) (T : N) (x : G) : ℂ :=
  truncatedKernel b H₀ Pℚ (fun Θ => parabolicClassKernel (Nu Θ) (Mℚ Θ) (dn Θ) o f) hK hH T x

/-- `J_o^T(f) = ∫_{G(ℚ)\G(𝔸)¹} k_o^T(x,f) dx` (`dx` on a fundamental domain); `J_o(f)` is
`RegularPolynomialExtension.value e T₀` for a polynomial extension `e` of `T ↦ J_o^T(f)`.
See more: arthur-intro-trace-formula, equation (10.5) and surrounding text, §10, pp. 55-56.
See more: clay-harmonic-analysis-trace-formula, equation (10.5), p. 56.
Catalogue: nt-def-the-o-component-distribution-jo-f. -/
def classTruncatedDistribution (dn : ∀ Θ, Measure (Nu Θ)) (dx : Measure G)
    (hK : ∀ Θ, ∀ p ∈ Pℚ Θ, ∀ y, parabolicClassKernel (Nu Θ) (Mℚ Θ) (dn Θ) o f (p * y) (p * y) =
      parabolicClassKernel (Nu Θ) (Mℚ Θ) (dn Θ) o f y y)
    (hH : ∀ Θ, ∀ p ∈ Pℚ Θ, ∀ y,
      b.parabolicProjection Θ (H₀ (p * y)) = b.parabolicProjection Θ (H₀ y)) (T : N) : ℂ :=
  ∫ x, classTruncatedKernel b H₀ Pℚ Mℚ Nu o f dn hK hH T x ∂dx

/-- `k̃_o^T(x) = Σ_P (−1)^{dim(A_P/A_G)} Σ_{δ ∈ P(ℚ)\G(ℚ)} K̃_{P,o}(δx,δx) τ̂_P(H_P(δx) − T)`:
`truncatedKernel` of the kernels `K̃_{P,o}`; `hf` as there, for every standard `P`; `hK`, `hH` make
the summand left `P(ℚ)`-invariant.
See more: arthur-intro-trace-formula, equation (11.1) and surrounding text, §11, p. 57.
See more: clay-harmonic-analysis-trace-formula, equation (11.1), p. 57.
Catalogue: nt-con-the-modified-kernel-k-p-o-and-modified-truncated-kernel-k-ot. -/
def modifiedClassTruncatedKernel (Nℚ : Set b.support → Subgroup G) (s : G → G)
    (dn : ∀ Θ, G → Measure (Nu Θ))
    (hf : ∀ Θ, HasInvariantSummand (Nu Θ) (Mℚ Θ) (Nℚ Θ) s (dn Θ) o f)
    (hK : ∀ Θ, ∀ p ∈ Pℚ Θ, ∀ y,
      modifiedParabolicClassKernel (Nu Θ) (Mℚ Θ) (Nℚ Θ) s (dn Θ) o f (hf Θ) (p * y) (p * y) =
        modifiedParabolicClassKernel (Nu Θ) (Mℚ Θ) (Nℚ Θ) s (dn Θ) o f (hf Θ) y y)
    (hH : ∀ Θ, ∀ p ∈ Pℚ Θ, ∀ y,
      b.parabolicProjection Θ (H₀ (p * y)) = b.parabolicProjection Θ (H₀ y)) (T : N) (x : G) : ℂ :=
  truncatedKernel b H₀ Pℚ
    (fun Θ => modifiedParabolicClassKernel (Nu Θ) (Mℚ Θ) (Nℚ Θ) s (dn Θ) o f (hf Θ)) hK hH T x

end AutomorphicForm
