import Canon.AlgebraicGeometry.Perverse.SemisimpleTrace
import Canon.NumberTheory.Automorphic.LocalLanglands

noncomputable section

open Matrix

namespace Representation

variable {Γ : Type*} [Group Γ]

/-- The local factor `Z_p(s, X) = ∏_{i=0}^{2d} det(1 - Np^{-s} Φ_p | H^i_c(X ×_E Q̄_p, Q_ℓ)^{Γ_p^0})
^{(-1)^{i+1}}` of the Hasse–Weil zeta function of a smooth `d`-dimensional `X` over a number
field, at a prime `p` of norm `q`: `H i` is `H^i_c` with its `Γ_p`-action `ρ i`, `I` the inertia and
`Φ_p = Frob⁻¹` the inverse of an arithmetic Frobenius.
See more: clay-harmonic-analysis-trace-formula, Definition 9.1.
Catalogue: nt-def-local-factor-of-the-hasse-weil-zeta-function. -/
def hasseWeilLocalFactor (I : Subgroup Γ) (Frob : Γ) (q : ℕ) {d : ℕ} {H : Fin (2 * d + 1) → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] (ρ : ∀ i, Representation ℂ Γ (H i)) (s : ℂ) :
    ℂ :=
  ∏ i : Fin (2 * d + 1), (inertiaLFactor (ρ i) I Frob⁻¹ q s) ^ ((-1 : ℤ) ^ (i : ℕ))

/-- The ℓ-adic avatar `ρ_λ` of a Weil–Deligne representation `(ρ, N)` of `W`:
`ρ_λ(Φ^n σ) = ρ(Φ^n σ) exp(N t(σ))` for `n ∈ ℤ`, `σ` in the inertia `ker ν`, `t` the fixed
homomorphism `t_ℓ : Γ_p^0 → Q_ℓ` (through `Q̄_ℓ ≅ Λ`), `ν(Frob) = 1`, `σ = Frob^{-ν(w)} w`.
See more: clay-harmonic-analysis-trace-formula, §9.3.2, unnumbered (p. 617, prose, cf. [Ta], 4.2.1).
Catalogue: nt-con-l-adic-galois-representation-attached-to-a-weil-deligne-repr. -/
def lAdicAvatar {Λ W V : Type*} [Field Λ] [Group W] [AddCommGroup V] [Module Λ V]
    (ρ : Representation Λ W V) (N : Module.End Λ V) (ν : W →* Multiplicative ℤ) (Frob : W)
    (hFrob : ν Frob = Multiplicative.ofAdd 1) (t : ν.ker → Λ) (w : W) : Module.End Λ V :=
  ρ w * ∑ i ∈ Finset.range (Module.finrank Λ V),
    ((i.factorial : Λ)⁻¹ * t ⟨Frob ^ (-Multiplicative.toAdd (ν w)) * w, by
      change ν _ = 1
      rw [map_mul, map_zpow, hFrob]
      apply Multiplicative.toAdd.injective
      simp only [_root_.zpow_neg, toAdd_mul, toAdd_inv, toAdd_zpow, toAdd_ofAdd, Int.zsmul_eq_mul,
        mul_one, neg_add_cancel, toAdd_one]⟩ ^ i) • N ^ i

/-- The local L-function `L(s, π_p, r) = det(1 - q^{-s} r(φ(Φ_p × diag(q^{-1/2}, q^{1/2})));
(ker N)^{Γ_p^0})⁻¹` of `π_p` with L-parameter `φ = φ_{π_p} : W × SL₂(ℂ) → ^L G`, `r` a
representation of `^L G`, `Φ_p = Frob⁻¹`, `I = Γ_p^0`, `r∘φ(1, u) = exp N` for `u = (1 1; 0 1)`.
See more: clay-harmonic-analysis-trace-formula, Definition 9.2.
Catalogue: nt-def-local-l-function-via-the-local-langlands-parameter. -/
def localLanglandsLFactor {W L V : Type*} [Group W] [Group L] [AddCommGroup V] [Module ℂ V]
    (r : Representation ℂ L V) (φ : W × SpecialLinearGroup (Fin 2) ℂ →* L) (I : Subgroup W)
    (Frob : W) (q : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  inertiaLFactor (r.comp φ)
    (I.prod (Subgroup.zpowers ⟨!![1, 1; 0, 1], by
      simp only [det_fin_two_of, mul_one, mul_zero, sub_zero]⟩))
    (Frob⁻¹, ⟨!![((Real.sqrt q : ℝ) : ℂ)⁻¹, 0; 0, ((Real.sqrt q : ℝ) : ℂ)], by
      rw [det_fin_two_of, mul_zero, sub_zero]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2
        (Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos q)).ne')⟩) q s

/-- The automorphic L-function `L(s, π, r) = ∏_v L(s, π_v, r)` of `π = ⊗_v π_v` on `G(𝔸)`:
`Linf s` is the archimedean factor `L(s, π_∞, r)` ([Ta]), and at the finite places `v ∈ P` the
factor is `L(s, π_v, r)` for the parameter `φ v` of `π_v` (inertia `I v`, Frobenius `Frob v`,
`q v = |k_v|`).
See more: clay-harmonic-analysis-trace-formula, §9.2, unnumbered (p. 616, prose).
Catalogue: nt-def-automorphic-l-function-2. -/
def localLanglandsAutomorphicLFunction {P L V : Type*} [Group L] [AddCommGroup V] [Module ℂ V]
    {W : P → Type*} [∀ v, Group (W v)] (r : Representation ℂ L V)
    (φ : ∀ v, W v × SpecialLinearGroup (Fin 2) ℂ →* L) (I : ∀ v, Subgroup (W v))
    (Frob : ∀ v, W v) (q : P → ℕ) [∀ v, NeZero (q v)] (Linf : ℂ → ℂ) (s : ℂ) : ℂ :=
  Linf s * ∏' v, localLanglandsLFactor r (φ v) (I v) (Frob v) (q v) s

/-- Rapoport's semi-simple local zeta function `Z_p^ss(s, X)`, `log Z_p^ss(s, X) =
Σ_{r ≥ 1} [Σ_i (-1)^i Tr^ss(Φ_p^r; H^i_c(X ×_E Q̄_p, Q_ℓ))] Np^{-rs}/r`, with `F i` an admissible
filtration of `H^i_c`, `Φ_p = Frob⁻¹`, `q = Np`.
See more: clay-harmonic-analysis-trace-formula, Definition 9.4.
Catalogue: nt-def-semi-simple-local-zeta-function. -/
def semisimpleLocalZeta (I : Subgroup Γ) [I.Normal] (Frob : Γ) (q : ℕ) {d : ℕ}
    {H : Fin (2 * d + 1) → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {ρ : ∀ i, Representation ℂ Γ (H i)} (F : ∀ i, (ρ i).AdmissibleFiltration I) (s : ℂ) : ℂ :=
  Complex.exp (∑' r : ℕ, (∑ i : Fin (2 * d + 1),
    (-1 : ℂ) ^ (i : ℕ) * (F i).semisimpleTrace (Frob⁻¹ ^ (r + 1))) *
      ((q : ℂ) ^ (-s)) ^ (r + 1) / (r + 1 : ℂ))

/-- The semi-simple zeta function `Z^ss(s, X) = ∏_p Z_p^ss(s, X)` over the finite places `p ∈ P`,
with the local data of `semisimpleLocalZeta` at each `p`.
See more: clay-harmonic-analysis-trace-formula, §9.3.1, unnumbered (p. 617, prose).
Catalogue: nt-def-semi-simple-zeta-function. -/
def semisimpleZeta {P : Type*} {Γ : P → Type*} [∀ v, Group (Γ v)] (I : ∀ v, Subgroup (Γ v))
    [∀ v, (I v).Normal] (Frob : ∀ v, Γ v) (q : P → ℕ) {d : ℕ} {H : P → Fin (2 * d + 1) → Type*}
    [∀ v i, AddCommGroup (H v i)] [∀ v i, Module ℂ (H v i)]
    {ρ : ∀ v i, Representation ℂ (Γ v) (H v i)} (F : ∀ v i, (ρ v i).AdmissibleFiltration (I v))
    (s : ℂ) : ℂ :=
  ∏' v, semisimpleLocalZeta (I v) (Frob v) (q v) (F v) s

/-- The semi-simple local L-function, `log L^ss(s, π_p, r) = Σ_{r ≥ 1} Tr^ss(ρ_λ(Φ_p^r); V_λ)
p^{-rs}/r`, for `ρ_λ` the ℓ-adic avatar of the Weil–Deligne representation `(ρ, N)` (that of
`r∘φ_{π_p}`, §9.3.2), `F` an admissible filtration of `ρ_λ` for the inertia `ker ν`, `Φ_p = Frob⁻¹`.
See more: clay-harmonic-analysis-trace-formula, Definition 9.8.
Catalogue: nt-def-semi-simple-local-l-function. -/
def semisimpleLocalLFunction {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ W V) (N : Module.End ℂ V) (ν : W →* Multiplicative ℤ) (Frob : W)
    (hFrob : ν Frob = Multiplicative.ofAdd 1) (t : ν.ker → ℂ) {ρl : Representation ℂ W V}
    (_hρl : ⇑ρl = lAdicAvatar ρ N ν Frob hFrob t) (F : ρl.AdmissibleFiltration ν.ker) (q : ℕ)
    (s : ℂ) : ℂ :=
  Complex.exp (∑' r : ℕ, F.semisimpleTrace (Frob⁻¹ ^ (r + 1)) * ((q : ℂ) ^ (-s)) ^ (r + 1) /
    (r + 1 : ℂ))

/-- The semi-simple automorphic L-function `L^ss(s, π, r) = ∏_v L^ss(s, π_v, r)`: `Linf s` is the
archimedean factor `L^ss(s, π_∞, r)` (assumed given), and at the finite places `v ∈ P` the factor is
`semisimpleLocalLFunction` of the Weil–Deligne representation `(ρ v, N v)` of `π_v`.
See more: clay-harmonic-analysis-trace-formula, §9.3.2, unnumbered (p. 618, prose).
Catalogue: nt-def-semi-simple-automorphic-l-function. -/
def semisimpleAutomorphicLFunction {P V : Type*} [AddCommGroup V] [Module ℂ V] {W : P → Type*}
    [∀ v, Group (W v)] (ρ : ∀ v, Representation ℂ (W v) V) (N : P → Module.End ℂ V)
    (ν : ∀ v, W v →* Multiplicative ℤ) (Frob : ∀ v, W v)
    (hFrob : ∀ v, ν v (Frob v) = Multiplicative.ofAdd 1) (t : ∀ v, (ν v).ker → ℂ)
    {ρl : ∀ v, Representation ℂ (W v) V}
    (hρl : ∀ v, ⇑(ρl v) = lAdicAvatar (ρ v) (N v) (ν v) (Frob v) (hFrob v) (t v))
    (F : ∀ v, (ρl v).AdmissibleFiltration (ν v).ker) (q : P → ℕ) (Linf : ℂ → ℂ) (s : ℂ) : ℂ :=
  Linf s * ∏' v, semisimpleLocalLFunction (ρ v) (N v) (ν v) (Frob v) (hFrob v) (t v) (hρl v) (F v)
    (q v) s

end Representation
