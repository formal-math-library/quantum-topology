import Canon.NumberTheory.Automorphic.TraceFormula.InvariantLocal
import Canon.Algebra.Central.Brauer
import Canon.NumberTheory.LocalField.BrauerGroup
import Canon.RepresentationTheory.Endoscopy.KGroup

noncomputable section
open Filter MeasureTheory Topology
universe u

/-- The algebra `A` of an inner twist of `GL(n)` over `F`: the `x ∈ M_n(Ω)` with
`a(τ) τ(x) a(τ)⁻¹ = x` for all `τ ∈ Aut(Ω/F)`, `a(τ) ∈ GL_n(Ω)` lifting `Int a(τ) = ψ ∘ τ(ψ)⁻¹`.
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered, pp. 166–167.
Catalogue: nt-con-the-central-simple-algebra-a-and-division-algebra-d-attached. -/
def Matrix.twistedForm {F Ω n : Type*} [Field F] [Field Ω] [Algebra F Ω] [Fintype n]
    [DecidableEq n] (a : (Ω ≃ₐ[F] Ω) → GL n Ω) : Subalgebra F (Matrix n n Ω) where
  carrier := {x | ∀ τ, (a τ : Matrix n n Ω) * τ.mapMatrix x * ↑(a τ)⁻¹ = x}
  mul_mem' {x y} hx hy τ :=
    calc _ = (↑(a τ) * τ.mapMatrix x * ↑(a τ)⁻¹) * (↑(a τ) * τ.mapMatrix y * ↑(a τ)⁻¹) := by
          simp only [map_mul, mul_assoc, Units.inv_mul_cancel_left]
      _ = x * y := by rw [hx τ, hy τ]
  add_mem' {x y} hx hy τ := by simp only [map_add, mul_add, add_mul, hx τ, hy τ]
  algebraMap_mem' c τ := by rw [AlgEquiv.commutes, ← Algebra.commutes, mul_assoc, Units.mul_inv,
    mul_one]

/-- `inv_v(G, ψ) = ⌊n · inv(A ⊗_F F_v)⌋ mod n ∈ ℤ/nℤ` for `x = [A] ∈ Br(F)`, `inv` the local
invariant map of `F_v` (`inv(A_v) ∈ n⁻¹ℤ/ℤ`: the floor is exact).
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered, p. 166.
Catalogue: nt-def-local-hasse-invariant-of-an-inner-form. -/
def BrauerGroup.innerFormInvariant (n : ℕ) (F Fv : Type u) [Field F] [Field Fv] [Algebra F Fv]
    (inv : BrauerGroup.{u, u} Fv → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))
    (x : BrauerGroup.{u, u} F) : ZMod n :=
  Quotient.lift (s := QuotientAddGroup.leftRel _) (fun q : ℚ => ((⌊(n : ℚ) * q⌋ : ℤ) : ZMod n))
    (fun a b h => by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp h)
      have e : (n : ℚ) * b = n * a + ((n * k : ℤ) : ℚ) := by
        rw [zsmul_one] at hk; rw [show b = a + k by linarith]; push_cast; ring
      rw [e, Int.floor_add_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_self, zero_mul, add_zero])
    (inv (baseChange F Fv x))

/-- `λ ⊢ m ↦ λ* ⊢ dm`, in which every part of `λ` occurs `d` times as often: the sizes of the Jordan
blocks of the unipotent class `u*` of `GL(dm)` of `u ∈ GL(m, D)` with the blocks `λ`, for a division
algebra `D` of degree `d`. The page says that the components of the partition are multiplied by `d`.
That holds for the dual partition, by which unipotent classes are also labelled, not for the sizes
of the blocks, where `1` would no longer go to `1`.
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered, pp. 167–168.
See more: arthur-intro-trace-formula, p. 168, unnumbered.
Catalogue: nt-con-transfer-u-u-of-general-conjugacy-classes-compatible-with-in. -/
def Nat.Partition.scale {m N : ℕ} (d : ℕ) (h : d * m = N) (p : Nat.Partition m) :
    Nat.Partition N where
  parts := d • p.parts
  parts_pos hi := p.parts_pos (Multiset.mem_of_mem_nsmul hi)
  parts_sum := by rw [Multiset.sum_nsmul, p.parts_sum, smul_eq_mul, h]

namespace TraceFormula

/-- `γ = σu ↦ γ* = σ*u*` on Jordan data, for `GL(m, D)` and `GL(n)` over `k`. The centralizer of a
semisimple `σ` is a product of groups `GL(m_{σ,i}, D_{σ,i})`, one for each factor `k_{σ,i}` of the
algebra `k[σ]` (`i ∈ B σ`), and that of `σ* = ssT σ` is the product of the `GL(d_{σ,i} m_{σ,i})`
over the same `k_{σ,i}` (`e σ`), `d_{σ,i}` the degree of `D_{σ,i}`. So `u` is a family of partitions
of the `m_{σ,i}`, each of which goes to its `Nat.Partition.scale`. The page has one factor only,
which is the case of a field `k[σ]`.
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered, pp. 167–168.
See more: arthur-intro-trace-formula, p. 168, unnumbered.
Catalogue: nt-con-transfer-u-u-of-general-conjugacy-classes-compatible-with-in. -/
def jordanClassTransfer {S S' : Type*} {B : S → Type*} {B' : S' → Type*} (m : ∀ σ, B σ → ℕ)
    (m' : ∀ σ, B' σ → ℕ) (ssT : S → S') (e : ∀ σ, B' (ssT σ) ≃ B σ) (d : ∀ σ, B σ → ℕ)
    (h : ∀ σ i, d σ (e σ i) * m σ (e σ i) = m' (ssT σ) i)
    (γ : Σ σ, ∀ i, Nat.Partition (m σ i)) : Σ σ', ∀ i, Nat.Partition (m' σ' i) :=
  ⟨ssT γ.1, fun i => (γ.2 (e γ.1 i)).scale (d γ.1 (e γ.1 i)) (h γ.1 i)⟩

open scoped Classical in
/-- `Φ_M(µ, γ)` for `γ ∈ M(ℝ)`. Let `T_M(ℝ)` run over the maximal tori of `M` (`𝒯`) that are compact
modulo `A_M(ℝ)` (`A`). For `γ ∈ T_M(ℝ) ∩ G_reg` (`reg`) it is
`|D^G_M(γ)|^{1/2} Σ_{π ∈ Π₂(µ)} Θ(π, γ)` (24.2), where `D^G_M = D^G / D^M`, the Weyl discriminants
of `Ad` on `𝔤`, `𝔪`. This function extends continuously to `T_M(ℝ)`: for the other `γ ∈ T_M(ℝ)` it
is the limit along `T_M(ℝ) ∩ G_reg`. If `γ` lies in no `T_M(ℝ)`, it is `0`.
See more: clay-harmonic-analysis-trace-formula, equation (24.2), pp. 159–160.
See more: arthur-intro-trace-formula, equation (24.2), pp. 159–160.
Catalogue: nt-def-the-archimedean-factor-m-r. -/
def archimedeanFactor {M P 𝔤 𝔪 : Type*} [Group M] [TopologicalSpace M] [AddCommGroup 𝔤]
    [Module ℝ 𝔤] [FiniteDimensional ℝ 𝔤] [AddCommGroup 𝔪] [Module ℝ 𝔪] [FiniteDimensional ℝ 𝔪]
    (adG : Representation ℝ M 𝔤) (adM : Representation ℝ M 𝔪) (𝒯 : Set (Subgroup M))
    (A : Subgroup M) (reg : Set M) (pkt : Finset P) (Θ : P → M → ℂ) (γ : M) : ℂ :=
  let Φ : M → ℂ := fun γ' =>
    (√|adG.weylDiscriminant γ' / adM.weylDiscriminant γ'| : ℂ) * ∑ π ∈ pkt, Θ π γ'
  if ∃ T ∈ 𝒯, T.IsEllipticIn ⊤ A ∧ γ ∈ T then
    if γ ∈ reg then Φ γ
    else limUnder (⨆ T ∈ {T ∈ 𝒯 | T.IsEllipticIn ⊤ A ∧ γ ∈ T}, 𝓝[T ∩ reg] γ) Φ
  else 0

/-- `h̄_M(γ) = δ_P(γ)^{1/2} ∫_K ∫_{N_P} ∫_{M_γ\M} h(k⁻¹m⁻¹γmnk)` on `G(𝔸_fin)`; `dk`, `dn` carried
by `K_fin`, `N_P(𝔸_fin)`; `M_γ\M` is `Q` with a section `s : Q → M`.
See more: clay-harmonic-analysis-trace-formula, equation (24.3), p. 160.
See more: arthur-intro-trace-formula, equation (24.3), p. 160.
Catalogue: nt-def-the-nonarchimedean-local-factor-h-m-and-its-normalization-h. -/
def unnormalizedLocalFactor {G Q : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Q]
    (dk dn : Measure G) (dm : Measure Q) (s : Q → G) (δ : G → ℝ) (h : G → ℂ) (γ : G) : ℂ :=
  (√(δ γ) : ℂ) * ∫ k, ∫ n, ∫ q, h (k⁻¹ * (s q)⁻¹ * γ * s q * n * k) ∂dm ∂dn ∂dk

/-- The normalised `h_M(γ) = |D_M(γ_fin)|^{1/2} h̄_M(γ)`, `D = D_M(γ_fin)`.
See more: clay-harmonic-analysis-trace-formula, equation (24.3), p. 160.
See more: arthur-intro-trace-formula, equation (24.3), p. 160.
Catalogue: nt-def-the-nonarchimedean-local-factor-h-m-and-its-normalization-h. -/
def normalizedLocalFactor {G Q : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Q]
    (dk dn : Measure G) (dm : Measure Q) (s : Q → G) (δ : G → ℝ) (D : ℝ) (h : G → ℂ) (γ : G) : ℂ :=
  unnormalizedLocalFactor dk dn dm s δ h γ * (√|D| : ℂ)

/-- `r_{P|Q}(π_ν) := r_{P*|Q*}(π*_ν)`: Langlands' factor `rStar` of `GL(n)` at the transfer `π*`.
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered (formula (25.1)).
See more: arthur-intro-trace-formula, equation (25.1).
Catalogue: nt-con-normalizing-factors-for-g-transported-from-g-gl-n. -/
def transferredNormalizingFactor {Par ParS Rep RepS X : Type*}
    (rStar : ParS → ParS → RepS → X → ℂ) (par : Par → ParS) (tr : Rep → RepS) (P Q : Par)
    (π : Rep) (ν : X) : ℂ := rStar (par P) (par Q) (tr π) ν

/-- `r_{Q|P}(τ_ν, π_ν) = r_{Q*|P*}(τ_{S,ν})⁻¹ r_{Q|P}(π_{S,ν})`, each a product over `v ∈ S`.
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered.
See more: arthur-intro-trace-formula, §25, unnumbered display, p. 171.
See more: arthur-intro-trace-formula, §25, unnumbered display, p. 171.
Catalogue: nt-con-g-m-family-r-q-p-built-from-the-ratio-r-q-p. -/
def normalizingRatio {V R X : Type*} (S : Finset V) (rStar r : V → R → X → ℂ) (Q : R) (ν : X) : ℂ :=
  (∏ v ∈ S, rStar v Q ν)⁻¹ * ∏ v ∈ S, r v Q ν

/-- The `(G,M)`-family `r_Q(Λ, τ_ν, π_ν, P) = δ_M(τ,π) r_{Q|P}(τ_{ν+Λ}, π_{ν+Λ}) r_Q|P(τ_ν,π_ν)⁻¹`.
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered.
See more: arthur-intro-trace-formula, §25, unnumbered display, p. 171.
See more: arthur-intro-trace-formula, §25, unnumbered display, p. 171.
Catalogue: nt-con-g-m-family-r-q-p-built-from-the-ratio-r-q-p. -/
def ratioFamily {V R X : Type*} [Add X] (δM : ℂ) (S : Finset V) (rStar r : V → R → X → ℂ) (ν : X)
    (Q : R) (Λ : X) : ℂ :=
  δM * normalizingRatio S rStar r Q (ν + Λ) * (normalizingRatio S rStar r Q ν)⁻¹

/-- `f_R` picks out `pkt = Π₂(µ∨)`: `f_{R,G}(π) = fG f π` is `1` on `pkt`, `0` at other `π ∈ Ptemp`.
See more: clay-harmonic-analysis-trace-formula, equation (24.7) and surrounding text, p. 161.
See more: arthur-intro-trace-formula, §24, unnumbered, equation (24.7).
Catalogue: nt-con-the-pseudocoefficient-f-r-of-a-discrete-series-packet. -/
def IsPseudocoefficient {H P : Type*} (fG : H → P → ℂ) (Ptemp pkt : Set P) (f : H) : Prop :=
  ∀ π ∈ Ptemp, fG f π = pkt.indicator 1 π

/-- `f = (f_R h)|_{G(𝔸)^1}`: `x ↦ f_R(x_ℝ) h(x_fin)` on `A₁ = G(𝔸)^1 ⊆ G(ℝ) × G(𝔸_fin)`.
See more: clay-harmonic-analysis-trace-formula, equation (24.7) and surrounding text, p. 161.
See more: arthur-intro-trace-formula, §24, unnumbered, equation (24.7).
Catalogue: nt-con-the-pseudocoefficient-f-r-of-a-discrete-series-packet. -/
def normOneProduct {G₁ G₂ : Type*} (A₁ : Set (G₁ × G₂)) (fR : G₁ → ℂ) (h : G₂ → ℂ) : A₁ → ℂ :=
  fun x => fR x.1.1 * h x.1.2

/-- `a_{M,E}(γ) := a^{M*}(γ*)` (`a = a^{M*}`), `star γ = γ*` the correspondence `Γ(M) → Γ(M*)`.
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered (formulas (25.2) and (25.3)).
See more: arthur-intro-trace-formula, equations (25.2), (25.3).
Catalogue: nt-con-the-transferred-coefficients-a-m-e-and-weighted-orbital-inte. -/
def transferredCoefficient {Γ Γ' : Type*} (a : Γ' → ℂ) (star : Γ → Γ') (γ : Γ) : ℂ := a (star γ)

/-- `I^E_M(γ, f) := I_{M*}(γ*, f*)`, `star γ = γ*`, `fStar f = f*`.
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered (formulas (25.2) and (25.3)).
See more: arthur-intro-trace-formula, equations (25.2), (25.3).
Catalogue: nt-con-the-transferred-coefficients-a-m-e-and-weighted-orbital-inte. -/
def transferredOrbitalIntegral {Γ ΓS H HS : Type*} (IStar : ΓS → HS → ℂ) (star : Γ → ΓS)
    (fStar : H → HS) (γ : Γ) (f : H) : ℂ := IStar (star γ) (fStar f)

/-- `Π^E_{t,disc}(G)`: constituents `cons` of `σ_ν^G`, `σ ∈ Π_{t,unit}(M(𝔸)^1)`, with
`a^{M,E}_disc(σ) ≠ 0` and `s σ_ν = σ_ν` (`tw M σ ν = σ_ν`) for some `s ∈ W^G(𝔞_M)_reg`.
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered.
Catalogue: nt-def-modified-discrete-and-full-spectral-sets-pi-e-t-disc-g-and-p. -/
def modifiedDiscreteSet {Lv D : Type*} {Pu Y W T : Lv → Type*} [∀ M, SMul (W M) (T M)]
    (aE : ∀ M, Pu M → ℂ) (Wreg : ∀ M, Set (W M)) (tw : ∀ M, Pu M → Y M → T M)
    (cons : ∀ M, Pu M → Y M → Set D) : Set D :=
  {π | ∃ M σ ν, aE M σ ≠ 0 ∧ (∃ s ∈ Wreg M, s • tw M σ ν = tw M σ ν) ∧ π ∈ cons M σ ν}

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {V : Type*} {Gv : V → Type*}
  [∀ v, Group (Gv v)] {W : ∀ v, Subgroup (Gv v) → Type*} [∀ v L, AddCommGroup (W v L)]
  [∀ v L, Module ℂ (W v L)] (fin : Set V) (𝓛 : ∀ v, Set (Subgroup (Gv v)))
  (M : ∀ v, Subgroup (Gv v)) (desc : ∀ v L, H →ₗ[ℂ] W v L)

open scoped Classical in
/-- `H(G(F_v))^0`: finite `v`: `f` with `f_G(zu) = 0`, `z ∈ A_G(F_v)`, `u ≠ 1` unipotent; else all.
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered.
See more: arthur-intro-trace-formula, §25, unnumbered, pp. 175-176.
Catalogue: nt-def-subspace-h-g-f-v-0-of-test-functions-vanishing-at-non-centra. -/
def vanishingSubspace {F G : Type*} [Field F] [Group G] (v : AbsoluteValue F ℝ)
    (fG : H →ₗ[ℂ] G → ℂ) (AG unip : Set G) : Submodule ℂ H := if IsNonarchimedean v then
  ⨅ (z ∈ AG) (u ∈ unip) (_ : u ≠ 1), LinearMap.ker (LinearMap.proj (z * u) ∘ₗ fG) else ⊤

/-- `f` is `M`-cuspidal at `v`: `f_{v,L} = desc L f = 0` for `L ∈ 𝓛` containing no conjugate of `M`.
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered.
See more: arthur-intro-trace-formula, §25, unnumbered, p. 176.
Catalogue: nt-def-m-cuspidal-subspaces-h-g-a-m-and-h-g-a-m-0. -/
def mCuspidalAt {Gv : Type*} [Group Gv] {W : Subgroup Gv → Type*} [∀ L, AddCommGroup (W L)]
    [∀ L, Module ℂ (W L)] (𝓛 : Set (Subgroup Gv)) (M : Subgroup Gv) (desc : ∀ L, H →ₗ[ℂ] W L) :
    Submodule ℂ H :=
  ⨅ L ∈ 𝓛, ⨅ (_ : ¬ ∃ g : Gv, M.map (MulAut.conj g).toMonoidHom ≤ L), LinearMap.ker (desc L)

/-- `H(G(𝔸), M)`: spanned by the `f` that are `M`-cuspidal at two finite places `v ≠ w` (`fin`).
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered.
See more: arthur-intro-trace-formula, §25, unnumbered, p. 176.
Catalogue: nt-def-m-cuspidal-subspaces-h-g-a-m-and-h-g-a-m-0. -/
def mCuspidalSubspace : Submodule ℂ H := ⨆ (v ∈ fin) (w ∈ fin) (_ : v ≠ w),
  mCuspidalAt (𝓛 v) (M v) (desc v) ⊓ mCuspidalAt (𝓛 w) (M w) (desc w)

/-- `H(G(𝔸), M)^0`: `f ∈ H(G(𝔸), M) ∩ H0` with `f(g) = 0` if `g_v ∈ A_G(F_v)` at all finite `v`.
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered.
See more: arthur-intro-trace-formula, §25, unnumbered, p. 176.
Catalogue: nt-def-m-cuspidal-subspaces-h-g-a-m-and-h-g-a-m-0. -/
def mCuspidalZeroSubspace {GA : Type*} (H0 : Submodule ℂ H) (ev : H →ₗ[ℂ] GA → ℂ)
    (comp : ∀ v, GA → Gv v) (AG : ∀ v, Set (Gv v)) : Submodule ℂ H :=
  mCuspidalSubspace fin 𝓛 M desc ⊓ H0 ⊓
    ⨅ (g : GA) (_ : ∀ v ∈ fin, comp v g ∈ AG v), LinearMap.ker (LinearMap.proj g ∘ₗ ev)

end TraceFormula
