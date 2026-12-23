import Canon.NumberTheory.Automorphic.TraceFormula.Combinatorics
import Canon.NumberTheory.Automorphic.AutomorphicRepresentation
import Canon.NumberTheory.Automorphic.TraceFormula.Cuspidal
import Canon.NumberTheory.Automorphic.EisensteinSeries.GLTwo
import Canon.RepresentationTheory.Lie.HarishChandraIsomorphism
import Canon.RepresentationTheory.Smooth.Tempered

noncomputable section

open MeasureTheory

namespace AutomorphicForm

variable {G : Type*} [Group G]

/-- `H_P`: the measurable `φ` on `N_P(𝔸) M_P(ℚ) A_P(ℝ)⁰ \ G(𝔸)` (`N`, `Γ`, `A`) with every
`φ_x : m ↦ φ(m x)` in `L²_disc(M_P(ℚ)\M_P(𝔸)¹)` (`D`, on `M₁`) and
`‖φ‖² = ∫_K ∫_{M_P(ℚ)\M_P(𝔸)¹} |φ(m k)|² dm dk < ∞` (`dm = μ`, `dk`).
See more: clay-harmonic-analysis-trace-formula, §7, unnumbered.
Catalogue: nt-def-the-hilbert-space-h-p. -/
def parabolicInducedSpace [MeasurableSpace G] (N Γ A : Subgroup G) {M₁ K : Subgroup G}
    (D : Submodule ℂ (M₁ → ℂ)) (μ : Measure M₁) (dk : Measure K) [SFinite dk] :
    Submodule ℂ (G → ℂ) where
  carrier := {φ | (∀ y ∈ N ⊔ Γ ⊔ A, ∀ x, φ (y * x) = φ x) ∧ Measurable φ ∧
    (∀ x, (fun m : M₁ => φ (m * x)) ∈ D) ∧ MemLp (fun p : M₁ × K => φ (p.1 * p.2)) 2 (μ.prod dk)}
  zero_mem' := ⟨fun _ _ _ => rfl, measurable_zero, fun _ => D.zero_mem, MemLp.zero⟩
  add_mem' := fun {f g} hf hg => ⟨fun y hy x => by simp only [Pi.add_apply, hf.1 y hy, hg.1 y hy],
    hf.2.1.add hg.2.1, fun x => D.add_mem (hf.2.2.1 x) (hg.2.2.1 x), hf.2.2.2.add hg.2.2.2⟩
  smul_mem' := fun c f hf => ⟨fun y hy x => by simp only [Pi.smul_apply, hf.1 y hy],
    hf.2.1.const_smul c, fun x => D.smul_mem c (hf.2.2.1 x), hf.2.2.2.const_smul c⟩

/-- `H_{P,χ,π} = H_{P,χ} ∩ H_{P,π}`: the `φ ∈ H_{P,χ}` (`Hχ`) in `H_P` (`HP`) with every
`φ_x : m ↦ φ(m x)` in the `π`-isotypic part of `L²_disc` (`D`): `isotypicSubspace` for the right
translation action `(m · f)(y) = f(y m)`, the sum of the right-translation-stable `W ≤ D` isomorphic
to `π`. `I_{P,χ,π}(λ,f)` is `I_{P,χ}(λ,f).domRestrict` to this space.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 116-117.
See more: arthur-intro-trace-formula, §20, p. 116, unnumbered.
Catalogue: nt-con-isotypic-decomposition-h-p-h-p. -/
def parabolicInducedIsotypic (HP Hχ : Submodule ℂ (G → ℂ)) {M₁ : Subgroup G} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (π : Representation ℂ M₁ V) (D : Submodule ℂ (M₁ → ℂ)) :
    Submodule ℂ (G → ℂ) :=
  Hχ ⊓ HP ⊓ ⨅ x : G, Submodule.comap (LinearMap.funLeft ℂ ℂ fun m : M₁ => (m : G) * x)
    (AutomorphicRepresentation.isotypicSubspace (fun m => π m) (fun m f y => f (y * m)) D)

/-- The Eisenstein series (7.1) `E(x,φ,λ) = Σ_{δ ∈ P(ℚ)\G(ℚ)} φ(δx) e^{(λ+ρ_P)(H_P(δx))}`
(`Pℚ ≤ Gℚ`, `λ = ν`, `ρ = ρ_P`, `H = H_P`), the summand left `P(ℚ)`-invariant by `hφ`, `hH`.
See more: clay-harmonic-analysis-trace-formula, equation (7.1).
See more: arthur-intro-trace-formula, equation (7.1), §7, p. 33.
See more: stein-modular-forms-computational, §A.2.6, unnumbered.
Catalogue: nt-def-eisenstein-series. -/
def eisensteinSeries {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞] (Gℚ Pℚ : Subgroup G) (H : G → 𝔞)
    (hH : ∀ p ∈ Pℚ, ∀ y, H (p * y) = H y) (ρ : Module.Dual ℝ 𝔞) (ν : 𝔞 →ₗ[ℝ] ℂ) (φ : G → ℂ)
    (hφ : ∀ p ∈ Pℚ, ∀ y, φ (p * y) = φ y) (x : G) : ℂ :=
  ∑' δ : Quotient (QuotientGroup.rightRel (Pℚ.subgroupOf Gℚ)), Quotient.lift
    (fun δ : Gℚ => φ (δ * x) * Complex.exp (ν (H (δ * x)) + ρ (H (δ * x)))) (fun a b hab => by
      have hp := Subgroup.mem_subgroupOf.1 (QuotientGroup.rightRel_apply.1 hab)
      have e : (b : G) * x = ((b * a⁻¹ : Gℚ) : G) * (a * x) := by
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc, inv_mul_cancel_left]
      rw [e, hφ _ hp, hH _ hp]) δ

/-- Langlands' intertwining operator (7.2): `(M(s,λ)φ)(x) = ∫ φ(w⁻¹nx) e^{(λ+ρ_P)(H_P(w⁻¹nx))}
e^{-(sλ+ρ_{P'})(H_{P'}(x))} dn` over `(N' ∩ w N w⁻¹)\N'` (`N = N_P(𝔸)`, `N' = N_{P'}(𝔸)`, `μ`),
`w = w_s`, `sλ = λ ∘ s⁻¹`, `H = H_P`, `H' = H_{P'}`, `φ` `E`-valued and left `N`-invariant.
See more: clay-harmonic-analysis-trace-formula, equation (7.2).
See more: arthur-intro-trace-formula, equation (7.2), §7, p. 34.
Catalogue: nt-def-langlands-intertwining-operator. -/
def langlandsIntertwining [MeasurableSpace G] {E 𝔞 𝔞' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [AddCommGroup 𝔞] [Module ℝ 𝔞] [AddCommGroup 𝔞'] [Module ℝ 𝔞']
    (N N' : Subgroup G) (w : G) (μ : Measure (Quotient (QuotientGroup.rightRel
      ((N' ⊓ N.comap (MulAut.conj w⁻¹).toMonoidHom).subgroupOf N'))))
    (H : G → 𝔞) (hH : ∀ n ∈ N, ∀ y, H (n * y) = H y) (H' : G → 𝔞') (ρ : Module.Dual ℝ 𝔞)
    (ρ' : Module.Dual ℝ 𝔞') (s : 𝔞 ≃ₗ[ℝ] 𝔞') (ν : 𝔞 →ₗ[ℝ] ℂ) (φ : G → E)
    (hφ : ∀ n ∈ N, ∀ y, φ (n * y) = φ y) (x : G) : E :=
  ∫ q, Quotient.lift (fun n : N' => Complex.exp (ν (H (w⁻¹ * n * x)) + ρ (H (w⁻¹ * n * x)) -
      (ν (s.symm (H' x)) + ρ' (H' x))) • φ (w⁻¹ * n * x)) (fun a b hab => by
    have hm : w⁻¹ * ((b : G) * (a : G)⁻¹) * w ∈ N := by
      simpa only [map_inv, MulEquiv.toMonoidHom_eq_coe, Subgroup.coe_mul, InvMemClass.coe_inv,
        Subgroup.mem_comap, MonoidHom.coe_coe, MulAut.inv_apply, MulAut.conj_symm_apply] using
        (Subgroup.mem_inf.1 (Subgroup.mem_subgroupOf.1 (QuotientGroup.rightRel_apply.1 hab))).2
    have e : w⁻¹ * (b : G) * x = w⁻¹ * ((b : G) * (a : G)⁻¹) * w * (w⁻¹ * a * x) := by
      simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]
    rw [e, hφ _ hm, hH _ hm]) q ∂μ

/-- `M(w̃_s, π_λ) : I_P(π_λ) → I_Q(sπ_λ)` on the induced model (`V`-valued `φ`, left
`N_P(𝔸)`-invariant, `φ(m x) = e^{(λ+ρ_P)(H_P(m))} π(m) φ(x)`): `(Mφ)(x) = ∫ φ(w̃⁻¹ n x) dn` over
`(N_Q(𝔸) ∩ w̃ N_P(𝔸) w̃⁻¹)\N_Q(𝔸)`, `w̃ = w̃_s ∈ K`; (7.2) without exponential factors.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered, p. 87.
Catalogue: nt-con-intertwining-operator-m-w-s-between-induced-representations. -/
def inducedIntertwining [MeasurableSpace G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (N N' : Subgroup G) (w : G) (μ : Measure (Quotient (QuotientGroup.rightRel
      ((N' ⊓ N.comap (MulAut.conj w⁻¹).toMonoidHom).subgroupOf N'))))
    (φ : G → V) (hφ : ∀ n ∈ N, ∀ y, φ (n * y) = φ y) : G → V :=
  langlandsIntertwining N N' w μ (0 : G → ℝ) (fun _ _ _ => rfl) (0 : G → ℝ) 0 0
    (LinearEquiv.refl ℝ ℝ) 0 φ hφ

/-- The local intertwining operator `J_{Q|P}(π_{v,λ}) : H_P(π_v) → H_Q(π_v)` on `G = G(F_v)`:
`∫ φ(n x) e^{(λ+ρ_P)(H_P(n x))} e^{-(λ+ρ_Q)(H_Q(x))} dn` over `(N_Q ∩ N_P)\N_Q` (`NQ`, `NP`, `μ`),
`P, Q ∈ 𝒫(M)`, `H_P, H_Q` valued in `𝔞_M`, `λ = ν`: (7.2) with `w = 1` and `s = 1`.
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, pp. 134-135.
See more: arthur-intro-trace-formula, §21, p. 135, unnumbered.
Catalogue: nt-con-local-intertwining-operator. -/
def localIntertwining [MeasurableSpace G] {E 𝔞 : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [AddCommGroup 𝔞] [Module ℝ 𝔞] (NP NQ : Subgroup G) (μ : Measure (Quotient
      (QuotientGroup.rightRel ((NQ ⊓ NP.comap (MulAut.conj (1 : G)⁻¹).toMonoidHom).subgroupOf NQ))))
    (HP : G → 𝔞) (hH : ∀ n ∈ NP, ∀ y, HP (n * y) = HP y) (HQ : G → 𝔞) (ρP ρQ : Module.Dual ℝ 𝔞)
    (ν : 𝔞 →ₗ[ℝ] ℂ) (φ : G → E) (hφ : ∀ n ∈ NP, ∀ y, φ (n * y) = φ y) : G → E :=
  langlandsIntertwining NP NQ 1 μ HP hH HQ ρP ρQ (LinearEquiv.refl ℝ 𝔞) ν φ hφ

end AutomorphicForm

namespace LieAlgebra

open LieModule UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A reductive `𝔤` (`L`) presented by the caller as `𝔷 ⊕ 𝔤_ss`: a linear map `centre : 𝔷 → 𝔤`
(`Z`) onto central elements and a Lie map `semisimple : 𝔤_ss → 𝔤` (`S`) with
`(X, Y) ↦ centre X + semisimple Y` bijective, so that `𝔤 ≅ 𝔷 × 𝔤_ss` as Lie algebras. The
semisimplicity `[IsKilling K S]` is imposed where the presentation is used.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 118.
Catalogue: nt-def-infinitesimal-character. -/
structure ReductiveSplitting (K Z S L : Type*) [CommRing K] [AddCommGroup Z] [Module K Z]
    [LieRing S] [LieAlgebra K S] [LieRing L] [LieAlgebra K L] where
  /-- The inclusion of the centre `𝔷 → 𝔤`. -/
  centre : Z →ₗ[K] L
  /-- The inclusion of the semisimple part `𝔤_ss → 𝔤`. -/
  semisimple : S →ₗ⁅K⁆ L
  centre_central : ∀ (x : Z) (y : L), ⁅centre x, y⁆ = 0
  bijective : Function.Bijective fun p : Z × S => centre p.1 + semisimple p.2

namespace ReductiveSplitting

section

variable {K Z S L : Type*} [Field K] [CharZero K] [AddCommGroup Z] [Module K Z] [LieRing S]
  [LieAlgebra K S] [IsKilling K S] [FiniteDimensional K S] [LieRing L] [LieAlgebra K L]
  (D : ReductiveSplitting K Z S L) (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
  [IsTriangularizable K H S] (b : (IsKilling.rootSystem H).Base) {V : Type*} [AddCommGroup V]
  [Module K V]

/-- The infinitesimal character `ν_{π∞}` of a `U(𝔤)`-module `V` (the Harish-Chandra module of
`π∞`), `𝔤 = 𝔷 ⊕ 𝔤_ss` (`D`) reductive with Cartan `𝔥 = 𝔷 ⊕ 𝔥_ss` (`𝔥_ss = H`, base `b`): the
`λ ∈ 𝔥^*` with `z v = χ_λ(z) v` for `z ∈ Z∞ = Z(U(𝔤)) = S(𝔷) ⊗ Z(U(𝔤_ss))`, where
`χ_λ = λ|_𝔷 ⊗ χ_{λ_ss}` and `χ_{λ_ss}(z) = h(z, λ_ss)` is the Harish-Chandra map of `𝔤_ss`
evaluated at `λ_ss = λ|_{𝔥_ss}`; imposed on the generators `𝔷` and `Z(U(𝔤_ss))`, `ρ` being an
algebra map. A `W`-orbit when `V` has an infinitesimal character.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 118.
See more: arthur-intro-trace-formula, §20, p. 118, unnumbered.
Catalogue: nt-def-infinitesimal-character. -/
def infinitesimalCharacterOrbit (ρ : UniversalEnvelopingAlgebra K L →ₐ[K] Module.End K V) :
    Set (Module.Dual K (Z × H)) :=
  {l | (∀ (x : Z) (v : V), ρ (ι K (D.centre x)) v = l (x, 0) • v) ∧
    ∀ (z : Subalgebra.center K (UniversalEnvelopingAlgebra K S)) (v : V),
      ρ (lift K ((ι K).comp D.semisimple) z) v =
        IsKilling.infinitesimalCharacter H b (l.comp (LinearMap.inr K Z H)) z • v}

end

end ReductiveSplitting

/-- A real form `𝔥` (`h`, Euclidean) of the Cartan `𝔥_ℂ = 𝔷 ⊕ 𝔥_ss` (`Z × H`), supplied by the
caller: `𝔥_ℂ = 𝔥 ⊕ i𝔥`, together with `𝔞_G ⊆ 𝔥` lying in the centre `𝔷`.
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, p. 138.
Catalogue: nt-def-infinitesimal-character-2. -/
structure CartanRealForm (h Z H : Type*) [NormedAddCommGroup h] [InnerProductSpace ℝ h]
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup H] [Module ℂ H] where
  /-- The real form `𝔥 → 𝔥_ℂ`. -/
  toLinearMap : h →ₗ[ℝ] Z × H
  bijective : Function.Bijective fun p : h × h => toLinearMap p.1 + Complex.I • toLinearMap p.2
  /-- `𝔞_G ⊆ 𝔥`. -/
  aG : Submodule ℝ h
  aG_central : ∀ a ∈ aG, (toLinearMap a).2 = 0

namespace CartanRealForm

variable {h Z H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℝ h] [AddCommGroup Z]
  [Module ℂ Z] [AddCommGroup H] [Module ℂ H]

/-- `i𝔞_G^* ⊆ 𝔥_ℂ^*`: the `ℂ`-linear `l` restricting to `x ↦ i⟨a, x⟩` on the real form `𝔥`, for
some `a ∈ 𝔞_G` (`𝔞_G^* ⊆ 𝔥^*` identified with `𝔞_G ⊆ 𝔥` by the inner product).
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, p. 138.
Catalogue: nt-def-infinitesimal-character-2. -/
def imaginarySplitCentreDual (F : CartanRealForm h Z H) :
    Submodule ℝ (Module.Dual ℂ (Z × H)) where
  carrier := {l | ∃ a ∈ F.aG, ∀ x, l (F.toLinearMap x) = Complex.I * (inner ℝ a x : ℝ)}
  zero_mem' := ⟨0, F.aG.zero_mem, fun x => by
    simp only [LinearMap.zero_apply, inner_zero_left, Complex.ofReal_zero, mul_zero]⟩
  add_mem' := by
    rintro l l' ⟨a, ha, hl⟩ ⟨a', ha', hl'⟩
    exact ⟨a + a', F.aG.add_mem ha ha', fun x => by
      simp only [LinearMap.add_apply, hl, hl', inner_add_left, Complex.ofReal_add, mul_add]⟩
  smul_mem' := by
    rintro c l ⟨a, ha, hl⟩
    refine ⟨c • a, F.aG.smul_mem c ha, fun x => ?_⟩
    simp only [LinearMap.smul_apply, hl, real_inner_smul_left, Complex.ofReal_mul,
      Complex.real_smul]
    ring

end CartanRealForm

namespace ReductiveSplitting

variable {Z S L h : Type*} [AddCommGroup Z] [Module ℂ Z] [LieRing S] [LieAlgebra ℂ S]
  [IsKilling ℂ S] [FiniteDimensional ℂ S] [LieRing L] [LieAlgebra ℂ L]
  (D : ReductiveSplitting ℂ Z S L) (H : LieSubalgebra ℂ S) [H.IsCartanSubalgebra]
  [IsTriangularizable ℂ H S] (b : (IsKilling.rootSystem H).Base) [NormedAddCommGroup h]
  [InnerProductSpace ℝ h] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The archimedean infinitesimal character `ν_π = X_π + iY_π ∈ 𝔥_ℂ^*/i𝔞_G^*` of
`π ∈ Π_unit(M(𝔸)¹)`: the image of `ν_{π∞}` (`V`, `ρ`) in the quotient by
`i𝔞_G^* = F.imaginarySplitCentreDual`, `F` a real form `𝔥 ⊇ 𝔞_G` of `𝔥_ℂ`. A representative
`ν` restricts to `𝔥 →L[ℝ] ℂ` on the real form, to which `infinitesimalCharacterParts` applies.
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, p. 138.
Catalogue: nt-def-infinitesimal-character-2. -/
def archimedeanInfinitesimalCharacter (F : CartanRealForm h Z H)
    (ρ : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] Module.End ℂ V) :
    Set (Module.Dual ℂ (Z × H) ⧸ F.imaginarySplitCentreDual) :=
  {q | ∃ l ∈ D.infinitesimalCharacterOrbit H b ρ, F.imaginarySplitCentreDual.mkQ l = q}

end ReductiveSplitting

end LieAlgebra

namespace AutomorphicRepresentation

/-- `(X_π, Y_π)` for a representative `ν ∈ 𝔥_ℂ^*` (`𝔥 →L[ℝ] ℂ`) of `ν_π`, `𝔥^* ≅ 𝔥` by the inner
product: `X_π` the real part, `Y_π` the smallest point of (imaginary part) `+ 𝔞_P^*` (`a`), i.e.
the orthogonal projection of the imaginary part to `aᗮ`.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, pp. 119-120.
See more: arthur-intro-trace-formula, §20, pp. 119-120, unnumbered.
Catalogue: nt-con-real-and-imaginary-parts-x-y-of-the-infinitesimal-character. -/
def infinitesimalCharacterParts {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℝ h]
    [CompleteSpace h] (a : Submodule ℝ h) [a.HasOrthogonalProjection] (ν : h →L[ℝ] ℂ) : h × h :=
  ((InnerProductSpace.toDual ℝ h).symm (Complex.reCLM.comp ν),
    aᗮ.starProjection ((InnerProductSpace.toDual ℝ h).symm (Complex.imCLM.comp ν)))

/-- A spectral class `χ` (pairs `(P, π)`, `π ∈ R P`) is unramified: for every `(P, π) ∈ χ` the
stabiliser of `π` in `W(𝔞_P, 𝔞_P)` (`W P`) is `{1}`.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered, p. 86.
See more: arthur-intro-trace-formula, p. 86, unnumbered, prose.
Catalogue: nt-def-unramified-spectral-class-x. -/
def IsUnramifiedClass {ι : Type*} {W R : ι → Type*} [∀ i, Group (W i)]
    [∀ i, MulAction (W i) (R i)] (χ : Set (Σ i, R i)) : Prop :=
  ∀ p ∈ χ, MulAction.stabilizer (W p.1) p.2 = ⊥

end AutomorphicRepresentation
