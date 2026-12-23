import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing
import Canon.NumberTheory.PAdicHodge.Thickening
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Kaehler.Basic

universe u v

open Filter TensorProduct WittVector

noncomputable section

/-- The usual `p`-adic log `log a = Σ_{n≥1} (-1)^{n+1} (a⁺ - 1)^n / n` of `a ∈ Oˣ`, `a = [ā] a⁺`,
`[·] = τ` the Teichmüller section of `O → O/I`, as the limit in `A` of the partial sums.
See more: fontaine-corps-periodes, n° 4.2.1.
Catalogue: nt-def-p-adic-logarithm. -/
def Units.padicLog {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] [Algebra ℚ A]
    [TopologicalSpace A] (I : Ideal O) (τ : O ⧸ I →* O) (a : Oˣ) : A :=
  limUnder atTop fun N : ℕ => ∑ n ∈ Finset.range N, algebraMap ℚ A ((-1) ^ n / (n + 1)) *
    algebraMap O A ((a : O) * τ (Ideal.Quotient.mk I ((a⁻¹ : Oˣ) : O)) - 1) ^ (n + 1)

section TateModule
variable (p : ℕ) [Fact p.Prime] (T : Type*) [AddCommGroup T]

local notation "𝐐" => ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])

/-- The Tate module `T_p(T) = Hom(ℚ_p/ℤ_p, T)` of an abelian group `T` (the `Hom` form of
`AddCommGroup.tateModule T p = lim_n T[pⁿ]`).
See more: fontaine-corps-periodes, 1.4.1.
Catalogue: nt-not-tate-module-and-tate-twist. -/
def AddCommGroup.HomTateModule : Type _ := 𝐐 →+ T
deriving AddCommGroup

set_option backward.isDefEq.respectTransparency false in
/-- The `ℤ_p`-module structure of `T_p(T)` from `ℤ_p` acting on `ℚ_p/ℤ_p`: `(c • f)(x) = f(c x)`.
See more: fontaine-corps-periodes, 1.4.1.
Catalogue: nt-not-tate-module-and-tate-twist. -/
instance AddCommGroup.HomTateModule.instModule : Module ℤ_[p] (HomTateModule p T) :=
  Module.compHom (R := ℤ_[p]ᵈᵐᵃ) (𝐐 →+ T) (RingEquiv.toOpposite ℤ_[p]).toRingHom

/-- `ℤ_p(1) = T_p(K^×)` for a field `K` (Fontaine: `K = K̄`).
See more: fontaine-corps-periodes, 1.4.1.
Catalogue: nt-not-tate-module-and-tate-twist. -/
abbrev AddCommGroup.HomTateModule.cyclotomic (K : Type*) [Field K] :=
  HomTateModule p (Additive Kˣ)

/-- `V_p(T) = ℚ_p ⊗_{ℤ_p} T_p(T)`.
See more: fontaine-corps-periodes, 1.4.1.
Catalogue: nt-not-tate-module-and-tate-twist. -/
abbrev AddCommGroup.RationalTateModule : Type _ := ℚ_[p] ⊗[ℤ_[p]] AddCommGroup.HomTateModule p T

/-- The Tate twist `M(1) = M ⊗_{ℤ_p} ℤ_p(1)` of a `ℤ_p`-module `M`, `ℤ_p(1) = T_p(K^×)`.
See more: fontaine-corps-periodes, 1.4.1.
Catalogue: nt-not-tate-module-and-tate-twist. -/
abbrev Module.TateTwist (K : Type*) [Field K] (M : Type*) [AddCommGroup M] [Module ℤ_[p] M] :=
  M ⊗[ℤ_[p]] AddCommGroup.HomTateModule.cyclotomic p K
end TateModule

section AinfK
variable (A : Type u) (V : Type v) [CommRing A] [CommRing V] [Algebra A V] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : V)] [IsAdicComplete (Ideal.span {(p : V)}) V]

/-- `A_{inf,K} = K ⊗_{O_K} A_inf = A_inf[1/p]` (`A = O_K`, `V = O_C`, `A_inf = A_inf(V/A)`).
See more: fontaine-corps-periodes, 1.5.1.
Catalogue: nt-def-the-ring-a-inf-k-and-the-extended-projection. -/
abbrev RelativeAinf.InvertP : Type (max u v) := Localization.Away (p : RelativeAinf A V p)

/-- The extension `θ : A_{inf,K} → V[1/p] (= C)` of `θ : A_inf → V`; `J_K` is its `RingHom.ker`.
See more: fontaine-corps-periodes, 1.5.1.
Catalogue: nt-def-the-ring-a-inf-k-and-the-extended-projection. -/
def RelativeAinf.thetaInvertP :
    Localization.Away (p : RelativeAinf A V p) →+* Localization.Away (p : V) :=
  Localization.awayLift ((algebraMap V _).comp (RelativeAinf.theta A V p)) (p : RelativeAinf A V p)
    (by simpa only [RingHom.comp_apply, map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (p : V))
end AinfK

section SplitExtension
variable (p : ℕ) (B M : Type*) [CommRing B] [AddCommGroup M] [Module B M]

/-- The sequences `(u_n)_{n ∈ ℕ}` in `M` with `p u_{n+1} = u_n` (1.4.7's `V_p(Ω)` for `M = Ω`).
See more: fontaine-corps-periodes, 1.4.7 (labelled 'Remarque').
Catalogue: nt-con-the-split-square-zero-extension-a-c-1-o-c-and-the-resulting. -/
def Module.pPowerCompatible : Submodule B (ℕ → M) where
  carrier := {u | ∀ n, p • u (n + 1) = u n}
  add_mem' hu hv n := by simp only [Pi.add_apply, smul_add, hu n, hv n]
  zero_mem' n := by simp only [Pi.zero_apply, smul_zero]
  smul_mem' c u hu n := by simp only [Pi.smul_apply, smul_comm p c, hu n]

/-- The right action of `B` on `V_p(M)`, equal to the left one.
See more: fontaine-corps-periodes, 1.4.7 (labelled 'Remarque').
Catalogue: nt-con-the-split-square-zero-extension-a-c-1-o-c-and-the-resulting. -/
instance Module.pPowerCompatible.instModuleOpposite : Module Bᵐᵒᵖ (pPowerCompatible p B M) :=
  Module.compHom _ (RingEquiv.toOpposite B).symm.toRingHom

/-- `V_p(M)` is a symmetric `B`-bimodule.
See more: fontaine-corps-periodes, 1.4.7 (labelled 'Remarque').
Catalogue: nt-con-the-split-square-zero-extension-a-c-1-o-c-and-the-resulting. -/
instance Module.pPowerCompatible.instIsCentralScalar : IsCentralScalar B (pPowerCompatible p B M) :=
  ⟨fun _ _ => rfl⟩

variable (A : Type*) [CommRing A] [Algebra A B]
/-- `A = V_p(Ω) ⊕ O_K̄`, the trivial square-zero extension of `B = O_K̄` by `V_p(Ω_{B/A})`.
See more: fontaine-corps-periodes, 1.4.7 (labelled 'Remarque').
Catalogue: nt-con-the-split-square-zero-extension-a-c-1-o-c-and-the-resulting. -/
abbrev KaehlerDifferential.SplitExtension := TrivSqZeroExt B (Module.pPowerCompatible p B Ω[B⁄A])

/-- `A_0 ⊆ A`, the pairs `(ω, a)` with `ω_0 = da`; `Â_0` is its `AdicCompletion` for `(p)`.
See more: fontaine-corps-periodes, 1.4.7 (labelled 'Remarque').
Catalogue: nt-con-the-split-square-zero-extension-a-c-1-o-c-and-the-resulting. -/
def KaehlerDifferential.splitExtensionZero : Subring (SplitExtension p B A) where
  carrier := {x | (x.snd : ℕ → Ω[B⁄A]) 0 = KaehlerDifferential.D A B x.fst}
  mul_mem' {x y} hx hy := by
    change x.fst • (y.snd : ℕ → Ω[B⁄A]) 0 + y.fst • (x.snd : ℕ → Ω[B⁄A]) 0 = _
    rw [hx, hy, TrivSqZeroExt.fst_mul, Derivation.leibniz]
  one_mem' := (Derivation.map_one_eq_zero _).symm
  add_mem' {x y} hx hy := by
    change (x.snd : ℕ → Ω[B⁄A]) 0 + (y.snd : ℕ → Ω[B⁄A]) 0 = _
    rw [hx, hy, TrivSqZeroExt.fst_add, map_add]
  zero_mem' := (map_zero (KaehlerDifferential.D A B)).symm
  neg_mem' {x} hx := by
    change -(x.snd : ℕ → Ω[B⁄A]) 0 = _
    rw [hx, TrivSqZeroExt.fst_neg, map_neg]
end SplitExtension

section DeRham
variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

local notation "𝕃" => Localization.Away (p : WittVector p (PreTilt O p))
local notation "𝕀" => RingHom.ker (fontaineThetaInvertP O p)
set_option quotPrecheck false in
local notation "𝔹" => Localization (M := BDeRhamPlus O p)
  (Submonoid.closure (AdicCompletion.of 𝕀 𝕃 '' {a | 𝕀 = Ideal.span {a}}))
local notation "ι" => @id (WittVector p (PreTilt O p) →+* BDeRhamPlus O p)
  (RingHom.comp (algebraMap 𝕃 (AdicCompletion 𝕀 𝕃)) (algebraMap _ 𝕃))

/-- `Fil^n B_dR⁺ = ker(B_dR⁺ → 𝕃/𝕀ⁿ)` (`= {v_dR ≥ n}`), `n ≥ 0`.
See more: fontaine-corps-periodes, 1.5.5.
See more: fontaine-ouyang, Remark 5.19(3).
Catalogue: nt-def-de-rham-filtration-on-b-dr. -/
def BDeRhamPlus.fil (n : ℕ) : Ideal (BDeRhamPlus O p) := RingHom.ker (AdicCompletion.evalₐ 𝕀 n)

/-- `Fil^m B_dR ⊆ 𝔹 = BDeRham O p`, `m ∈ ℤ`: the `b` with `b Fil^n ⊆ Fil^{m+n} B_dR⁺` if `m+n ≥ 0`.
See more: fontaine-corps-periodes, 1.5.5.
See more: fontaine-ouyang, Remark 5.19(3).
Catalogue: nt-def-de-rham-filtration-on-b-dr. -/
def BDeRham.fil (m : ℤ) : Submodule (BDeRhamPlus O p) 𝔹 where
  carrier := {b | ∀ n : ℕ, 0 ≤ m + n → ∀ y ∈ BDeRhamPlus.fil O p n,
    ∃ z ∈ BDeRhamPlus.fil O p (m + n).toNat, b * algebraMap _ 𝔹 y = algebraMap _ 𝔹 z}
  add_mem' {a b} ha hb n hn y hy :=
    let ⟨z, hz, e⟩ := ha n hn y hy; let ⟨z', hz', e'⟩ := hb n hn y hy
    ⟨z + z', add_mem hz hz', by rw [add_mul, e, e', map_add]⟩
  zero_mem' n _ y _ := ⟨0, zero_mem _, by rw [zero_mul, map_zero]⟩
  smul_mem' c b hb n hn y hy := let ⟨z, hz, e⟩ := hb n hn y hy
    ⟨c * z, Ideal.mul_mem_left _ _ hz, by rw [Algebra.smul_def, mul_assoc, e, map_mul]⟩

/-- See more: fontaine-corps-periodes, 1.5.5.
See more: fontaine-ouyang, Remark 5.19(3).
Catalogue: nt-def-de-rham-filtration-on-b-dr. -/
def BDeRham.ord (b : 𝔹) : WithTop ℤ := sSup ((↑) '' {m : ℤ | b ∈ BDeRham.fil O p m})

/-- `S = W(R)[β] ⊆ B_dR⁺`: the sums `x = Σ_{k≥0} a_k β^k`, `a_k ∈ W(R)`: `x - Σ_{k<n} ∈ Fil^n`.
See more: fontaine-corps-periodes, p. 31, prose (within the proof continuing from §4.3.2).
Catalogue: nt-con-the-subring-s-w-r-of-b-dr-and-its-truncated-projections-i. -/
def BDeRhamPlus.wittSeries (β : BDeRhamPlus O p) : Set (BDeRhamPlus O p) :=
  {x | ∃ a : ℕ → WittVector p (PreTilt O p),
    ∀ n, x - ∑ k ∈ Finset.range n, ι (a k) * β ^ k ∈ BDeRhamPlus.fil O p n}

open scoped Classical in
/-- `θ_i : Fil^i S → C`, `β^i a ↦ θ(a)` (`a ∈ S` chosen; `0` off `β^i S`), `θ : B_dR⁺ → 𝕃/𝕀 → C`.
See more: fontaine-corps-periodes, p. 31, prose (within the proof continuing from §4.3.2).
Catalogue: nt-con-the-subring-s-w-r-of-b-dr-and-its-truncated-projections-i. -/
def BDeRhamPlus.wittSeriesTheta (β : BDeRhamPlus O p) (i : ℕ) (x : BDeRhamPlus O p) :
    Localization.Away (p : O) :=
  if h : ∃ a ∈ BDeRhamPlus.wittSeries O p β, x = β ^ i * a then
    Ideal.Quotient.lift (𝕀 ^ 1) (fontaineThetaInvertP O p)
      (fun a ha => RingHom.mem_ker.1 (by rwa [pow_one] at ha)) (AdicCompletion.evalₐ 𝕀 1 h.choose)
  else 0

variable {O}

/-- `ε ∈ R` generates `ℤ_p(1)`: `ε⁽⁰⁾ = 1` and `ε⁽¹⁾ = (φ⁻¹ε)⁽⁰⁾ ≠ 1`.
See more: fontaine-corps-periodes, §5.1.2.
Catalogue: nt-def-the-element-1-and-the-valuations-v-0-v-r. -/
def PreTilt.IsCyclotomicGenerator (ε : PreTilt O p) : Prop :=
  PreTilt.untilt ε = 1 ∧ PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt O p) p).symm ε) ≠ 1

/-- `π_ε = [ε] - 1 ∈ W(R)`.
See more: fontaine-corps-periodes, §5.1.2.
Catalogue: nt-def-the-element-1-and-the-valuations-v-0-v-r. -/
def WittVector.piEpsilon (ε : PreTilt O p) : WittVector p (PreTilt O p) := teichmuller p ε - 1

/-- `ξ = Σ_{0 ≤ i < p} [ε']^i ∈ W(R)`, `ε' = φ⁻¹(ε)`.
See more: fontaine-corps-periodes, §5.1.2.
Catalogue: nt-def-the-element-1-and-the-valuations-v-0-v-r. -/
def WittVector.xiEpsilon (ε : PreTilt O p) : WittVector p (PreTilt O p) :=
  ∑ i ∈ Finset.range p, teichmuller p ((_root_.frobeniusEquiv (PreTilt O p) p).symm ε) ^ i
end DeRham
