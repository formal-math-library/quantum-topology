import Canon.NumberTheory.ModularForms.ModularCurve.AuxiliaryLevel
import Canon.NumberTheory.ModularForms.Newform
import Canon.NumberTheory.GaloisRepresentation.Deformation.TypeSigma
import Mathlib.Data.ZMod.QuotientRing

open scoped MatrixGroups
open CongruenceSubgroup NumberField UpperHalfPlane

noncomputable section

namespace TaylorWiles

variable (ℓ N : ℕ) (good : Prop) [Decidable good] (S : Finset ℕ)
variable {k : Type*} [Field k] [TopologicalSpace k] (ρ : GaloisRepresentation k 2)
variable {K : Type*} [Field K] [Algebra k K] (O : Subring ℂ) (red : O →+* K)

/-- `f ∈ N_Σ`: `f` is a newform of weight 2 on `Γ₀(N_f)`, `N_f ∣ N_Σ`, with `ρ̄_f ∼ ρ̄` over `k_f`,
i.e. for every prime `p ∤ N_Σ ℓ` and every arithmetic Frobenius `σ` at a prime of `𝓞 ℚ̄` over `p`,
`aₚ(f)` is `λ₀`-integral and reduces to `tr ρ̄(σ)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, p. 112, prose.
Catalogue: nt-con-the-companion-eigenform-g-attached-to-a-newform-f-with-f-ove. -/
def IsResidualNewform {M : ℕ} [NeZero M] (f : CuspForm (Gamma0 M) 2) : Prop :=
  M ∣ level ℓ N good S ∧ CuspForm.IsNewform f ∧
    ∀ p : ℕ, p.Prime → ¬ p ∣ level ℓ N good S * ℓ →
      ∀ (P : Ideal (𝓞 (AlgebraicClosure ℚ))) (σ : Gal(AlgebraicClosure ℚ/ℚ)), P.IsPrime →
        P.under ℤ = Ideal.span {(p : ℤ)} → IsArithFrobAt ℤ σ P →
          ∃ x : O, (x : ℂ) = (qExpansion 1 f).coeff p ∧
            red x = algebraMap k K (ρ σ : Matrix (Fin 2) (Fin 2) k).trace

/-- See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, p. 112, prose.
Catalogue: nt-con-the-companion-eigenform-g-attached-to-a-newform-f-with-f-ove. -/
def IsCompanionEigenform [NeZero (level ℓ N good S)] {M : ℕ} [NeZero M]
    (f : CuspForm (Gamma0 M) 2) (g : CuspForm (Gamma0 (level ℓ N good S)) 2) : Prop :=
  IsResidualNewform ℓ N good S ρ O red f ∧
    (∀ n : ℕ, ∃ c : ℂ, CuspForm.gamma0Hecke (level ℓ N good S) n g = c • g) ∧
    (qExpansion 1 g).coeff 1 = 1 ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ level ℓ N good S / M →
      (qExpansion 1 g).coeff p = (qExpansion 1 f).coeff p) ∧
    (∀ p : ℕ, p.Prime → p ≠ ℓ → p ∣ level ℓ N good S / M → (qExpansion 1 g).coeff p = 0) ∧
    (ℓ ∣ level ℓ N good S / M →
      (qExpansion 1 g).coeff ℓ ^ 2 - (qExpansion 1 f).coeff ℓ * (qExpansion 1 g).coeff ℓ + ℓ = 0 ∧
        ∃ x : O, (x : ℂ) = (qExpansion 1 g).coeff ℓ ∧ red x ≠ 0)

/-- Forms on `Γ = Γ₀(N_∅) ∩ Γ₁(M)` of trivial character are the forms on
`Γ₀(lcm(N_∅, M))`; `g` is an eigenvector of every `Tₙ` there with `a₁(g) = 1`, `aₚ(g) = aₚ(f)` for
primes `p ∉ Σ`, `a_q(g) = α̃_q(f)` (the root of `X² − a_q(f)X + q` reducing to `α_q`) for `q ∈ Q`,
and `aₚ(g) = 0` for `p ∈ Σ − Q`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, p. 115, prose.
Catalogue: nt-con-the-trivial-character-companion-eigenform-g-and-its-reductio. -/
def IsTwistedCompanion (α : ℕ → k) {M : ℕ} [NeZero M] (f : CuspForm (Gamma0 M) 2)
    [NeZero (Nat.lcm (level ℓ N good ∅) (auxModulus ℓ S))]
    (g : CuspForm (Gamma0 (Nat.lcm (level ℓ N good ∅) (auxModulus ℓ S))) 2) : Prop :=
  IsResidualNewform ℓ N good ∅ ρ O red f ∧
    (∀ n : ℕ, ∃ c : ℂ,
      CuspForm.gamma0Hecke (Nat.lcm (level ℓ N good ∅) (auxModulus ℓ S)) n g = c • g) ∧
    (qExpansion 1 g).coeff 1 = 1 ∧
    (∀ p : ℕ, p.Prime → p ∉ S → (qExpansion 1 g).coeff p = (qExpansion 1 f).coeff p) ∧
    (∀ q ∈ auxPrimes ℓ S,
      (qExpansion 1 g).coeff q ^ 2 - (qExpansion 1 f).coeff q * (qExpansion 1 g).coeff q + q = 0 ∧
        ∃ x : O, (x : ℂ) = (qExpansion 1 g).coeff q ∧ red x = algebraMap k K (α q)) ∧
    (∀ p ∈ S, p ∉ auxPrimes ℓ S → (qExpansion 1 g).coeff p = 0)

/-- The reduction `ḡ = Σ red(aₙ) qⁿ ∈ K[[q]]` of a `q`-expansion `Σ aₙ qⁿ` with `λ₀`-integral
coefficients: the `q`-expansion of the mod-`λ₀` form `ḡ` of the source, Mathlib's composite
`PowerSeries.map red (F.toSubring O hF)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, p. 115, prose.
Catalogue: nt-con-the-trivial-character-companion-eigenform-g-and-its-reductio. -/
def qExpansionReduction (F : PowerSeries ℂ) (hF : ∀ n, F.coeff n ∈ O) : PowerSeries K :=
  PowerSeries.map red (F.toSubring O hF)

/-- `N'`: the newforms `g` (weight 2, level `N_g ∣ N_Σ`, any character) with `ρ̄_g ∼ ρ̄` (traces of
Frobenius at `p ∤ N_Σ ℓ`) and `aₚ(ḡ) = αₚ` for every prime `p ∣ N_g/N_∅`, read as
`v_p(N_g) > v_p(N_∅)` (`p` divides the numerator of `N_g/N_∅`).
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, p. 115, prose.
Catalogue: nt-con-the-set-of-newforms-n-with-prescribed-reduction-at-q. -/
def prescribedNewforms (α : ℕ → k) : Set ((Ng : ℕ+) × ModularForm (Gamma1 Ng) 2) :=
  {g | (g.1 : ℕ) ∣ level ℓ N good S ∧ ModularForm.IsNewform g.2 ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ level ℓ N good S * ℓ →
      ∀ (P : Ideal (𝓞 (AlgebraicClosure ℚ))) (σ : Gal(AlgebraicClosure ℚ/ℚ)), P.IsPrime →
        P.under ℤ = Ideal.span {(p : ℤ)} → IsArithFrobAt ℤ σ P →
          ∃ x : O, (x : ℂ) = (qExpansion 1 g.2).coeff p ∧
            red x = algebraMap k K (ρ σ : Matrix (Fin 2) (Fin 2) k).trace) ∧
    ∀ p : ℕ, p.Prime → padicValNat p (level ℓ N good ∅) < padicValNat p g.1 →
      ∃ x : O, (x : ℂ) = (qExpansion 1 g.2).coeff p ∧ red x = algebraMap k K (α p)}

end TaylorWiles

/-- `ξ_ψ`: for a Dirichlet character `ψ` with primitive character `ψ₀` (mod `Q_ψ`, the conductor),
`ξ = (ψ₀⁻¹)^{(o+1)/2}`, `o = ord ψ₀`. For odd `o` (e.g. `ℓ`-power order, `ℓ` odd) it is the unique
character of odd order with `ξ⁻² = ψ₀`, of order dividing `o`; for even `o` it is a chosen power.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, p. 115, prose.
Catalogue: nt-con-the-character-g-and-the-twist-g-g. -/
def DirichletCharacter.invSqrt {n : ℕ} (ψ : DirichletCharacter ℂ n) :
    DirichletCharacter ℂ ψ.conductor :=
  ψ.primitiveCharacter⁻¹ ^ ((orderOf ψ.primitiveCharacter + 1) / 2)

/-- The twist `g ⊗ ξ = Σₙ ξ(n) aₙ(g) qⁿ` of `g : ℍ → ℂ` by a Dirichlet character `ξ` (extended by
zero), `aₙ(g)` the coefficients of the `q`-expansion of `g` at `∞`, `q = e^{2πiτ}`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, p. 115, prose.
Catalogue: nt-con-the-character-g-and-the-twist-g-g. -/
def ModularForm.twist {m : ℕ} (ξ : DirichletCharacter ℂ m) (g : ℍ → ℂ) : ℍ → ℂ :=
  fun τ ↦ ∑' n : ℕ, ξ n * (qExpansion 1 g).coeff n * Function.Periodic.qParam 1 τ ^ n

/-- The prime-to-`ℓ` part of a commutative group: the elements of order prime to `ℓ`. For `G`
finite, `G ⧸ primeToComponent G ℓ` is the maximal quotient of `ℓ`-power order.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, p. 116, prose.
Catalogue: nt-con-the-subgroup-h-and-the-o-q-algebra-structure-on-t-m. -/
def CommGroup.primeToComponent (G : Type*) [CommGroup G] (ℓ : ℕ) : Subgroup G where
  carrier := {g | (orderOf g).Coprime ℓ}
  one_mem' := by simp only [Set.mem_ofPred_eq, orderOf_one, Nat.coprime_one_left_eq_true]
  mul_mem' {a b} ha hb :=
    Nat.Coprime.coprime_dvd_left ((Commute.all a b).orderOf_mul_dvd_mul_orderOf)
      (Nat.coprime_mul_iff_left.2 ⟨ha, hb⟩)
  inv_mem' {a} ha := by simpa only [Set.mem_ofPred_eq, orderOf_inv] using ha

namespace TaylorWiles

variable (ℓ : ℕ) (S : Finset ℕ)

/-- `Δ_Q = ∏_{q ∈ Q} Δ_q`, `Δ_q` the maximal quotient of `(ℤ/qℤ)ˣ` of `ℓ`-power order (the
library's §2.8 `Rat.taylorWilesGroup`), `Q = {q ∈ Σ : q ≡ 1 mod ℓ}`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, p. 116, prose.
Catalogue: nt-con-the-subgroup-h-and-the-o-q-algebra-structure-on-t-m. -/
abbrev deltaQ : Type :=
  ∀ q : auxPrimes ℓ S, Rat.taylorWilesGroup ℓ q

/-- The group structure of `Δ_Q = ∏_{q ∈ Q} Δ_q`, the product structure (`Pi.commGroup`), fixed
once so that every use elaborates through the same instance.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, p. 116, prose.
Catalogue: nt-con-the-subgroup-h-and-the-o-q-algebra-structure-on-t-m. -/
instance : CommGroup (deltaQ ℓ S) :=
  Pi.commGroup

/-- The map `(ℤ/Mℤ)ˣ → ∏_{q ∈ Q} (ℤ/qℤ)ˣ → Δ_Q`, the product of the reductions `(ℤ/Mℤ)ˣ → Δ_q`
(`q ∣ M`; surjective for `M ≥ 1` and `Q` a set of primes, by the Chinese remainder theorem).
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, p. 116, prose.
Catalogue: nt-con-the-subgroup-h-and-the-o-q-algebra-structure-on-t-m. -/
def deltaQMap : (ZMod (auxModulus ℓ S))ˣ →* deltaQ ℓ S :=
  MonoidHom.pi fun q ↦ (QuotientGroup.mk' _).comp
    (ZMod.unitsMap ((Finset.dvd_prod_of_mem (fun q ↦ q) q.2).trans (dvd_mul_left _ _)))

/-- `H'`: the kernel of the map `(ℤ/Mℤ)ˣ → Δ_Q = ∏_{q ∈ Q} Δ_q`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, p. 116, prose.
Catalogue: nt-con-the-subgroup-h-and-the-o-q-algebra-structure-on-t-m. -/
def hPrime : Subgroup (ZMod (auxModulus ℓ S))ˣ :=
  (deltaQMap ℓ S).ker

/-- The `O[Δ_Q]`-algebra structure on `T` (DDT: `T_𝔪`) with diamond operators
`⟨·⟩ : (ℤ/Mℤ)ˣ →* T` trivial on `H' = ker((ℤ/Mℤ)ˣ → Δ_Q)` (a theorem of the source, an argument
here): the `O`-algebra map `O[Δ_Q] → T`, `[δ] ↦ ⟨d⟩` for any `d ↦ δ`, for `Q` a set of primes
(the source's; `(ℤ/Mℤ)ˣ → Δ_Q` is then surjective by the Chinese remainder theorem).
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, p. 116, prose.
Catalogue: nt-con-the-subgroup-h-and-the-o-q-algebra-structure-on-t-m. -/
def deltaQAlgHom [NeZero (auxModulus ℓ S)] (hQ : ∀ q ∈ auxPrimes ℓ S, q.Prime)
    (O T : Type*) [CommRing O] [CommRing T] [Algebra O T]
    (diamond : (ZMod (auxModulus ℓ S))ˣ →* T)
    (h : (MonoidHom.pi fun q ↦ (QuotientGroup.mk' _).comp
      (ZMod.unitsMap ((Finset.dvd_prod_of_mem (fun q ↦ q) q.2).trans (dvd_mul_left _ _))) :
        (ZMod (auxModulus ℓ S))ˣ →* deltaQ ℓ S).ker ≤ diamond.ker) :
    MonoidAlgebra O (deltaQ ℓ S) →ₐ[O] T :=
  let φ : (ZMod (auxModulus ℓ S))ˣ →* deltaQ ℓ S := MonoidHom.pi fun q ↦ (QuotientGroup.mk' _).comp
    (ZMod.unitsMap ((Finset.dvd_prod_of_mem (fun q ↦ q) q.2).trans (dvd_mul_left _ _)))
  have hφ : Function.Surjective φ := by
    intro y
    choose x hx using fun q ↦ QuotientGroup.mk'_surjective _ (y q)
    have hcop : Pairwise (Function.onFun Nat.Coprime fun q : auxPrimes ℓ S ↦ (q : ℕ)) :=
      fun a b hab ↦ (Nat.coprime_primes (hQ a a.2) (hQ b b.2)).2 (Subtype.coe_injective.ne hab)
    have hP : (∏ q : auxPrimes ℓ S, (q : ℕ)) ∣ auxModulus ℓ S :=
      (Finset.prod_coe_sort (auxPrimes ℓ S) fun q ↦ q).symm ▸ dvd_mul_left _ _
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hP
      (Units.map (ZMod.prodEquivPi _ hcop).symm.toRingHom.toMonoidHom
        (MulEquiv.piUnits.symm x))
    refine ⟨u, funext fun q ↦ ?_⟩
    rw [← hx q]
    refine congrArg (QuotientGroup.mk' _) (Units.ext ?_)
    have h1 : ((ZMod.unitsMap hP u : (ZMod _)ˣ) : ZMod _) =
        (ZMod.prodEquivPi _ hcop).symm fun q ↦ (x q : ZMod q) := by
      rw [hu]; rfl
    calc ((ZMod.unitsMap _ u : (ZMod q)ˣ) : ZMod q)
        = ZMod.castHom (Finset.dvd_prod_of_mem (fun q : auxPrimes ℓ S ↦ (q : ℕ))
            (Finset.mem_univ q)) (ZMod q) ((ZMod.unitsMap hP u : (ZMod _)ˣ) : ZMod _) := by
          show ZMod.castHom ((Finset.dvd_prod_of_mem _ (Finset.mem_univ q)).trans hP) (ZMod q)
              (u : ZMod (auxModulus ℓ S)) =
            ZMod.castHom _ (ZMod q) (ZMod.castHom hP (ZMod _) (u : ZMod (auxModulus ℓ S)))
          rw [← RingHom.comp_apply, ZMod.castHom_comp]
      _ = x q := by
          rw [← ZMod.prodEquivPi_apply _ hcop, h1, RingEquiv.apply_symm_apply]
  MonoidAlgebra.lift O T _ ((QuotientGroup.lift φ.ker diamond h).comp
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.toMonoidHom)

end TaylorWiles
