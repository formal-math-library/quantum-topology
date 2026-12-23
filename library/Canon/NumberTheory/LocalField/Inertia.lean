import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.RamificationGroup

open scoped Valued

noncomputable section

namespace PadicAlgCl

variable (p : ℕ) [Fact p.Prime]

open Classical in
/-- The `p`-adic valuation `v_p : ℚ̄_p → ℝ ∪ {∞}` extending `v_p` on `ℚ_p` (`v_p(p) = 1`):
`v_p(x) = -log_p ‖x‖` for the spectral norm, `v_p(0) = ∞`. Its values on `ℚ̄_p^×` are rational.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, prose.
Catalogue: nt-con-extension-of-a-valuation-to-an-algebraic-closure. -/
def addValuation : AddValuation (PadicAlgCl p) (WithTop ℝ) :=
  AddValuation.of (fun x => if x = 0 then ⊤ else ((-Real.logb p ‖x‖ : ℝ) : WithTop ℝ))
    (by simp only [↓reduceIte])
    (by simp only [one_ne_zero, ↓reduceIte, norm_one, Real.logb_one, neg_zero, WithTop.coe_zero])
    (fun x y => by
      have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte, le_top, inf_of_le_right, zero_add, le_refl]
      by_cases hy : y = 0
      · simp only [hy, ↓reduceIte, le_top, inf_of_le_left, add_zero, le_refl]
      by_cases hxy : x + y = 0
      · simp only [hxy, ↓reduceIte, le_top]
      simp only [hx, hy, hxy, ↓reduceIte, min_le_iff, WithTop.coe_le_coe, neg_le_neg_iff]
      exact (le_max_iff.1 (IsUltrametricDist.norm_add_le_max x y)).imp
        (Real.logb_le_logb_of_le hp (norm_pos_iff.2 hxy))
        (Real.logb_le_logb_of_le hp (norm_pos_iff.2 hxy)))
    (fun x y => by
      by_cases hx : x = 0
      · simp only [hx, zero_mul, ↓reduceIte, top_add]
      by_cases hy : y = 0
      · simp only [hy, mul_zero, ↓reduceIte, add_top]
      simp only [mul_eq_zero, hx, hy, or_self, ↓reduceIte, norm_mul,
        Real.logb_mul (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy), neg_add, WithTop.coe_add])

/-- The ring of integers `𝒪_{ℚ̄_p} = 𝒪[PadicAlgCl p] = {‖x‖ ≤ 1}` is `G_{ℚ_p}`-stable (elements of
`G_{ℚ_p}` are isometries of the spectral norm), so `G_{ℚ_p}` acts on it through Mathlib's
`IsInvariantSubring.toMulSemiringAction`, hence on its maximal ideal and on the residue field
`𝓀[PadicAlgCl p]`, an algebraic closure of `𝔽_p`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, prose.
Catalogue: nt-def-ring-of-integers-of-a-local-field. -/
instance isInvariantSubring_integers :
    IsInvariantSubring Gal(PadicAlgCl p/ℚ_[p]) (𝒪[PadicAlgCl p] : Subring (PadicAlgCl p)) where
  smul_mem σ x hx := by
    have hσ : ‖σ x‖ = ‖x‖ := (spectralNorm_eq_of_equiv σ x).symm
    have hx : ‖x‖₊ ≤ 1 := hx
    change ‖σ x‖₊ ≤ 1
    rwa [← NNReal.coe_le_coe, coe_nnnorm, hσ, ← coe_nnnorm, NNReal.coe_le_coe]

/-- The reduction map `ϱ : G_{ℚ_p} → Aut(𝓀[ℚ̄_p]) = G_{𝔽_p}`, the action of `G_{ℚ_p}` on the
residue field `𝒪_{ℚ̄_p}/𝔪_{ℚ̄_p} ≅ 𝔽̄_p` (ring automorphisms of a field of characteristic `p` are
`𝔽_p`-linear).
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, prose.
Catalogue: nt-def-inertia-group. -/
def residueRep : Gal(PadicAlgCl p/ℚ_[p]) →* RingAut 𝓀[PadicAlgCl p] :=
  MulSemiringAction.toRingAut _ _

/-- The inertia group `I_p = ker(ϱ : G_{ℚ_p} → G_{𝔽_p})`, realised as Mathlib's inertia subgroup
`Ideal.inertia` of the maximal ideal `𝓂[PadicAlgCl p]`: the `σ` with `σ x ≡ x` mod `𝔪_{ℚ̄_p}` for
every `x ∈ 𝒪_{ℚ̄_p}`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, prose.
Catalogue: nt-def-inertia-group. -/
def inertia : Subgroup Gal(PadicAlgCl p/ℚ_[p]) :=
  (IsLocalRing.maximalIdeal 𝒪[PadicAlgCl p]).inertia Gal(PadicAlgCl p/ℚ_[p])

/-- The wild inertia group `P_p ⊂ I_p`, the unique maximal pro-`p` subgroup of `I_p`, realised as
`{σ | v_p(σ x - x) > v_p(x) for all x ∈ ℚ̄_p^×}` (`σ x / x ≡ 1` mod `𝔪_{ℚ̄_p}`).
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, prose.
Catalogue: nt-def-wild-inertia-group. -/
def wildInertia : Subgroup Gal(PadicAlgCl p/ℚ_[p]) where
  carrier := {σ | ∀ x : PadicAlgCl p, x ≠ 0 → ‖σ x - x‖ < ‖x‖}
  one_mem' x hx := by simpa only [AlgEquiv.one_apply, sub_self, norm_zero, norm_pos_iff] using hx
  mul_mem' {σ τ} hσ hτ x hx := by
    calc ‖(σ * τ) x - x‖ = ‖(σ (τ x) - τ x) + (τ x - x)‖ := by
          rw [AlgEquiv.mul_apply, sub_add_sub_cancel]
      _ ≤ max ‖σ (τ x) - τ x‖ ‖τ x - x‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < ‖x‖ := max_lt ((hσ (τ x) ((map_ne_zero τ).2 hx)).trans_eq
          (spectralNorm_eq_of_equiv τ x).symm) (hτ x hx)
  inv_mem' {σ} hσ x hx := by
    have h := hσ (σ⁻¹ x) ((map_ne_zero _).2 hx)
    have hn : ‖σ⁻¹ x‖ = ‖x‖ := (spectralNorm_eq_of_equiv σ⁻¹ x).symm
    rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hn, norm_sub_rev] at h

/-- The arithmetic Frobenius lifts: `σ ∈ G_{ℚ_p}` acting on `𝓀[ℚ̄_p] ≅ 𝔽̄_p` as `x ↦ x^p`, the
coset `Frob_p I_p`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered (paragraph headed "The field
Q").
Catalogue: nt-def-decomposition-group-2. -/
def frobeniusSet : Set Gal(PadicAlgCl p/ℚ_[p]) :=
  {σ | ∀ x : 𝓀[PadicAlgCl p], residueRep p σ x = x ^ p}

end PadicAlgCl

namespace Rat

/-- `ℚ̄ = AlgebraicClosure ℚ` is an algebraic closure of `ℚ` for the `ℚ`-algebra structure that
instance search finds (`DivisionRing.toRatAlgebra`, equal to `AlgebraicClosure.instAlgebra ℚ` only
up to unfolding), so that `IsGalois ℚ ℚ̄` and `IsSepClosure ℚ ℚ̄` hold for `G_ℚ`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered (paragraph headed "The field
Q").
Catalogue: nt-def-decomposition-group-2. -/
instance isAlgClosure_algebraicClosure : IsAlgClosure ℚ (AlgebraicClosure ℚ) := by
  convert AlgebraicClosure.instIsAlgClosure (k := ℚ)
  · rfl
  · exact Subsingleton.elim _ _

/-- The transport along an embedding `ι : ℚ̄ → L` of a subgroup `H ⊂ Gal(L/K_v)` to `G_ℚ`: the `σ`
with `ι ∘ σ = τ ∘ ι` for some `τ ∈ H` (for `L = ℚ̄_p`, the preimage of `H` under `G_p ≅ G_{ℚ_p}`).
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered (paragraph headed "The field
Q").
Catalogue: nt-def-decomposition-group-2. -/
def galoisTransport {Kv L : Type*} [Field Kv] [Field L] [Algebra ℚ L] [Algebra Kv L]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] L) (H : Subgroup Gal(L/Kv)) :
    Subgroup Gal(AlgebraicClosure ℚ/ℚ) where
  carrier := {σ | ∃ τ ∈ H, ∀ x, ι (σ x) = τ (ι x)}
  mul_mem' := by
    rintro σ₁ σ₂ ⟨τ₁, h₁, e₁⟩ ⟨τ₂, h₂, e₂⟩
    exact ⟨τ₁ * τ₂, H.mul_mem h₁ h₂, fun x => by simp only [AlgEquiv.mul_apply, e₁, e₂]⟩
  one_mem' := ⟨1, H.one_mem, fun _ => rfl⟩
  inv_mem' := by
    rintro σ ⟨τ, h, e⟩
    refine ⟨τ⁻¹, H.inv_mem h, fun x => ?_⟩
    have h' := e (σ⁻¹ x)
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h'
    rw [h', ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

variable (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p)

/-- The decomposition group `G_p ⊂ G_ℚ` at the place `v = v_p ∘ ι` of `ℚ̄` above `p`: the
stabiliser `{σ | v ∘ σ = v}` of the extension `v` of `v_p` to `ℚ̄`, realised as Mathlib's stabiliser
`ValuationSubring.decompositionSubgroup` of the valuation ring `{x | ‖ι x‖ ≤ 1}` of `v`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered (paragraph headed "The field
Q").
Catalogue: nt-def-decomposition-group-2. -/
def decompositionGroup : Subgroup Gal(AlgebraicClosure ℚ/ℚ) :=
  ValuationSubring.decompositionSubgroup ℚ
    ((Valued.v : Valuation (PadicAlgCl p) NNReal).valuationSubring.comap ι.toRingHom)

/-- The inertia group `I_p ⊂ G_p ⊂ G_ℚ` at the place `ι`: the transport of `I_p ⊂ G_{ℚ_p}`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered (paragraph headed "The field
Q").
Catalogue: nt-def-decomposition-group-2. -/
def inertiaGroup : Subgroup Gal(AlgebraicClosure ℚ/ℚ) :=
  galoisTransport ι (PadicAlgCl.inertia p)

/-- The Frobenius lifts at the place `ι`: the transport of `Frob_p I_p`, a coset of `I_p` in `G_p`
(the element `Frob_p ∈ G_p / I_p`).
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered (paragraph headed "The field
Q").
Catalogue: nt-def-decomposition-group-2. -/
def frobeniusSet : Set Gal(AlgebraicClosure ℚ/ℚ) :=
  {σ | ∃ τ ∈ PadicAlgCl.frobeniusSet p, ∀ x, ι (σ x) = τ (ι x)}

/-- The complex conjugations `[c] ⊂ G_ℚ`: the `c` acting as complex conjugation through some
embedding `j : ℚ̄ → ℂ` (`j ∘ c = conj ∘ j`); a single conjugacy class.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered (end of paragraph headed
⸢The field Q⸣).
Catalogue: nt-def-complex-conjugation. -/
def complexConjugations : Set Gal(AlgebraicClosure ℚ/ℚ) :=
  {c | ∃ j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ, ∀ x, j (c x) = starRingEnd ℂ (j x)}

/-- The decomposition group `G_∞ = {1, c} ⊂ G_ℚ` at the embedding `j : ℚ̄ → ℂ`: the transport of
`Gal(ℂ/ℝ)`, i.e. the `σ` with `j ∘ σ = j` or `j ∘ σ = conj ∘ j`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered (end of paragraph headed
⸢The field Q⸣).
Catalogue: nt-def-complex-conjugation. -/
def infiniteDecompositionGroup (j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    Subgroup Gal(AlgebraicClosure ℚ/ℚ) :=
  galoisTransport j (⊤ : Subgroup Gal(ℂ/ℝ))

end Rat

/-- An algebraic extension `F ⊂ ℚ̄` of `ℚ` is unramified at `p`: every `G_ℚ`-conjugate of `I_p`
(the inertia group at every place `ι` above `p`) lies in `G_F`; ramified at `p` otherwise.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered (paragraph headed "The field
Q").
Catalogue: nt-def-unramified-extension. -/
def IntermediateField.IsUnramifiedAt (p : ℕ) [Fact p.Prime]
    (F : IntermediateField ℚ (AlgebraicClosure ℚ)) : Prop :=
  ∀ ι : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p, Rat.inertiaGroup p ι ≤ F.fixingSubgroup
