/-
Goldman's bracket on a torus comes from the symplectic form at the diagonal representations.
-/
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.AbsolutelyIrreducible
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.BracketValue
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Criterion
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Irreducible
import Canon.Lemmas.CharacterVariety.SurfaceGroup.UnitaryDensityLowGenus
import Canon.Lemmas.CharacterVariety.TorusLaurent
import Canon.Lemmas.Supplements.GoldmanBracket.CommutingVariation
import Canon.Lemmas.StatementNotions.PairingForm.TorusQuotient

/-!
# The crossing formula and the symplectic form on a torus

The fundamental group of a torus is commutative and has no irreducible representation in `SL₂(ℂ)`.
Its representations with a value that has two different eigenvalues are diagonal in a basis.  At
them the cup product is a symplectic form on the first cohomology, and a Poisson structure on the
ring of characters has the values of the crossing formula exactly when it is the Poisson bracket of
this form there.

## Main results

* `Supplements.eq_zero_of_forall_trace_sq_ne_four`: these representations are dense.
* `Supplements.isGoldmanBracket_iff_of_torus`: the Poisson structures.
-/

open ComparisonTheorems.GoldmanBracket CharacterVariety Goldman LieAlgebra.SpecialLinear Matrix
open scoped Manifold ContDiff Topology

noncomputable section

namespace Supplements

section Density

variable {π : Type*} [Group π]

/-- A representation of a commutative group in `SL₂(ℂ)` has the traces of a diagonal one. -/
theorem exists_trace_eq_sl2DiagHom (hπ : ∀ γ δ : π, γ * δ = δ * γ)
    (ρ : π →* SpecialLinearGroup (Fin 2) ℂ) :
    ∃ χ : π →* ℂˣ, ∀ γ, (ρ γ).1.trace = (sl2DiagHom (χ γ)).1.trace := by
  obtain ⟨v, hv, hρ⟩ : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ t : ℂ, (ρ γ).1 *ᵥ v = t • v := by
    by_contra hρ
    have hs : ∀ γ, ∃ t : ℂ, (ρ γ).1 = t • 1 := fun γ => exists_smul_one_of_commute hρ fun δ =>
      congrArg Subtype.val ((map_mul ρ δ γ).symm.trans ((congrArg ρ (hπ δ γ)).trans (map_mul ρ γ δ)))
    exact hρ ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), fun γ => (hs γ).imp fun t ht => by
      rw [ht, smul_mulVec, one_mulVec]⟩
  choose t ht using hρ
  have hinj : ∀ a b : ℂ, a • v = b • v → a = b := fun a b h => smul_left_injective ℂ hv h
  have h1 : (ρ 1).1 = 1 := congrArg Subtype.val (map_one ρ)
  have hm : ∀ a b, (ρ (a * b)).1 = (ρ a).1 * (ρ b).1 := fun a b =>
    congrArg Subtype.val (map_mul ρ a b)
  let χ : π →* ℂˣ := MonoidHom.toHomUnits
    { toFun := t
      map_one' := hinj _ _ (by rw [← ht, h1, one_mulVec, one_smul])
      map_mul' := fun a b => hinj _ _ (by
        rw [← ht, hm, ← mulVec_mulVec, ht, mulVec_smul, ht, smul_smul, mul_comm]) }
  refine ⟨χ, fun γ => ?_⟩
  rw [trace_sl2DiagHom, Units.val_inv_eq_inv_val]
  exact (trace_eq_add_inv_of_mulVec_eq_smul (ρ γ) hv (ht γ)).2

/-- **The diagonal representations are dense.**  An invariant function on the representations of a
commutative group with an additive function that is not zero vanishes as soon as it does at the
representations with a value that has two different eigenvalues. -/
theorem eq_zero_of_forall_trace_sq_ne_four (hπ : ∀ γ δ : π, γ * δ = δ * γ) {l : π → ℂ}
    (hl : ∀ γ δ, l (γ * δ) = l γ + l δ) {γ₁ : π} (h₁ : l γ₁ ≠ 0)
    {f : (π →* SpecialLinearGroup (Fin 2) ℂ) → ℂ} (hf : f ∈ invariantRing π)
    (h : ∀ ρ : π →* SpecialLinearGroup (Fin 2) ℂ, (∃ γ, (ρ γ).1.trace ^ 2 ≠ 4) → f ρ = 0) :
    f = 0 := by
  replace hf : f ∈ traceAlgebra SpecialLinearGroup.coeMonoidHom π := by
    rwa [traceAlgebra_eq_invariantRing]
  refine funext fun ρ => ?_
  obtain ⟨χ, hχ⟩ := exists_trace_eq_sl2DiagHom hπ ρ
  have hl1 : l 1 = 0 := by simpa using hl 1 1
  let e : ℂ → π →* ℂˣ := fun z => MonoidHom.toHomUnits
    { toFun := fun γ => Complex.exp (z * l γ)
      map_one' := by rw [hl1, mul_zero, Complex.exp_zero]
      map_mul' := fun γ δ => by rw [← Complex.exp_add, hl, mul_add] }
  let σ : ℂ → π →* SpecialLinearGroup (Fin 2) ℂ := fun z => sl2DiagHom.comp (χ * e z)
  have hσ : ∀ z γ, (σ z γ).1.trace = χ γ * Complex.exp (z * l γ) +
      (χ γ : ℂ)⁻¹ * Complex.exp (-(z * l γ)) := fun z γ => by
    refine (trace_sl2DiagHom _).trans ?_
    rw [Units.val_inv_eq_inv_val]
    show (χ γ : ℂ) * Complex.exp (z * l γ) + ((χ γ : ℂ) * Complex.exp (z * l γ))⁻¹ = _
    rw [_root_.mul_inv, Complex.exp_neg]
  have h0 : f ρ = f (σ 0) := traceAlgebra_apply_eq_of_forall_trace_eq hf fun γ => by
    rw [hσ, hχ, trace_sl2DiagHom, Units.val_inv_eq_inv_val]
    simp
  have hcont : Continuous fun z => f (σ z) := by
    clear h h0
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨γ, rfl⟩ := hf
      refine (show Continuous fun z => χ γ * Complex.exp (z * l γ) +
        (χ γ : ℂ)⁻¹ * Complex.exp (-(z * l γ)) by fun_prop).congr fun z => (hσ z γ).symm
    | algebraMap c => exact continuous_const
    | add f₁ f₂ _ _ h₁ h₂ => exact h₁.add h₂
    | mul f₁ f₂ _ _ h₁ h₂ => exact h₁.mul h₂
  have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f (σ z) = 0 := by
    have hχ₁ : (χ γ₁ : ℂ) ≠ 0 := (χ γ₁).ne_zero
    have hd : HasDerivAt (fun z : ℂ => ((χ γ₁ : ℂ) * Complex.exp (z * l γ₁)) ^ 2)
        (2 * (χ γ₁ : ℂ) ^ 2 * l γ₁) 0 := by
      refine (((((hasDerivAt_id (0 : ℂ)).mul_const (l γ₁)).cexp).const_mul
        (χ γ₁ : ℂ)).pow 2).congr_deriv ?_
      simp
      ring
    filter_upwards [hd.eventually_ne (c := 1) (by simp [hχ₁, h₁])] with z hz
    refine h _ ⟨γ₁, fun h4 => hz ?_⟩
    rw [hσ, Complex.exp_neg] at h4
    have hE := Complex.exp_ne_zero (z * l γ₁)
    field_simp at h4
    have h5 : ((χ γ₁ * Complex.exp (z * l γ₁)) ^ 2 - 1 : ℂ) ^ 2 = 0 := by linear_combination h4
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
  rw [h0]
  exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hev.mono fun z hz => hz.symm))

end Density

/-- **The crossing formula and the symplectic form on a torus.**  On a closed oriented surface of
genus one a Poisson structure on the invariant functions satisfies the crossing formula exactly when
its value at every diagonal representation with a value that has two different eigenvalues is the
Poisson bracket of the differentials for Goldman's symplectic form. -/
theorem isGoldmanBracket_iff_of_torus {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) (x : S) (hS : Surface.IsOfType S 1 0 0) {c : ℂ} (hc : c ≠ 0)
    (P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup S x))) :
    IsGoldmanBracket o x c P ↔ ∀ a b (ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ),
      (∃ γ, (ρ γ).1.trace ^ 2 ≠ 4) →
        ∃ Ω da db, IsGoldmanForm o x (A := Rep.of (adjoint.comp ρ))
            (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) Ω ∧
          IsDifferential ρ a da ∧ IsDifferential ρ b db ∧
          Ω.IsPoissonBracket da db ((P.bracket a b).1 ρ) := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.pathConnectedSpace
  -- the group is free abelian of rank two
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨e'⟩ := StatementNotions.TorusQuotient.nonempty_mulEquiv_surfaceGroup
  let ε := ((MulEquiv.inv' _).trans e).trans e'.symm
  have hπ : ∀ γ δ : FundamentalGroup S x, γ * δ = δ * γ := fun γ δ => ε.injective
    ((map_mul ε γ δ).trans ((mul_comm _ _).trans (map_mul ε δ γ).symm))
  let l : FundamentalGroup S x → ℂ := fun γ => ((ε γ).toAdd.1 : ℤ)
  have hl : ∀ γ δ, l (γ * δ) = l γ + l δ := fun γ δ => by
    show (((ε (γ * δ)).toAdd.1 : ℤ) : ℂ) = _
    rw [map_mul, toAdd_mul, Prod.fst_add, Int.cast_add]
  have h1 : l (ε.symm (Multiplicative.ofAdd (1, 0))) ≠ 0 := by simp [l]
  let I : Set (FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ) :=
    {ρ | ∃ γ, (ρ γ).1.trace ^ 2 ≠ 4}
  have hV : ∀ ρ ∈ I, Function.Bijective (firstVariation ρ) := fun ρ ⟨γ, hγ⟩ =>
    ⟨firstVariation_injective ρ, surjective_firstVariation_of_commute hπ hγ⟩
  choose! D hD hl' hr hcross using fun ρ h => exists_symplecticBracketMap o hS le_rfl hc (hV ρ h)
  refine (isGoldmanBracket_iff_of_dense o (I := I)
    (fun f hf h => eq_zero_of_forall_trace_sq_ne_four hπ hl h1 hf h) hl' hr
    (fun ρ hρ α β hαβ γα γβ hα hβ e he =>
      hcross ρ hρ α β hαβ γα γβ hα hβ e he _ _ (fun _ => rfl) fun _ => rfl) P).trans ?_
  exact ⟨fun h a b ρ hρ => (hD ρ hρ a b _).2 (h ρ hρ a b),
    fun h ρ hρ a b => (hD ρ hρ a b _).1 (h a b ρ hρ)⟩

end Supplements
