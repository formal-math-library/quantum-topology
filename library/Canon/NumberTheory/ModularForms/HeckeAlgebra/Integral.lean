import Canon.NumberTheory.ModularForms.HeckeAlgebra.WeightTwo
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Spectrum.Maximal.Defs

open scoped MatrixGroups ModularForm Pointwise TensorProduct

open UpperHalfPlane CongruenceSubgroup ConjAct Matrix.SpecialLinearGroup

noncomputable section

namespace ModularForm

variable {k : ℤ}

/-- `[f]`: the newforms `g` of level `M` with `aₙ(g) = σ(aₙ(f))` for all `n`, `σ ∈ Aut(ℂ)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 40, prose.
Catalogue: nt-def-galois-orbit-of-a-newform-and-its-hecke-eigenvalue-field. -/
def galoisOrbit {M : ℕ+} (f : ModularForm (Gamma1 M) k) : Set (ModularForm (Gamma1 M) k) :=
  {g | g.IsNewform ∧ ∃ σ : ℂ ≃+* ℂ, ∀ n, (qExpansion 1 g).coeff n = σ ((qExpansion 1 f).coeff n)}

/-- `K_f = ℚ(aₙ(f) : n ≥ 0) ⊆ ℂ`, the subfield of `ℂ` generated over `ℚ` by the
`q`-expansion coefficients of `f`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 40, prose.
Catalogue: nt-def-galois-orbit-of-a-newform-and-its-hecke-eigenvalue-field. -/
def coeffField {M : ℕ+} (f : ModularForm (Gamma1 M) k) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range fun n ↦ (qExpansion 1 f).coeff n)

/-- `⊕_{g ∈ [f]} S_g` at level `N`, `S_g` spanned by the `g(aτ)`, `aM ∣ N`, as functions.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 40, prose.
Catalogue: nt-def-the-q-rational-subspace-s-f. -/
def galoisOrbitSpan (N : ℕ+) {M : ℕ+} (f : ModularForm (Gamma1 M) k) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ {h | ∃ g ∈ galoisOrbit f, ∃ (t : ℕ+) (ht : (M : ℕ) * t ∣ N),
    h = ⇑(degeneracyAlpha M N t ht k g)}

/-- `S[f]`: the forms in `⊕_{g ∈ [f]} S_g` with rational Fourier coefficients, a `ℚ`-space.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 40, prose.
Catalogue: nt-def-the-q-rational-subspace-s-f. -/
def rationalOrbitSpace (N : ℕ+) {M : ℕ+} (f : ModularForm (Gamma1 M) k) : Submodule ℚ (ℍ → ℂ) :=
  (galoisOrbitSpan N f).restrictScalars ℚ ⊓ CuspForm.rationalSubspace (Gamma1 N) le_rfl k

end ModularForm

namespace CuspForm

variable (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne] (k : ℤ)

/-- `[Γ g Γ] f = Σᵢ f ∣[k] g γᵢ`, `γᵢ` over `(g⁻¹ Γ g ∩ Γ) \ Γ`, for `g ∈ GL(2, ℚ)`, `det g > 0`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 39, prose.
Catalogue: nt-def-hecke-algebra-8. -/
def doubleCoset (g₀ : GL (Fin 2) ℚ) (hdet : 0 < (g₀.map (Rat.castHom ℝ)).det.val) :
    Module.End ℂ (CuspForm Γ k) :=
  let g : GL (Fin 2) ℝ := g₀.map (Rat.castHom ℝ)
  have hg : 0 < g.det.val := hdet
  haveI : (toConjAct g⁻¹ • Γ).IsFiniteRelIndex Γ := by
    have h := Subgroup.IsArithmetic.conj Γ g₀⁻¹
    rw [map_inv] at h
    exact ⟨(h.is_commensurable.trans (Subgroup.IsArithmetic.is_commensurable (𝒢 := Γ)).symm).1⟩
  { toFun f := CuspForm.trace _ (CuspForm.translate f g)
    map_add' f f' := by
      ext z
      simp only [CuspForm.coe_trace, Finset.sum_apply, FunLike.coe_add, Pi.add_apply,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      induction q using Quotient.inductionOn with
      | h r =>
        change ((⇑(f + f') ∣[k] g) ∣[k] (_ : GL (Fin 2) ℝ)) z =
          ((⇑f ∣[k] g) ∣[k] (_ : GL (Fin 2) ℝ)) z + ((⇑f' ∣[k] g) ∣[k] (_ : GL (Fin 2) ℝ)) z
        simp only [FunLike.coe_add, SlashAction.add_slash, Pi.add_apply]
    map_smul' c f := by
      ext z
      simp only [CuspForm.coe_trace, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      induction q using Quotient.inductionOn with
      | h r =>
        change ((⇑(c • f) ∣[k] g) ∣[k] ((r : GL (Fin 2) ℝ)⁻¹)) z =
          c • ((⇑f ∣[k] g) ∣[k] ((r : GL (Fin 2) ℝ)⁻¹)) z
        simp only [FunLike.coe_smul, ModularForm.smul_slash, σ, hg, map_inv,
          Subgroup.HasDetOne.det_eq r.2, inv_one, Units.val_one, zero_lt_one, ↓reduceIte,
          ContinuousAlgEquiv.refl_apply, Pi.smul_apply, smul_eq_mul] }

/-- The Hecke operator `T_p = [Γ (1 0; 0 p) Γ]`, `p` prime (`U_p` when `p ∣ N`).
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 39, prose.
Catalogue: nt-def-hecke-algebra-8. -/
def heckeT (p : Nat.Primes) : Module.End ℂ (CuspForm Γ k) :=
  doubleCoset Γ k (heckeDiag 1 p) (by
    simp only [heckeDiag]
    split_ifs with h
    · simp only [map_one, Units.val_one, zero_lt_one]
    · simp only [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_map_apply,
        Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Rat.coe_castHom, Matrix.det_fin_two,
        Fin.isValue, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        sub_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Rat.cast_natCast, Rat.cast_zero,
        mul_zero]
      exact_mod_cast Nat.pos_of_ne_zero h)

/-- `γ_d = (a -b; N d̃) ∈ Γ₀(N)`, `d̃ ∈ [0, N)` lifting `d ∈ (ℤ/N)ˣ`, `a d̃ + b N = 1` (Bézout).
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 39, prose.
Catalogue: nt-def-hecke-algebra-8. -/
def diamondMatrix (N : ℕ) (d : (ZMod N)ˣ) : SL(2, ℤ) :=
  ⟨!![Int.gcdA (d : ZMod N).val N, -Int.gcdB (d : ZMod N).val N; N, (d : ZMod N).val], by
    have h := Int.gcd_eq_gcd_ab ((d : ZMod N).val) N
    rw [Int.gcd_natCast_natCast, ZMod.val_coe_unit_coprime d, Nat.cast_one] at h
    rw [Matrix.det_fin_two_of]
    linear_combination -h⟩

/-- The diamond operator `⟨d⟩ f = [Γ γ_d Γ] f`; DDT's `⟨d⟩ f = f ∣[k] γ_d` only when
`Γ₁(N) ≤ Γ ≤ Γ₀(N)` (then `Γ` is normal in `Γ₀(N)`), as `heckeRing` requires.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 39, prose.
Catalogue: nt-def-hecke-algebra-8. -/
def diamond (N : ℕ) (d : (ZMod N)ˣ) : Module.End ℂ (CuspForm Γ k) :=
  doubleCoset Γ k (mapGL ℚ (diamondMatrix N d)) (by
    rw [Matrix.GeneralLinearGroup.map_det, det_mapGL, map_one, Units.val_one]; exact one_pos)

/-- `𝕋_ℤ`: the subring of `End(S_k(Γ))` generated by the `T_p` and the `⟨d⟩`, `d ∈ (ℤ/N)ˣ`
(the same ring as the one generated by all `Tₙ` and `⟨d⟩`), for `Γ₁(N) ≤ Γ ≤ Γ₀(N)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 39, prose.
Catalogue: nt-def-hecke-algebra-8. -/
def heckeRing (N : ℕ) (_hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (_hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :
    Subalgebra ℤ (Module.End ℂ (CuspForm Γ k)) :=
  Algebra.adjoin ℤ (Set.range (heckeT Γ k) ∪ Set.range (diamond Γ k N))

/-- `𝕋_A = 𝕋_ℤ ⊗ A`, an `A`-algebra, for a commutative ring `A` and `Γ₁(N) ≤ Γ ≤ Γ₀(N)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 39, prose.
Catalogue: nt-def-hecke-algebra-8. -/
abbrev heckeRingOver (N : ℕ) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) (A : Type*) [CommRing A] : Type _ :=
  A ⊗[ℤ] heckeRing Γ k N hΓ hΓ₀

/-- `S_k(Γ, ℤ)`: the forms in `S_k(Γ)` whose `q`-expansion (`q = e^{2πiτ}`) lies in `ℤ[[q]]`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 38, prose.
Catalogue: nt-def-integral-and-a-valued-structure-on-the-space-of-cusp-forms. -/
def integralForms (N : ℕ) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ) :
    Submodule ℤ (CuspForm Γ k) :=
  have hT : (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem ((Gamma1_mem N _).2 (by
      simp only [ModularGroup.T, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one,
        Int.cast_zero, and_self]))]
    exact AddSubgroup.mem_zmultiples 1
  have h1 : (1 : ℝ) ∈ Γ.strictPeriods :=
    Subgroup.mem_strictPeriods_iff.2 (hΓ (Subgroup.mem_strictPeriods_iff.1 hT))
  AddSubgroup.toIntSubmodule <| AddSubgroup.comap
    ((ModularForm.qExpansionAddHom one_pos h1 k).comp (toModularFormₗ (Γ := Γ) (k := k)))
    (PowerSeries.map (Int.castRingHom ℂ)).range.toAddSubgroup

/-- `S_k(Γ, A) = S_k(Γ, ℤ) ⊗ A`, as the base change `A ⊗[ℤ] S_k(Γ, ℤ)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 38, prose.
Catalogue: nt-def-integral-and-a-valued-structure-on-the-space-of-cusp-forms. -/
abbrev formsOver (N : ℕ) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ) (A : Type*)
    [CommRing A] : Type _ := A ⊗[ℤ] integralForms Γ k N hΓ

/-- `S_k(N, χ, A) ⊆ S_k(N, A)` (`Γ = Γ₁(N)`): where `⟨d⟩ ⊗ A` acts as `χ(d)`, `χ : (ℤ/N)ˣ → Aˣ`;
`⟨d⟩ ⊗ A` is the base change of any `φ` restricting `⟨d⟩` to `S_k(Γ₁(N), ℤ)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 38, prose.
Catalogue: nt-def-integral-and-a-valued-structure-on-the-space-of-cusp-forms. -/
def formsOverWithCharacter (N : ℕ) [NeZero N] (A : Type*) [CommRing A] (χ : (ZMod N)ˣ →* Aˣ) :
    Submodule A (A ⊗[ℤ] integralForms (Gamma1 N) k N le_rfl) :=
  ⨅ (d : (ZMod N)ˣ) (φ : integralForms (Gamma1 N) k N le_rfl →ₗ[ℤ] integralForms _ k N le_rfl)
    (_ : ∀ f, (φ f : CuspForm (Gamma1 N) k) = diamond (Gamma1 N) k N d (f : CuspForm _ k)),
    LinearMap.ker (φ.baseChange A - ((χ d : Aˣ) : A) • LinearMap.id)

/-- `f ↦ f` from `S_k(Γ)` to functions `ℍ → ℂ`, `ℂ`-linearly.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, Definition 1.21, p. 31.
Catalogue: nt-def-old-subspace-of-cusp-forms. -/
def coeLinear : CuspForm Γ k →ₗ[ℂ] ℍ → ℂ where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The old subspace of `S_k(Γ)`, `Γ₁(N) ≤ Γ`: the forms lying in the span of the `g(aτ)`,
`g ∈ S_k(Γ₁(M))`, `M ⊊ N`, `aM ∣ N` (Stein's old subspace of `S_k(Γ₁(N))`). At level `1` it is `0`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, Definition 1.21, p. 31.
Catalogue: nt-def-old-subspace-of-cusp-forms. -/
def oldForms (N : ℕ+) (_hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ) :
    Submodule ℂ (CuspForm Γ k) :=
  (ModularForm.oldSubspace N k).map
    ({ toFun f := f, map_add' _ _ := rfl, map_smul' _ _ := rfl } :
      ModularForm (Gamma1 N) k →ₗ[ℂ] ℍ → ℂ) |>.comap (coeLinear Γ k)

/-- `⟨f, g⟩ = ∫_{Γ\ℍ} f conj(g) y^k dμ`, as `∫_𝓕 Σ_{γ ∈ SL(2, ℤ)/Γ} (f conj(g) y^k)(γ⁻¹τ) dμ`
(`𝓕` the standard fundamental domain, `dμ = y⁻² dx dy`; twice DDT's value if `-1 ∉ Γ`).
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, Definition 1.21, p. 31.
Catalogue: nt-def-new-subspace-of-cusp-forms. -/
def peterssonProduct (f g : CuspForm Γ k) : ℂ :=
  ∫ τ in ModularGroup.fd, ∑ᶠ q : SL(2, ℤ) ⧸ Γ.comap (mapGL ℝ), petersson k g f (q.out⁻¹ • τ)

/-- The new subspace of `S_k(Γ)`, `Γ₁(N) ≤ Γ`: the Petersson-orthogonal complement of `oldForms`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, Definition 1.21, p. 31.
Catalogue: nt-def-new-subspace-of-cusp-forms. -/
def newForms (N : ℕ+) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ) :
    Submodule ℂ (CuspForm Γ k) :=
  Submodule.span ℂ {f | ∀ g ∈ oldForms Γ k N hΓ, peterssonProduct Γ k f g = 0}

/-- A normalized eigenform: an eigenvector of every `t ∈ 𝕋_ℤ` with `a₁(f) = 1`, for
`Γ₁(N) ≤ Γ ≤ Γ₀(N)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 30, prose.
Catalogue: nt-def-normalized-eigenform. -/
def IsNormalizedEigenform (N : ℕ) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) (f : CuspForm Γ k) : Prop :=
  (∀ t ∈ heckeRing Γ k N hΓ hΓ₀, ∃ c : ℂ, t f = c • f) ∧ (qExpansion 1 f).coeff 1 = 1

/-- `θ_f : 𝕋_ℤ → ℂ`, `t ↦` the eigenvalue of `t` on `f` (so `Tₙ ↦ aₙ(f)`), `Γ₁(N) ≤ Γ ≤ Γ₀(N)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 108, prose, unnumbered.
Catalogue: nt-def-eigenvalue-homomorphism-f-associated-to-a-normalized-eigenfo. -/
def eigenvalueHom {N : ℕ} {hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ}
    {hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))} {f : CuspForm Γ k}
    (hf : IsNormalizedEigenform Γ k N hΓ hΓ₀ f) : heckeRing Γ k N hΓ hΓ₀ →+* ℂ :=
  have hf0 : f ≠ 0 := fun h ↦ by
    have h2 := hf.2
    rw [h, FunLike.coe_zero, qExpansion_zero, map_zero] at h2
    exact zero_ne_one h2
  let c (t : heckeRing Γ k N hΓ hΓ₀) : ℂ := Classical.choose (hf.1 t t.2)
  have hs (t : heckeRing Γ k N hΓ hΓ₀) : t.1 f = c t • f := Classical.choose_spec (hf.1 t t.2)
  have key (t : heckeRing Γ k N hΓ hΓ₀) (a : ℂ) (h : t.1 f = a • f) : c t = a :=
    smul_left_injective ℂ hf0 ((hs t).symm.trans h)
  { toFun := c
    map_one' := key 1 1 (by rw [one_smul]; rfl)
    map_mul' s t := key _ _ <| calc (s * t).1 f = s.1 (t.1 f) := rfl
      _ = c t • s.1 f := (congrArg s.1 (hs t)).trans (map_smul s.1 _ _)
      _ = (c s * c t) • f := by rw [hs s, smul_smul, mul_comm]
    map_zero' := key 0 0 (by rw [zero_smul]; rfl)
    map_add' s t := key _ _ <| calc (s + t).1 f = s.1 f + t.1 f := rfl
      _ = (c s + c t) • f := by rw [hs s, hs t, add_smul] }

/-- `a₁ : S_k(Γ, ℤ) → ℤ`, the first Fourier coefficient (`q = e^{2πiτ}`) of an integral form.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 108, prose, unnumbered.
Catalogue: nt-def-eigenvalue-homomorphism-f-associated-to-a-normalized-eigenfo. -/
def coeffOneInt (N : ℕ) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ) :
    integralForms Γ k N hΓ →ₗ[ℤ] ℤ :=
  have hF (g : integralForms Γ k N hΓ) := Classical.choose_spec g.2
  have hinj := PowerSeries.map_injective _ (Int.cast_injective (α := ℂ))
  AddMonoidHom.toIntLinearMap
    { toFun g := PowerSeries.coeff 1 (Classical.choose g.2)
      map_zero' := by
        rw [← map_zero (PowerSeries.coeff (R := ℤ) 1)]
        refine congrArg _ (hinj ?_)
        rw [hF, map_zero, Submodule.coe_zero, map_zero]
      map_add' g h := by
        rw [← map_add]
        refine congrArg _ (hinj ?_)
        rw [map_add, hF, hF, hF, Submodule.coe_add, map_add] }

/-- `a₁ : S_k(Γ, A) → A`, the base change `A ⊗ S_k(Γ, ℤ) → A ⊗ ℤ = A` of `a₁` on `S_k(Γ, ℤ)`
(`S_k(Γ, A) = A ⊗[ℤ] S_k(Γ, ℤ)` is `formsOver`).
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 108, prose, unnumbered.
Catalogue: nt-def-eigenvalue-homomorphism-f-associated-to-a-normalized-eigenfo. -/
def coeffOneOver (N : ℕ) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ) (A : Type*)
    [CommRing A] : A ⊗[ℤ] integralForms Γ k N hΓ →ₗ[A] A :=
  (TensorProduct.AlgebraTensorModule.rid ℤ A A).toLinearMap ∘ₗ
    (coeffOneInt Γ k N hΓ).baseChange A

/-- A normalized eigenform in `S_k(Γ, A) = A ⊗[ℤ] S_k(Γ, ℤ)` (`formsOver`), `Γ₁(N) ≤ Γ ≤ Γ₀(N)`:
each `t ∈ 𝕋_ℤ` restricts to `S_k(Γ, ℤ)` and `f` is an eigenvector of the base change `φ ⊗ A` of
every restriction `φ` of `t` (the restriction is unique), with `a₁(f) = 1`; `A = K̄` (`K` `ℓ`-adic)
or `k̄` (`k` finite).
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 108, prose, unnumbered.
Catalogue: nt-def-eigenvalue-homomorphism-f-associated-to-a-normalized-eigenfo. -/
def IsNormalizedEigenformOver (N : ℕ) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) (A : Type*) [CommRing A]
    (f : A ⊗[ℤ] integralForms Γ k N hΓ) : Prop :=
  (∀ t ∈ heckeRing Γ k N hΓ hΓ₀, ∃ c : A,
    (∃ φ : integralForms Γ k N hΓ →ₗ[ℤ] integralForms Γ k N hΓ,
      ∀ g, (φ g : CuspForm Γ k) = t g) ∧
    ∀ φ : integralForms Γ k N hΓ →ₗ[ℤ] integralForms Γ k N hΓ,
      (∀ g, (φ g : CuspForm Γ k) = t g) → φ.baseChange A f = c • f) ∧
  coeffOneOver Γ k N hΓ A f = 1

/-- `θ_f : 𝕋_ℤ → A`, `t ↦` the eigenvalue of `t ⊗ A` on a normalized eigenform `f ∈ S_k(Γ, A)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 108, prose, unnumbered.
Catalogue: nt-def-eigenvalue-homomorphism-f-associated-to-a-normalized-eigenfo. -/
def eigenvalueHomOver {N : ℕ} {hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ}
    {hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))} {A : Type*} [CommRing A]
    {f : A ⊗[ℤ] integralForms Γ k N hΓ} (hf : IsNormalizedEigenformOver Γ k N hΓ hΓ₀ A f) :
    heckeRing Γ k N hΓ hΓ₀ →+* A :=
  let c (t : heckeRing Γ k N hΓ hΓ₀) : A := Classical.choose (hf.1 t t.2)
  have hs (t : heckeRing Γ k N hΓ hΓ₀) := Classical.choose_spec (hf.1 t t.2)
  have key (t : heckeRing Γ k N hΓ hΓ₀) (a : A)
      (φ : integralForms Γ k N hΓ →ₗ[ℤ] integralForms Γ k N hΓ)
      (hφ : ∀ g, (φ g : CuspForm Γ k) = t.1 g) (h : φ.baseChange A f = a • f) : c t = a := by
    have h1 : c t * coeffOneOver Γ k N hΓ A f = a * coeffOneOver Γ k N hΓ A f := by
      have h2 := congrArg (coeffOneOver Γ k N hΓ A) (((hs t).2 φ hφ).symm.trans h)
      rwa [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
    rwa [hf.2, mul_one, mul_one] at h1
  { toFun := c
    map_one' := key 1 1 LinearMap.id (fun _ ↦ rfl) (by rw [LinearMap.baseChange_id, one_smul]; rfl)
    map_mul' s t := by
      obtain ⟨φ, hφ⟩ := (hs s).1
      obtain ⟨ψ, hψ⟩ := (hs t).1
      refine key _ _ (φ ∘ₗ ψ) (fun g ↦ (hφ (ψ g)).trans (congrArg s.1 (hψ g))) ?_
      rw [LinearMap.baseChange_comp, LinearMap.comp_apply, (hs t).2 ψ hψ, map_smul,
        (hs s).2 φ hφ, smul_smul, mul_comm]
    map_zero' := key 0 0 0 (fun _ ↦ rfl) (by rw [LinearMap.baseChange_zero, zero_smul]; rfl)
    map_add' s t := by
      obtain ⟨φ, hφ⟩ := (hs s).1
      obtain ⟨ψ, hψ⟩ := (hs t).1
      refine key _ _ (φ + ψ) (fun g ↦ congrArg₂ (· + ·) (hφ g) (hψ g)) ?_
      rw [LinearMap.baseChange_add, LinearMap.add_apply, (hs s).2 φ hφ, (hs t).2 ψ hψ,
        add_smul] }

/-- `θ_f : 𝕋_K = K ⊗ 𝕋_ℤ → A`, the `K`-algebra extension of `θ_f : 𝕋_ℤ → A` for a `K`-algebra `A`
(DDT: `A = K̄`).
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 108, prose, unnumbered.
Catalogue: nt-def-eigenvalue-homomorphism-f-associated-to-a-normalized-eigenfo. -/
def eigenvalueAlgHom {N : ℕ} {hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ}
    {hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))} (K : Type*) [CommRing K] {A : Type*}
    [CommRing A] [Algebra K A] {f : A ⊗[ℤ] integralForms Γ k N hΓ}
    (hf : IsNormalizedEigenformOver Γ k N hΓ hΓ₀ A f) : heckeRingOver Γ k N hΓ hΓ₀ K →ₐ[K] A :=
  Algebra.TensorProduct.lift (Algebra.ofId K A) (eigenvalueHomOver Γ k hf).toIntAlgHom
    fun _ _ ↦ Commute.all _ _

/-- `𝕋_{ℤ,[f]}`: the ring generated by the restrictions of `𝕋_ℤ` to `S_{[f]} ⊆ S_k(Γ)`, for
`Γ₁(N) ≤ Γ ≤ Γ₀(N)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 41, prose.
Catalogue: nt-def-integral-hecke-ring-attached-to-a-galois-orbit-f. -/
def orbitHeckeRing (N : ℕ+) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) {M : ℕ+} (f : ModularForm (Gamma1 M) k) :
    Subalgebra ℤ (Module.End ℂ ((ModularForm.galoisOrbitSpan N f).comap (coeLinear Γ k))) :=
  Algebra.adjoin ℤ {φ | ∃ t ∈ heckeRing Γ k N hΓ hΓ₀, ∀ v, (φ v : CuspForm Γ k) = t v}

/-- `𝕋_𝔪`: the localization of `𝕋_{ℤ_ℓ}` at a maximal ideal `𝔪` (of its centre, all of it), for
`Γ₁(N) ≤ Γ ≤ Γ₀(N)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 43, prose.
Catalogue: nt-def-decomposition-of-the-integral-adic-hecke-algebra-into-local. -/
abbrev heckeLocalFactor (N : ℕ) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) (ℓ : ℕ) [Fact ℓ.Prime]
    (m : MaximalSpectrum (Subalgebra.center ℤ_[ℓ] (heckeRingOver Γ k N hΓ hΓ₀ ℤ_[ℓ]))) :
    Type _ :=
  Localization (haveI := m.isMaximal.isPrime; m.asIdeal.primeCompl)

/-- The centre of `𝕋_{ℤ_ℓ}` is a commutative ring (named, so that instance search on `𝕋_𝔪` does
not re-derive it through the tensor product).
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 43, prose.
Catalogue: nt-def-decomposition-of-the-integral-adic-hecke-algebra-into-local. -/
instance instCommRingCenterHeckeRingOver (N : ℕ)
    (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) (ℓ : ℕ) [Fact ℓ.Prime] :
    CommRing (Subalgebra.center ℤ_[ℓ] (heckeRingOver Γ k N hΓ hΓ₀ ℤ_[ℓ])) :=
  inferInstance

/-- `𝕋_𝔪` is a commutative ring (`Localization`'s ring structure over the centre's).
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 43, prose.
Catalogue: nt-def-decomposition-of-the-integral-adic-hecke-algebra-into-local. -/
instance instCommRingHeckeLocalFactor (N : ℕ) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) (ℓ : ℕ) [Fact ℓ.Prime]
    (m : MaximalSpectrum (Subalgebra.center ℤ_[ℓ] (heckeRingOver Γ k N hΓ hΓ₀ ℤ_[ℓ]))) :
    CommRing (heckeLocalFactor Γ k N hΓ hΓ₀ ℓ m) :=
  inferInstance

end CuspForm
