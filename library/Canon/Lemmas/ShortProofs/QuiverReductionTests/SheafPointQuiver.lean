/-
A line without arrows.
-/
import Canon.Lemmas.ChainFactorization.QuiverLocalization
import Canon.Lemmas.ShortProofs.QuiverReduction.SectionFractions
import Canon.Lemmas.ShortProofs.QuiverReductionTests.LocusLines

/-!
# One line without arrows

The moment maps of a quiver of one vertex and no arrow are one.  So the quantum moment ideal is
everything at `ξ ≠ 1`, and at `ξ = 1` a character of the quantum algebra kills it.

## Main results

* `ShortProofs.QuiverReductionTests.pointQuiver_ideal_top`: the ideal at `ξ ≠ 1`.
* `ShortProofs.QuiverReductionTests.exists_character`: the character at `ξ = 1`.
* `ShortProofs.QuiverReductionTests.value_eq_of_isFraction`: a fraction has a well defined value at
  such a character.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver

namespace ShortProofs.QuiverReductionTests

/-- The quiver of one vertex and no arrow. -/
abbrev pointQuiver : SourceTargetQuiver.{0, 0} := ⟨Fin 1, Fin 0, Fin.elim0, Fin.elim0⟩

/-- There is one representation, so a function is its value there. -/
theorem pointQuiver_eq_algebraMap (x : FramedLocusRing ℂ pointQuiver (fun _ => 1) →ₐ[ℂ] ℂ)
    (z : FramedLocusRing ℂ pointQuiver fun _ => 1) : z = algebraMap ℂ _ (x z) :=
  AlgHom.congr_fun (φ₁ := AlgHom.id ℂ _) (φ₂ := (Algebra.ofId ℂ _).comp x)
    (Localization.algHom_ext (A := MvPolynomial (pointQuiver.Entry fun _ => 1) ℂ)
      (Submonoid.powers _) (MvPolynomial.algHom_ext fun e => e.1.elim Fin.elim0 Fin.elim0)) z

/-- The quantum moment map is one. -/
theorem pointQuiver_momentMap (q : ℂˣ) (v : Fin 1) :
    DetLocalizedQuantumQuiverAlgebra.momentMap q pointQuiver (fun _ => 1) v = 1 := by
  simp [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, momentProduct]

/-- So the quantum moment ideal of other scalars is everything. -/
theorem pointQuiver_ideal_top (q : ℂˣ) {ξ : Fin 1 → ℂˣ} (hξ : ξ 0 ≠ 1) :
    reductionIdeal (Q := pointQuiver) (d := fun _ => 1) q ξ = ⊤ := by
  refine Ideal.eq_top_of_isUnit_mem _ (Submodule.subset_span ⟨(0 : Fin 1), (0 : Fin 1), (0 : Fin 1),
    rfl⟩) ?_
  have h := (IsUnit.mk0 (1 - (ξ 0 : ℂ)) (sub_ne_zero.2 fun e => hξ (Units.val_eq_one.1 e.symm))).map
    (algebraMap ℂ (DetLocalizedQuantumQuiverAlgebra q pointQuiver fun _ => 1))
  rw [map_sub, map_one, Algebra.algebraMap_eq_smul_one] at h
  rw [pointQuiver_momentMap]
  simpa using h

/-- At `ξ = 1` a character of the quantum algebra kills it. -/
theorem exists_character (q : ℂˣ) :
    ∃ φ : DetLocalizedQuantumQuiverAlgebra q pointQuiver (fun _ => 1) →ₐ[ℂ] ℂ,
      ∀ z ∈ reductionIdeal (Q := pointQuiver) (d := fun _ => 1) q 1, φ z = 0 := by
  let G : pointQuiver.MatrixFamily (fun _ => 1) ℂ := fun x =>
    Sum.elim (fun e => Fin.elim0 e) (fun e => Fin.elim0 e) x
  have hG : QuiverFrobenius.IsQuiverFamily q G :=
    ⟨fun e => Fin.elim0 e, fun e => Fin.elim0 e, fun x => x.elim Fin.elim0 Fin.elim0⟩
  let φ := DetLocalizedQuantumQuiverAlgebra.lift G hG fun x => x.elim Fin.elim0 Fin.elim0
  refine ⟨φ, fun z hz => ?_⟩
  induction hz using Submodule.span_induction with
  | zero => exact map_zero φ
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [smul_eq_mul, map_mul, ha, mul_zero]
  | mem a ha =>
    obtain ⟨v, i, j, rfl⟩ := ha
    simp [pointQuiver_momentMap]

/-- Scalars are semi-invariants of the trivial weight. -/
theorem scalar_mem_quantumSemi {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (ξ : Fin 1 → ℂˣ) {θ : Fin 1 → ℤ} {m : ℕ} (h : m * θ 0 = 0)
    (c : ℂ) : algebraMap ℂ (DetLocalizedQuantumQuiverAlgebra q pointQuiver fun _ => 1) c ∈
      QuiverReduction.quantumSemi (Q := pointQuiver) hℓ hℓ1 hq ξ θ m := by
  refine ⟨⟨_, ?_, by rw [sub_self]; exact Submodule.zero_mem _⟩,
    fun v => ⟨fun μ => ?_, fun p => p.elim0⟩⟩
  · rw [Algebra.algebraMap_eq_smul_one]
    refine Submodule.smul_mem _ c (Submodule.subset_span ⟨[], fun v => ?_, rfl⟩)
    obtain rfl : v = (0 : Fin 1) := Subsingleton.elim _ _
    simp [mul_assoc, h]
  · simp [Algebra.algebraMap_eq_smul_one, Bialgebra.ModuleAlgebra.act_one, RestrictedUq.counit_K]

/-- **A fraction has a well defined value** at a character that kills the moment ideal. -/
theorem value_eq_of_isFraction {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₁]
    [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ}
    {hq : IsPrimitiveRoot (q : ℂ) ℓ} {ξ : Q.I₀ → ℂˣ} {Z : Type*} [CommRing Z] [Algebra ℂ Z]
    {σ : GlModuleAlgebra d Z} {I : Ideal Z} {θ : Q.I₀ → ℤ} {m : ℕ}
    {Fr : Z →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d} {hFr : ∀ z b, Fr z * b = b * Fr z}
    {f : σ.semiInvariants I θ m} (φ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ] ℂ)
    (hφ : ∀ z ∈ reductionIdeal q ξ, φ z = 0) (hf : φ (Fr f) ≠ 0)
    {s : CentralSections hℓ hℓ1 hq ξ hFr f}
    {r r' : DetLocalizedQuantumQuiverAlgebra q Q d} {k k' : ℕ} (hs : s.IsFraction r k)
    (hs' : s.IsFraction r' k') : φ r * φ (Fr f) ^ k' = φ r' * φ (Fr f) ^ k := by
  have e := hs.symm.trans hs'
  rw [QuiverReduction.fractionClass_eq, QuiverReduction.fractionClass_eq,
    Submodule.Quotient.eq, ← QuiverReduction.frac_mul_pow _ r k k',
    ← QuiverReduction.frac_mul_pow _ r' k' k, add_comm k' k, QuiverReduction.frac_eq,
    QuiverReduction.frac_eq, ← sub_mul, ← map_sub, ← QuiverReduction.frac_eq] at e
  obtain ⟨i, hi⟩ :=
    (QuiverReduction.frac_mem_localizedIdeal_iff _ (fun x => (hFr f x).symm) _ _).1 e
  have h := hφ _ hi
  simpa [hf, sub_eq_zero] using h

end ShortProofs.QuiverReductionTests

end
