import Canon.AlgebraicGeometry.Group.Reductive.LeviProjection.Sanity
import Canon.Lemmas.ComplementaryLemmas.Semisimplification.CompletelyReducible
import Canon.Lemmas.ComplementaryLemmas.Semisimplification.Uniqueness
import Canon.NumberTheory.Automorphic.ArtinConjecture
import Canon.NumberTheory.ClassFieldTheory.IdeleNorm.Sanity
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

open NumberField IsDedekindDomain

namespace AlgebraicClosure

/-- A square root `i` of `-1` in `ℚ̄`. -/
def sqrtNegOne : AlgebraicClosure ℚ :=
  (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) two_pos).choose

theorem sqrtNegOne_sq : sqrtNegOne ^ 2 = -1 :=
  (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) two_pos).choose_spec

theorem neg_sqrtNegOne_ne : -sqrtNegOne ≠ sqrtNegOne := by
  intro h
  have h2 : (2 : AlgebraicClosure ℚ) * sqrtNegOne = 0 := by linear_combination -h
  rcases mul_eq_zero.1 h2 with h0 | h0
  · exact two_ne_zero h0
  · have := sqrtNegOne_sq
    rw [h0] at this
    norm_num at this

theorem gal_apply_sqrtNegOne (σ : Gal(AlgebraicClosure ℚ/ℚ)) :
    σ sqrtNegOne = sqrtNegOne ∨ σ sqrtNegOne = -sqrtNegOne :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, sqrtNegOne_sq, map_neg, map_one])

open Classical in
/-- The sign of the action of `G_ℚ` on `i`: the quadratic character of `ℚ(i)/ℚ`. -/
def signSqrtNegOne : Gal(AlgebraicClosure ℚ/ℚ) →* ℤˣ where
  toFun σ := if σ sqrtNegOne = sqrtNegOne then 1 else -1
  map_one' := by simp only [AlgEquiv.one_apply, ↓reduceIte]
  map_mul' σ τ := by
    have hne := neg_sqrtNegOne_ne
    rcases gal_apply_sqrtNegOne σ with h1 | h1 <;> rcases gal_apply_sqrtNegOne τ with h2 | h2 <;>
      simp only [AlgEquiv.mul_apply, h1, h2, hne, map_neg, neg_neg, ↓reduceIte, mul_neg, mul_one]

/-- The character `χ_{-4} : G_ℚ → GL_1(ℂ)`, `σ ↦ ±1` as `σ i = ±i`. -/
def quadraticCharacterHom : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 1) ℂ :=
  (Units.map (Matrix.scalar (Fin 1) : ℂ →+* Matrix (Fin 1) (Fin 1) ℂ).toMonoidHom).comp
    ((Units.map (Int.castRingHom ℂ).toMonoidHom).comp signSqrtNegOne)

theorem quadraticCharacterHom_apply_of_fix (σ : Gal(AlgebraicClosure ℚ/ℚ))
    (h : σ sqrtNegOne = sqrtNegOne) : quadraticCharacterHom σ = 1 := by
  simp only [quadraticCharacterHom, RingHom.toMonoidHom_eq_coe, signSqrtNegOne, MonoidHom.coe_comp,
    MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply, h, ↓reduceIte, map_one]

theorem continuous_quadraticCharacterHom : Continuous quadraticCharacterHom := by
  refine continuous_of_continuousAt_one quadraticCharacterHom ?_
  have hint : IsIntegral ℚ sqrtNegOne := Algebra.IsIntegral.isIntegral _
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {sqrtNegOne}) :=
    IntermediateField.adjoin.finiteDimensional hint
  refine (continuousAt_const (y := (1 : GL (Fin 1) ℂ))).congr (Filter.eventually_of_mem
    ((IntermediateField.adjoin ℚ {sqrtNegOne}).fixingSubgroup_isOpen.mem_nhds
      (Subgroup.one_mem _)) fun σ hσ => (quadraticCharacterHom_apply_of_fix σ
        ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _
          (IntermediateField.mem_adjoin_simple_self ℚ sqrtNegOne))).symm)

theorem quadraticCharacterHom_apply_of_ne (σ : Gal(AlgebraicClosure ℚ/ℚ))
    (h : σ sqrtNegOne ≠ sqrtNegOne) :
    ((quadraticCharacterHom σ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) =
      -1 := by
  have hs : signSqrtNegOne σ = -1 := if_neg h
  simp only [quadraticCharacterHom, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    Function.comp_apply, hs, Units.map_neg, map_one, Units.val_neg, Units.val_one]

/-- `χ_{-4}` as a one-dimensional Artin representation. -/
def quadraticCharacter : GaloisRepresentation ℂ 1 :=
  ⟨quadraticCharacterHom, continuous_quadraticCharacterHom⟩

/-- An embedding `ℚ̄ → ℂ`. -/
def someEmbedding : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift

theorem complex_conj_of_sq_eq_neg_one {z : ℂ} (hz : z ^ 2 = -1) : starRingEnd ℂ z = -z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hz.trans Complex.I_sq.symm) with h | h <;>
    simp only [h, map_neg, Complex.conj_I, neg_neg]

end AlgebraicClosure

namespace PadicComplex

variable (p : ℕ) [Fact p.Prime]

/-- Every `p²`-th root of unity of `ℂ_p` lies in `ℚ_p^cycl` (not only the `p`-th ones). -/
theorem mem_cyclotomicCompletion_of_pow_sq (x : ℂ_[p]) (hx : x ^ p ^ 2 = 1) :
    x ∈ cyclotomicCompletion p :=
  Subfield.le_topologicalClosure _ (IntermediateField.subset_adjoin ℚ_[p] _ ⟨2, hx⟩)

/-- Every `p`-power root of unity lies in `ℚ_p^cycl`. -/
theorem mem_cyclotomicCompletion_of_pow (n : ℕ) (x : ℂ_[p]) (hx : x ^ p ^ n = 1) :
    x ∈ cyclotomicCompletion p :=
  Subfield.le_topologicalClosure _ (IntermediateField.subset_adjoin ℚ_[p] _ ⟨n, hx⟩)

/-- `ℚ_p ⊆ ℚ_p^cycl`. -/
theorem algebraMap_mem_cyclotomicCompletion (x : ℚ_[p]) :
    algebraMap ℚ_[p] ℂ_[p] x ∈ cyclotomicCompletion p :=
  Subfield.le_topologicalClosure _ (IntermediateField.algebraMap_mem _ x)

/-- Agreement: `ℚ_p^cycl` is Mathlib's `Subfield.topologicalClosure` of `ℚ_p(μ_{p^∞})`; in
particular it is closed in `ℂ_p`, hence complete. -/
theorem isClosed_cyclotomicCompletion : IsClosed (cyclotomicCompletion p : Set ℂ_[p]) :=
  Subfield.isClosed_topologicalClosure _

end PadicComplex

namespace AlgebraicClosure

/-- Characterisation: `ι ∘ c_ι = conj ∘ ι`. -/
theorem complexConjugation_apply (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) (x : AlgebraicClosure ℚ) :
    ι (complexConjugation ι x) = starRingEnd ℂ (ι x) := by
  let := ι.toRingHom.toAlgebra
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, inferInstance⟩
  exact AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) (AlgebraicClosure ℚ) x

/-- Complex conjugation sends a square root of `-1` to its negative. -/
theorem complexConjugation_apply_sqrtNegOne (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    complexConjugation ι sqrtNegOne = -sqrtNegOne := by
  apply ι.toRingHom.injective
  change ι (complexConjugation ι sqrtNegOne) = ι (-sqrtNegOne)
  rw [complexConjugation_apply, map_neg]
  exact complex_conj_of_sq_eq_neg_one (by rw [← map_pow, sqrtNegOne_sq, map_neg, map_one])

/-- `c_ι ≠ 1`. -/
theorem complexConjugation_ne_one (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) : complexConjugation ι ≠ 1 :=
  fun h => neg_sqrtNegOne_ne (by
    rw [← complexConjugation_apply_sqrtNegOne ι, h, AlgEquiv.one_apply])

end AlgebraicClosure

namespace GaloisRepresentation

open AlgebraicClosure

/-- `χ_{-4}` is odd. -/
theorem isOdd_quadraticCharacter : quadraticCharacter.IsOdd := by
  intro ι
  have h := complexConjugation_apply_sqrtNegOne ι
  have hne : complexConjugation ι sqrtNegOne ≠ sqrtNegOne := h ▸ neg_sqrtNegOne_ne
  show ((quadraticCharacterHom _ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).det = -1
  rw [quadraticCharacterHom_apply_of_ne _ hne]
  simp only [Matrix.det_unique, Fin.default_eq_zero, Fin.isValue, Matrix.neg_apply,
    Matrix.one_apply_eq]

/-- Non-instance: `χ_{-4}` is not even. -/
theorem not_isEven_quadraticCharacter : ¬ quadraticCharacter.IsEven := by
  intro h
  have h1 := h someEmbedding
  rw [isOdd_quadraticCharacter someEmbedding] at h1
  norm_num at h1

/-- The trivial representation is even. -/
theorem isEven_one (n : ℕ) : (1 : GaloisRepresentation ℂ n).IsEven := fun ι => by
  simp only [ContinuousMonoidHom.one_toFun, Units.val_one, Matrix.det_one]

/-- Degenerate case `n = 0`: no representation of dimension `0` over `ℂ` is odd. -/
theorem not_isOdd_of_dim_zero (ρ : GaloisRepresentation ℂ 0) : ¬ ρ.IsOdd := fun h => by
  have h1 := h someEmbedding
  rw [Matrix.det_isEmpty] at h1
  norm_num at h1

end GaloisRepresentation

namespace MonoidHom

open Matrix Matrix.GeneralLinearGroup ComplementaryLemmas.Cocharacter ComplementaryLemmas.LeviProjectionSanity
  ComplementaryLemmas.Unipotent Topology

section

variable {Γ LZ n k : Type*} [Group Γ] [Group LZ] [Fintype n] [DecidableEq n] [Field k]
  [IsAlgClosed k] {L : Subgroup (GL n k)}
  (hL : IsClosed[LinearAlgebraicGroup.zariskiTopology n k] (L : Set (GL n k)))
  (red : LZ →* L) (σ : Γ →* LZ) (c : Cocharacter L)
  (hc : Minimal (fun Q => Q ∈ Set.range Cocharacter.parabolic ∧ ∀ g, red (σ g) ∈ Q) c.parabolic)

/-- If `σ̄` has its image in the Levi subgroup `M(λ)`, then `σ^ss = σ̄`. -/
theorem semisimplification_eq_of_mem_levi (h : ∀ g, red (σ g) ∈ c.levi) :
    semisimplification hL red σ c hc = red.comp σ :=
  MonoidHom.ext fun g => leviProjection_of_mem c hL ⟨red (σ g), hc.1.2 g⟩ (h g)

/-- `σ^ss` has its image in the Levi subgroup `M(λ)`. -/
theorem semisimplification_mem_levi (g : Γ) : semisimplification hL red σ c hc g ∈ c.levi :=
  (leviProjection c hL _).2

/-- A regular function that is constant on conjugacy classes has the same values on `σ^ss` and on
`σ̄`, whatever the choice of the minimal parabolic subgroup and of its Levi subgroup. -/
theorem apply_semisimplification {f : GL n k → k}
    (hf : f ∈ LinearAlgebraicGroup.regularFunctions n k)
    (h : ∀ g x : L, f ((g * x * g⁻¹ : L) : GL n k) = f x) (g : Γ) :
    f (semisimplification hL red σ c hc g) = f (red (σ g)) :=
  apply_limit c hf h ⟨red (σ g), hc.1.2 g⟩

/-- `σ^ss` and `σ̄` have the same characteristic polynomials. -/
theorem charpoly_semisimplification (g : Γ) :
    ((semisimplification hL red σ c hc g : GL n k) : Matrix n n k).charpoly =
      ((red (σ g) : GL n k) : Matrix n n k).charpoly :=
  charpoly_limit c ⟨red (σ g), hc.1.2 g⟩

/-- The image of `σ^ss` in `GL_n(k)` is completely reducible. -/
theorem isCompletelyReducible_semisimplification (red : LZ →* (⊤ : Subgroup (GL n k)))
    (c : Cocharacter (⊤ : Subgroup (GL n k)))
    (hc : Minimal (fun Q => Q ∈ Set.range Cocharacter.parabolic ∧ ∀ g, red (σ g) ∈ Q)
      c.parabolic) :
    IsCompletelyReducibleSubgroup (semisimplification isClosed_top red σ c hc).range :=
  ComplementaryLemmas.isCompletelyReducibleSubgroup_semisimplification isClosed_top (red.comp σ) c hc

/-- The semisimplification of a homomorphism to `GL_n(k)` is unique up to conjugation: all choices
of a minimal parabolic subgroup and of its Levi subgroup give conjugate homomorphisms. -/
theorem exists_conj_semisimplification (red : LZ →* (⊤ : Subgroup (GL n k)))
    (c c' : Cocharacter (⊤ : Subgroup (GL n k)))
    (hc : Minimal (fun Q => Q ∈ Set.range Cocharacter.parabolic ∧ ∀ g, red (σ g) ∈ Q) c.parabolic)
    (hc' : Minimal (fun Q => Q ∈ Set.range Cocharacter.parabolic ∧ ∀ g, red (σ g) ∈ Q)
      c'.parabolic) :
    ∃ x, ∀ g, x * semisimplification isClosed_top red σ c hc g * x⁻¹ =
      semisimplification isClosed_top red σ c' hc' g := by
  have hle (μ : Cocharacter (⊤ : Subgroup (GL n k))) (h : ∀ g, red (σ g) ∈ μ.parabolic) :
      (red.comp σ).range ≤ μ.parabolic := by
    rintro _ ⟨g, rfl⟩
    exact h g
  have hentry (μ : Cocharacter (⊤ : Subgroup (GL n k)))
      (h : Minimal (fun Q => Q ∈ Set.range Cocharacter.parabolic ∧ ∀ g, red (σ g) ∈ Q) μ.parabolic)
      (g : Γ) (i j : n) : ((μ.conj⁻¹ * semisimplification isClosed_top red σ μ h g * μ.conj :
        GL n k) : Matrix n n k) i j = if μ.weight i = μ.weight j then
          ((μ.conj⁻¹ * red (σ g) * μ.conj : GL n k) : Matrix n n k) i j else 0 := by
    have h1 : (μ.conj⁻¹ * limit μ ⟨red (σ g), h.1.2 g⟩ * μ.conj).1 =
        ComplementaryLemmas.weightBlocks μ.weight (μ.conj⁻¹ * (red (σ g) : GL n k) * μ.conj).1 := by
      rw [Units.val_mul, Units.val_mul, coe_limit, Matrix.mul_assoc, Matrix.mul_assoc,
        Units.inv_mul, Matrix.mul_one, Units.inv_mul_cancel_left]
    exact congrFun (congrFun h1 i) j
  exact ComplementaryLemmas.Semisimplification.exists_conj_of_minimal (red.comp σ) _ _ (hle c hc.1.2)
    (hle c' hc'.1.2)
    (fun μ h1 h2 => le_antisymm h2 (hc.2 ⟨⟨μ, rfl⟩, fun g => h1 ⟨g, rfl⟩⟩ h2))
    (fun μ h1 h2 => le_antisymm h2 (hc'.2 ⟨⟨μ, rfl⟩, fun g => h1 ⟨g, rfl⟩⟩ h2))
    (hentry c hc) (hentry c' hc')

end

/-- The semisimplification of the representation `n ↦ [[1, n], [0, 1]]` of `ℤ` is trivial, for every
choice of a minimal parabolic subgroup and of its Levi subgroup. -/
theorem semisimplification_unipotent (c : Cocharacter (⊤ : Subgroup (GL (Fin 2) ℂ)))
    (hc : Minimal (fun Q => Q ∈ Set.range Cocharacter.parabolic ∧
      ∀ g, MonoidHom.id _ (representation g) ∈ Q) c.parabolic) :
    semisimplification isClosed_top (MonoidHom.id _) representation c hc = 1 := by
  have hw : c.weight 0 ≠ c.weight 1 := fun hw => by
    let l : (⊤ : Subgroup (GL (Fin 2) ℂ)) :=
      ⟨mkOfDetNeZero !![1, 0; 1, 1] (by simp [det_fin_two_of]), Subgroup.mem_top _⟩
    have htop : ∀ x, x ∈ c.parabolic := fun x => by
      rw [Cocharacter.mem_parabolic, blockTriangular_iff]
      simp [hw]
    have hl : l ∈ cocharacter.parabolic :=
      hc.2 minimal_parabolic_cocharacter.1 (fun x _ => htop x) (htop _)
    rw [mem_parabolic_cocharacter] at hl
    exact one_ne_zero hl
  refine MonoidHom.ext_mint ?_
  set y := semisimplification isClosed_top (MonoidHom.id _) representation c hc
    (Multiplicative.ofAdd 1) with hy
  set A : GL (Fin 2) ℂ := c.conj⁻¹ * (y : GL (Fin 2) ℂ) * c.conj with hA
  have hy' : y ∈ c.levi := semisimplification_mem_levi isClosed_top _ _ c hc _
  have h01 : (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := apply_eq_zero_of_mem_levi c hy' hw
  have h10 : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := apply_eq_zero_of_mem_levi c hy' hw.symm
  have hchar : (A : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
      ((shear : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly := by
    rw [hA, Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj', hy,
      charpoly_semisimplification, MonoidHom.id_apply, representation_ofAdd_one]
  rw [charpoly_fin_two, charpoly_fin_two] at hchar
  have hdet := congrArg (Polynomial.eval 0) hchar
  have htr := congrArg (Polynomial.eval 1) hchar
  simp [coe_shear, det_fin_two, trace_fin_two, h01] at hdet htr
  have h00 : (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 :=
    sub_eq_zero.1 (mul_self_eq_zero.1 (by
      linear_combination ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - 1) * hdet -
        (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * htr))
  have h11 : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by rw [h00, one_mul] at hdet; exact hdet
  have hA1 : A = 1 := Units.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11])
  have h1 := congrArg (fun z => c.conj * z * c.conj⁻¹) hA1
  simpa [hA, mul_assoc] using h1

end MonoidHom

namespace NumberField

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L] {n : ℕ}

/-- Independence of the choice (guard): for `v ∉ S`, `c_v(r)` is the class of `r(σ)` for EVERY
arithmetic Frobenius `σ` at EVERY prime `Q` of `L` above `v`. -/
theorem frobeniusFamily_eq_mk (r : Gal(L/K) →* GL (Fin n) ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (hS : ∀ v ∉ S, v.asIdeal.ramificationIdxIn (𝓞 L) = 1)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [hQ : Q.IsPrime]
    [hQv : Q.LiesOver v.asIdeal] (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    frobeniusFamily r S hS ⟨v, hv⟩ = ConjClasses.mk (r σ) := by
  have hex : ∃ σ : Gal(L/K), ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.LiesOver v.asIdeal ∧
      IsArithFrobAt (𝓞 K) σ Q := ⟨σ, Q, hQ, hQv, hσ⟩
  obtain ⟨Q₀, hQ₀, hQ₀v, hσ₀⟩ := Classical.epsilon_spec hex
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K) Q₀ Q
    (hQ₀v.over.symm.trans hQv.over)
  have h1 := hσ₀.conj τ
  rw [← hτ] at h1
  have h2 := hσ.mul_inv_mem_inertia h1
  have := v.isMaximal
  have : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  have : Finite v.asIdeal.ResidueField := Finite.of_surjective _
    v.asIdeal.bijective_algebraMap_quotient_residueField.surjective
  have h3 : Nat.card (Q.inertia Gal(L/K)) = 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal Q]
    exact hS v hv
  rw [Subgroup.card_eq_one] at h3
  rw [h3, Subgroup.mem_bot, mul_inv_eq_one] at h2
  show ConjClasses.mk (r _) = ConjClasses.mk (r σ)
  rw [ConjClasses.mk_eq_mk_iff_isConj, h2, map_mul, map_mul, map_inv]
  exact isConj_iff.2 ⟨r τ, rfl⟩

/-- Degenerate case: the trivial representation has the trivial family. -/
theorem frobeniusFamily_one (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∉ S, v.asIdeal.ramificationIdxIn (𝓞 L) = 1) :
    frobeniusFamily (1 : Gal(L/K) →* GL (Fin n) ℂ) S hS = fun _ => 1 :=
  funext fun _ => rfl

end NumberField

namespace NumberField.IdeleGroup.NormMap

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Characterisation: `ω_{K/F}(α) = ω(N_{K/F} α)` on the class of an idèle `a`. -/
theorem baseChange_mk (N : NormMap K L)
    (ω : ContinuousMonoidHom (IdeleGroup K ⧸ (principal K).range) ℂˣ) (a : IdeleGroup L) :
    N.baseChange ω (QuotientGroup.mk a) = ω (QuotientGroup.mk (N.toHom a)) :=
  rfl

/-- `ω_{K/F}` is trivial exactly when `ω` is trivial on the norm classes `N_{K/F}(C_K)`. -/
theorem baseChange_eq_one_iff (N : NormMap K L)
    (ω : ContinuousMonoidHom (IdeleGroup K ⧸ (principal K).range) ℂˣ) :
    N.baseChange ω = 1 ↔ N.classNorm.range ≤ ω.toMonoidHom.ker := by
  constructor
  · rintro h _ ⟨x, rfl⟩
    exact DFunLike.congr_fun h x
  · intro h
    exact MonoidHom.ext fun x => h ⟨x, rfl⟩

/-- For the trivial extension `K/K`, `ω_{K/K} = ω`. -/
theorem baseChange_self (N : NormMap K K)
    (ω : ContinuousMonoidHom (IdeleGroup K ⧸ (principal K).range) ℂˣ) :
    N.baseChange ω = ω.toMonoidHom := by
  rw [IdeleGroup.NormMap.baseChange, IdeleGroup.NormMap.classNorm_self, MonoidHom.comp_id]

end NumberField.IdeleGroup.NormMap

namespace AutomorphicRepresentation

/-- The toy model `ℓ = 2`: `R₁ = Bool` with `σ = not`, one η-stable `π''`, base change to the
multiset `{true, false}`, and the isobaric sum of a pair the multiset of its entries. -/
def toyInduction (π₁ : Bool) (π'' : Unit) : Prop :=
  IsAutomorphicInduction 2 Set.univ Set.univ not id
    (fun _ : Unit => ({true, false} : Multiset Bool))
    (fun f : Fin 2 → Bool => ({f 0, f 1} : Multiset Bool)) π₁ π''

/-- Both `true` and its conjugate `false` induce `π''` (the map is `2`-to-`1`). -/
theorem toyInduction_true_false : toyInduction true () ∧ toyInduction false () := by
  refine ⟨⟨trivial, by decide, trivial, rfl, ?_⟩, ⟨trivial, by decide, trivial, rfl, ?_⟩⟩
  · rfl
  · exact Multiset.pair_comm _ _

/-- Non-instance: a `σ`-fixed `π₁` induces nothing. -/
theorem not_isAutomorphicInduction_of_fixed {R₁ R R'' : Type*} (ℓ : ℕ) (P₁ : Set R₁)
    (P'' : Set R'') (twistη : R'' → R'') (bc : R'' → R) (isobaricSum : (Fin ℓ → R₁) → R)
    (π₁ : R₁) (π'' : R'') :
    ¬ IsAutomorphicInduction ℓ P₁ P'' id twistη bc isobaricSum π₁ π'' :=
  fun h => h.2.1 rfl

end AutomorphicRepresentation

end
