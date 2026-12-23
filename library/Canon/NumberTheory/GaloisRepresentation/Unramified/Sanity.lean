import Canon.NumberTheory.GaloisRepresentation.Unramified
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.Tactic.LinearCombination

open NumberField Polynomial Topology IntermediateField

noncomputable section

namespace GaloisRepresentation

local notation "Qbar" => AlgebraicClosure ℚ
local notation "GQ" => Gal(AlgebraicClosure ℚ/ℚ)
local notation "OQ" => 𝓞 (AlgebraicClosure ℚ)

/-- `ℚ̄/ℚ` is algebraic for the `ℚ`-algebra structure found by instance search (there are two,
equal because `ℚ`-algebra structures are unique). -/
instance isAlgebraic_algebraicClosure_rat : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
  convert AlgebraicClosure.isAlgebraic (k := ℚ)
  · rfl
  · exact Subsingleton.elim _ _

/-- `ℚ̄/ℚ` is Galois. -/
instance isGalois_algebraicClosure_rat : IsGalois ℚ (AlgebraicClosure ℚ) :=
  isGalois_iff.2 ⟨inferInstance,
    normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩⟩

/-- Every prime number has a prime of `𝓞 ℚ̄` above it. -/
theorem exists_prime_over (p : ℕ) (hp : p.Prime) :
    ∃ P : Ideal OQ, P.IsPrime ∧ P.under ℤ = Ideal.span {(p : ℤ)} := by
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
  have hle : Ideal.comap (algebraMap ℤ OQ) ⊥ ≤ Ideal.span {(p : ℤ)} := by
    intro z hz
    rw [Ideal.mem_comap, Ideal.mem_bot] at hz
    have h0 : z = 0 := by
      apply (algebraMap ℤ Qbar).injective_int
      rw [map_zero, IsScalarTower.algebraMap_apply ℤ OQ Qbar, hz, map_zero]
    simp [h0]
  obtain ⟨Q, -, hQ, hQp⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (Ideal.span {(p : ℤ)}) (⊥ : Ideal OQ) hle
  exact ⟨Q, hQ, hQp⟩

/-- `σ ↦ σ • b` is locally constant on `Gal(ℚ̄/ℚ)` for `b ∈ 𝓞 ℚ̄`. -/
theorem continuous_smul_const [TopologicalSpace OQ] [DiscreteTopology OQ] (b : OQ) : Continuous fun g : GQ => g • b := by
  have : FiniteDimensional ℚ ℚ⟮(b : Qbar)⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have hU := IntermediateField.fixingSubgroup_isOpen ℚ⟮(b : Qbar)⟯
  rw [continuous_iff_continuousAt]
  intro g
  refine ContinuousAt.congr (f := fun _ => g • b) continuousAt_const ?_
  filter_upwards [(hU.leftCoset g).mem_nhds ((mem_leftCoset_iff g).2 (by simp))] with h hh
  rw [mem_leftCoset_iff] at hh
  have hfix : (g⁻¹ * h) • b = b := RingOfIntegers.ext
    ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ (mem_adjoin_simple_self ℚ _))
  show g • b = h • b
  calc g • b = g • ((g⁻¹ * h) • b) := by rw [hfix]
    _ = h • b := by rw [smul_smul, mul_inv_cancel_left]

/-- The elements of `𝓞 ℚ̄` fixed by `Gal(ℚ̄/ℚ)` are the integers. -/
theorem isInvariant : Algebra.IsInvariant ℤ OQ GQ := by
  refine ⟨fun b hb => ?_⟩
  have h1 : (b : Qbar) ∈ fixedField (⊥ : IntermediateField ℚ Qbar).fixingSubgroup := by
    rw [mem_fixedField_iff]
    intro σ _
    exact congrArg (fun y : OQ => (y : Qbar)) (hb σ)
  rw [InfiniteGalois.fixedField_fixingSubgroup, IntermediateField.mem_bot] at h1
  obtain ⟨q, hq⟩ := h1
  have hint : IsIntegral ℤ q := (isIntegral_algebraMap_iff (algebraMap ℚ Qbar).injective).1
    (by rw [hq]; exact b.isIntegral_coe)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨z, RingOfIntegers.ext ?_⟩
  rw [← hq, ← hz]
  simp

/-- Arithmetic Frobenius elements exist in `Gal(ℚ̄/ℚ)` at every prime of `𝓞 ℚ̄` above `p`. -/
theorem exists_isArithFrobAt (p : ℕ) [hp : Fact p.Prime] (Q : Ideal OQ) [Q.IsPrime]
    (hQ : Q.under ℤ = Ideal.span {(p : ℤ)}) : ∃ σ : GQ, IsArithFrobAt ℤ σ Q := by
  let : TopologicalSpace OQ := ⊥
  have : DiscreteTopology OQ := ⟨rfl⟩
  have : ContinuousSMul GQ OQ :=
    ⟨continuous_prod_of_discrete_right.2 fun b => continuous_smul_const b⟩
  have : Algebra.IsInvariant ℤ OQ GQ := isInvariant
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hQ.symm⟩
  have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q (Ideal.span {(p : ℤ)})
  let _fQ := Ideal.Quotient.field Q
  let _fp := Ideal.Quotient.field (Ideal.span {(p : ℤ)})
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let : Fintype (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
    Fintype.ofEquiv (ZMod p) (Int.quotientSpanNatEquivZMod p).toEquiv.symm
  obtain ⟨⟨σ, hσs⟩, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := GQ)
    (Ideal.span {(p : ℤ)}) Q
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ Ideal.span {(p : ℤ)}) (OQ ⧸ Q))
  refine ⟨σ, fun x => ?_⟩
  have h1 : Ideal.Quotient.mk Q (σ • x) =
      Ideal.Quotient.mk Q x ^ Fintype.card (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
    DFunLike.congr_fun hσ (Ideal.Quotient.mk Q x)
  rw [hQ, Nat.card_eq_fintype_card, ← Ideal.Quotient.eq, map_pow]
  exact h1

/-- A square root `i` of `-1` in `ℚ̄`. -/
def iQ : Qbar := Classical.choose (IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) two_pos)

theorem iQ_sq : iQ ^ 2 = -1 :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) two_pos)

theorem iQ_ne_neg : iQ ≠ -iQ := by
  intro h
  have h2 : (2 : Qbar) * iQ = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h0 | h0
  · exact two_ne_zero h0
  · have h3 := iQ_sq
    rw [h0] at h3
    norm_num at h3

theorem neg_ne_iQ : -iQ ≠ iQ := fun h => iQ_ne_neg h.symm

theorem fix_or_neg (σ : GQ) : σ iQ = iQ ∨ σ iQ = -iQ := by
  have h : (σ iQ) ^ 2 = iQ ^ 2 := by rw [← map_pow, iQ_sq, map_neg, map_one]
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h

/-- `i` as an element of `𝓞 ℚ̄`. -/
def iO : OQ := ⟨iQ, IsIntegral.of_pow two_pos (by rw [iQ_sq]; exact isIntegral_one.neg)⟩

open scoped Classical in
/-- The sign character of `ℚ(i)/ℚ` with values in `GL_1(ℂ)`. -/
def signHom : GQ →* GL (Fin 1) ℂ where
  toFun σ := if σ iQ = iQ then 1 else -1
  map_one' := by simp
  map_mul' σ τ := by
    rcases fix_or_neg σ with h | h <;> rcases fix_or_neg τ with h' | h' <;>
      simp [h, h', neg_ne_iQ]

theorem signHom_of_fix {σ : GQ} (h : σ iQ = iQ) : signHom σ = 1 := by
  simp [signHom, h]

/-- The sign character of `ℚ(i)/ℚ` as a Galois representation of degree one. -/
def signRep : GaloisRepresentation ℂ 1 where
  toMonoidHom := signHom
  continuous_toFun := by
    have : FiniteDimensional ℚ ℚ⟮iQ⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    have hU := IntermediateField.fixingSubgroup_isOpen ℚ⟮iQ⟯
    refine continuous_of_continuousAt_one signHom ?_
    refine ContinuousAt.congr (f := fun _ => signHom 1) continuousAt_const ?_
    filter_upwards [hU.mem_nhds (Subgroup.one_mem _)] with u hu
    show signHom 1 = signHom u
    rw [map_one, signHom_of_fix
      ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hu _ (mem_adjoin_simple_self ℚ iQ))]

theorem signRep_of_fix {σ : GQ} (h : σ iQ = iQ) : signRep σ = 1 := signHom_of_fix h

theorem signRep_of_neg {σ : GQ} (h : σ iQ = -iQ) : signRep σ = -1 := by
  show signHom σ = -1
  simp [signHom, h, neg_ne_iQ]

/-- `2 ∉ P` for a prime `P` of `𝓞 ℚ̄` above an odd prime. -/
theorem two_notMem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Ideal OQ}
    (hP : P.under ℤ = Ideal.span {(p : ℤ)}) : (2 : OQ) ∉ P := by
  intro h2
  have h : (2 : ℤ) ∈ P.under ℤ := by
    show algebraMap ℤ OQ 2 ∈ P
    rw [map_ofNat]
    exact h2
  rw [hP, Ideal.mem_span_singleton] at h
  have h' : p ∣ 2 := by exact_mod_cast h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h')

/-- An arithmetic Frobenius at a prime above `3` sends `i` to `-i`. -/
theorem frob_three_neg {Q : Ideal OQ} {σ : GQ} (hQ : Q.under ℤ = Ideal.span {((3 : ℕ) : ℤ)})
    (hf : IsArithFrobAt ℤ σ Q) : σ iQ = -iQ := by
  rcases fix_or_neg σ with h | h
  · exfalso
    have hmem := hf iO
    rw [hQ, Int.card_ideal_quot] at hmem
    apply two_notMem Nat.prime_three (by norm_num) hQ
    have key : ((MulSemiringAction.toAlgHom ℤ OQ σ) iO - iO ^ 3) * (-iO) = 2 := by
      apply RingOfIntegers.ext
      show algebraMap OQ Qbar _ = algebraMap OQ Qbar 2
      rw [map_mul, map_sub, map_pow, map_neg, map_ofNat]
      show (σ iQ - iQ ^ 3) * -iQ = 2
      rw [h]
      linear_combination (iQ ^ 2 - 2) * iQ_sq
    rw [← key]
    exact Q.mul_mem_right _ hmem
  · exact h

/-- A representative of the class of a central element is that element. -/
theorem rep_eq_of_central {α : Type*} [Group α] {c : ConjClasses α} {g : α}
    (hg : ∀ h, h * g = g * h) (hc : c = ConjClasses.mk g) : c.exists_rep.choose = g := by
  subst hc
  have hrc : IsConj (ConjClasses.mk g).exists_rep.choose g :=
    ConjClasses.mk_eq_mk_iff_isConj.1 (ConjClasses.mk g).exists_rep.choose_spec
  obtain ⟨d, hd⟩ := isConj_iff.1 hrc
  calc (ConjClasses.mk g).exists_rep.choose
      = d⁻¹ * (d * (ConjClasses.mk g).exists_rep.choose * d⁻¹) * d := by group
    _ = g := by rw [hd, hg d⁻¹, inv_mul_cancel_right]

/-- The trivial representation `G → GL_1(ℂ)` is a Galois representation, with image
`{1}` (finite). -/
theorem range_one : Set.range (1 : GaloisRepresentation ℂ 1) = {1} :=
  Set.range_const

/-- Over a discrete field (the source's cases (a) and (b)) a Galois representation has finite
image. -/
theorem finite_range_of_discrete {k : Type*} [Field k] [TopologicalSpace k] [DiscreteTopology k]
    {n : ℕ} (ρ : GaloisRepresentation k n) : (Set.range ρ).Finite :=
  (isCompact_range (map_continuous ρ)).finite_of_discrete

/-- The trivial representation is unramified at every prime. -/
theorem isUnramifiedAt_one {p : ℕ} (hp : p.Prime) :
    (1 : GaloisRepresentation ℂ 1).IsUnramifiedAt p := by
  obtain ⟨P, hPp, hP⟩ := exists_prime_over p hp
  exact ⟨hp, P, hPp, hP, fun _ _ => rfl⟩

/-- No representation is unramified at `0`, which is not a prime. -/
theorem not_isUnramifiedAt_zero {k : Type*} [Field k] [TopologicalSpace k] {n : ℕ}
    (ρ : GaloisRepresentation k n) : ¬ ρ.IsUnramifiedAt 0 :=
  fun h => Nat.not_prime_zero h.1

/-- The sign character of `ℚ(i)/ℚ` is unramified at every odd prime (although its Frobenius at
`p ≡ 3 mod 4` is nontrivial). -/
theorem signRep_isUnramifiedAt {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    signRep.IsUnramifiedAt p := by
  obtain ⟨P, hPp, hP⟩ := exists_prime_over p hp
  refine ⟨hp, P, hPp, hP, fun σ hσ => ?_⟩
  rcases fix_or_neg σ with h | h
  · exact signRep_of_fix h
  · exfalso
    have hmem : σ • iO - iO ∈ P := hσ iO
    apply two_notMem hp hp2 hP
    have key : (σ • iO - iO) * iO = 2 := by
      apply RingOfIntegers.ext
      show algebraMap OQ Qbar _ = algebraMap OQ Qbar 2
      rw [map_mul, map_sub, map_ofNat]
      show (σ iQ - iQ) * iQ = 2
      rw [h]
      linear_combination (-2 : Qbar) * iQ_sq
    rw [← key]
    exact P.mul_mem_right _ hmem

/-- The Frobenius class of the trivial representation is the class of `1`. -/
theorem frobeniusClass_one (p : ℕ) :
    (1 : GaloisRepresentation ℂ 1).frobeniusClass p = ConjClasses.mk 1 := by
  rw [frobeniusClass]
  split_ifs
  · rfl
  · exact ConjClasses.one_eq_mk_one

/-- The Frobenius class at `3` of the sign character of `ℚ(i)/ℚ` is `{-1}`
(`3` is inert in `ℚ(i)`). -/
theorem frobeniusClass_signRep_three : signRep.frobeniusClass 3 = ConjClasses.mk (-1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P, hPp, hP⟩ := exists_prime_over 3 Nat.prime_three
  have := hPp
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt 3 P hP
  have hex : ∃ (P : Ideal OQ) (σ : GQ), P.IsPrime ∧
      P.under ℤ = Ideal.span {((3 : ℕ) : ℤ)} ∧ IsArithFrobAt ℤ σ P := ⟨P, σ, hPp, hP, hσ⟩
  rw [frobeniusClass, dif_pos hex]
  obtain ⟨-, hQ, hfrob⟩ := hex.choose_spec.choose_spec
  rw [signRep_of_neg (frob_three_neg hQ hfrob)]

/-- `P_{p,1}(T) = 1 - T` for the trivial representation of degree one. -/
theorem frobeniusCharpoly_one (p : ℕ) :
    (1 : GaloisRepresentation ℂ 1).frobeniusCharpoly p = 1 - X := by
  rw [frobeniusCharpoly, rep_eq_of_central (fun h => by simp) (frobeniusClass_one p)]
  simp [Matrix.charpolyRev, Matrix.det_unique]

/-- `P_{3,χ}(T) = 1 + T` for the sign character `χ` of `ℚ(i)/ℚ`. -/
theorem frobeniusCharpoly_signRep_three : signRep.frobeniusCharpoly 3 = 1 + X := by
  rw [frobeniusCharpoly, rep_eq_of_central (fun h => by simp) frobeniusClass_signRep_three]
  simp [Matrix.charpolyRev, Matrix.det_unique]

/-- The sign character of `ℚ(i)/ℚ` is unramified outside `2`. -/
theorem signRep_isUnramifiedOutside_two : signRep.IsUnramifiedOutside 2 :=
  fun _ hp hpN => signRep_isUnramifiedAt hp (by rintro rfl; exact hpN dvd_rfl)

/-- Degenerate level `N = 0`: every prime divides `0`, so every representation is unramified
outside `0`. -/
theorem isUnramifiedOutside_zero {k : Type*} [Field k] [TopologicalSpace k] {n : ℕ}
    (ρ : GaloisRepresentation k n) : ρ.IsUnramifiedOutside 0 :=
  fun _ _ h => (h (dvd_zero _)).elim

end GaloisRepresentation

end
