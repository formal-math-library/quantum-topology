import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.TensorCat.CStar.Inner
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.SimpleDual
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# C*-fusion categories: normalised pairings of simple objects

Let `p` be an exact pairing of a simple object `S` of a unitary fusion category in the sense of
C*-categories with an object `T`, with coevaluation `η : 𝟙 ⟶ S ⊗ T` and evaluation
`ε : T ⊗ S ⟶ 𝟙`.  Then `η ≫ η†` and `ε† ≫ ε` are positive multiples of the identity of the unit
object, and rescaling `η` by a positive real number and `ε` by its inverse makes the two
multiples equal (`TensorCat.exists_exactPairing_normalized`).  In particular every class of simple
objects has a dual class and such a pairing of the chosen objects of the two classes
(`TensorCat.exists_simpleClass_exactPairing_normalized`).
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- An exact pairing of a simple object can be rescaled so that its coevaluation and the dagger of
its evaluation have the same norm. -/
theorem exists_exactPairing_normalized {S T : C} [Simple S] (p : ExactPairing S T) :
    ∃ (q : ExactPairing S T) (d : ℝ), 0 < d ∧
      q.coevaluation' ≫ dagger q.coevaluation' = (d : ℂ) • 𝟙 (𝟙_ C) ∧
      dagger q.evaluation' ≫ q.evaluation' = (d : ℂ) • 𝟙 (𝟙_ C) := by
  have := IsFusion.simple_unit ℂ C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hη : p.coevaluation' ≠ 0 :=
    letI := p
    CategoryTheory.Semisimple.coevaluation_ne_zero S T (id_nonzero S)
  have hε : dagger p.evaluation' ≠ 0 := fun h =>
    letI := p
    CategoryTheory.Semisimple.evaluation_ne_zero S T (id_nonzero S) ((dagger_eq_zero_iff _).1 h)
  -- the two squared norms
  obtain ⟨r', hr', hr'eq⟩ : ∃ r' : ℝ, 0 < r' ∧
      daggerInner p.coevaluation' p.coevaluation' = (r' : ℂ) := by
    have h0 := daggerInner_self_nonneg p.coevaluation'
    have hne : daggerInner p.coevaluation' p.coevaluation' ≠ 0 := fun h =>
      hη ((daggerInner_self_eq_zero_iff _).1 h)
    rw [Complex.nonneg_iff] at h0
    refine ⟨(daggerInner p.coevaluation' p.coevaluation').re, lt_of_le_of_ne h0.1 ?_,
      Complex.ext rfl (by simpa using h0.2.symm)⟩
    intro h
    exact hne (Complex.ext h.symm (by simpa using h0.2.symm))
  obtain ⟨r, hr, hreq⟩ : ∃ r : ℝ, 0 < r ∧
      daggerInner (dagger p.evaluation') (dagger p.evaluation') = (r : ℂ) := by
    have h0 := daggerInner_self_nonneg (dagger p.evaluation')
    have hne : daggerInner (dagger p.evaluation') (dagger p.evaluation') ≠ 0 := fun h =>
      hε ((daggerInner_self_eq_zero_iff _).1 h)
    rw [Complex.nonneg_iff] at h0
    refine ⟨(daggerInner (dagger p.evaluation') (dagger p.evaluation')).re,
      lt_of_le_of_ne h0.1 ?_, Complex.ext rfl (by simpa using h0.2.symm)⟩
    intro h
    exact hne (Complex.ext h.symm (by simpa using h0.2.symm))
  -- the scaling factor
  set s : ℝ := Real.sqrt (Real.sqrt (r / r')) with hs
  have hq : 0 < r / r' := div_pos hr hr'
  have hs0 : 0 < s := Real.sqrt_pos.2 (Real.sqrt_pos.2 hq)
  have hs2 : s ^ 2 = Real.sqrt (r / r') := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 2 * s ^ 2 = r / r' := by
    rw [hs2, ← sq, Real.sq_sqrt hq.le]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
  let q : ExactPairing S T :=
    { coevaluation' := (s : ℂ) • p.coevaluation'
      evaluation' := (s : ℂ)⁻¹ • p.evaluation'
      coevaluation_evaluation' := by
        rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
          Linear.comp_smul, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hsC, one_smul]
        exact p.coevaluation_evaluation'
      evaluation_coevaluation' := by
        rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
          Linear.comp_smul, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hsC, one_smul]
        exact p.evaluation_coevaluation' }
  refine ⟨q, s ^ 2 * r', mul_pos (pow_pos hs0 2) hr', ?_, ?_⟩
  · show ((s : ℂ) • p.coevaluation') ≫ dagger ((s : ℂ) • p.coevaluation') = _
    rw [dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      comp_dagger_eq_daggerInner_smul, hr'eq, smul_smul, Complex.conj_ofReal]
    congr 1
    push_cast
    ring
  · show dagger ((s : ℂ)⁻¹ • p.evaluation') ≫ ((s : ℂ)⁻¹ • p.evaluation') = _
    have h1 := comp_dagger_eq_daggerInner_smul (dagger p.evaluation') (dagger p.evaluation')
    rw [dagger_dagger, hreq] at h1
    rw [dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, h1, smul_smul, map_inv₀,
      Complex.conj_ofReal]
    congr 1
    have hr4 : r = s ^ 2 * s ^ 2 * r' := by
      rw [hs4, div_mul_cancel₀ _ hr'.ne']
    rw [hr4]
    push_cast
    field_simp

/-- Every class of simple objects has a dual class and an exact pairing of the chosen objects of
the two classes whose coevaluation and evaluation have the same norm. -/
theorem exists_simpleClass_exactPairing_normalized (i : SimpleClass C) :
    ∃ (i' : SimpleClass C) (q : ExactPairing i.out i'.out) (d : ℝ), 0 < d ∧
      q.coevaluation' ≫ dagger q.coevaluation' = (d : ℂ) • 𝟙 (𝟙_ C) ∧
      dagger q.evaluation' ≫ q.evaluation' = (d : ℂ) • 𝟙 (𝟙_ C) := by
  obtain ⟨T, ⟨p⟩⟩ := IsMultitensor.exists_rightDual ℂ i.out
  have hT : Simple T := IsMultitensor.simple_of_exactPairing ℂ i.out T
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso T
  obtain ⟨q, d, hd, h1, h2⟩ := exists_exactPairing_normalized
    (exactPairingCongrRight (X := i.out) e : ExactPairing i.out (SimpleClass.mk T).out)
  exact ⟨SimpleClass.mk T, q, d, hd, h1, h2⟩

end TensorCat
