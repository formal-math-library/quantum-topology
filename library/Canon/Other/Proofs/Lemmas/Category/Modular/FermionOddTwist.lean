import Canon.Other.Proofs.Lemmas.Category.BosonAlgebra
import Canon.Other.Proofs.Lemmas.Category.Modular.FermionCentralizerCases
import Canon.Other.Proofs.Lemmas.Category.Modular.Integrality
import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion

/-!
# The twists of odd objects when only super vector spaces centralise a fermion

A ribbon fusion category with positive dimensions, in which the unit and a fermion `f` are the only
simple objects centralising `f`, is modular as soon as it has another simple object, and the twist
of every such object is a sixteenth root of unity.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [Finite (SimpleClass C)] {f : C} [Simple f]

namespace IsFermion

variable (hf : IsFermion f)
  (hcent : ∀ X : C, Simple X → Centralizes X f → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ f))
  (X : C) [Simple X] (h1 : ¬ Nonempty (X ≅ 𝟙_ C)) (h2 : ¬ Nonempty (X ≅ f))

include hcent h1 h2

omit [RibbonCategory C] [Finite (SimpleClass C)] [Simple f] in
/-- If there is a simple object besides the unit and the fermion, the Müger centre is trivial. -/
theorem hasTrivialMuegerCentre : HasTrivialMuegerCentre C := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := C)
  refine hasTrivialMuegerCentre_of_simple fun Y hY hc => ?_
  refine (hcent Y hY (hc f trivial)).resolve_right fun ⟨i⟩ => ?_
  exact not_or.2 ⟨h1, h2⟩ (hcent X inferInstance ((hc X trivial).symm.of_iso_right i))

omit [Simple f] in
/-- If there is a simple object besides the unit and the fermion, the S-matrix is invertible. -/
theorem isUnit_sMatrix : IsUnit (sMatrix ℂ C) :=
  (isUnit_sMatrix_iff ℂ).2
    ⟨sphericalDim_ne_zero (k := ℂ) (C := C), hasTrivialMuegerCentre hcent X h1 h2⟩

variable (hpos : HasPositiveDimensions C)

include hf hpos

/-- The eighth power of the twist of an odd simple object is a sign. -/
theorem twistScalar_pow_eight_eq_or : twistScalar ℂ X ^ 8 = 1 ∨ twistScalar ℂ X ^ 8 = -1 := by
  rcases exists_odd hpos hf hcent (isUnit_sMatrix hcent X h1 h2) with
    ⟨-, σ, _, hσ1, hσ2, hd, hall⟩ | ⟨-, a, _, ha1, ha2, hd, hall⟩
  · obtain ⟨i⟩ := ((hall X inferInstance).resolve_left h1).resolve_left h2
    rw [twistScalar_congr i]
    exact Or.inr (twistScalar_odd_pow_eight hpos hf hcent σ hσ1 hσ2 hd hall)
  · have := hf.isInvertibleObject.simple_tensor_right a
    have h8 := twistScalar_pow_eight_eq_one hpos hf hcent a ha1 ha2 hd
    refine Or.inl ?_
    rcases ((hall X inferInstance).resolve_left h1).resolve_left h2 with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
    · rw [twistScalar_congr i, h8]
    · rw [twistScalar_congr i, twistScalar_tensor_fermion hpos hf hcent a ha1 ha2 hd, h8]

/-- The twist of an odd simple object is a sixteenth root of unity. -/
theorem twistScalar_pow_sixteen : twistScalar ℂ X ^ 16 = 1 := by
  rcases twistScalar_pow_eight_eq_or hf hcent X h1 h2 hpos with h | h <;>
    rw [show 16 = 8 * 2 from rfl, pow_mul, h] <;> norm_num

/-- An odd simple object of trivial twist is a boson. -/
theorem exists_bosonData (hθ : twistScalar ℂ X = 1) : ∃ b : BosonData C, b.obj = X := by
  have hd : qdim ℂ X = 1 := by
    rcases exists_odd hpos hf hcent (isUnit_sMatrix hcent X h1 h2) with
      ⟨-, σ, _, hσ1, hσ2, hd, hall⟩ | ⟨-, a, _, ha1, ha2, hd, hall⟩
    · obtain ⟨i⟩ := ((hall X inferInstance).resolve_left h1).resolve_left h2
      have h := twistScalar_odd_pow_eight hpos hf hcent σ hσ1 hσ2 hd hall
      rw [← twistScalar_congr i, hθ] at h
      norm_num at h
    · rcases ((hall X inferInstance).resolve_left h1).resolve_left h2 with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
      · rw [qdim_congr i, hd]
      · rw [qdim_congr i, qdim_tensor, hd, hf.qdim_eq_one hpos, one_mul]
  obtain ⟨e⟩ := nonempty_tensor_self_iso_unit hpos hf hcent X h1 h2 hd (by rw [hθ, one_pow])
  have := (hpos.isInvertibleObject_of_qdim_eq_one X hd).simple_tensor X
  exact ⟨⟨X, e, by
    rw [braiding_self_eq_smul (k := ℂ) X (by rw [hd]; exact one_ne_zero)
      (by rw [qdim_tensor, hd, one_mul]), hθ, one_smul]⟩, rfl⟩

end IsFermion

end Canon
