import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion
import Canon.Other.Proofs.Lemmas.StateSum.BendingLinear
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory

/-!
# The loop in the Kirby colour

In a modular category the loop in the colour `∑ dim s • s` around any object is the dimension of
the category times the projection onto the part of the object isomorphic to sums of the unit.

## Main definitions

* `Canon.kirbyLoop`: the loop in the Kirby colour around an object.

## Main statements

* `Canon.sum_qdim_mul_sMatrix_of_isModular`: the weighted column sums of the S-matrix.
* `Canon.kirbyLoop_eq`: the loop is the dimension times the projection onto the unit part.
* `Canon.kirbyLoop_eq_zero`: it vanishes on objects that receive nothing from the unit.
* `Canon.kirbyLoop_tensor`: around `Y ⊗ X'`, `X'` dual to `X`, it is the canonical element of
  the morphisms between `X` and `Y`.
* `Canon.kirbyLoop_tensor_rightDual`: around a simple object and its dual it is a cap and a cup.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]

/-- The loop in the Kirby colour around an object: the sum over the simple classes of the
dimension times the loop in that colour. -/
noncomputable def kirbyLoop (U : C) : U ⟶ U :=
  ∑ s : SimpleClass C,
    qdim k s.rep • rightPartialTrace s.rep ((β_ U s.rep).hom ≫ (β_ s.rep U).hom)

variable {k}

omit [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] in
/-- The loop in the Kirby colour commutes with all morphisms. -/
theorem kirbyLoop_naturality {U V : C} (f : U ⟶ V) :
    f ≫ kirbyLoop k V = kirbyLoop k U ≫ f := by
  simp only [kirbyLoop, Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul,
    Linear.smul_comp]
  refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
  have e : f ▷ s.rep ≫ ((β_ V s.rep).hom ≫ (β_ s.rep V).hom) ≫ (𝟙 V) ▷ s.rep =
      (𝟙 U) ▷ s.rep ≫ ((β_ U s.rep).hom ≫ (β_ s.rep U).hom) ≫ f ▷ s.rep := by
    simp
  have h := congrArg (rightPartialTrace s.rep) e
  rwa [rightPartialTrace_naturality, rightPartialTrace_naturality, Category.comp_id,
    Category.id_comp] at h

/-- In a modular category the weighted column sums of the S-matrix vanish off the unit. -/
theorem sum_qdim_mul_sMatrix_of_isModular (t : SimpleClass C)
    (ht : IsEmpty (t.rep ≅ 𝟙_ C)) : ∑ s : SimpleClass C, qdim k s.rep * sMatrix k C t s = 0 := by
  have := simple_unit k (C := C)
  by_contra h
  rw [Finset.sum_congr rfl fun s _ => by rw [sMatrix_comm t s]] at h
  obtain ⟨e⟩ := hasTrivialMuegerCentre_iff_simple.1
    (hasTrivialMuegerCentre_of_isUnit_sMatrix k (IsModularCategory.isUnit_sMatrix (k := k)))
    t.rep inferInstance (muegerCentre_of_sum_qdim_mul_sMatrix_ne_zero k t (by convert h))
  exact ht.false e

/-- Around a simple object that is not the unit the loop in the Kirby colour is zero. -/
theorem kirbyLoop_rep_eq_zero (t : SimpleClass C) (ht : IsEmpty (t.rep ≅ 𝟙_ C)) :
    kirbyLoop k t.rep = 0 := by
  have := simple_unit k (C := C)
  have hsum : ∑ s : SimpleClass C, qdim k s.rep * loopScalar k t.rep s.rep = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_right (qdim_ne_zero (k := k) t.rep (id_nonzero _))
    rw [Finset.sum_mul, ← sum_qdim_mul_sMatrix_of_isModular t ht]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sMatrix, Matrix.of_apply, hopfLinkScalar_eq_loopScalar_mul, mul_assoc]
  simp only [kirbyLoop, rightPartialTrace_monodromy k, smul_smul, ← Finset.sum_smul, hsum,
    zero_smul]

omit [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] in
/-- Around the unit the loop in the Kirby colour is the dimension of the category. -/
theorem kirbyLoop_unit : kirbyLoop k (𝟙_ C) = sphericalDim k C • 𝟙 (𝟙_ C) := by
  simp only [kirbyLoop, rightPartialTrace_monodromy k, smul_smul, ← Finset.sum_smul]
  rw [sphericalDim]
  refine congrArg (· • 𝟙 (𝟙_ C)) (Finset.sum_congr (by ext; simp) fun s _ => ?_)
  have h := hopfLinkScalar_eq_loopScalar_mul (k := k) (𝟙_ C) s.rep
  rw [hopfLinkScalar_unit_left, qdim_tensorUnit, mul_one] at h
  rw [sq, ← h]

open StateSum

variable [DecidableEq (SimpleClass C)]

/-- The loop in the Kirby colour is the dimension times the projection onto the unit part. -/
theorem kirbyLoop_eq (U : C) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
      Module.Basis κ k (𝟙_ C ⟶ U)) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    kirbyLoop k U = sphericalDim k C • ∑ i, traceDual b i ≫ b i := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have := simple_unit k (C := C)
  rw [← sub_eq_zero]
  refine (isCompleteSimpleFamily_rep k).eq_zero_of_forall_comp_left fun t p => ?_
  rw [Preadditive.comp_sub, sub_eq_zero, kirbyLoop_naturality, Linear.comp_smul,
    Preadditive.comp_sum]
  by_cases ht : IsEmpty (t.rep ≅ 𝟙_ C)
  · rw [kirbyLoop_rep_eq_zero t ht, Limits.zero_comp, Finset.sum_eq_zero, smul_zero]
    intro i _
    rw [← Category.assoc, show p ≫ traceDual b i = 0 by
      by_contra hne
      exact ht.false (@asIso _ _ _ _ _ (isIso_of_hom_simple hne)), Limits.zero_comp]
  · obtain ⟨e⟩ := not_isEmpty_iff.1 ht
    rw [← cancel_epi e.inv, Linear.comp_smul, Preadditive.comp_sum, ← Category.assoc,
      kirbyLoop_naturality, kirbyLoop_unit]
    simp only [Linear.smul_comp, Category.id_comp]
    refine congrArg _ ?_
    conv_lhs => rw [← sum_traceScalar_smul b (e.inv ≫ p)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Category.assoc, ← Category.assoc]
    conv_rhs => rw [← endScalar_smul_id (k := k) ((e.inv ≫ p) ≫ traceDual b i)]
    rw [Linear.smul_comp, Category.id_comp, endScalar_eq_traceScalar_div, qdim_tensorUnit, div_one]

/-- The loop in the Kirby colour is zero around an object that receives nothing from the unit. -/
theorem kirbyLoop_eq_zero (U : C) (h : Subsingleton (𝟙_ C ⟶ U)) : kirbyLoop k U = 0 := by
  rw [kirbyLoop_eq U (Module.Basis.empty (ι := Empty) (𝟙_ C ⟶ U))]
  simp

/-- Around a simple object and its dual the loop in the Kirby colour is a cap and a cup, times
the dimension of the category over that of the object. -/
theorem kirbyLoop_tensor_rightDual (s : SimpleClass C) :
    kirbyLoop k (s.rep ⊗ (s.repᘁ : C)) = (sphericalDim k C / qdim k s.rep) •
      (pivotalEvaluation s.rep ≫ η_ s.rep (s.repᘁ : C)) := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have := simple_unit k (C := C)
  set c := η_ s.rep (s.repᘁ : C)
  have hd : qdim k s.rep ≠ 0 := qdim_ne_zero (k := k) s.rep (id_nonzero _)
  have hce : endScalar k (c ≫ pivotalEvaluation s.rep) = qdim k s.rep := rfl
  have hc0 : c ≠ 0 := fun h => hd (by rw [← hce, h, Limits.zero_comp, endScalar_eq_iff, zero_smul])
  have hrank : Module.finrank k (𝟙_ C ⟶ s.rep ⊗ (s.repᘁ : C)) = 1 := by
    have hl : ∀ A B : C, Module.finrank k (A ⟶ B) = Module.finrank k ((Bᘁ : C) ⟶ (Aᘁ : C)) :=
      fun A B => (HomFinrank.finrank_hom_dual A (Aᘁ : C) B (Bᘁ : C)).symm
    rw [HomFinrank.finrank_hom_unit_tensor s.rep (s.repᘁ : C) (s.repᘁ : C), ← hl]
    exact (isSplittingFamily_simpleRep k).finrank_end_eq_one s
  let b : Module.Basis Unit k (𝟙_ C ⟶ s.rep ⊗ (s.repᘁ : C)) :=
    FiniteDimensional.basisSingleton Unit hrank c hc0
  rw [kirbyLoop_eq _ b, Fintype.sum_unique]
  have hb : b () = c := FiniteDimensional.basisSingleton_apply Unit hrank c hc0 ()
  have key : traceDual b () = (qdim k s.rep)⁻¹ • pivotalEvaluation s.rep := by
    have ht : traceScalar k (𝟙_ C) (c ≫ pivotalEvaluation s.rep) = qdim k s.rep := by
      rw [← hce]
      conv_lhs => rw [← endScalar_smul_id (k := k) (c ≫ pivotalEvaluation s.rep), map_smul,
        traceScalar_id, qdim_tensorUnit, smul_eq_mul, mul_one]
    refine Eq.trans ?_ (sum_traceScalar_smul_dual b ((qdim k s.rep)⁻¹ • pivotalEvaluation s.rep))
    rw [Fintype.sum_unique]
    show _ = traceScalar k (𝟙_ C) (b () ≫ _) • traceDual b ()
    rw [hb, Linear.comp_smul, LinearMap.map_smul, ht, smul_eq_mul, inv_mul_cancel₀ hd, one_smul]
  show sphericalDim k C • (traceDual b () ≫ b ()) = _
  rw [key, hb, Linear.smul_comp, smul_smul, div_eq_mul_inv]

/-- Around `Y ⊗ X'`, with `X'` dual to `X`, the loop in the Kirby colour is the dimension times
the sum over a basis of the morphisms from `X` to `Y`, bent up, against its trace dual, bent
down. -/
theorem kirbyLoop_tensor {X X' Y : C} (φ : X' ≅ Xᘁ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
      Module.Basis κ k (X ⟶ Y)) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    kirbyLoop k (Y ⊗ X') = sphericalDim k C • ∑ i,
      bendR φ (traceDual b i ≫ (λ_ X).inv) ≫ bendR' φ ((λ_ X).hom ≫ b i) := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  let E : (X ⟶ Y) ≃ₗ[k] (𝟙_ C ⟶ Y ⊗ X') :=
    (Linear.homCongr k (λ_ X).symm (Iso.refl Y)).trans (bendR'Equiv k φ)
  have hE : ∀ f, E f = bendR' φ ((λ_ X).hom ≫ f) := fun f => by
    simp [E, bendR'Equiv_apply, Linear.homCongr_apply]
  have hdual : ∀ i, traceDual (b.map E) i = bendR φ (traceDual b i ≫ (λ_ X).inv) := fun i => by
    refine (eq_pairingDualBasis _ _ _ _ _ fun l => ?_).symm
    rw [← pairing_pairingDualBasis (homTracePairing k X Y) (homTracePairing_flip_bijective k X Y)
      b l i, Module.Basis.map_apply, hE]
    refine congrArg (endScalar k) ?_
    rw [catTrace_bendR'_comp_bendR]
    show catTrace ((traceDual b i ≫ (λ_ X).inv) ≫ (λ_ X).hom ≫ b l) = catTrace (b l ≫ _)
    rw [Category.assoc, Iso.inv_hom_id_assoc, catTrace_comp_comm]
  rw [kirbyLoop_eq _ (b.map E)]
  simp only [hdual, Module.Basis.map_apply, hE]

end Canon
