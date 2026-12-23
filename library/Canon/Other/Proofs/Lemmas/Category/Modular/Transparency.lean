import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily
import Canon.Other.Proofs.Lemmas.Category.Modular.Simple
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre
import Canon.Other.Proofs.Lemmas.Category.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Trace
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical
import Canon.Other.Proofs.Lemmas.Category.Sliding

/-!
# Transparency and the weighted column sums of the S-matrix

In a braided spherical fusion category with split simple objects the weighted sum `∑ s, d s * S s t`
vanishes unless `t` is transparent, and products of two entries of the S-matrix in one column
expand by the fusion rules. This needs no assumption on the field.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [PivotalCategory C] [IsSpherical C] [IsFusionCategory k C]

/-- The trace of an endomorphism as a linear map to scalars. -/
noncomputable def scalarTrace (X : C) : (X ⟶ X) →ₗ[k] k where
  toFun f := endScalar k (catTrace f)
  map_add' f g := by rw [catTrace_add, endScalar_add]
  map_smul' c f := by rw [catTrace_smul, endScalar_smul]; rfl

omit [BraidedCategory C] [IsSpherical C] in
/-- The trace is cyclic. -/
theorem scalarTrace_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    scalarTrace k X (f ≫ g) = scalarTrace k Y (g ≫ f) :=
  congrArg (endScalar k) (catTrace_comp_comm f g)

omit [BraidedCategory C] [IsSpherical C] in
/-- The trace of the identity is the dimension. -/
theorem scalarTrace_id (X : C) : scalarTrace k X (𝟙 X) = qdim k X :=
  congrArg (endScalar k) (catTrace_id X)

/-- The dual pair on the other side given by the pivotal structure. -/
@[implicit_reducible]
noncomputable def pivotalPairing (X : C) : ExactPairing (Xᘁ : C) X :=
  exactPairingDualSelf X

omit [Abelian C] [MonoidalPreadditive C] [BraidedCategory C] [IsSpherical C] in
/-- With the pivotal pairing a left loop is the left partial trace. -/
theorem loopLeft_pivotal (S : C) {A B : C} (g : S ⊗ A ⟶ S ⊗ B) :
    (letI := pivotalPairing S; loopLeft S (Sᘁ : C) g) = leftPartialTrace S g :=
  rfl

omit [Abelian C] [MonoidalPreadditive C] [BraidedCategory C] [IsSpherical C] in
/-- With the pivotal pairing a right loop of the dual is the right partial trace. -/
theorem loopRight_pivotal (S : C) {A B : C} (g : A ⊗ (Sᘁ : C) ⟶ B ⊗ (Sᘁ : C)) :
    (letI := pivotalPairing S; loopRight S (Sᘁ : C) g) = rightPartialTrace (Sᘁ : C) g := by
  let := pivotalPairing S
  have hev : pivotalEvaluation (Sᘁ : C) =
      (Sᘁ : C) ◁ (PivotalCategory.pivotalIso S).inv ≫ ε_ S (Sᘁ : C) := by
    rw [pivotalEvaluation, pivotalIso_rightDual, rightAdjointMate_comp_evaluation]
  change (ρ_ A).inv ≫ A ◁ (η_ (Sᘁ : C) ((Sᘁ)ᘁ : C) ≫
    (Sᘁ : C) ◁ (PivotalCategory.pivotalIso S).inv) ≫
    (α_ A (Sᘁ : C) S).inv ≫ g ▷ S ≫ (α_ B (Sᘁ : C) S).hom ≫ B ◁ ε_ S (Sᘁ : C) ≫ (ρ_ B).hom = _
  calc
    _ = 𝟙 _ ⊗≫ A ◁ η_ (Sᘁ : C) ((Sᘁ)ᘁ : C) ⊗≫
          ((A ⊗ (Sᘁ : C)) ◁ (PivotalCategory.pivotalIso S).inv ≫ g ▷ S) ⊗≫
          B ◁ ε_ S (Sᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [whisker_exchange, rightPartialTrace, hev]; monoidal

omit [BraidedCategory C] in
/-- The trace of a left partial trace is the trace. -/
theorem scalarTrace_leftPartialTrace (S : C) {A : C} (g : S ⊗ A ⟶ S ⊗ A) :
    scalarTrace k A (leftPartialTrace S g) = scalarTrace k _ g := by
  change endScalar k _ = endScalar k _
  rw [IsSpherical.trace_eq (leftPartialTrace S g), IsSpherical.trace_eq g,
    rightCatTrace_tensor_eq]

omit [BraidedCategory C] [IsSpherical C] in
/-- The trace of a right partial trace is the trace. -/
theorem scalarTrace_rightPartialTrace (D : C) {A : C} (g : A ⊗ D ⟶ A ⊗ D) :
    scalarTrace k A (rightPartialTrace D g) = scalarTrace k _ g :=
  (congrArg (endScalar k) (catTrace_tensor_eq g)).symm

omit [IsSpherical C] in
/-- If two objects centralize each other their Hopf link is the product of the dimensions. -/
theorem hopfLinkScalar_of_centralizes {X Y : C} (h : Centralizes X Y) :
    hopfLinkScalar k X Y = qdim k X * qdim k Y := by
  rw [← qdim_tensor, ← scalarTrace_id k (X ⊗ Y), ← show _ = 𝟙 (X ⊗ Y) from h]
  rfl

variable [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)]

/-- A weighted column sum of the S-matrix vanishes off the Müger centre. -/
theorem muegerCentre_of_sum_qdim_mul_sMatrix_ne_zero (t : SimpleClass C)
    (h : ∑ s : SimpleClass C, qdim k s.rep * sMatrix k C s t ≠ 0) : muegerCentre C t.rep := by
  let _ : ∀ s : SimpleClass C, ExactPairing (s.repᘁ : C) s.rep := fun s => pivotalPairing s.rep
  let E := ∑ s : SimpleClass C,
    qdim k s.rep • loopLeft s.rep (s.repᘁ : C) ((β_ s.rep t.rep).hom ≫ (β_ t.rep s.rep).hom)
  have hE : endScalar k E * qdim k t.rep =
      ∑ s : SimpleClass C, qdim k s.rep * sMatrix k C s t := by
    calc
      _ = scalarTrace k t.rep (endScalar k E • 𝟙 t.rep) := by
        rw [map_smul, scalarTrace_id, smul_eq_mul]
      _ = ∑ s : SimpleClass C, qdim k s.rep * sMatrix k C s t := by
        rw [endScalar_smul_id, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_smul, loopLeft_pivotal, scalarTrace_leftPartialTrace, smul_eq_mul]
        rfl
  rw [muegerCentre_iff]
  intro U
  have key := smul_monodromy_sub_id_eq_zero (isSplittingFamily_simpleRep k)
    (isSplittingFamily_rightDual k) (fun s : SimpleClass C => qdim k s.rep) (scalarTrace k)
    (fun f g => scalarTrace_comm k f g) (fun s => scalarTrace_id k s.rep)
    (fun s => (scalarTrace_id k _).trans (qdim_rightDual (k := k) s.rep))
    (fun s A g => by rw [loopLeft_pivotal, scalarTrace_leftPartialTrace])
    (fun s A g => by rw [loopRight_pivotal, scalarTrace_rightPartialTrace])
    (endScalar k E) (endScalar_smul_id E).symm U
  refine Centralizes.symm ?_
  rcases smul_eq_zero.1 key with h0 | h0
  · rw [h0, zero_mul] at hE
    exact absurd hE.symm h
  · exact sub_eq_zero.1 h0

omit [IsSpherical C] in
/-- Products in one column of the S-matrix expand by the fusion rules. -/
theorem sMatrix_mul_sMatrix (r s t : SimpleClass C) :
    sMatrix k C r t * sMatrix k C s t = qdim k t.rep *
      ∑ i : SimpleClass C, (Module.finrank k (i.rep ⟶ r.rep ⊗ s.rep) : k) * sMatrix k C i t := by
  obtain ⟨π, q, htot, hdual⟩ := (isSplittingFamily_simpleRep k).exists_total (r.rep ⊗ s.rep)
    Finset.univ fun i hi => absurd (Finset.mem_univ i) hi
  have h : hopfLinkScalar k t.rep (r.rep ⊗ s.rep) =
      ∑ p : Σ i : (Finset.univ : Finset (SimpleClass C)),
        Fin (Module.finrank k (i.1.rep ⟶ r.rep ⊗ s.rep)), sMatrix k C p.1.1 t := by
    rw [hopfLinkScalar_eq_sum (fun p : Σ i : (Finset.univ : Finset (SimpleClass C)),
      Fin (Module.finrank k (i.1.rep ⟶ r.rep ⊗ s.rep)) => p.1.1.rep) π q
      (fun ⟨i, b⟩ => by simpa using hdual i b b) htot]
    exact Finset.sum_congr rfl fun p _ => hopfLinkScalar_comm _ _
  change hopfLinkScalar k r.rep t.rep * hopfLinkScalar k s.rep t.rep = _
  rw [hopfLinkScalar_comm r.rep, hopfLinkScalar_comm s.rep, hopfLinkScalar_mul, h,
    Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact congrArg _ (Finset.sum_coe_sort Finset.univ
    fun i => (Module.finrank k (i.rep ⟶ r.rep ⊗ s.rep) : k) * sMatrix k C i t)

end Canon
