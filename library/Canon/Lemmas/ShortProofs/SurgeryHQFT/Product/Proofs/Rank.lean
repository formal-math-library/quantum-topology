/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.HQFT.NeutralRank
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Proofs.RepsIso
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Proofs.Simples
import Canon.Lemmas.TensorCat.GCentre.Fusion
import Canon.Lemmas.TensorCat.GCentre.Neutral

/-!
# The rank of the `G`-centre of a modular crossed category

The `G`-centre has the product of two ranks of the neutral component as a rank, and the formula of
a filling coloured by products in its simple objects is the product of two formulas.

## Main results

* `ShortProofs.SurgeryHQFT.centre_isGFusion_prod`: the `G`-centre is a fusion graded category.
* `ShortProofs.SurgeryHQFT.isNeutralRank_mul`: the rank.
* `ShortProofs.SurgeryHQFT.value_toProd_simples`: the formula.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open CategoryTheory.PivotalCategoryB (scalarDim)
open TensorCat.Grading (Crossing Anchor)

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  [IsIdempotentComplete C] {S : BraidedGCrossed k G C} (hS : S.IsGModular) {N : G → ℕ}
  {R : ∀ g, Fin (N g) → C} (hR : ∀ g, S.grading.IsRepresentativeSimples k g (R g)) {N₁ : ℕ}
  {I : Fin N₁ → C} (hI : S.grading.IsRepresentativeSimples k 1 I)
  (a : ∀ g, Anchor k S.grading g)
  (cr : ∀ (g : G) (A : S.grading.GCentre), Crossing S.grading g A)

include hS in
/-- The `G`-centre of a modular crossed category is a fusion graded category. -/
theorem centre_isGFusion_prod :
    letI := Grading.GCentre.rightRigid S.grading
    letI := Grading.GCentre.pivotal S.grading
    (Grading.GCentre.grading S.grading).IsGFusion k := by
  let _ := Grading.GCentre.rightRigid S.grading
  let _ := Grading.GCentre.pivotal S.grading
  have := hS.1.hasFiniteBiproducts
  have hI := hS.1.isRepresentativeSimples 1
  obtain ⟨u, hu⟩ := hI.unit_mem rfl
  exact
    { linear := inferInstanceAs (MonoidalLinear k S.grading.GCentre)
      dual_mem := (Grading.GCentre.grading S.grading).dual_mem
      hasFiniteBiproducts := Grading.GCentre.hasFiniteBiproducts
      exists_representativeSet := ⟨_, _,
        isRepresentativeSet_prodSimples hS hS.1.isRepresentativeSimples hI hu hu⟩ }

include hS in
/-- **The product of two ranks** is a rank of the `G`-centre. -/
theorem isNeutralRank_mul {D D' : k} (hD : IsNeutralRank S D) (hD' : IsNeutralRank S D') :
    letI := Grading.GCentre.rightRigid S.grading
    letI := Grading.GCentre.pivotal S.grading
    IsNeutralRank (Crossing.structure' a cr) (D * D') := by
  let _ := Grading.GCentre.rightRigid S.grading
  let _ := Grading.GCentre.pivotal S.grading
  have hI := hS.1.isRepresentativeSimples 1
  obtain ⟨u, hu⟩ := hI.unit_mem rfl
  have := Grading.GCentre.isSpherical S.grading
  rw [isNeutralRank_iff_sum_sq this]
  intro M J hJ
  have hZ := centre_isGFusion_prod hS
  have hP := (isRepresentativeSet_prodSimples hS hS.1.isRepresentativeSimples hI hu
    hu).isRepresentativeSimples 1
  rw [← hZ.categoryDim_component_one hJ, hZ.categoryDim_component_one hP, mul_pow,
    (isNeutralRank_iff_sum_sq ‹IsSpherical C› S D).1 hD _ _ hI,
    (isNeutralRank_iff_sum_sq ‹IsSpherical C› S D').1 hD' _ _ hI, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun i => ?_
  obtain ⟨e⟩ := nonempty_prodSimples_iso S hS.1.simples _ hI.mem hu hu 1 (finProdFinEquiv i)
  rw [PivotalCategoryB.scalarDim_eq_of_iso k e, prodReps, scalarDim_prodObj S hS.1, mul_pow,
    Equiv.symm_apply_apply]

variable {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {P : Filling S φ} {u : Fin (N 1)} {u' : Fin N₁} (hu : R 1 u = 𝟙_ C) (hu' : I u' = 𝟙_ C)

include hS hu hu' in
/-- **The formula of a filling coloured by products** in the simple objects of the `G`-centre. -/
theorem value_toProd_simples (Q : SurgeryPresentation P) (A : NeutralDecoration P) (D D' : k) :
    letI := Grading.GCentre.rightRigid S.grading
    letI := Grading.GCentre.pivotal S.grading
    (SurgeryPresentation.toProd a cr P A Q).value (D * D') (fun g => N g * N₁)
        (prodSimples S R I hI.mem u u')
        (fun g i => (isRepresentativeSet_prodSimples hS hR hI hu hu').mem g i) =
      Q.value D N R (fun g => (hR g).mem) * revValue Q A D' I hI.mem := by
  let _ := Grading.GCentre.rightRigid S.grading
  let _ := Grading.GCentre.pivotal S.grading
  refine Eq.trans ?_ (value_toProd hS.1 a cr Q A D D' N R (fun g => (hR g).mem) I hI.mem)
  exact value_eq_of_iso (Grading.GCentre.algebraMap_end_unit_bijective hS.1.unit_end) _ _ _ _ _
    fun g i => (nonempty_prodSimples_iso S R I hI.mem hu hu' g i).some

end ShortProofs.SurgeryHQFT

end
