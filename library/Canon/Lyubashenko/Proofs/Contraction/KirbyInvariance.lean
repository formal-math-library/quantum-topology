import Canon.Lyubashenko.Proofs.Contraction.BandSlide
import Canon.Lyubashenko.Proofs.Contraction.Juxtaposition
import Canon.Lyubashenko.Proofs.Contraction.KinkCircle
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SigmaInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.BlowUp

/-!
# The normalised contraction under Kirby moves

When the element put in absorbs a parallel strand, is fixed by the reversals of the legs and
gives the kinked circles nonzero scalars, the contraction normalised by these scalars is an
invariant of Kirby equivalence.

## Main definitions

* `Lyubashenko.Contraction.normLinkVal`: the normalised contraction.

## Main results

* `Lyubashenko.Contraction.normLinkVal_eq_of_isKirbyEquivalent`
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (α : 𝟙_ C ⟶ F)

/-- The contraction normalised by the scalars of the two kinked circles. -/
def normLinkVal (dp dm : k) (L : SpatialFramedLink) :
    lineObj ([] : List (TangleEnd C)) ⟶ 𝟙_ C :=
  ((dp ^ L.sigmaPos)⁻¹ * (dm ^ L.sigmaNeg)⁻¹) • linkVal j α L

variable {j α} {dp dm : k}

theorem normLinkVal_congr (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α)
    {L L' : SpatialFramedLink} (h : L.IsIsotopicUnoriented L') :
    normLinkVal j α dp dm L = normLinkVal j α dp dm L' := by
  rw [normLinkVal, normLinkVal, linkVal_congr hj hα h, h.sigma_eq.1, h.sigma_eq.2]

/-- A kinked circle with a new label does not change the normalised contraction. -/
theorem normLinkVal_eq_of_isUnitCircleAdded (hj : IsRightDualCoend F j)
    (hα : IsReversalFixed j α) (hdp : dp ≠ 0) (hdm : dm ≠ 0)
    (hkink : ∀ o, kinkVal j α o = (bif o then dp else dm) • 𝟙 (𝟙_ C)) {A B : SpatialFramedLink}
    (h : A.IsUnitCircleAdded B) : normLinkVal j α dp dm B = normLinkVal j α dp dm A := by
  obtain ⟨d, hd⟩ := A.exists_isNumberedDiagram
  obtain ⟨o, B', hB, hrep, hp, hn⟩ := h.exists_stackLabelled hd.representsFramed
  have hk := isComponentLabelled_kinkCircleDiagram o
  rw [normLinkVal_congr hj hα hB, normLinkVal, normLinkVal,
    linkVal_eq hj hα (hd.isComponentLabelled.stack hk) hrep,
    linkVal_eq hj hα hd.isComponentLabelled hd.representsFramed, hp, hn]
  have e : evs (d.stackLabelled (kinkCircleDiagram (0 : Fin 1) o)).slices =
      evs d.slices ++ evs (kinkCircleDiagram (0 : Fin 1) o).slices := by
    rw [← evs_colourStrands (Fin.castAdd 1) d.slices,
      ← evs_colourStrands (Fin.natAdd A.numComponents) (kinkCircleDiagram (0 : Fin 1) o).slices,
      ← evs_append]
    rfl
  rw [e, zv_append hj (valid_evs d.isPath) [] rfl]
  change (_ : k) • (zv j α (evs d.slices) [] ≫ kinkVal j α o) = _
  rw [hkink o]
  refine (congrArg (_ • ·) ((Linear.comp_smul _ _ _ _ _ _).trans
    (congrArg (_ • ·) (Category.comp_id _)))).trans ?_
  rw [smul_smul]
  congr 1
  cases o <;> simp [pow_succ] <;> field_simp

/-- Band slides keep the inertia. -/
theorem normLinkVal_eq_of_isBandSlide (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α)
    (hab : IsAbsorbing j α) {A B : SpatialFramedLink} (h : A.IsBandSlide B) :
    normLinkVal j α dp dm A = normLinkVal j α dp dm B := by
  rw [normLinkVal, normLinkVal, linkVal_eq_of_isBandSlide hj hα hab h, h.sigma_eq.1, h.sigma_eq.2]

/-- **Kirby equivalent links have one normalised contraction.** -/
theorem normLinkVal_eq_of_isKirbyEquivalent (hj : IsRightDualCoend F j)
    (hα : IsReversalFixed j α) (hab : IsAbsorbing j α) (hdp : dp ≠ 0) (hdm : dm ≠ 0)
    (hkink : ∀ o, kinkVal j α o = (bif o then dp else dm) • 𝟙 (𝟙_ C))
    {L L' : SpatialFramedLink} (h : L.IsKirbyEquivalent L') :
    normLinkVal j α dp dm L = normLinkVal j α dp dm L' := by
  have blowUp : ∀ {P Q : SpatialFramedLink}, P.IsBlowUp Q →
      normLinkVal j α dp dm P = normLinkVal j α dp dm Q := by
    rintro P Q ⟨A, B, ha, hab', hb⟩
    rw [normLinkVal_congr hj hα ha, ← normLinkVal_congr hj hα hb,
      normLinkVal_eq_of_isUnitCircleAdded hj hα hdp hdm hkink hab']
  induction h with
  | rel P Q hPQ =>
    rcases hPQ with h | h | h | ⟨A, B, ha, hs, hb⟩
    · exact normLinkVal_congr hj hα h
    · exact blowUp h
    · exact (blowUp h).symm
    · rw [normLinkVal_congr hj hα ha, normLinkVal_eq_of_isBandSlide hj hα hab hs,
        normLinkVal_congr hj hα hb]
  | refl P => rfl
  | symm P Q _ ih => exact ih.symm
  | trans P Q S _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Lyubashenko.Contraction
