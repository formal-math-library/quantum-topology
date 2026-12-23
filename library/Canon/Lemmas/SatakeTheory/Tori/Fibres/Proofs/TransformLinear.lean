import Canon.Lemmas.SatakeTheory.Tori.Fibres.ProjectionFamily
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorTransform

/-!
# Transforms are linear over the target

Let `W` be a perfect stack and `Φ` a transform from sheaves on `E` to sheaves on `C`.  By the
projection formula it carries tensor products with sheaves that come from `C` to tensor products,
naturally in both factors.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.

## Main results

* `SatakeTheory.Tori.IsTransform.areNaturallyEquivalent_tensor`: naturally in both factors.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory LanglandsTheory LanglandsSpectral.RK1

namespace SatakeTheory.Tori.IsTransform

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {W C E : Prestack k}
  {q : prod W C ⟶ E} {c : SheafClasses (prod W C)}
  {Φ : (QCoh E : SSet.{u + 1}) ⟶ (QCoh C : SSet.{u + 1})}

/-- **Transforms are linear over the target**, naturally in both factors: sheaves on the source
whose pullbacks to the product come from the target may be tensored after the transform. -/
theorem areNaturallyEquivalent_tensor (hW : IsPerfectArtinStack W) (h : IsTransform hq q c Φ)
    {T₀ : (QCoh E : SSet.{u + 1}) ⊗ (QCoh E : SSet.{u + 1}) ⟶ (QCoh E : SSet.{u + 1})}
    (hT₀ : (qcohMonoidal hq E).IsTensorProduct T₀)
    {T₁ : (QCoh C : SSet.{u + 1}) ⊗ (QCoh C : SSet.{u + 1}) ⟶ (QCoh C : SSet.{u + 1})}
    (hT₁ : (qcohMonoidal hq C).IsTensorProduct T₁) {K : SSet.{u + 1}}
    (m : K ⟶ (QCoh E : SSet.{u + 1})) {j : K ⟶ (QCoh E : SSet.{u + 1})}
    {i : K ⟶ (QCoh C : SSet.{u + 1})}
    (hij : AreNaturallyEquivalent (j ≫ underlyingPullback q)
      (i ≫ underlyingPullback (prod.snd W C))) :
    AreNaturallyEquivalent ((lift m j ≫ T₀) ≫ Φ) (lift (m ≫ Φ) i ≫ T₁) := by
  have : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hq Z)).property
  obtain ⟨S, adj, hS⟩ := exists_projectionFormula_prodSnd (hq := hq) hW C
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (qcohMonoidal hq (prod W C))
  obtain ⟨L, hL⟩ := exists_sheafClass_eq c
  have e := h.areNaturallyEquivalent_kernel adj hT hL
  let s := underlyingPullback (prod.snd W C)
  let m₁ := m ≫ underlyingPullback q
  let m₂ : K ⟶ (QCoh (prod W C) : SSet.{u + 1}) := lift m₁ (SSet.const L) ≫ T
  -- pullback to the product
  have h₁ : AreNaturallyEquivalent ((lift m j ≫ T₀) ≫ underlyingPullback q)
      (lift m₁ (i ≫ s) ≫ T) :=
    (areNaturallyEquivalent_lift_comp_tensor (C := qcohMonoidal hq E)
      (D := qcohMonoidal hq (prod W C)) (isSymMonFunctor_pullback hq q) hT₀ hT m j).symm.trans
        ((AreNaturallyEquivalent.lift hij _).comp_right T)
  -- the kernel
  have h₂ : AreNaturallyEquivalent ((lift m₁ (i ≫ s) ≫ T) ≫ lift (𝟙 _) (SSet.const L) ≫ T)
      (lift m₂ (i ≫ s) ≫ T) := by
    have a := ((areNaturallyEquivalent_tensor_comm (C := qcohMonoidal hq (prod W C)) hT
      m₁ (i ≫ s)).lift_left (SSet.const L)).comp_right T
    have b := areNaturallyEquivalent_tensor_assoc (C := qcohMonoidal hq (prod W C)) hT (i ≫ s)
      m₁ (SSet.const L)
    have d := areNaturallyEquivalent_tensor_comm (C := qcohMonoidal hq (prod W C)) hT (i ≫ s) m₂
    rw [comp_lift_assoc, Category.comp_id, SSet.comp_const]
    exact a.trans (b.trans d)
  -- the pushforward
  have h₃ := areNaturallyEquivalent_lift_push_tensor hS hT₁ hT m₂ i
  have h₄ : AreNaturallyEquivalent (lift (m ≫ Φ) i ≫ T₁) (lift (m₂ ≫ S.hom) i ≫ T₁) := by
    have a := e.comp_left m
    have hm : m ≫ underlyingPullback q ≫ (lift (𝟙 _) (SSet.const L) ≫ T) ≫ S.hom =
        m₂ ≫ S.hom := by
      rw [← Category.assoc, ← Category.assoc, comp_lift_assoc, Category.comp_id, SSet.comp_const]
    rw [hm] at a
    exact (a.lift_left i).comp_right T₁
  have h₅ := e.comp_left (lift m j ≫ T₀)
  have h₆ := h₁.comp_right ((lift (𝟙 _) (SSet.const L) ≫ T) ≫ S.hom)
  have h₇ := h₂.comp_right S.hom
  simp only [Category.assoc] at h₃ h₅ h₆ h₇ ⊢
  exact h₅.trans (h₆.trans (h₇.trans (h₃.symm.trans h₄.symm)))

end SatakeTheory.Tori.IsTransform

end
