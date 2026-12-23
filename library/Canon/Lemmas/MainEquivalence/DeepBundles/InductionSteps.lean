import Canon.Lemmas.MainEquivalence.Slice.LeviFamilies

/-!
# Induced torsors in two steps

A reduction of a torsor to a subgroup gives one to each larger subgroup.

## Main results

* `LanglandsSpectral.exists_homAlong_comp`: torsors on affine schemes.
* `LanglandsSpectral.exists_familyAlong_comp`: families on a curve.
-/

noncomputable section

universe u

open HopfAlgebra TensorProduct ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral

variable {k H H₁ H₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FinitePresentation k H]
  [Algebra.FinitePresentation k H₁] [Algebra.FinitePresentation k H₂] {π₁ : H →ₐc[k] H₁}
  {π₂ : H₁ →ₐc[k] H₂} {π : H →ₐc[k] H₂} (hπ : ∀ a, π₂ (π₁ a) = π a)

include hπ

/-- A reduction along a composite comes from one along the first map. -/
theorem exists_homAlong_comp {B : Type u} [CommRing B] [Algebra k B] {T : AffineTorsor k H B}
    {W : AffineTorsor k H₂ B} (r : HomAlong π (AlgHom.id k B) T W) :
    ∃ (E : AffineTorsor k H₁ B) (e : HomAlong π₁ (AlgHom.id k B) T E)
      (q : HomAlong π₂ (AlgHom.id k B) E W), q.toAlgHom.comp e.toAlgHom = r.toAlgHom := by
  obtain rfl : π₂.comp π₁ = π := BialgHom.ext hπ
  obtain ⟨E, ⟨q⟩⟩ := exists_homAlong π₂ W
  obtain ⟨T', ⟨t⟩⟩ := exists_homAlong π₁ E
  obtain ⟨h, hh, -⟩ := (t.trans q).existsUnique_comp_eq r
  exact ⟨E, t.compHom h fun _ ↦ rfl, q, hh⟩

/-- A reduction of a family along a composite comes from one along the first map. -/
theorem exists_familyAlong_comp {C : TwoChartCurve k} {A : Type u} [CommRing A] [Algebra k A]
    {T : TwoChartTorsor H C A} {W : TwoChartTorsor H₂ C A} (r : FamilyAlong π T W) :
    ∃ (E : TwoChartTorsor H₁ C A) (e : FamilyAlong π₁ T E) (q : FamilyAlong π₂ E W),
      q.hom₀.toAlgHom.comp e.hom₀.toAlgHom = r.hom₀.toAlgHom ∧
        q.hom₁.toAlgHom.comp e.hom₁.toAlgHom = r.hom₁.toAlgHom := by
  obtain ⟨E₀, e₀, q₀, h₀⟩ := exists_homAlong_comp hπ r.hom₀
  obtain ⟨E₁, e₁, q₁, h₁⟩ := exists_homAlong_comp hπ r.hom₁
  obtain ⟨E, e, q, h⟩ := exists_homAlong_comp hπ r.hom
  obtain ⟨ι₀, k₀, -⟩ := q₀.existsUnique_hom q W.ι₀
  obtain ⟨ι₁, k₁, -⟩ := q₁.existsUnique_hom q W.ι₁
  refine ⟨⟨E₀, E₁, E, ι₀, ι₁⟩, ⟨e₀, e₁, e, ?_, ?_⟩, ⟨q₀, q₁, q, k₀, k₁⟩, h₀, h₁⟩
  · refine q.toAlgHom_eq_of_comp_eq (q := e₀.homComp ι₀ fun _ ↦ rfl)
      (p := e.compHom T.ι₀ (χ := (C.res₀ A).restrictScalars k) fun _ ↦ rfl) ?_
    change q.toAlgHom.comp (e.toAlgHom.comp T.ι₀.toAlgHom) =
      q.toAlgHom.comp (ι₀.toAlgHom.comp e₀.toAlgHom)
    rw [← AlgHom.comp_assoc, h, r.comm₀, ← AlgHom.comp_assoc, k₀, AlgHom.comp_assoc, h₀]
  · refine q.toAlgHom_eq_of_comp_eq (q := e₁.homComp ι₁ fun _ ↦ rfl)
      (p := e.compHom T.ι₁ (χ := (C.res₁ A).restrictScalars k) fun _ ↦ rfl) ?_
    change q.toAlgHom.comp (e.toAlgHom.comp T.ι₁.toAlgHom) =
      q.toAlgHom.comp (ι₁.toAlgHom.comp e₁.toAlgHom)
    rw [← AlgHom.comp_assoc, h, r.comm₁, ← AlgHom.comp_assoc, k₁, AlgHom.comp_assoc, h₁]

end LanglandsSpectral

end
