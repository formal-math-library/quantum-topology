import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.LanglandsTheory.ChartDetect.FiniteCover
import Canon.Lemmas.LanglandsSpectral.HK.Torsor.DiscDescent

/-!
# Sections of torsors on discs over a domain

A torsor on the disc of a tuple of points of a curve over a domain of finite type has a section over
the disc over a larger domain of finite type: it has one on the points over an algebraic closure of
the fractions, and sections extend from the points to the disc.

## Main results

* `MainEquivalence.exists_section_of_isDomain`: the section.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open HopfAlgebra LanglandsSpectral
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I]

/-- **Torsors on discs over a domain have sections** over a larger domain. -/
theorem exists_section_of_isDomain {D : Type u} [CommRing D] [IsDomain D] [Algebra k D]
    [Algebra.FiniteType k D] {x : I → ((Spec (.of D)).asOver (Spec (.of k)) ⟶ X)}
    (E : AffineTorsor k H (discRing x)) : ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A)
      (_ : Algebra k A) (_ : Algebra.FiniteType k A) (f : D →ₐ[k] A), Function.Injective f ∧
      ∀ {w : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
        (hw : ∀ j, w j = algHomEquivSpec f ≫ x j),
        ∃ s : E.A →ₐ[k] discRing w, ∀ b, s (algebraMap _ E.A b) = discHom hw b := by
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  have := E.isTorsor.smooth
  have := E.isTorsor.faithfullyFlat
  have := (isBandIdeal_discKer x).finite_quotient 1
  have := (isBandIdeal_discKer x).projective_quotient 1
  let Γ := discRing x ⧸ discKer x 0 ^ 1
  obtain ⟨A, _, _, _, _, _, _, hinj, -, f, hf⟩ :=
    LanglandsTheory.exists_algHom_tensorProduct k D Γ (Γ ⊗[discRing x] E.A)
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.toAlgHom k D A, hinj, fun {w} hw => ?_⟩
  let Q := discRing w ⧸ discKer w 0 ^ 1
  let _ : Algebra D Q := ((algebraMap A Q).comp (algebraMap D A)).toAlgebra
  have : IsScalarTower D A Q := .of_algebraMap_eq fun _ => rfl
  let b : Γ →ₐ[D] Q :=
    { Ideal.quotientMap (I := discKer x 0 ^ 1) (discKer w 0 ^ 1) (discHom hw).toRingHom
        (Ideal.map_le_iff_le_comap.1 (by
          rw [Ideal.map_pow]
          exact Ideal.pow_right_mono (map_discKer_discHom hw).le 1)) with
      commutes' := fun r => congrArg (Ideal.Quotient.mk _) (discHom_algebraMap hw r) }
  let m := (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom D A Q) b
    fun _ _ => Commute.all _ _).toRingHom.comp f
  let _ : Algebra (discRing x) (discRing w) := (discHom hw).toRingHom.toAlgebra
  -- the section on the points
  let s₀ : E.A →ₐ[discRing x] Q :=
    { m.comp (Algebra.TensorProduct.includeRight : E.A →ₐ[discRing x] Γ ⊗[discRing x] E.A) with
      commutes' := fun r => by
        change Algebra.TensorProduct.lift (IsScalarTower.toAlgHom D A Q) b
          (fun _ _ => Commute.all _ _) (f (1 ⊗ₜ algebraMap _ E.A r)) = _
        rw [← Algebra.TensorProduct.algebraMap_apply' (A := Γ) r,
          IsScalarTower.algebraMap_apply (discRing x) Γ, hf, Algebra.TensorProduct.lift_tmul,
          map_one, one_mul]
        rfl }
  have : IsAdicComplete (discKer w 0 ^ 1) (discRing w) := by
    rw [pow_one]
    exact isAdicComplete_discKer w
  obtain ⟨s, -⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete s₀
  refine ⟨{ s.toRingHom with commutes' := fun c => ?_ }, s.commutes⟩
  refine (congrArg s (IsScalarTower.algebraMap_apply k (discRing x) E.A c)).trans ?_
  exact (s.commutes _).trans ((discHom hw).commutes c)

/-- Torsors under two groups on discs over a domain have sections over one larger domain. -/
theorem exists_sections_of_isDomain {L : Type u} [CommRing L] [HopfAlgebra k L]
    [Algebra.FiniteType k L] {D : Type u} [CommRing D] [IsDomain D] [Algebra k D]
    [Algebra.FiniteType k D] {x : I → ((Spec (.of D)).asOver (Spec (.of k)) ⟶ X)}
    (E : AffineTorsor k H (discRing x)) (F : AffineTorsor k L (discRing x)) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A) (_ : Algebra.FiniteType k A)
      (f : D →ₐ[k] A), Function.Injective f ∧
      ∀ {w : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
        (hw : ∀ j, w j = algHomEquivSpec f ≫ x j),
        (∃ s : E.A →ₐ[k] discRing w, ∀ b, s (algebraMap _ E.A b) = discHom hw b) ∧
          ∃ s : F.A →ₐ[k] discRing w, ∀ b, s (algebraMap _ F.A b) = discHom hw b := by
  obtain ⟨A₁, _, _, _, _, f₁, hf₁, h₁⟩ := exists_section_of_isDomain E
  have hx : ∀ j, paramTuple x f₁ j = algHomEquivSpec f₁ ≫ x j := fun _ => rfl
  obtain ⟨s, hs⟩ := h₁ hx
  obtain ⟨A, _, _, _, _, f, hf, h⟩ := exists_section_of_isDomain (F.baseChange (discHom hx))
  refine ⟨A, _, inferInstance, _, inferInstance, f.comp f₁, hf.comp hf₁, fun {w} hw => ?_⟩
  have hw' (j) : w j = algHomEquivSpec f ≫ paramTuple x f₁ j := by
    rw [hw, algHomEquivSpec_comp, Category.assoc]
  have hc (b) : discHom hw' (discHom hx b) = discHom hw b :=
    DFunLike.congr_fun (discHom_comp hx hw' hw rfl) b
  obtain ⟨t, ht⟩ := h hw'
  refine ⟨⟨(discHom hw').comp s, fun b => ?_⟩, t.comp (F.baseChangeHom _).toAlgHom, fun b => ?_⟩
  · rw [AlgHom.comp_apply, hs, hc]
  · rw [AlgHom.comp_apply, AffineTorsor.Hom.map_algebraMap, ht, hc]

end MainEquivalence
