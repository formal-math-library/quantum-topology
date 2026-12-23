import Canon.Lemmas.MainEquivalence.Push.AtlasNumbers
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Numbers of coordinates of coproducts

In a prestack, let the coproducts of two points with a third one be affine spaces over these two
points.  If the two points have maps to a common one that is not empty, then the two affine spaces
have the same dimension.

## Main results

* `BunUnipotent.IsFreeExtension.eq_of_nontrivial`: the number of variables of a polynomial algebra.
* `MainEquivalence.eq_of_coproducts`: **numbers of coordinates of coproducts.**
-/

noncomputable section

universe u

open CategoryTheory TensorProduct
open DerivedGeometry (ClassicalPrestack)

namespace BunUnipotent

/-- The number of variables of a polynomial algebra over a nontrivial algebra. -/
theorem IsFreeExtension.eq_of_nontrivial {k : Type u} [Field k] {A B : CommAlgCat.{u} k}
    [Nontrivial A] {f : A ⟶ B} {n m : ℕ} {x : Fin n → B} {y : Fin m → B}
    (hx : IsFreeExtension f x) (hy : IsFreeExtension f y) : n = m := by
  obtain ⟨a, ha⟩ := hx.exists_iso_mvPolynomial
  obtain ⟨b, hb⟩ := hy.exists_iso_mvPolynomial
  obtain ⟨I, hI⟩ := Ideal.exists_maximal A
  let _ : Field (A ⧸ I) := Ideal.Quotient.field I
  let e : MvPolynomial (Fin n) A ≃ₐ[A] MvPolynomial (Fin m) A :=
    AlgEquiv.ofRingEquiv (f := (CommAlgCat.algEquivOfIso (a ≪≫ b.symm)).toRingEquiv) fun s =>
      congrArg (fun g : A ⟶ _ => g s) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ b.inv) (ha.trans hb.symm)).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) b.hom_inv_id).trans (Category.comp_id _)))))
  have h := ringKrullDim_eq_of_ringEquiv (((MvPolynomial.algebraTensorAlgEquiv A (A ⧸ I)).symm.trans
    ((Algebra.TensorProduct.congr .refl e).trans
      (MvPolynomial.algebraTensorAlgEquiv A (A ⧸ I)))).toRingEquiv)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field] at h
  simpa using h

end BunUnipotent

namespace MainEquivalence

open BunUnipotent

/-- **Numbers of coordinates of coproducts** of two points with a third one. -/
theorem eq_of_coproducts {k : Type u} [Field k] {P : ClassicalPrestack k} {a a' b c c' w : P.obj}
    {i : a ⟶ c} {j : b ⟶ c} {n : ℕ} {x : Fin n → P.p.obj c} (hx : IsFreeExtension (P.p.map i) x)
    (hc : ∀ {d : P.obj} (f : a ⟶ d) (g : b ⟶ d), ∃! h : c ⟶ d, i ≫ h = f ∧ j ≫ h = g)
    {i' : a' ⟶ c'} {j' : b ⟶ c'} {m : ℕ} {y : Fin m → P.p.obj c'}
    (hy : IsFreeExtension (P.p.map i') y)
    (hc' : ∀ {d : P.obj} (f : a' ⟶ d) (g : b ⟶ d), ∃! h : c' ⟶ d, i' ≫ h = f ∧ j' ≫ h = g)
    (f : a ⟶ w) (f' : a' ⟶ w) [Nontrivial (P.p.obj w)] : n = m := by
  obtain ⟨c₁, i₁, j₁, x₁, hx₁, hc₁⟩ := exists_coproduct_of_hom f hx hc
  obtain ⟨c₂, i₂, j₂, x₂, hx₂, hc₂⟩ := exists_coproduct_of_hom f' hy hc'
  obtain ⟨f, ⟨hf, hf'⟩, -⟩ := hc₁ i₂ j₂
  obtain ⟨g, ⟨hg, hg'⟩, -⟩ := hc₂ i₁ j₁
  let τ : c₁ ≅ c₂ := ⟨f, g,
    (hc₁ i₁ j₁).unique ⟨by rw [reassoc_of% hf, hg], by rw [reassoc_of% hf', hg']⟩
      ⟨Category.comp_id _, Category.comp_id _⟩,
    (hc₂ i₂ j₂).unique ⟨by rw [reassoc_of% hg, hf], by rw [reassoc_of% hg', hf']⟩
      ⟨Category.comp_id _, Category.comp_id _⟩⟩
  exact (hx₁.of_iso (.refl _) (P.p.mapIso τ) ((Category.id_comp _).trans
    ((congrArg P.p.map hf.symm).trans (P.p.map_comp _ _)))).eq_of_nontrivial hx₂

end MainEquivalence

end
