import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Polynomials over a base change

The polynomials over an algebra `S` are the pushout of the polynomials over `A` along `A → S`.

## Main results

* `CommAlgCat.isPushout_of_coordinates`
* `CommAlgCat.exists_algEquiv_mvPolynomial`
-/

universe u

open CategoryTheory MvPolynomial

/-- Maps out of a polynomial ring are determined by the coefficients and the variables. -/
theorem AlgEquiv.algHom_ext_mvPolynomial {k A P B σ : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing P] [Algebra k P] [CommRing B] [Algebra k B] (ξ : P ≃ₐ[k] MvPolynomial σ A)
    {φ ψ : P →ₐ[k] B} (h : ∀ a, φ (ξ.symm (C a)) = ψ (ξ.symm (C a)))
    (h' : ∀ i, φ (ξ.symm (X i)) = ψ (ξ.symm (X i))) : φ = ψ := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := ξ.symm.surjective x
  induction x using MvPolynomial.induction_on with
  | C a => exact h a
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, h']

namespace CommAlgCat

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {σ : Type*}
  {P R S : CommAlgCat.{u} k} (ξ : P ≃ₐ[k] MvPolynomial σ A) {κ : CommAlgCat.of k A ⟶ S}
  {g : P ⟶ R} {f : S ⟶ R}

/-- An algebra that is the polynomials over `S`, with the coordinates of those over `A`, is the
pushout. -/
theorem isPushout_of_coordinates (e : R ≃ₐ[k] MvPolynomial σ S) (hf : ∀ s, e (f.hom s) = C s)
    (hg : ∀ a, g.hom (ξ.symm (C a)) = f.hom (κ.hom a))
    (hX : ∀ i, e (g.hom (ξ.symm (X i))) = X i) :
    IsPushout (CommAlgCat.ofHom ((ξ.symm : MvPolynomial σ A →ₐ[k] P).comp
      (IsScalarTower.toAlgHom k A (MvPolynomial σ A)))) κ g f := by
  refine ⟨⟨CommAlgCat.hom_ext (AlgHom.ext hg)⟩, ⟨Limits.PushoutCocone.isColimitAux' _ fun s ↦ ?_⟩⟩
  let l : MvPolynomial σ S →ₐ[k] s.pt :=
    { eval₂Hom s.inr.hom.toRingHom fun i ↦ s.inl.hom (ξ.symm (X i)) with
      commutes' := fun r ↦ (eval₂_C _ _ _).trans (s.inr.hom.commutes r) }
  have hC (x) : l (C x) = s.inr.hom x := eval₂_C _ _ _
  have hX' (i) : l (X i) = s.inl.hom (ξ.symm (X i)) := eval₂_X _ _ _
  have hs (a) : s.inl.hom (ξ.symm (C a)) = s.inr.hom (κ.hom a) :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom s.condition) a
  have hl (a) : (l.comp (e : R →ₐ[k] MvPolynomial σ S)) (f.hom a) = s.inr.hom a :=
    (congrArg l (hf a)).trans (hC a)
  have hl' (i) : (l.comp (e : R →ₐ[k] MvPolynomial σ S)) (g.hom (ξ.symm (X i))) =
      s.inl.hom (ξ.symm (X i)) := (congrArg l (hX i)).trans (hX' i)
  refine ⟨CommAlgCat.ofHom (l.comp (e : R →ₐ[k] MvPolynomial σ S)),
    CommAlgCat.hom_ext (ξ.algHom_ext_mvPolynomial (fun a ↦ ?_) hl'),
    CommAlgCat.hom_ext (AlgHom.ext hl),
    fun {m} h₁ h₂ ↦ CommAlgCat.hom_ext (e.algHom_ext_mvPolynomial (fun a ↦ ?_) fun i ↦ ?_)⟩
  · exact (congrArg _ (hg a)).trans ((hl _).trans (hs a).symm)
  · rw [← hf, e.symm_apply_apply]
    exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h₂) a).trans (hl a).symm
  · rw [← hX, e.symm_apply_apply]
    exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h₁) _).trans (hl' i).symm

/-- The pushout of the polynomials over `A` along `A → S` is the polynomials over `S`. -/
theorem exists_algEquiv_mvPolynomial {σ : Type} {ξ : P ≃ₐ[k] MvPolynomial σ A}
    (h : IsPushout (CommAlgCat.ofHom ((ξ.symm : MvPolynomial σ A →ₐ[k] P).comp
      (IsScalarTower.toAlgHom k A (MvPolynomial σ A)))) κ g f) :
    ∃ e : R ≃ₐ[k] MvPolynomial σ S, (∀ s, e (f.hom s) = C s) ∧
      ∀ i, e (g.hom (ξ.symm (X i))) = X i := by
  let g' : P ⟶ CommAlgCat.of k (MvPolynomial σ S) := CommAlgCat.ofHom
    ((MvPolynomial.mapAlgHom κ.hom).comp (ξ : P →ₐ[k] MvPolynomial σ A))
  let f' : S ⟶ CommAlgCat.of k (MvPolynomial σ S) := CommAlgCat.ofHom
    (IsScalarTower.toAlgHom k S (MvPolynomial σ S))
  have hg' (x) : g'.hom (ξ.symm x) = MvPolynomial.map κ.hom.toRingHom x :=
    congrArg (MvPolynomial.map _) (ξ.apply_symm_apply x)
  have h' := isPushout_of_coordinates ξ (κ := κ) (g := g') (f := f') AlgEquiv.refl (fun _ ↦ rfl)
    (fun a ↦ (hg' _).trans (map_C _ _)) fun i ↦ (hg' _).trans (map_X _ _)
  let e := IsPushout.isoIsPushout _ _ h h'
  have h₁ : g ≫ e.hom = g' := IsPushout.inl_isoIsPushout_hom _ _ _ _
  have h₂ : f ≫ e.hom = f' := IsPushout.inr_isoIsPushout_hom _ _ _ _
  exact ⟨CommAlgCat.algEquivOfIso e, fun s ↦ DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h₂) s,
    fun i ↦ (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h₁) _).trans
      ((hg' _).trans (map_X _ _))⟩

end CommAlgCat
