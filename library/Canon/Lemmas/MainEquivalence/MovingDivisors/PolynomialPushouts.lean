import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.RingTheory.Smooth.Basic

/-!
# Base change of polynomials over polynomials

The polynomials over an algebra of polynomials over `R` are a smooth algebra over `R`, and a base
change from `R` to `S` gives the same polynomials over `S`.

## Main results

* `CommAlgCat.exists_iso_mvPolynomial`: the base change.
* `CommAlgCat.smooth_of_iso_mvPolynomial`: smoothness.
-/

universe u

open CategoryTheory MvPolynomial

/-- Algebras of polynomials over polynomials are smooth. -/
theorem CommAlgCat.smooth_of_iso_mvPolynomial {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k}
    [Algebra.Smooth k A] {σ : Type u} [Finite σ] {d : ℕ}
    (e : CommAlgCat.of k (MvPolynomial σ (MvPolynomial (Fin d) A)) ≅ B) : Algebra.Smooth k B := by
  have : Algebra.Smooth A (MvPolynomial (Fin d) A) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k (MvPolynomial (Fin d) A) := .comp k A _
  have : Algebra.Smooth (MvPolynomial (Fin d) A) (MvPolynomial σ (MvPolynomial (Fin d) A)) :=
    ⟨inferInstance, inferInstance⟩
  have := Algebra.Smooth.comp k (MvPolynomial (Fin d) A) (MvPolynomial σ (MvPolynomial (Fin d) A))
  exact .of_equiv (CommAlgCat.algEquivOfIso e)

/-- Maps from polynomials over an extension of the coefficients. -/
theorem MvPolynomial.exists_algHom_comp_mapAlgHom {k R S E σ : Type*} [CommSemiring k]
    [CommSemiring R] [CommSemiring S] [CommSemiring E] [Algebra k R] [Algebra k S] [Algebra k E]
    (f : R →ₐ[k] S) (α : S →ₐ[k] E) (β : MvPolynomial σ R →ₐ[k] E)
    (h : α.comp f = β.comp (IsScalarTower.toAlgHom k R _)) :
    ∃ γ : MvPolynomial σ S →ₐ[k] E,
      γ.comp (IsScalarTower.toAlgHom k S _) = α ∧ γ.comp (mapAlgHom f) = β := by
  let γ : MvPolynomial σ S →ₐ[k] E :=
    { eval₂Hom (α : S →+* E) (fun i => β (X i)) with
      commutes' := fun r => (eval₂_C _ _ _).trans (α.commutes r) }
  have hγ (s) : γ (C s) = α s := eval₂_C _ _ _
  refine ⟨γ, AlgHom.ext hγ, algHom_ext' (AlgHom.ext fun r => ?_) fun i => ?_⟩
  · exact (congrArg γ (map_C f.toRingHom r)).trans ((hγ _).trans congr($h r))
  · exact (congrArg γ (map_X f.toRingHom i)).trans (eval₂_X _ _ _)

/-- Base change of an algebra of polynomials over polynomials. -/
theorem CommAlgCat.exists_iso_mvPolynomial {k : Type u} [CommRing k] {R S A B : CommAlgCat.{u} k}
    {f : R ⟶ S} {l : R ⟶ A} {r : S ⟶ B} {m : A ⟶ B} (h : IsPushout f l r m) {σ : Type u} {d : ℕ}
    (e : .of k (MvPolynomial σ (MvPolynomial (Fin d) R)) ≅ A)
    (he : CommAlgCat.ofHom (IsScalarTower.toAlgHom k R _) ≫ e.hom = l) :
    ∃ a : .of k (MvPolynomial σ (MvPolynomial (Fin d) S)) ≅ B,
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _) ≫ a.hom = r ∧
        CommAlgCat.ofHom (mapAlgHom (mapAlgHom f.hom)) ≫ a.hom = e.hom ≫ m := by
  subst he
  obtain ⟨γ₁, h₁, h₂⟩ := exists_algHom_comp_mapAlgHom (σ := Fin d) f.hom r.hom
    ((e.hom ≫ m).hom.comp (IsScalarTower.toAlgHom k _ _)) congr(($(h.w)).hom)
  obtain ⟨γ, h₃, h₄⟩ :=
    exists_algHom_comp_mapAlgHom (σ := σ) (mapAlgHom f.hom) γ₁ (e.hom ≫ m).hom h₂
  have hr : CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _) ≫ CommAlgCat.ofHom γ = r :=
    CommAlgCat.hom_ext (AlgHom.ext fun x => congr($h₃ (C x)).trans congr($h₁ x))
  have hm : CommAlgCat.ofHom (mapAlgHom (mapAlgHom f.hom)) ≫ CommAlgCat.ofHom γ = e.hom ≫ m :=
    CommAlgCat.hom_ext h₄
  let N : CommAlgCat.of k (MvPolynomial σ (MvPolynomial (Fin d) R)) ⟶
      .of k (MvPolynomial σ (MvPolynomial (Fin d) S)) :=
    CommAlgCat.ofHom (mapAlgHom (mapAlgHom f.hom))
  let δ := h.desc (CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _)) (e.inv ≫ N) <| by
    rw [Category.assoc, e.hom_inv_id_assoc]
    exact CommAlgCat.hom_ext (AlgHom.ext fun x =>
      ((map_C (map f.hom.toRingHom) (C x)).trans (congrArg C (map_C f.hom.toRingHom x))).symm)
  have hS : CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _) ≫ CommAlgCat.ofHom γ ≫ δ =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _) := by
    rw [← Category.assoc, hr, h.inl_desc]
  have hN : N ≫ CommAlgCat.ofHom γ ≫ δ = N := by
    rw [← Category.assoc, hm, Category.assoc, h.inr_desc, e.hom_inv_id_assoc]
  refine ⟨⟨CommAlgCat.ofHom γ, δ, ?_, h.hom_ext ?_ ?_⟩, hr, hm⟩
  · refine CommAlgCat.hom_ext (algHom_ext' (algHom_ext' (AlgHom.ext fun x => congr($(hS).hom x))
      fun i => ?_) fun i => ?_)
    · have h := congr($(hN).hom (C (X i)))
      simpa [N] using h
    · have h := congr($(hN).hom (X i))
      simpa [N] using h
  · rw [h.inl_desc_assoc, hr, Category.comp_id]
  · rw [h.inr_desc_assoc, Category.assoc, hm, e.inv_hom_id_assoc, Category.comp_id]
