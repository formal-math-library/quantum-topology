import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Algebras
import Canon.Lemmas.MainEquivalence.Reducible.PowerRegular
import Canon.Lemmas.RingTheory.MvPolynomial.MonicSequence
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The variables of a polynomial algebra are a regular sequence

Let `A` be a polynomial algebra over `R`. The variables are a regular sequence, in all powers, on
the module `A ⊗ H` of each module `H` over `R`.

## Main results

* `MvPolynomial.isWeaklyRegular_ofFn_X_pow`: powers of the variables and flat modules.
* `BunUnipotent.IsFreeExtension.isPowerRegular`: the variables and extended modules.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct RingTheory.Sequence

/-- Powers of the variables are a weakly regular sequence on flat modules over polynomials. -/
theorem MvPolynomial.isWeaklyRegular_ofFn_X_pow {k M : Type*} [CommRing k] {n : ℕ} [AddCommGroup M]
    [Module (MvPolynomial (Fin n) k) M] [Module.Flat (MvPolynomial (Fin n) k) M] (m : Fin n → ℕ) :
    IsWeaklyRegular M (List.ofFn fun i => (X i : MvPolynomial (Fin n) k) ^ m i) := by
  have h := isWeaklyRegular_ofFn_of_monic (R := k) .refl (fun i : Fin n => X i ^ m i) id
    (fun i => ⟨m i, fun _ => 0, fun _ => zero_mem _, by simp⟩) fun i j hj =>
      pow_mem (Algebra.subset_adjoin (Set.mem_image_of_mem X (Fin.ne_of_lt hj))) _
  exact ((TensorProduct.lid _ M).isWeaklyRegular_congr _).1 h.isWeaklyRegular_rTensor

namespace BunUnipotent.IsFreeExtension

/-- Free extensions of isomorphic algebras. -/
theorem of_iso {k : Type u} [CommRing k] {A B A' B' : CommAlgCat.{u} k} {j : A ⟶ B} {n : ℕ}
    {x : Fin n → B} (h : IsFreeExtension j x) (σ : A ≅ A') (τ : B ≅ B') {j' : A' ⟶ B'}
    (hj : σ.hom ≫ j' = j ≫ τ.hom) : IsFreeExtension j' fun t => τ.hom (x t) := fun C i y => by
  obtain ⟨g, ⟨hg, hx⟩, hu⟩ := h C (σ.hom ≫ i) y
  refine ⟨τ.inv ≫ g, ⟨?_, fun t => ?_⟩, fun g' ⟨hg', hx'⟩ => ?_⟩
  · rw [← cancel_epi σ.hom, ← hg, reassoc_of% hj, τ.hom_inv_id_assoc]
  · exact (congrArg g (ConcreteCategory.congr_hom τ.hom_inv_id (x t))).trans (hx t)
  · rw [← hu (τ.hom ≫ g') ⟨by rw [← reassoc_of% hj, hg'], hx'⟩, τ.inv_hom_id_assoc]

section

variable {k : Type u} [CommRing k] {R A B : CommAlgCat.{u} k} {p : R ⟶ A} {n : ℕ} {x : Fin n → A}

/-- Free extensions in the same number of variables are isomorphic. -/
theorem exists_iso (h : IsFreeExtension p x) {q : R ⟶ B} {y : Fin n → B}
    (h' : IsFreeExtension q y) : ∃ e : A ≅ B, p ≫ e.hom = q ∧ ∀ t, e.hom (x t) = y t := by
  obtain ⟨f, ⟨hf, hfx⟩, -⟩ := h B q y
  obtain ⟨g, ⟨hg, hgy⟩, -⟩ := h' A p x
  exact ⟨⟨f, g, (h A p x).unique ⟨by rw [reassoc_of% hf, hg], fun t => by simp [hfx, hgy]⟩
    ⟨Category.comp_id _, fun _ => rfl⟩, (h' B q y).unique ⟨by rw [reassoc_of% hg, hf],
      fun t => by simp [hfx, hgy]⟩ ⟨Category.comp_id _, fun _ => rfl⟩⟩, hf, hfx⟩

/-- Free extensions are flat. -/
theorem flat (h : IsFreeExtension p x) : p.hom.toRingHom.Flat := by
  obtain ⟨e, rfl, -⟩ := (isFreeExtension_mvPolynomial R n).exists_iso h
  exact .comp (f := algebraMap R (MvPolynomial (Fin n) R)) (RingHom.flat_algebraMap_iff.2
    inferInstance) (.of_bijective (CommAlgCat.algEquivOfIso e).bijective)

end

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- **The variables of a free extension** are a regular sequence, in all powers, on extended
modules. -/
theorem isPowerRegular {k R A : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing A]
    [Algebra k A] [Algebra R A] [IsScalarTower k R A] {n : ℕ} {x : Fin n → A}
    (h : IsFreeExtension (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R A)) x) (H : Type u)
    [AddCommGroup H] [Module R H] [Module k H] [IsScalarTower k R H] [Module.Flat k H] :
    IsPowerRegular (A ⊗[R] H) (List.ofFn x) := by
  let P := MvPolynomial (Fin n) k
  let := (MvPolynomial.aeval x : P →ₐ[k] A).toAlgebra
  have : IsScalarTower k P A :=
    .of_algebraMap_eq fun r => ((MvPolynomial.aeval x : P →ₐ[k] A).commutes r).symm
  obtain ⟨e, he, hx⟩ := (isFreeExtension_mvPolynomial (.of k R) n).exists_iso h
  have : Algebra.IsPushout k P R A := by
    have h₁ : (CommAlgCat.algEquivOfIso e).toAlgHom.comp
        (MvPolynomial.mapAlgHom (Algebra.ofId k R)) = MvPolynomial.aeval x :=
      MvPolynomial.algHom_ext fun t =>
        (congrArg e.hom (MvPolynomial.map_X _ t)).trans ((hx t).trans (by simp))
    exact .of_equiv { CommAlgCat.algEquivOfIso e with commutes' := DFunLike.congr_fun h₁ }
      (RingHom.ext fun r => congrArg (fun f => f r) he)
  have : Module.Flat P (A ⊗[R] H) := .of_linearEquiv (Algebra.IsPushout.cancelBaseChange k P R A H)
  intro gs hgs
  obtain ⟨m, rfl⟩ : ∃ m : Fin n → ℕ, gs = (List.ofFn fun i => (MvPolynomial.X i : P) ^ m i).map
      (algebraMap P A) := by
    obtain ⟨hl, hg⟩ := List.forall₂_iff_get.1 hgs
    rw [List.length_ofFn] at hl
    subst hl
    choose m hm using fun i : Fin gs.length => hg i i.2 (by simp)
    refine ⟨m, List.ext_get (by simp) fun i h₁ _ => (hm ⟨i, h₁⟩).trans ?_⟩
    simp [P, RingHom.algebraMap_toAlgebra]
  exact (isWeaklyRegular_map_algebraMap_iff _ _ _).2 (MvPolynomial.isWeaklyRegular_ofFn_X_pow m)

end BunUnipotent.IsFreeExtension

end
