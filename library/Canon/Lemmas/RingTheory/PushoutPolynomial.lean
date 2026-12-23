import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Polynomial extensions under pushouts

If `S` is the polynomial ring over `R` in elements `v i`, a pushout `S'` of `S` along `R ⟶ R'` is
the polynomial ring over `R'` in their images.

## Main results

* `CommRingCat.bijective_eval₂Hom_of_isPushout`.
-/

universe u

open CategoryTheory MvPolynomial

namespace CommRingCat

/-- A pushout of a polynomial extension is one, in the images of the variables. -/
theorem bijective_eval₂Hom_of_isPushout {R R' S S' : CommRingCat.{u}} {φ : R ⟶ R'} {θ : R ⟶ S}
    {ι : R' ⟶ S'} {ψ : S ⟶ S'} (h : IsPushout φ θ ι ψ) {n : ℕ} (v : Fin n → S)
    (hv : Function.Bijective (eval₂Hom θ.hom v)) :
    Function.Bijective (eval₂Hom ι.hom fun i => ψ.hom (v i)) := by
  let e := RingEquiv.ofBijective _ hv
  let β : S ⟶ CommRingCat.of (MvPolynomial (Fin n) R') :=
    CommRingCat.ofHom ((MvPolynomial.map φ.hom).comp e.symm.toRingHom)
  have he : ∀ x, e.symm (eval₂Hom θ.hom v x) = x := e.symm_apply_apply
  have hβX : ∀ i, β.hom (v i) = X i := fun i => by
    change MvPolynomial.map φ.hom (e.symm (v i)) = X i
    rw [show e.symm (v i) = X i from (congrArg e.symm (eval₂Hom_X' _ _ i).symm).trans (he _),
      map_X]
  have hcomm : φ ≫ CommRingCat.ofHom (C (R := R') (σ := Fin n)) = θ ≫ β := by
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    change C (φ r) = MvPolynomial.map φ.hom (e.symm (θ r))
    rw [show e.symm (θ r) = C r from (congrArg e.symm (eval₂Hom_C θ.hom v r).symm).trans (he _),
      map_C]
  let g := h.desc _ _ hcomm
  have hg₁ : ∀ r, g.hom (ι.hom r) = C r := fun r =>
    ConcreteCategory.congr_hom (h.inl_desc _ _ hcomm) r
  have hg₂ : ∀ s, g.hom (ψ.hom s) = β.hom s := fun s =>
    ConcreteCategory.congr_hom (h.inr_desc _ _ hcomm) s
  let f : CommRingCat.of (MvPolynomial (Fin n) R') ⟶ S' :=
    CommRingCat.ofHom (eval₂Hom ι.hom fun i => ψ.hom (v i))
  have hgf : f ≫ g = 𝟙 _ := by
    refine CommRingCat.hom_ext (ringHom_ext (fun r => ?_) fun i => ?_)
    · simp [f, hg₁]
    · simp [f, hg₂, hβX]
  have hfg : g ≫ f = 𝟙 S' := by
    refine h.hom_ext ?_ ?_
    · rw [reassoc_of% h.inl_desc _ _ hcomm, Category.comp_id]
      ext r
      simp [f]
    · rw [reassoc_of% h.inr_desc _ _ hcomm, Category.comp_id]
      ext s
      obtain ⟨x, rfl⟩ := hv.2 s
      change eval₂Hom ι.hom (fun i => ψ.hom (v i)) (MvPolynomial.map φ.hom (e.symm _)) = _
      rw [he, eval₂Hom_map_hom]
      have hw : ι.hom.comp φ.hom = ψ.hom.comp θ.hom := congrArg CommRingCat.Hom.hom h.w
      rw [hw]
      exact (DFunLike.congr_fun (comp_eval₂Hom θ.hom v ψ.hom) x).symm
  exact ⟨Function.LeftInverse.injective (g := g.hom) fun x => ConcreteCategory.congr_hom hgf x,
    Function.RightInverse.surjective (g := g.hom) fun x => ConcreteCategory.congr_hom hfg x⟩

end CommRingCat
