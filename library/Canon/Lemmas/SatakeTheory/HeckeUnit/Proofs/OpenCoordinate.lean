import Canon.Lemmas.SatakeTheory.HeckeUnit.Proofs.LinePoint
import Canon.Lemmas.LanglandsSpectral.SL.CurveCharts

/-!
# Affine opens with an étale coordinate

An affine open of a scheme over a field with an étale coordinate is the spectrum of an algebra with
an étale element, and elements of the algebra are coordinates of its functor of points.

## Main results

* `SatakeTheory.HeckeUnit.exists_coordinate_eq`: coordinates from elements;
* `SatakeTheory.HeckeUnit.exists_algSpec_iso_of_etale`: the algebra.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped Polynomial
open LanglandsSpectral (constantsMap)

noncomputable section

namespace SatakeTheory.HeckeUnit

/-- An element of the algebra of a corepresented functor is a coordinate. -/
theorem exists_coordinate_eq {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ Type u}
    {O : CommAlgCat.{u} k} {η₀ : G.obj O}
    (hη : ∀ B, Function.Bijective fun f : O ⟶ B => G.map f η₀) (t : O) :
    ∃ α : G ⟶ forget (CommAlgCat.{u} k), α.app O η₀ = t := by
  let e := fun B => Equiv.ofBijective _ (hη B)
  have he : ∀ {B B' : CommAlgCat.{u} k} (f : B ⟶ B') (x : G.obj B),
      (e B').symm (G.map f x) = (e B).symm x ≫ f := fun {B B'} f x => by
    rw [Equiv.symm_apply_eq]
    refine Eq.trans ?_ (Functor.map_comp_apply G _ f η₀).symm
    exact congrArg (G.map f) ((e B).apply_symm_apply x).symm
  refine ⟨{ app := fun B => ↾fun x => ((e B).symm x).hom t
            naturality := fun B B' f => ?_ }, ?_⟩
  · ext x
    exact congrArg (fun g => CommAlgCat.Hom.hom g t) (he f x)
  · have h : (e O).symm η₀ = 𝟙 O := by
      rw [Equiv.symm_apply_eq]
      exact (Functor.map_id_apply G O η₀).symm
    exact congrArg (fun g => CommAlgCat.Hom.hom g t) h

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Maps out of an affine scheme are maps of algebras. -/
theorem bijective_schemePoints_map {O : CommAlgCat.{u} k}
    (i : (algSpec (CommRingCat.of k)).obj (op O) ⟶ X) [IsIso i] (B : CommAlgCat.{u} k) :
    Function.Bijective fun f : O ⟶ B =>
      ((Scheme.schemePoints (CommRingCat.of k)).obj X).map f i := by
  let hf := algSpec.fullyFaithful (R := CommRingCat.of k)
  refine ⟨fun f f' h => Quiver.Hom.op_inj (hf.map_injective ((cancel_mono i).1 h)), fun x =>
    ⟨(hf.preimage (x ≫ inv i)).unop, ?_⟩⟩
  change (algSpec (CommRingCat.of k)).map (hf.preimage (x ≫ inv i)) ≫ i = x
  rw [hf.map_preimage]
  exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (IsIso.inv_hom_id i)).trans
    (Category.comp_id x))

/-- **An affine open with an étale coordinate is a spectrum with an étale element.** -/
theorem exists_algSpec_iso_of_etale {W : X.left.Opens} (hW : IsAffineOpen W)
    {g : MvPolynomial (Fin 1) k →+* Γ(X.left, W)} (hg : g.comp MvPolynomial.C = constantsMap W)
    (hge : g.Etale) :
    ∃ (O : CommAlgCat.{u} k) (i : (algSpec (CommRingCat.of k)).obj (op O) ⟶ openOver W) (t : O),
      IsIso i ∧ (Polynomial.aeval t : k[X] →ₐ[k] O).toRingHom.Etale := by
  let _ : Algebra k Γ(X.left, W) := (constantsMap W).toAlgebra
  let O : CommAlgCat.{u} k := CommAlgCat.of k Γ(X.left, W)
  have h : hW.isoSpec.inv ≫ W.ι ≫ X.hom = Spec.map (CommRingCat.ofHom (constantsMap W)) := by
    rw [← Category.assoc, hW.isoSpec_inv_ι,
      ← IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top _) hW
        (le_top.trans X.hom.preimage_top.ge), IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
      ← Spec.map_comp]
    rfl
  let i : (algSpec (CommRingCat.of k)).obj (op O) ≅ openOver W := Over.isoMk hW.isoSpec.symm h
  refine ⟨O, i.hom, g (MvPolynomial.X 0), inferInstance, ?_⟩
  have he : (Polynomial.aeval (g (MvPolynomial.X 0)) : k[X] →ₐ[k] Γ(X.left, W)).toRingHom =
      g.comp (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toRingEquiv.toRingHom :=
    Polynomial.ringHom_ext (fun a => by simp; exact (RingHom.congr_fun hg a).symm) (by simp)
  exact he ▸ RingHom.Etale.respectsIso.2 g _ hge

end SatakeTheory.HeckeUnit
