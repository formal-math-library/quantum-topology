import Canon.Lemmas.MainEquivalence.LineImages.AffineTower
import Canon.Lemmas.MainEquivalence.Punctured.FreeVariables

/-!
# Polynomial algebras as free extensions, and universal points of lines

A polynomial algebra is a free extension of its constants.  So over every point of a prestack there
is a universal point with one coordinate.

## Main results

* `BunUnipotent.isFreeExtension_of_bijective`: polynomials with any names of the variables.
* `BunUnipotent.isFreeExtension_polynomial`: polynomials in one variable.
* `SatakeTheory.MainEquivalence.exists_isFreeExtension_line`: universal points with a coordinate.
-/

universe u

open CategoryTheory BunUnipotent
open DerivedGeometry (ClassicalPrestack)

namespace BunUnipotent

variable {k : Type u} [CommRing k] {R A : CommAlgCat.{u} k}

/-- Polynomials in finitely many variables, with any names, are a free extension. -/
theorem isFreeExtension_of_bijective {φ : R ⟶ A} {I : Type u} {x : I → A}
    (h : Function.Bijective (MvPolynomial.aevalTower φ.hom x)) {n : ℕ} (e : I ≃ Fin n) :
    IsFreeExtension φ (x ∘ e.symm) := by
  intro C i y
  let α : MvPolynomial I R ≃ₐ[k] A := AlgEquiv.ofBijective _ h
  have hφ (s : R) : α.symm (φ.hom s) = .C s :=
    (AlgEquiv.symm_apply_eq α).2 (MvPolynomial.aevalTower_C _ _ _).symm
  have hx (j : I) : α.symm (x j) = .X j :=
    (AlgEquiv.symm_apply_eq α).2 (MvPolynomial.aevalTower_X _ _ _).symm
  refine ⟨CommAlgCat.ofHom ((MvPolynomial.aevalTower i.hom (y ∘ e)).comp α.symm.toAlgHom),
    ⟨CommAlgCat.hom_ext (AlgHom.ext fun s => ?_), fun t => ?_⟩, fun g ⟨hg, hy⟩ => ?_⟩
  · simp [hφ]
  · simp [hx]
  · have hg' : g.hom.comp α.toAlgHom = MvPolynomial.aevalTower i.hom (y ∘ e) := by
      refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun s => ?_) fun j => ?_)
      · have h := congrArg (fun t => t.hom s) hg
        simpa [α] using h
      · have h := hy (e j)
        simpa [α] using h
    exact CommAlgCat.hom_ext (AlgHom.ext fun a => by simp [← hg'])

/-- Polynomials in one variable are a free extension. -/
theorem isFreeExtension_polynomial (R : CommAlgCat.{u} k) :
    IsFreeExtension (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Polynomial R)) :
      R ⟶ .of k (Polynomial R)) (fun _ : Fin 1 => Polynomial.X) := by
  intro C i y
  refine ⟨CommAlgCat.ofHom (Polynomial.aevalTower i.hom (y 0)),
    ⟨CommAlgCat.hom_ext (AlgHom.ext fun s => ?_), fun t => ?_⟩, fun g ⟨hg, hy⟩ => ?_⟩
  · exact Polynomial.aevalTower_C _ _ _
  · exact (Polynomial.aevalTower_X _ _).trans (congrArg y (Subsingleton.elim 0 t))
  · refine CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective
      (Polynomial.ringHom_ext (fun a => ?_) ?_))
    · exact (congrArg (fun t => t.hom a) hg).trans (Polynomial.aevalTower_C _ _ _).symm
    · exact (hy 0).trans (Polynomial.aevalTower_X _ _).symm

end BunUnipotent

namespace SatakeTheory.MainEquivalence

/-- Every point has a universal point with a coordinate over it. -/
theorem exists_isFreeExtension_line {k : Type u} [CommRing k] {X : ClassicalPrestack k}
    (x : X.obj) : ∃ (z : (timesFunctor X (forget (CommAlgCat.{u} k))).obj) (f : x ⟶ z.1),
      IsFreeExtension (X.p.map f) (fun _ : Fin 1 => (z.2 : X.p.obj z.1)) := by
  let A := X.p.obj x
  let ι : A ⟶ CommAlgCat.of k (Polynomial A) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Polynomial A))
  obtain ⟨w, f, hf⟩ := X.exists_lift x ι
  have e : X.p.obj w = CommAlgCat.of k (Polynomial A) := IsHomLift.codomain_eq X.p ι f
  exact ⟨⟨w, (eqToHom e.symm).hom Polynomial.X⟩, f, (isFreeExtension_polynomial A).of_iso
    (Iso.refl _) (eqToIso e.symm) ((Category.id_comp _).trans
      ((IsHomLift.fac' X.p ι f).trans (Category.id_comp _)))⟩

end SatakeTheory.MainEquivalence
