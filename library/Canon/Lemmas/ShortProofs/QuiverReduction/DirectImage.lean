/-
The direct image of a sheaf of algebras along an affine open immersion.
-/
import Canon.Lemmas.ShortProofs.QuiverSheaf.AzumayaLocal
import Canon.QuantumGroup.QuantumQuiver.Reduction.CoherentOn
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# Direct images of sheaves of algebras

The direct image of a coherent sheaf of algebras along an affine open immersion is coherent on the
image, and Azumaya where the given one is.

* `ShortProofs.QuiverReduction.directImage j A`, `ShortProofs.QuiverReduction.directImageMap j A ι`:
  the direct image of a sheaf of algebras.
* `ShortProofs.QuiverReduction.isCoherentOn_directImage`,
  `ShortProofs.QuiverReduction.isAzumayaOn_directImage`: its properties on the image.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite ShortProofs.AlgebraSheaf
  ShortProofs.AlgebraSheafRestrict

namespace ShortProofs.QuiverReduction

variable {X Y : Scheme.{u}} (j : X ⟶ Y) (A : TopCat.Sheaf RingCat.{u} X) (ι : X.ringCatSheaf ⟶ A)

/-- The direct image of a sheaf of rings. -/
abbrev directImage : TopCat.Sheaf RingCat.{u} Y := (TopCat.Sheaf.pushforward RingCat j.base).obj A

/-- Its map from the structure sheaf. -/
abbrev directImageMap : Y.ringCatSheaf ⟶ directImage j A :=
  j.toRingCatSheafHom ≫ (TopCat.Sheaf.pushforward RingCat j.base).map ι

variable {A ι}

/-- The direct image of a sheaf of algebras is one. -/
theorem isCentral_directImage (hc : IsCentral A ι) :
    IsCentral (directImage j A) (directImageMap j A ι) := fun V c a =>
  hc (j ⁻¹ᵁ V) (j.app V c) a

/-- The direct image along an affine morphism is quasi-coherent. -/
theorem invertsOn_directImage [IsAffineHom j]
    (h : ∀ (U : X.affineOpens) (g : Γ(X, U)), InvertsOn A ι U g) (V : Y.affineOpens)
    (g : Γ(Y, V)) : InvertsOn (directImage j A) (directImageMap j A ι) V g :=
  inverts_of_eq (A := A) (ι := ι) (Scheme.preimage_basicOpen j g)
    (homOfLE fun _ hx => Y.basicOpen_le g hx) (h ⟨j ⁻¹ᵁ V.1, V.2.preimage j⟩ _)

/-- **It is an Azumaya algebra on an open subset of the image over which the given one is.** -/
theorem isAzumayaOn_directImage [IsOpenImmersion j] [IsAffineHom j] {V : X.Opens} {W : Y.Opens}
    (h : IsAzumayaOn A ι V) (hV : j ⁻¹ᵁ W ≤ V) (hW : W ≤ j.opensRange) :
    IsAzumayaOn (directImage j A) (directImageMap j A ι) W := by
  obtain ⟨hc, hq, hf⟩ := h
  refine ⟨isCentral_directImage j hc, invertsOn_directImage j hq, fun U hU => ?_⟩
  have hiso := j.isIso_app U.1 (hU.trans hW)
  let τ : Γ(Y, U) ≃+* Γ(X, j ⁻¹ᵁ U.1) := (asIso (j.app U.1)).commRingCatIsoToRingEquiv
  let := sectionsAlgebra A ι hc (j ⁻¹ᵁ U.1)
  let := sectionsAlgebra (directImage j A) (directImageMap j A ι) (isCentral_directImage j hc) U
  let e : A.presheaf.obj (op (j ⁻¹ᵁ U.1)) ≃+* (directImage j A).presheaf.obj (op U.1) :=
    RingEquiv.refl (A.presheaf.obj (op (j ⁻¹ᵁ U.1)))
  exact (QuiverSheaf.finite_and_isAzumaya_of_ringEquiv τ.symm e fun r =>
    congrArg (ι.hom.app (op (j ⁻¹ᵁ U.1))) (τ.apply_symm_apply r).symm).2
      (hf ⟨j ⁻¹ᵁ U.1, U.2.preimage j⟩ fun _ hx => hV (hU hx))

/-- **The direct image of a coherent sheaf of algebras along an affine open immersion is coherent
on the image.** -/
theorem isCoherentOn_directImage [IsOpenImmersion j] [IsAffineHom j] (h : IsCoherent A ι) :
    IsCoherentOn (directImage j A) (directImageMap j A ι) j.opensRange := by
  obtain ⟨hc, hq, hf⟩ := h
  let i := j.opensRange.ι
  have hc' : IsCentral (restrict i (directImage j A)) (restrictMap i (directImageMap j A ι)) :=
    fun V c a => isCentral_directImage j hc (i ''ᵁ V) ((i.appIso V).inv c) a
  refine ⟨hc', fun V g => ?_, fun V => ?_⟩
  · exact inverts_of_eq (Scheme.image_basicOpen i g)
      (i.opensFunctor.map (homOfLE (j.opensRange.toScheme.basicOpen_le g)))
      (invertsOn_directImage j hq ⟨i ''ᵁ V, V.2.image_of_isOpenImmersion i⟩ ((i.appIso V).inv g))
  · have hV : i ''ᵁ V.1 ≤ j.opensRange := by
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    have hiso := j.isIso_app (i ''ᵁ V.1) hV
    let U := j ⁻¹ᵁ (i ''ᵁ V.1)
    let := sectionsAlgebra A ι hc U
    let := sectionsAlgebra _ _ hc' V
    let e : Γ(X, U) ≃+* Γ(j.opensRange.toScheme, V) :=
      (asIso (j.app (i ''ᵁ V.1))).commRingCatIsoToRingEquiv.symm.trans
        (i.appIso V).commRingCatIsoToRingEquiv
    let : Module Γ(j.opensRange.toScheme, V) (A.presheaf.obj (op U)) :=
      (sectionsAlgebra (restrict i (directImage j A)) (restrictMap i (directImageMap j A ι)) hc'
        V).toModule
    refine coherent_of_ringEquiv (M := A.presheaf.obj (op U)) e (fun r m => ?_)
      (hf ⟨U, (V.2.image_of_isOpenImmersion i).preimage j⟩)
    exact congrArg (fun c => ι.hom.app (op U) c * m) (e.symm_apply_apply r)

end ShortProofs.QuiverReduction

end
