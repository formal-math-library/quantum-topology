import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RepresentationSections
import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeDegrees
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviColours
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ExteriorClasses

/-!
# The sheaves of twisted restrictions

Let `P → G` be a homomorphism and `g` a character of `P`. The sheaf on the classifying stack of `P`
that belongs to a representation of `G`, twisted by `g⁻ⁿ`, is a product of inverse images from the
classifying stacks of `G` and of `𝔾ₘ`.

## Main result

* `SatakeTheory.MainEquivalence.isRepresentationClass_tensor_character`
-/

universe u

open CategoryTheory MonoidalCategory HopfAlgebra DerivedGeometry DerivedGeometry.Prestack
open LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor _root_.MainEquivalence
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k A H : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing H] [HopfAlgebra k H]

/-- A character of `𝔾ₘ`, restricted along the inverse of a character. -/
theorem nonempty_restrictRep_character_iso (g : GroupLike k A) {n : ℤ}
    (hn : IsGroupLikeElem k (AddMonoidAlgebra.single n (1 : k))) :
    Nonempty (restrictRep (groupLikeHom g⁻¹) (characterComodule _ hn) ≅
      characterComodule (g ^ (-n) : GroupLike k A).1 (g ^ (-n) : GroupLike k A).2) := by
  have h : (g ^ (-n) : GroupLike k A).1 = groupLikeHom g⁻¹ (AddMonoidAlgebra.single n 1) :=
    ((groupLikeHom_single g⁻¹ n).trans (congrArg _ (inv_zpow' g n))).symm
  exact ⟨FDComod.isoOfLinearEquiv (LinearEquiv.refl k k) (LinearMap.ext fun c =>
    (congrArg ((c : k) ⊗ₜ[k] ·) h).trans (LinearMap.congr_fun (LinearMap.rTensor_id ..) _).symm)⟩

variable [CharZero k] [Algebra.FiniteType k A] {BP BG BL : Prestack k}
  {ηP : classifyingPoints k A ⟶ BP.obj} {η : classifyingPoints k H ⟶ BG.obj}
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}

/-- **The sheaf of a twisted restriction** is a product of inverse images. -/
theorem isRepresentationClass_tensor_character (hηP : IsClassifyingStack k A ηP)
    {π : H →ₐc[k] A} {f : BP ⟶ BG} (hf : IsInducedClassifyingMap π ηP η f) {g : GroupLike k A}
    {r : BP ⟶ BL} (hr : IsInducedClassifyingMap (groupLikeHom g⁻¹) ηP ηL r)
    {V : FDComod.{u, u} k H} {n : ℤ}
    (hn : IsGroupLikeElem k (AddMonoidAlgebra.single n (1 : k))) {c : SheafClasses BG}
    {c' : SheafClasses BL} (hc : IsRepresentationClass η (degreeZero V) c)
    (hc' : IsRepresentationClass ηL (degreeZero (characterComodule _ hn)) c') :
    IsRepresentationClass ηP (degreeZero (restrictRep π V ⊗
      characterComodule (g ^ (-n) : GroupLike k A).1 (g ^ (-n) : GroupLike k A).2))
        (pullbackClass f c * pullbackClass r c') := by
  obtain ⟨χ, hχ, hmul⟩ := exists_representationClass hηP
  obtain ⟨i⟩ := nonempty_restrictRep_character_iso g hn
  let i' := (restrictRep π V) ◁ᵢ i
  rw [(isRepresentationClass_restrictRep hf hc).unique hηP (hχ _),
    (isRepresentationClass_restrictRep hr hc').unique hηP (hχ _), ← hmul]
  exact isRepresentationClass_of_iso hηP
    ⟨Comod.ofHom i'.hom.1 i'.hom.2, Comod.ofHom i'.inv.1 i'.inv.2,
      Comod.hom_ext (congrArg FDComod.Hom.toLinearMap i'.hom_inv_id),
      Comod.hom_ext (congrArg FDComod.Hom.toLinearMap i'.inv_hom_id)⟩ (hχ _)

end SatakeTheory.MainEquivalence
