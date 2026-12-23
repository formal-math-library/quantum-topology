/-
The relative tensor product over the annulus is unique up to equivalence.
-/
import Canon.Lemmas.Supplements.AnnulusTensor.Proofs.Universal

/-!
# Uniqueness of the relative tensor product over the annulus

Two universal shifts for the same attachments differ by a cocontinuous linear equivalence of their
targets.  A relative tensor product over the category of the annulus is a universal shift, so it is
unique up to such an equivalence.

## Main results

* `FactorizationHomology.Bridge.MarkedShift.IsUniversal.exists_equivalence`: for universal shifts.
* `Supplements.IsAnnulusTensorProduct.exists_equivalence`: for relative tensor products.
-/

universe w uA uE uM

open CategoryTheory MonoidalCategory MonoidalRightAction
open FactorizationHomology.Bridge PrTensor
open Published.Links.CocontinuousLinear (isCocontinuousLinear_iff)

noncomputable section

/-- Two universal shifts for the same attachments differ by an equivalence of their targets. -/
theorem FactorizationHomology.Bridge.MarkedShift.IsUniversal.exists_equivalence {k : Type w}
    [Field k] {A : Type uA} [Category.{w} A] {E : Type uE} [Category.{w} E] [Preadditive E]
    [Linear k E] {M : Type uM} [Category.{w} M] [Preadditive M] [Linear k M]
    {d : AttachmentPair A E M} {T T' : Pr.{w, w, w + 1} k} {Q : MarkedShift d k T.carrier}
    {Q' : MarkedShift d k T'.carrier} (h : Q.IsUniversal) (h' : Q'.IsUniversal) :
    ∃ Φ : T.carrier ≌ T'.carrier, IsCocontinuousLinear k Φ.functor ∧
      Nonempty (Q.functor ⋙ (Functor.whiskeringRight M _ _).obj Φ.functor ≅ Q'.functor) := by
  have key {T T' : Pr.{w, w, w + 1} k} {Q : MarkedShift d k T.carrier}
      {Q' : MarkedShift d k T'.carrier} (h : Q.IsUniversal) {Φ : T.carrier ⥤ T'.carrier}
      {Ψ : T'.carrier ⥤ T.carrier} (hΦ : IsCocontinuousLinear k Φ)
      (hΨ : IsCocontinuousLinear k Ψ)
      {e : Q.functor ⋙ (Functor.whiskeringRight M _ _).obj Φ ≅ Q'.functor}
      {e' : Q'.functor ⋙ (Functor.whiskeringRight M _ _).obj Ψ ≅ Q.functor}
      (he : ∀ (P : E) (a : A) (m : M),
        Φ.map (Q.shift P a m).hom ≫ (e.hom.app ((d.out.obj a).obj P)).app m =
          (e.hom.app P).app ((d.into.obj a).obj m) ≫ (Q'.shift P a m).hom)
      (he' : ∀ (P : E) (a : A) (m : M),
        Ψ.map (Q'.shift P a m).hom ≫ (e'.hom.app ((d.out.obj a).obj P)).app m =
          (e'.hom.app P).app ((d.into.obj a).obj m) ≫ (Q.shift P a m).hom) :
      Nonempty (Φ ⋙ Ψ ≅ 𝟭 _) := by
    refine h.2 (Φ ⋙ Ψ) ((isCocontinuousLinear_iff _).2 (hΦ.comp k hΨ))
      (Functor.isoWhiskerRight e ((Functor.whiskeringRight M _ _).obj Ψ) ≪≫ e') fun P a m => ?_
    change Ψ.map (Φ.map (Q.shift P a m).hom) ≫ Ψ.map ((e.hom.app ((d.out.obj a).obj P)).app m) ≫
        (e'.hom.app ((d.out.obj a).obj P)).app m =
      (Ψ.map ((e.hom.app P).app ((d.into.obj a).obj m)) ≫
        (e'.hom.app P).app ((d.into.obj a).obj m)) ≫ (Q.shift P a m).hom
    rw [← Functor.map_comp_assoc, he, Functor.map_comp_assoc, he', Category.assoc]
  obtain ⟨Φ, hΦ, e, he⟩ := h.1 T' Q'
  obtain ⟨Ψ, hΨ, e', he'⟩ := h'.1 T Q
  have hΦ := (isCocontinuousLinear_iff _).1 hΦ
  have hΨ := (isCocontinuousLinear_iff _).1 hΨ
  obtain ⟨η⟩ := key h hΦ hΨ he he'
  obtain ⟨ε⟩ := key h' hΨ hΦ he' he
  exact ⟨CategoryTheory.Equivalence.mk Φ Ψ η.symm ε, hΦ, ⟨e⟩⟩

namespace Supplements

attribute [local instance] leftActionOfRight

variable {k : Type w} [Field k] {A : Type (w + 1)} [Category.{w} A] [MonoidalCategory A]
  [BraidedCategory A]
  {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N] [MonoidalRightAction A N]
  {T : Type (w + 1)} [Category.{w} T] [Preadditive T] [Linear k T]
  {T' : Type (w + 1)} [Category.{w} T'] [Preadditive T'] [Linear k T']
  {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a} {E : TensorCat.BraidedModuleCategory A N}

/-- **The relative tensor product over the category of the annulus is unique**: two of them differ
by a cocontinuous linear equivalence which takes `m ⊠ n` to `m ⊠ n`. -/
theorem IsAnnulusTensorProduct.exists_equivalence {B : M ⥤ N ⥤ T} {B' : M ⥤ N ⥤ T'}
    (h : IsAnnulusTensorProduct k Γ E B) (h' : IsAnnulusTensorProduct k Γ E B') :
    ∃ Φ : T ≌ T', IsCocontinuousLinear k Φ.functor ∧
      Nonempty (B ⋙ (Functor.whiskeringRight N T T').obj Φ.functor ≅ B') := by
  have := h.2.1
  have := h'.2.1
  obtain ⟨Q, rfl, hQ⟩ := exists_isUniversal_of_isAnnulusTensorProduct h
  obtain ⟨Q', rfl, hQ'⟩ := exists_isUniversal_of_isAnnulusTensorProduct h'
  exact MarkedShift.IsUniversal.exists_equivalence (T := ⟨T⟩) (T' := ⟨T'⟩) hQ hQ'

end Supplements

end
