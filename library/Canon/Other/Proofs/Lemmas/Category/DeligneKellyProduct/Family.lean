import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear.Family
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Extension

/-!
# Families of functors out of a Deligne–Kelly product

A family, over any category of parameters, of functors on pairs cocontinuous in each variable
extends to a family of cocontinuous linear functors on the product. If on every pair the family is
cocontinuous and linear in the parameter, so is the extension on the whole product.
-/

open CategoryTheory Limits

namespace Canon

universe w v v₁ u₁ u₂ u₃ u

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{v} L]
  {box : C × D ⥤ P}

namespace IsDeligneKellyProduct

variable (h : IsDeligneKellyProduct k (Functor.curry.obj box))
include h

/-- Transformations between cocontinuous linear functors which agree on pairs are equal. -/
theorem natTrans_ext_pairs {G G' : P ⥤ L} (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G') {α β : G ⟶ G'}
    (hαβ : ∀ x, α.app (box.obj x) = β.app (box.obj x)) : α = β :=
  h.natTrans_ext hG hG' fun X Y ↦ hαβ (X, Y)

/-- A transformation between cocontinuous linear functors invertible on pairs is invertible. -/
theorem isIso_of_isIso_app_pairs {G G' : P ⥤ L} (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G') (φ : G ⟶ G') (hφ : ∀ x, IsIso (φ.app (box.obj x))) :
    IsIso φ := by
  have : ∀ x, IsIso ((Functor.whiskerLeft box φ).app x) := hφ
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft box φ)
  obtain ⟨η, hη⟩ := h.exists_natIso_pairs hG hG' (asIso (Functor.whiskerLeft box φ))
  rw [show φ = η.hom from h.natTrans_ext_pairs hG hG' fun x ↦ (hη x).symm]
  infer_instance

variable {Z : Type u₃}

/-- A family of functors on pairs extends to the product. -/
theorem exists_family [Category.{v₁} Z] (F : Z ⥤ C × D ⥤ L)
    (hF : ∀ z, IsCocontinuousBilinear k (Functor.curry.obj (F.obj z))) :
    ∃ T : Z ⥤ P ⥤ L, (∀ z, IsCocontinuousLinear k (T.obj z)) ∧
      Nonempty (T ⋙ (Functor.whiskeringLeft (C × D) P L).obj box ≅ F) := by
  choose G hG e using fun z ↦ h.exists_functor_pairs (F.obj z) (hF z)
  let e' := fun z ↦ (e z).some
  choose η hη using fun {z z' : Z} (f : z ⟶ z') ↦ h.exists_natTrans_pairs (hG z) (hG z')
    ((e' z).hom ≫ F.map f ≫ (e' z').inv)
  let T : Z ⥤ P ⥤ L :=
    { obj := G
      map := fun f ↦ η f
      map_id := fun z ↦ h.natTrans_ext_pairs (hG z) (hG z) fun x ↦ by simp [hη]
      map_comp := fun {z _ z''} f g ↦ h.natTrans_ext_pairs (hG z) (hG z'') fun x ↦ by
        simp [hη] }
  exact ⟨T, hG, ⟨NatIso.ofComponents e' fun f ↦ by
    ext x
    simp [T, hη]⟩⟩

/-- A family of cocontinuous linear functors which is cocontinuous and linear in the parameter on
every pair is so at every object of the product. -/
theorem isCocontinuousLinear_flip [Category.{v} Z] [Preadditive Z] [Linear k Z]
    {T : Z ⥤ P ⥤ L} (hT : ∀ z, IsCocontinuousLinear k (T.obj z))
    (hpair : ∀ x, IsCocontinuousLinear k (T.flip.obj (box.obj x))) (p : P) :
    IsCocontinuousLinear k (T.flip.obj p) :=
  haveI : HasColimitsOfSize.{v, v} L := by
    obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} L
    infer_instance
  isCocontinuousLinear_flip_obj hT (fun hG hG' _ _ hαβ ↦ h.natTrans_ext_pairs hG hG' hαβ)
    (fun hG hG' φ hφ ↦ h.isIso_of_isIso_app_pairs hG hG' φ hφ) hpair p

end IsDeligneKellyProduct

end Canon
