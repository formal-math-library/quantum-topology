/-
Functors isomorphic to a Deligne product.
-/
import Canon.TensorCat.Deligne

/-!
# Functors isomorphic to a Deligne product

A functor isomorphic to one that exhibits a Deligne product exhibits one.
-/

open CategoryTheory CategoryTheory.Limits

universe w v₁ u₁ u₂ u₃

namespace TensorCat

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₁} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v₁} E] [Preadditive E] [Linear k E] {T T' : C × D ⥤ E}

/-- A functor isomorphic to one exhibiting a Deligne product exhibits one. -/
theorem IsDeligneProduct.of_natIso (h : IsDeligneProduct k T) (e : T ≅ T') :
    IsDeligneProduct k T' := by
  have := h.hasFiniteBiproducts
  refine ⟨this, fun X X' Y Y' => ?_, fun Z => ?_⟩
  · obtain ⟨u, hu⟩ := h.exists_homEquiv X X' Y Y'
    refine ⟨u.trans (Linear.homCongr k (e.app (X, Y)) (e.app (X', Y'))), fun f g => ?_⟩
    rw [LinearEquiv.trans_apply, hu, Linear.homCongr_apply, Category.assoc]
    change e.inv.app (X, Y) ≫ T.map (Prod.mkHom f g) ≫ e.hom.app (X', Y') = _
    rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
  · obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨i⟩⟩ := h.exists_biproduct Z
    refine ⟨n, X, Y, biproduct.bicone _, ⟨biproduct.isBilimit _⟩, ⟨?_ ≪≫ i⟩⟩
    exact (biproduct.mapIso fun a => (e.app (X a, Y a)).symm) ≪≫
      (biproduct.uniqueUpToIso _ hb).symm

end TensorCat
