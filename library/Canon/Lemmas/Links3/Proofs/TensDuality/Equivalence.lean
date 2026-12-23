import Canon.BraidedDualizability.TensExistence.Proofs.Tens.CoreRestrict
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.LabelData
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.RestrictIso

/-!
# Equivalent tensor categories have isomorphic labels

* `Published3.Links.TensDuals.nonempty_iso_obj`: the statement.
-/

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability BraidedDualizability.TensBridge

namespace Published3.Links.TensDuals

universe w v u

variable {k : Type u} [Field k] {H : Type w} [Category.{v} H] [MonoidalCategory H]
  (L : LabelData k H)

/-- Two tensor categories with a monoidal equivalence have isomorphic labels. -/
theorem nonempty_iso_obj {A B : TensCat k} (e : A.carrier ≌ B.carrier) [e.functor.Monoidal]
    (h : IsCocontinuousLinear k e.functor) : Nonempty (L.obj A ≅ L.obj B) := by
  have := h.1
  have := h.2.1
  have h' : IsCocontinuousLinear k e.inverse :=
    ⟨e.inverse_additive, e.inverseLinear k, inferInstance⟩
  let := e.inverseMonoidal
  have hm : e.IsMonoidal :=
    let _ := e.toAdjunction.rightAdjointLaxMonoidal
    (inferInstance : e.toAdjunction.IsMonoidal)
  have : NatTrans.IsMonoidal e.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.unit)
  have : NatTrans.IsMonoidal e.unitIso.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.unitIso.inv)
  have : NatTrans.IsMonoidal e.counitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.counit)
  have key {A B : TensCat k} {F : A.carrier ⥤ B.carrier} {G : B.carrier ⥤ A.carrier} [F.Monoidal]
      [G.Monoidal] (hF : IsCocontinuousLinear k F) (hG : IsCocontinuousLinear k G)
      (φ : F ⋙ G ≅ 𝟭 A.carrier) [NatTrans.IsMonoidal φ.hom] :
      L.hom (restrictLeft F hF (BimodCatB.regular B)) ≫
        L.hom (restrictLeft G hG (BimodCatB.regular A)) = 𝟙 _ := by
    obtain ⟨c⟩ := nonempty_composite_restrictLeft_regular (F := F) (hF := hF)
      (restrictLeft G hG (BimodCatB.regular A))
    rw [← L.hom_composite c, ← (L.hom_eq_iff _ _).2
      (nonempty_equivalence_restrictLeft_restrictLeft (hGF := hF.comp k hG)),
      (L.hom_eq_iff _ _).2 (nonempty_equivalence_restrictLeft (hF' := isCocontinuousLinear_id k) φ
        ⟨Bicategory.Equivalence.id _⟩),
      (L.hom_eq_iff _ _).2 nonempty_equivalence_restrictLeft_id, L.hom_regular]
  exact ⟨⟨_, _, key h h' e.unitIso.symm, key h' h e.counitIso⟩⟩

end Published3.Links.TensDuals
