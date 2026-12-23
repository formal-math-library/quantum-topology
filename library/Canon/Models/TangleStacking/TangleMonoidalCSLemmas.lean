import Canon.Models.TangleStacking.TangleMonoidalCS

open CategoryTheory MonoidalCategory

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The morphism of a tangle: its class under isotopy with compact support, from its bottom word
to its top word. -/
def toTangHomCS (T : RibbonTangle Lab) : @Quiver.Hom (TangObjCS Lab) _ T.source T.target :=
  TangHomCS.mk ⟨T, rfl, rfl⟩

/-- Every morphism is, read through `eqToHom` along the ends, the morphism of a tangle. -/
theorem toTangHomCS_exists {x y : TangObjCS Lab} (f : x ⟶ y) :
    ∃ (T : RibbonTangle Lab) (hx : T.source = x) (hy : T.target = y),
      toTangHomCS T = eqToHom (C := TangObjCS Lab) hx ≫ f ≫
        eqToHom (C := TangObjCS Lab) hy.symm := by
  obtain ⟨T, rfl⟩ := TangHomCS.exists_mk f
  exact ⟨T.1, T.2.1, T.2.2, (TangHomCS.eqToHom_comp_mk_comp_eqToHom T.2.1 T.2.2.symm T).symm⟩

/-- Two tangles with the same ends have the same morphism, read through `eqToHom`, exactly when
they are isotopic through an isotopy with compact support. -/
theorem toTangHomCS_eq_iff (T T' : RibbonTangle Lab) (hx : T.source = T'.source)
    (hy : T.target = T'.target) :
    toTangHomCS T = eqToHom (C := TangObjCS Lab) hx ≫ toTangHomCS T' ≫
      eqToHom (C := TangObjCS Lab) hy.symm ↔ IsotopicCS T T' := by
  have e : eqToHom (C := TangObjCS Lab) hx ≫ toTangHomCS T' ≫
      eqToHom (C := TangObjCS Lab) hy.symm = TangHomCS.mk ⟨T', hx.symm, hy.symm⟩ :=
    TangHomCS.eqToHom_comp_mk_comp_eqToHom hx hy.symm ⟨T', rfl, rfl⟩
  rw [e]
  exact TangHomCS.mk_eq_mk_iff _ _

/-- The morphism of a stacking is the composite of the morphisms of its two factors, read
through `eqToHom` along the equalities of their ends. -/
theorem toTangHomCS_stacking (T₁ T₂ T : RibbonTangle Lab) (h₁ : T.source = T₁.source)
    (h₂ : T₁.target = T₂.source) (h₃ : T₂.target = T.target) (h : T₁.IsStacking T₂ T) :
    toTangHomCS T = eqToHom (C := TangObjCS Lab) h₁ ≫ toTangHomCS T₁ ≫
      eqToHom (C := TangObjCS Lab) h₂ ≫ toTangHomCS T₂ ≫ eqToHom (C := TangObjCS Lab) h₃ := by
  have e₂ : eqToHom (C := TangObjCS Lab) h₂ ≫ toTangHomCS T₂ ≫
      eqToHom (C := TangObjCS Lab) h₃ = TangHomCS.mk ⟨T₂, h₂.symm, h₃⟩ :=
    TangHomCS.eqToHom_comp_mk_comp_eqToHom h₂ h₃ ⟨T₂, rfl, rfl⟩
  rw [e₂]
  exact ((congrArg (eqToHom (C := TangObjCS Lab) h₁ ≫ ·)
    (TangHomCS.mk_comp ⟨T₁, rfl, rfl⟩ ⟨T₂, h₂.symm, h₃⟩ ⟨T, h₁, rfl⟩ h)).trans
    (TangHomCS.eqToHom_comp_mk h₁ ⟨T, h₁, rfl⟩)).symm

/-- The morphism of a juxtaposition is the tensor product of the morphisms of its two factors,
read through `eqToHom` along the equalities of the ends (the tensor product of two words is
their concatenation). -/
theorem toTangHomCS_juxtaposition (T₁ T₂ T : RibbonTangle Lab)
    (h₁ : T.source = tensorObjCS T₁.source T₂.source)
    (h₂ : tensorObjCS T₁.target T₂.target = T.target) (h : T₁.IsJuxtaposition T₂ T) :
    toTangHomCS T = eqToHom (C := TangObjCS Lab) h₁ ≫ (toTangHomCS T₁ ⊗ₘ toTangHomCS T₂) ≫
      eqToHom (C := TangObjCS Lab) h₂ := by
  have e : (toTangHomCS T₁ ⊗ₘ toTangHomCS T₂) = TangHomCS.mk ⟨T, h₁, h₂.symm⟩ :=
    tensorHomCS_mk_of_isJuxtaposition ⟨T₁, rfl, rfl⟩ ⟨T₂, rfl, rfl⟩ ⟨T, h₁, h₂.symm⟩ h
  rw [e]
  exact (TangHomCS.eqToHom_comp_mk_comp_eqToHom h₁ h₂ ⟨T, h₁, h₂.symm⟩).symm

end TangleStacking

end
