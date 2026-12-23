import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Natural isomorphisms on full subcategories of derived categories

A natural isomorphism of functors on a full subcategory of a derived category can be given on
complexes.

## Main results

* `DerivedCategory.nonempty_ι_comp_iso`
-/

noncomputable section

universe w v u

open CategoryTheory Limits

/-- Functors on a full subcategory of the derived category are isomorphic if they are on complexes.
-/
theorem DerivedCategory.nonempty_ι_comp_iso {C : Type u} [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{w} C] {E : Type*} [Category* E] {P : ObjectProperty (DerivedCategory C)}
    [P.IsClosedUnderIsomorphisms] {G G' : DerivedCategory C ⥤ E}
    (τ : (P.inverseImage Q).ι ⋙ Q ⋙ G ≅ (P.inverseImage Q).ι ⋙ Q ⋙ G') :
    Nonempty (P.ι ⋙ G ≅ P.ι ⋙ G') := by
  let t (K : CochainComplex C ℤ) (hK : P (Q.obj K)) : G.obj (Q.obj K) ≅ G'.obj (Q.obj K) :=
    τ.app ⟨K, hK⟩
  have ht {K L : CochainComplex C ℤ} (f : K ⟶ L) (hK hL) :
      G.map (Q.map f) ≫ (t L hL).hom = (t K hK).hom ≫ G'.map (Q.map f) :=
    τ.hom.naturality (X := ⟨K, hK⟩) (Y := ⟨L, hL⟩) ⟨f⟩
  have ht' {K L : CochainComplex C ℤ} (f : Q.obj K ⟶ Q.obj L) (hK hL) :
      G.map f ≫ (t L hL).hom = (t K hK).hom ≫ G'.map f := by
    obtain ⟨K', s, _, g, rfl⟩ := right_fac f
    have hK' : P (Q.obj K') := P.prop_of_iso (asIso (Q.map s)).symm hK
    rw [← cancel_epi (G.map (Q.map s)), ← Category.assoc, ← G.map_comp, IsIso.hom_inv_id_assoc,
      ht g hK' hL, ← Category.assoc (G.map (Q.map s)), ht s hK' hK, Category.assoc, ← G'.map_comp,
      IsIso.hom_inv_id_assoc]
  let i (M : P.FullSubcategory) : Q.obj (Q.objPreimage M.obj) ≅ M.obj := Q.objObjPreimageIso M.obj
  have hi (M : P.FullSubcategory) : P (Q.obj (Q.objPreimage M.obj)) := P.prop_of_iso (i M).symm M.2
  refine ⟨NatIso.ofComponents
    (fun M => G.mapIso (i M).symm ≪≫ t _ (hi M) ≪≫ G'.mapIso (i M)) fun {M N} f => ?_⟩
  have h := ht' ((i M).hom ≫ f.hom ≫ (i N).inv) (hi M) (hi N) =≫ G'.map (i N).hom
  simpa [← Functor.map_comp_assoc, ← Functor.map_comp, ← cancel_epi (G.map (i M).hom)] using h

end
