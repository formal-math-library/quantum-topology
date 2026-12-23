import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Braiding
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Inclusion
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Ribbon
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Image

/-!
# The centralizer of the fermion in the extension by the odd objects

The braiding of the extension squares to the ambient double braiding when a factor comes from
`B`. So the fermion has monodromy `-1` with the odd objects, the objects centralizing the image of
the Müger centre of `B` are those coming from `B`, and the only transparent simple object is the
unit.
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RigidCategory B]

namespace OddAmbient

variable {A : OddAmbient B}

/-- An object coming from `B` centralizes the image of a transparent object. -/
theorem centralizes_of_muegerCentre {b : B} (hb : muegerCentre B b) {X : A.carrier}
    (hX : A.even.prop X) : Centralizes X (A.incl.obj b) := by
  obtain ⟨c, ⟨e⟩⟩ := (A.even_prop_iff X).1 hX
  exact .of_iso_left e ((muegerCentre_iff.1 hb c).symm.map A.incl)

omit [RigidCategory B] in
/-- An odd object centralizing the fermion is zero. -/
theorem IsOdd.id_eq_zero_of_centralizes {X : A.carrier} (hX : A.IsOdd X)
    (h : Centralizes X (A.incl.obj A.fermion)) : 𝟙 X = 0 := by
  have h1 : 𝟙 (X ⊗ A.incl.obj A.fermion) = 0 := by
    have h2 := hX.monodromy.symm.trans h
    have : (2 : ℂ) • 𝟙 (X ⊗ A.incl.obj A.fermion) = 0 := by
      rw [two_smul]; nth_rw 1 [← h2]; exact neg_add_cancel _
    simpa using this
  let g := A.incl.obj A.fermion
  let a : X ≅ (X ⊗ g) ⊗ g := (ρ_ X).symm ≪≫
    whiskerLeftIso X (Functor.Monoidal.εIso A.incl ≪≫
      A.incl.mapIso A.isFermion_fermion.tensor_self.some.symm ≪≫
      (Functor.Monoidal.μIso A.incl _ _).symm) ≪≫ (α_ X g g).symm
  rw [← cancel_mono a.hom, ← cancel_epi a.inv]
  simp only [Category.id_comp, Iso.inv_hom_id, zero_comp, comp_zero]
  rw [← id_whiskerRight, h1, MonoidalPreadditive.zero_whiskerRight]

/-- An object of the extension comes from `B` exactly if it centralizes the fermion. -/
theorem even_iff_centralizes_fermion {X : A.carrier} (hX : A.inExtension X) :
    A.even.prop X ↔ Centralizes X (A.incl.obj A.fermion) := by
  refine ⟨centralizes_of_muegerCentre A.muegerCentre_fermion, fun h => ?_⟩
  obtain ⟨O, i, p, hO, hip, hpi⟩ := inExtension_iff.1 hX
  have hret : centralizer (fun Y => Y = A.incl.obj A.fermion) O :=
    (centralizer fun Y => Y = A.incl.obj A.fermion).prop_of_retract ⟨i, p, hip⟩
      fun _ hY => hY ▸ h
  have hO0 : 𝟙 O = 0 := hO.id_eq_zero_of_centralizes (hret _ rfl)
  have hodd : A.oddProj X = 0 := by
    rw [← hpi, ← Category.id_comp i, hO0, zero_comp, comp_zero]
  exact A.even.prop.prop_of_retract ⟨A.even.partπ X, A.even.partι X,
    (sub_eq_zero.1 hodd).symm⟩ (A.even.part_prop X)

/-- An object of the extension comes from `B` exactly if it centralizes the image of the Müger
centre of `B`. -/
theorem even_iff_forall_centralizes {X : A.carrier} (hX : A.inExtension X) :
    A.even.prop X ↔ ∀ b, muegerCentre B b → Centralizes X (A.incl.obj b) :=
  ⟨fun h _ hb => centralizes_of_muegerCentre hb h,
    fun h => (even_iff_centralizes_fermion hX).2 (h _ A.muegerCentre_fermion)⟩

omit [RigidCategory B] in
/-- An object of `B` is simple when its image is. -/
theorem simple_of_simple_incl (A : OddAmbient B) (b : B) [Simple (A.incl.obj b)] : Simple b where
  mono_isIso_iff_nonzero {y} f _ := by
    refine ⟨fun _ h0 => id_nonzero (A.incl.obj b) ?_, fun hne => ?_⟩
    · rw [← A.incl.map_id, ← IsIso.inv_hom_id f, A.incl.map_comp]
      simp [h0]
    · have : Epi (A.incl.map f) :=
        epi_of_nonzero_to_simple fun h => hne (A.incl.map_injective (by rw [h, A.incl.map_zero]))
      obtain ⟨r, hr⟩ := exists_retract_of_epi (A.incl.map f)
      obtain ⟨t, ht⟩ := A.incl.map_surjective r.i
      have : IsSplitEpi f := ⟨⟨⟨t, A.incl.map_injective (by
        rw [A.incl.map_comp, ht, ← hr, r.retract, A.incl.map_id])⟩⟩⟩
      exact isIso_of_mono_of_isSplitEpi f

namespace Coefficients

variable (K : A.Coefficients)

/-- Where the product is the ambient one and the braiding is not deformed, centralizing in the
extension is centralizing. -/
theorem braidHom_comp_braidHom_eq_id_iff_of_eq_id {X Y : A.carrier}
    (hP : A.prodProj X Y = 𝟙 _) (hS : A.oddScale₂ (K.phase * K.phase) X Y = 𝟙 _) :
    K.braidHom X Y ≫ K.braidHom Y X = 𝟙 _ ↔ Centralizes X Y := by
  have h1 : A.prodπ X Y ≫ A.prodι X Y = 𝟙 _ := by rw [A.prodπ_ι, hP]
  have h2 := K.braidHom_braidHom_prodι X Y
  rw [hS, Category.id_comp] at h2
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [reassoc_of% e] at h2
    have := congrArg (A.prodπ X Y ≫ ·) h2
    simp only [reassoc_of% h1, h1] at this
    exact this.symm
  · rw [← Category.comp_id (K.braidHom Y X), ← A.prodι_π, reassoc_of% h2,
      reassoc_of% (show (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ from e)]

/-- When the left factor comes from `B`, centralizing in the extension is centralizing. -/
theorem braidHom_comp_braidHom_eq_id_iff_left {X Y : A.carrier} (hX : A.even.prop X) :
    K.braidHom X Y ≫ K.braidHom Y X = 𝟙 _ ↔ Centralizes X Y :=
  K.braidHom_comp_braidHom_eq_id_iff_of_eq_id (A.prodProj_of_even_left hX Y)
    (A.oddScale₂_of_even_left _ hX Y)

/-- When the right factor comes from `B`, centralizing in the extension is centralizing. -/
theorem braidHom_comp_braidHom_eq_id_iff {X Y : A.carrier} (hY : A.even.prop Y) :
    K.braidHom X Y ≫ K.braidHom Y X = 𝟙 _ ↔ Centralizes X Y :=
  K.braidHom_comp_braidHom_eq_id_iff_of_eq_id (A.prodProj_of_even_right X hY)
    (A.oddScale₂_of_even_right _ X hY)

/-- An object of the extension whose double braiding with the fermion is trivial comes from
`B`. -/
theorem even_of_braidHom_comp_braidHom_fermion {X : A.carrier} (hX : A.inExtension X)
    (h : K.braidHom X (A.incl.obj A.fermion) ≫ K.braidHom (A.incl.obj A.fermion) X = 𝟙 _) :
    A.even.prop X :=
  (even_iff_centralizes_fermion hX).2
    ((K.braidHom_comp_braidHom_eq_id_iff (A.even_prop_obj _)).1 h)

/-- The unit is the only simple object of the extension with trivial double braidings. -/
theorem nonempty_iso_unit_of_braidHom_comp_braidHom_eq_id {S : A.carrier} [Simple S]
    (hS : A.inExtension S)
    (h : ∀ Y, A.IsHomogeneous Y → K.braidHom S Y ≫ K.braidHom Y S = 𝟙 _) :
    Nonempty (S ≅ 𝟙_ A.carrier) := by
  have hSe := K.even_of_braidHom_comp_braidHom_fermion hS (h _ (.inl (A.even_prop_obj _)))
  obtain ⟨b, ⟨e⟩⟩ := (A.even_prop_iff S).1 hSe
  have : Simple (A.incl.obj b) := Simple.of_iso e
  have hc : ∀ Y, A.IsHomogeneous Y → Centralizes (A.incl.obj b) Y := fun Y hY =>
    .of_iso_left e.symm ((K.braidHom_comp_braidHom_eq_id_iff_left hSe).1 (h Y hY))
  have hb : muegerCentre B b :=
    muegerCentre_iff.2 fun c => (hc _ (.inl (A.even_prop_obj c))).of_map
  rcases A.eq_or_of_muegerCentre b (A.simple_of_simple_incl b) hb with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
  · exact ⟨e.symm ≪≫ A.incl.mapIso i ≪≫ (Functor.Monoidal.εIso A.incl).symm⟩
  · have hf : Centralizes A.odd (A.incl.obj A.fermion) :=
      (Centralizes.of_iso_left (A.incl.mapIso i) (hc _ (.inr isOdd_odd))).symm
    exact absurd (isOdd_odd.id_eq_zero_of_centralizes hf) (id_nonzero A.odd)

/-- A simple object of the extension is simple in the ambient category. -/
theorem simple_obj (X : K.Extension) [Simple X] : Simple X.obj where
  mono_isIso_iff_nonzero {Y} f _ := by
    let Y' : K.Extension := K.ofObj Y (A.inExtension.prop_of_mono f X.property)
    let f' : Y' ⟶ X := homMk K f
    have : Mono f' := ⟨fun g g' e => K.hom_ext (by
      rw [← cancel_mono f]; exact congrArg (·.hom) e)⟩
    have hiff := Simple.mono_isIso_iff_nonzero f'
    refine ⟨fun _ h0 => hiff.1 ⟨⟨homMk K (inv f),
      K.hom_ext (IsIso.hom_inv_id f), K.hom_ext (IsIso.inv_hom_id f)⟩⟩ (K.hom_ext h0),
      fun hne => ?_⟩
    have : IsIso f' := hiff.2 fun h0 => hne (congrArg (·.hom) h0)
    exact ⟨⟨(inv f').hom, congrArg (·.hom) (IsIso.hom_inv_id f'),
      congrArg (·.hom) (IsIso.inv_hom_id f')⟩⟩

/-- A simple object of the extension comes from `B` or is odd. -/
theorem prop_obj_or_isOdd (X : K.Extension) [Simple X] :
    A.even.prop X.obj ∨ A.IsOdd X.obj :=
  have := K.simple_obj X
  X.property X.obj (𝟙 _) (id_nonzero _)

/-- An object of the extension is in the image of `B` exactly if it comes from `B`. -/
theorem inclExtension_essImage_iff (X : K.Extension) :
    K.inclExtension.essImage X ↔ A.even.prop X.obj := by
  rw [A.even_prop_iff]
  exact ⟨fun ⟨b, ⟨e⟩⟩ => ⟨b, ⟨A.inExtension.ι.mapIso e⟩⟩,
    fun ⟨b, ⟨e⟩⟩ => ⟨b, ⟨InducedCategory.isoMk e⟩⟩⟩

/-- Centralizing in the extension, in terms of the deformed braiding. -/
theorem centralizes_iff (X Y : K.Extension) :
    Centralizes X Y ↔ K.braidHom X.obj Y.obj ≫ K.braidHom Y.obj X.obj = 𝟙 _ := by
  refine ⟨fun h => ?_, fun h => K.hom_ext ?_⟩
  · have := congrArg (·.hom) h
    simpa using this
  · simpa using h

/-- The objects centralizing the image of the Müger centre of `B` are those coming from `B`. -/
theorem centralizer_inclExtension :
    centralizer ((muegerCentre B).map K.inclExtension) = K.inclExtension.essImage := by
  ext X
  rw [K.inclExtension_essImage_iff, even_iff_forall_centralizes X.property]
  refine ⟨fun h b hb' => ?_, fun h Y ⟨b, hb', ⟨e⟩⟩ => ?_⟩
  · exact (K.braidHom_comp_braidHom_eq_id_iff (A.even_prop_obj b)).1
      ((K.centralizes_iff X _).1 (h _ ⟨b, hb', ⟨Iso.refl _⟩⟩))
  · exact .of_iso_right e ((K.centralizes_iff X _).2
      ((K.braidHom_comp_braidHom_eq_id_iff (A.even_prop_obj b)).2 (h b hb')))

/-- The only transparent simple object of the extension is the unit. -/
theorem not_muegerCentre (X : K.Extension) (hX : Simple X)
    (h : ¬ Nonempty (X ≅ 𝟙_ K.Extension)) : ¬ muegerCentre K.Extension X := fun hm => by
  have := K.simple_obj X
  obtain ⟨e⟩ := K.nonempty_iso_unit_of_braidHom_comp_braidHom_eq_id X.property fun Y hY =>
    (K.centralizes_iff X (K.ofObj Y (hY.elim inExtension_of_even IsOdd.inExtension))).1
      (muegerCentre_iff.1 hm _)
  exact h ⟨InducedCategory.isoMk e⟩

end Coefficients

end OddAmbient

end Canon

end
