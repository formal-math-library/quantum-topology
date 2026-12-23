import Canon.Lemmas.MainEquivalence.Deformations.ObstructionBaseChange

/-!
# Classes of deformations

Let `I ⊣ S` be the inverse and direct image along a closed immersion whose structure sheaf is the
cofibre of a map to the unit, with connecting map `S 1 ⟶ S L`, and let `R` be a functor to the
sheaves on the ambient space whose composition with `I` is full and essentially surjective: the
constant deformations.  The class of a sheaf `M` is the map `I M ⟶ I M ⊗ L` that gives the
obstructions to lifting the maps from `M` to the constant deformations.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsDeformationClass`: the class of a deformation.
* `SatakeTheory.MainEquivalence.exists_isDeformationClass`,
  `SatakeTheory.MainEquivalence.IsDeformationClass.naturality`: classes exist and are natural.
* `SatakeTheory.MainEquivalence.IsDeformationClass.tensor`: the Leibniz rule.
* `SatakeTheory.MainEquivalence.IsDeformationClass.baseChange`: inverse images.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal LanglandsSpectral.RankOne

namespace SatakeTheory.MainEquivalence

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type*} [Category* A] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [HasShift D ℤ]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {I : D ⥤ C} {S : C ⥤ D}

section

variable [I.Monoidal] {adj : I ⊣ S} (T : UnitTriangle adj) (R : A ⥤ D)

/-- The **class of the deformation** `M` of `I M`, compared with the constant deformations. -/
def IsDeformationClass {M : D} (x : I.obj M ⟶ I.obj M ⊗ T.degree) : Prop :=
  ∀ (a : A) (f : I.obj M ⟶ I.obj (R.obj a)), IsObstruction T f (x ≫ f ▷ T.degree)

variable {T R}

/-- The class is known from one isomorphism to a constant deformation. -/
theorem isDeformationClass_of_iso [(R ⋙ I).Full] {M : D} {x : I.obj M ⟶ I.obj M ⊗ T.degree} {a : A}
    (f : I.obj M ≅ I.obj (R.obj a)) (h : IsObstruction T f.hom (x ≫ f.hom ▷ T.degree)) :
    IsDeformationClass T R x := by
  intro b g
  obtain ⟨m, hm⟩ := (R ⋙ I).map_surjective (f.inv ≫ g)
  have h' := h.comp_right (R.map m)
  have e : I.map (R.map m) = f.inv ≫ g := hm
  rw [e, Iso.hom_inv_id_assoc, assoc, ← comp_whiskerRight, Iso.hom_inv_id_assoc] at h'
  exact h'

variable [(R ⋙ I).EssSurj]

/-- Each deformation has a class. -/
theorem exists_isDeformationClass [(R ⋙ I).Full]
    [∀ a, IsIso (adj.projectionMap (R.obj a) (𝟙_ C))] (M : D) :
    ∃ x, IsDeformationClass T R (M := M) x := by
  let f : I.obj M ≅ I.obj (R.obj ((R ⋙ I).objPreimage (I.obj M))) :=
    ((R ⋙ I).objObjPreimageIso (I.obj M)).symm
  obtain ⟨x, hx⟩ := exists_isObstruction T f.hom
  refine ⟨x ≫ f.inv ▷ T.degree, isDeformationClass_of_iso f ?_⟩
  rwa [assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, comp_id]

/-- The classes of deformations are natural. -/
theorem IsDeformationClass.naturality [∀ a, IsIso (adj.projectionMap (R.obj a) (𝟙_ C))] {M N : D}
    {x : I.obj M ⟶ I.obj M ⊗ T.degree} {y : I.obj N ⟶ I.obj N ⊗ T.degree}
    (hx : IsDeformationClass T R x) (hy : IsDeformationClass T R y) (g : M ⟶ N) :
    x ≫ I.map g ▷ T.degree = I.map g ≫ y := by
  let f : I.obj N ≅ I.obj (R.obj ((R ⋙ I).objPreimage (I.obj N))) :=
    ((R ⋙ I).objObjPreimageIso (I.obj N)).symm
  have h := (hx _ (I.map g ≫ f.hom)).unique ((hy _ f.hom).comp_left g)
  rw [comp_whiskerRight] at h
  rw [← cancel_mono (f.hom ▷ T.degree), assoc, assoc, h]

/-- Classes of deformations change base. -/
theorem IsDeformationClass.baseChange {A' : Type*} [Category* A'] {C' : Type u₃} [Category.{v₃} C']
    [MonoidalCategory C'] {D' : Type u₄} [Category.{v₄} D'] [MonoidalCategory D'] [Preadditive D']
    [HasShift D' ℤ] [HasZeroObject D'] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
    {I' : D' ⥤ C'} [I'.Monoidal] {S' : C' ⥤ D'} {adj' : I' ⊣ S'} {T' : UnitTriangle adj'}
    {R' : A' ⥤ D'} {F : D ⥤ D'} [F.Monoidal] {G : C ⥤ C'} [G.Monoidal] (c : F ⋙ I' ≅ I ⋙ G)
    [NatTrans.IsMonoidal c.hom] {l : G.obj T.degree ⟶ T'.degree} [(R' ⋙ I').Full]
    (hT : T.IsBaseChange T' c l) (hR : ∀ a, ∃ a', Nonempty (F.obj (R.obj a) ≅ R'.obj a')) {M : D}
    {x : I.obj M ⟶ I.obj M ⊗ T.degree} (hx : IsDeformationClass T R x) :
    IsDeformationClass T' R' (M := F.obj M)
      (c.hom.app M ≫ G.map x ≫ δ G _ _ ≫ (c.inv.app M ⊗ₘ l)) := by
  let f : I.obj M ≅ I.obj (R.obj ((R ⋙ I).objPreimage (I.obj M))) :=
    ((R ⋙ I).objObjPreimageIso (I.obj M)).symm
  obtain ⟨a', ⟨e⟩⟩ := hR ((R ⋙ I).objPreimage (I.obj M))
  have h := ((hx _ f.hom).baseChange c hT).comp_right e.hom
  refine isDeformationClass_of_iso (c.app M ≪≫ G.mapIso f ≪≫ (c.app _).symm ≪≫ I'.mapIso e) ?_
  convert h using 1
  · simp
  · have hn : G.map (f.hom ▷ T.degree) ≫ δ G _ _ = δ G _ _ ≫ G.map f.hom ▷ G.obj T.degree :=
      (δ_natural_left G f.hom T.degree).symm
    have hc : (c.app M ≪≫ G.mapIso f ≪≫ (c.app _).symm ≪≫ I'.mapIso e).hom =
      c.hom.app M ≫ G.map f.hom ≫ c.inv.app _ ≫ I'.map e.hom := rfl
    rw [hc, G.map_comp]
    simp only [assoc]
    rw [reassoc_of% hn, ← tensorHom_id, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Iso.inv_hom_id_app_assoc, comp_id,
      id_comp]

end

variable {R : A ⥤ D} [S.LaxMonoidal] {adj : I ⊣ S} [Preadditive C] [I.Additive]
  [MonoidalPreadditive D] [(R ⋙ I).Full]

/-- Constant deformations have the class zero. -/
theorem isDeformationClass_zero [MonoidalPreadditive C] [I.Monoidal] [adj.IsMonoidal]
    {T : UnitTriangle adj} (a : A) : IsDeformationClass T R (M := R.obj a) 0 := by
  intro b f
  obtain ⟨m, rfl⟩ := (R ⋙ I).map_surjective f
  rw [zero_comp]
  exact isObstruction_map (R.map m)

/-- **The Leibniz rule.**  The class of a tensor product of deformations. -/
theorem IsDeformationClass.tensor [BraidedCategory C] [BraidedCategory D] [I.Braided]
    [adj.IsMonoidal] [MonoidalCategory A] [R.Monoidal] [(R ⋙ I).EssSurj] {T : UnitTriangle adj}
    (hT : T.IsDerivation) {M N : D} {x : I.obj M ⟶ I.obj M ⊗ T.degree}
    {y : I.obj N ⟶ I.obj N ⊗ T.degree} (hx : IsDeformationClass T R x)
    (hy : IsDeformationClass T R y) :
    IsDeformationClass T R (δ I M N ≫ leibniz (𝟙 _) x (𝟙 _) y ≫ μ I M N ▷ T.degree) := by
  let f : I.obj M ≅ I.obj (R.obj ((R ⋙ I).objPreimage (I.obj M))) :=
    ((R ⋙ I).objObjPreimageIso (I.obj M)).symm
  let g : I.obj N ≅ I.obj (R.obj ((R ⋙ I).objPreimage (I.obj N))) :=
    ((R ⋙ I).objObjPreimageIso (I.obj N)).symm
  have h := ((hx _ f.hom).tensor hT (hy _ g.hom)).comp_right (μ R _ _)
  refine isDeformationClass_of_iso ((Functor.Monoidal.μIso I M N).symm ≪≫ tensorIso f g ≪≫
    Functor.Monoidal.μIso I _ _ ≪≫ I.mapIso (Functor.Monoidal.μIso R _ _)) ?_
  have h₁ := leibniz_comp_tensorHom (𝟙 (I.obj M)) x (𝟙 (I.obj N)) y f.hom g.hom
  rw [id_comp, id_comp] at h₁
  rw [← h₁] at h
  convert h using 1
  · simp
  · simp [← comp_whiskerRight]

end SatakeTheory.MainEquivalence
