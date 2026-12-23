import Canon.Other.Proofs.Lemmas.Category.GeneratorExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.LevelHom
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CopowerExchange

/-!
# Icons over the empty colour

When the unit of a level diagram generates the categories of its empty colour freely, an icon
between two morphisms is prescribed there: it is the comparison of their comparisons of units.
That icon exists, and it commutes with the comparisons of products with an empty colour for every
choice of components at the other colour.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe w v u

/-- The morphisms out of a generator span every object. -/
theorem isSpanningFamily_of_generator {C : Type u} [Category.{v} C] [Preadditive C] {U X : C}
    (h : ∃ (r : ℕ) (ι : Fin r → (U ⟶ X)) (π : Fin r → (X ⟶ U)), ∑ s, π s ≫ ι s = 𝟙 X) :
    IsSpanningFamily fun u : U ⟶ X ↦ u := by
  obtain ⟨r, ι, π, e⟩ := h
  exact ⟨r, ι, π, e⟩

/-- An additive functor preserves spanning families. -/
theorem IsSpanningFamily.map {C D : Type u} [Category.{v} C] [Category.{v} D] [Preadditive C]
    [Preadditive D] {I : Type*} {X Z : C} {j : I → (X ⟶ Z)} (hj : IsSpanningFamily j)
    (G : C ⥤ D) [G.Additive] : IsSpanningFamily fun i ↦ G.map (j i) := by
  obtain ⟨n, i, p, hp⟩ := hj
  refine ⟨n, i, fun s ↦ G.map (p s), ?_⟩
  simp only [← Functor.map_comp, ← G.map_sum, hp, CategoryTheory.Functor.map_id]

variable {k : Type w} [Field k] {m : ℕ} {P : Type} [Preorder P] {L L' : LevelData k m P}

/-- The cell of a unit collage generates each of its categories. -/
theorem LevelData.IsUnitCollage.generates (hL : L.IsUnitCollage) {S : Fin m → Bool}
    (hS : IsColourEmpty S) {i j : P} (h : i ≤ j) (X : (L.collage S).Cell i j h) :
    ∃ (n : ℕ) (p : Fin n → (X ⟶ (L.one hS).cell i j h))
      (s : Fin n → ((L.one hS).cell i j h ⟶ X)), ∑ t, p t ≫ s t = 𝟙 X := by
  obtain ⟨r, ι, π, e⟩ := (hL hS i j h).2 X
  exact ⟨r, π, ι, e⟩

/-- The cell of a unit collage has scalar endomorphisms only. -/
theorem LevelData.IsUnitCollage.exists_smul_id (hL : L.IsUnitCollage) {S : Fin m → Bool}
    (hS : IsColourEmpty S) {i j : P} (h : i ≤ j)
    (c : (L.one hS).cell i j h ⟶ (L.one hS).cell i j h) : ∃ r : k, c = r • 𝟙 _ := by
  obtain ⟨r, hr⟩ := (hL hS i j h).1.2 c
  exact ⟨r, hr.symm⟩

namespace LevelHom

variable {F G : LevelHom L L'}

/-- Icons over an empty colour of a unit collage that commute with the comparisons of units are
equal. -/
theorem app_ext_of_isUnitCollage (hL : L.IsUnitCollage) {S : Fin m → Bool} (hS : IsColourEmpty S)
    {α β : F.hom S ⟶ G.hom S}
    (h : ∀ i j e, (α.app i j e).app ((L.one hS).cell i j e) =
      (β.app i j e).app ((L.one hS).cell i j e)) : α = β :=
  CollageHom.hom_ext fun i j e ↦
    haveI := ((F.hom S).rightExactLinear i j e).additive
    NatTrans.ext (funext fun X ↦ hom_ext_of_generator _ (hL.generates hS e) fun t ↦ by
      rw [(α.app i j e).naturality, (β.app i j e).naturality, h i j e])

/-- Over an empty colour of a unit collage there is an icon commuting with the comparisons of
units. -/
theorem exists_unit_icon (hL : L.IsUnitCollage) {S : Fin m → Bool} (hS : IsColourEmpty S)
    (F G : LevelHom L L') : ∃ η : F.hom S ⟶ G.hom S, ∀ (i j : P) (h : i ≤ j),
      (F.oneIso hS h).hom ≫ (η.app i j h).app ((L.one hS).cell i j h) = (G.oneIso hS h).hom := by
  have hex : ∀ (i j : P) (h : i ≤ j), ∃ η : (F.hom S).app i j h ⟶ (G.hom S).app i j h,
      η.app ((L.one hS).cell i j h) = (F.oneIso hS h).inv ≫ (G.oneIso hS h).hom := fun i j h ↦ by
    have := ((F.hom S).rightExactLinear i j h).additive
    have := ((F.hom S).rightExactLinear i j h).linear
    have := ((G.hom S).rightExactLinear i j h).additive
    have := ((G.hom S).rightExactLinear i j h).linear
    exact exists_natTrans_of_generator _ _ (hL.generates hS h) (hL.exists_smul_id hS h) _
  choose η hη using hex
  have hone : ∀ (i j : P) (h : i ≤ j),
      (F.oneIso hS h).hom ≫ (η i j h).app ((L.one hS).cell i j h) = (G.oneIso hS h).hom :=
    fun i j h ↦ by rw [hη, Iso.hom_inv_id_assoc]
  refine ⟨{ app := η, μ_comm := fun {i j l} h h' X Y ↦ ?_, ε_comm := fun i ↦ ?_ }, hone⟩
  · have := ((F.hom S).rightExactLinear i j h).additive
    have := ((F.hom S).rightExactLinear j l h').additive
    have hspan := ((isSpanningFamily_of_generator ((hL hS i j h).2 X)).map
      ((F.hom S).app i j h)).bimap ((L'.collage S).comp h h')
      (fun A ↦ ((L'.collage S).rightExactLinear_left h h' A).additive)
      (fun A ↦ ((L'.collage S).rightExactLinear_right h h' A).additive)
      ((isSpanningFamily_of_generator ((hL hS j l h').2 Y)).map ((F.hom S).app j l h'))
    refine hspan.hom_ext fun ⟨u, u'⟩ ↦ ?_
    change (L'.collage S).mulHom h h' (((F.hom S).app i j h).map u)
        (((F.hom S).app j l h').map u') ≫ _ = (L'.collage S).mulHom h h' _ _ ≫
      ((L'.collage S).mulRight h h' _ _ ≫ (L'.collage S).mulLeft h h' _ _ ≫ _)
    rw [(F.hom S).μ_naturality_assoc, NatTrans.naturality, ← Category.assoc ((L'.collage S).mulRight
      h h' _ _), ← Collage.mulHom, (L'.collage S).mulHom_comp_assoc, NatTrans.naturality,
      NatTrans.naturality, ← (L'.collage S).mulHom_comp_assoc, (G.hom S).μ_naturality,
      ← Category.assoc, ← Category.assoc]
    congr 1
    have hmul : IsIso ((L'.collage S).mulHom h h' (F.oneIso hS h).hom (F.oneIso hS h').hom) :=
      ⟨(L'.collage S).mulHom h h' (F.oneIso hS h).inv (F.oneIso hS h').inv,
        by rw [(L'.collage S).mulHom_comp]; simp, by rw [(L'.collage S).mulHom_comp]; simp⟩
    have eF := F.oneIso_comp hS h h'
    have eG := G.oneIso_comp hS h h'
    rw [← cancel_epi ((L'.collage S).mulHom h h' (F.oneIso hS h).hom (F.oneIso hS h').hom),
      (L'.collage S).mulHom_comp_assoc, hone, hone,
      ← cancel_mono (((G.hom S).app i l (h.trans h')).map ((L.one hS).compIso h h').hom)]
    simp only [Category.assoc, ← NatTrans.naturality, ← reassoc_of% eF, hone, eG]
  · have eF := F.oneIso_unit hS i
    have eG := G.oneIso_unit hS i
    rw [← cancel_mono (((G.hom S).app i i le_rfl).map ((L.one hS).unitIso i).hom), Category.assoc,
      ← NatTrans.naturality, ← reassoc_of% eF, hone, eG]

variable (η : ∀ T : Fin m → Bool, F.hom T ⟶ G.hom T)

/-- Components over an empty colour that commute with the comparisons of units commute with the
comparisons of products from the left. -/
theorem ν_comm_of_isColourEmpty_left (hL : L.IsUnitCollage) {E S : Fin m → Bool}
    (hE : IsColourEmpty E) (s : IsColourSum E S S) {i j : P} (h : i ≤ j)
    (hη : (F.oneIso hE h).hom ≫ ((η E).app i j h).app ((L.one hE).cell i j h) =
      (G.oneIso hE h).hom)
    (X : (L.collage E).Cell i j h) (Y : (L.collage S).Cell i j h) :
    (F.ν s h X Y).hom ≫ ((η S).app i j h).app (L.times s h X Y) =
      (L'.prod s).map h (((η E).app i j h).app X) (((η S).app i j h).app Y) ≫
        (G.ν s h X Y).hom := by
  have := ((F.hom E).rightExactLinear i j h).additive
  refine (((isSpanningFamily_of_generator ((hL hE i j h).2 X)).map ((F.hom E).app i j h)).bimap
    ((L'.prod s).functor i j h) (fun A ↦ ((L'.prod s).rightExactLinear_left i j h A).additive)
    (fun A ↦ ((L'.prod s).rightExactLinear_right i j h A).additive)
    (IsSpanningFamily.id (((F.hom S).app i j h).obj Y))).hom_ext fun ⟨u, _⟩ ↦ ?_
  change (L'.prod s).map h (((F.hom E).app i j h).map u) (𝟙 _) ≫ _ =
    (L'.prod s).map h (((F.hom E).app i j h).map u) (𝟙 _) ≫ _
  rw [← ((F.hom S).app i j h).map_id Y, reassoc_of% (F.ν_naturality s h u (𝟙 Y)),
    NatTrans.naturality, (L'.prod s).map_comp_assoc, NatTrans.naturality, NatTrans.naturality,
    ← (L'.prod s).map_comp_assoc, G.ν_naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  have hmap : IsIso ((L'.prod s).map h (F.oneIso hE h).hom (𝟙 (((F.hom S).app i j h).obj Y))) :=
    ⟨(L'.prod s).map h (F.oneIso hE h).inv (𝟙 _), by rw [(L'.prod s).map_comp]; simp,
      by rw [(L'.prod s).map_comp]; simp⟩
  rw [← cancel_epi ((L'.prod s).map h (F.oneIso hE h).hom (𝟙 (((F.hom S).app i j h).obj Y))),
    ← cancel_mono (((G.hom S).app i j h).map (L.υ hE s h Y).hom)]
  simp only [Category.assoc, ← NatTrans.naturality]
  rw [reassoc_of% (F.ν_υ hE s h Y), (L'.prod s).map_comp_assoc, hη, Category.id_comp]
  have e : (L'.prod s).map h (G.oneIso hE h).hom (((η S).app i j h).app Y) =
      (L'.prod s).map h (𝟙 _) (((η S).app i j h).app Y) ≫
        (L'.prod s).map h (G.oneIso hE h).hom (𝟙 _) := by
    rw [(L'.prod s).map_comp, Category.id_comp, Category.comp_id]
  rw [e, Category.assoc, G.ν_υ hE s h Y, L'.υ_naturality hE s h]

/-- Components over an empty colour that commute with the comparisons of units commute with the
comparisons of products from the right. -/
theorem ν_comm_of_isColourEmpty_right (hL : L.IsUnitCollage) {E S : Fin m → Bool}
    (hE : IsColourEmpty E) (s : IsColourSum S E S) {i j : P} (h : i ≤ j)
    (hη : (F.oneIso hE h).hom ≫ ((η E).app i j h).app ((L.one hE).cell i j h) =
      (G.oneIso hE h).hom)
    (Y : (L.collage S).Cell i j h) (X : (L.collage E).Cell i j h) :
    (F.ν s h Y X).hom ≫ ((η S).app i j h).app (L.times s h Y X) =
      (L'.prod s).map h (((η S).app i j h).app Y) (((η E).app i j h).app X) ≫
        (G.ν s h Y X).hom := by
  rw [← cancel_mono (((G.hom S).app i j h).map (L.σ s s.symm h Y X).hom), Category.assoc,
    ← NatTrans.naturality, reassoc_of% (F.ν_σ s s.symm h Y X),
    ν_comm_of_isColourEmpty_left η hL hE s.symm h hη X Y,
    ← reassoc_of% (L'.σ_naturality s s.symm h (((η S).app i j h).app Y)
      (((η E).app i j h).app X)), Category.assoc, G.ν_σ s s.symm h Y X]

end LevelHom

end Canon

end
