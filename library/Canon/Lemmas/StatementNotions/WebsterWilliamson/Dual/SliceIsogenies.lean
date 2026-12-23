import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Family
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.RestrictedMaps

/-!
# Isogenies between the restrictions of two sheaves

The maps between the restrictions of two sheaves to an object `X` of a site act on the sheaves of
the maps in the derived category, over `X`. So a sheaf has torsion duals over `X`, if it is
isogenous there to one that has.

## Main results

* `WebsterWilliamson.smul_sheafMaps_eq_zero_of_slice`
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] {X : C}

section

variable {D : Type*} [Category* D] [Preadditive D] [Linear R D] [LocallySmall.{0} D]
  {F : C ⥤ D ⥤ D} {L P P' : D}

theorem mapsSection_smul {Y : C} (r : R) (x : (F.obj Y).obj P ⟶ L) :
    mapsSection R J F (r • x) = r • mapsSection R J F x :=
  (congrArg _ (map_smul (mapsToEquiv R) r x)).trans (map_smul _ _ _)

/-- The section of a map vanishes if and only if the map vanishes on a covering. -/
theorem exists_map_app_comp_eq_zero {Y : C} {x : (F.obj Y).obj P ⟶ L}
    (h : mapsSection R J F x = 0) :
    ∃ S ∈ J Y, ∀ ⦃Z : C⦄ (g : Z ⟶ Y), S g → (F.map g).app P ≫ x = 0 := by
  let Q := ((mapsPresheaf R F).obj L).obj (op P)
  refine ⟨_, Presheaf.equalizerSieve_mem J (toSheafify J Q) (mapsToEquiv R x) 0
    (h.trans (map_zero _).symm), fun Z g hg ↦ (mapsToEquiv R).map_eq_zero_iff.1 ?_⟩
  exact (map_mapsToEquiv ((F.map g).app P) x).symm.trans (hg.trans (map_zero _))

/-- Let the maps `α i` and `β i` between the values of two objects `P` and `P'` over `X` compose to
the multiplication by `a` on `P`. If `b` kills the sheaf of the maps from `P'` over `X`, then
`b * a` kills that of the maps from `P`. -/
theorem smul_mapsSheaf_eq_zero_of_comp {ι : Type*} (t : Finset ι)
    (α : ι → ∀ {Y : C}, (Y ⟶ X) → ((F.obj Y).obj P ⟶ (F.obj Y).obj P'))
    (β : ι → ∀ {Y : C}, (Y ⟶ X) → ((F.obj Y).obj P' ⟶ (F.obj Y).obj P))
    (hα : ∀ i {Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y),
      (F.map g).app P ≫ α i f = α i (g ≫ f) ≫ (F.map g).app P') {a b : R}
    (h : ∀ {Y : C} (f : Y ⟶ X), ∑ i ∈ t, α i f ≫ β i f = a • 𝟙 _)
    (h' : ∀ {Y : C} (_ : Y ⟶ X) (s : (((mapsSheaf J R F).obj L).obj (op P')).obj.obj (op Y)),
      b • s = 0) {Y : C} (f : Y ⟶ X)
    (s : (((mapsSheaf J R F).obj L).obj (op P)).obj.obj (op Y)) : (b * a) • s = 0 := by
  have key {Y : C} (f : Y ⟶ X) (x : (F.obj Y).obj P ⟶ L) :
      (b * a) • mapsSection R J F x = 0 := by
    choose S hS hSx using fun i ↦ exists_map_app_comp_eq_zero (x := b • β i f ≫ x)
      ((mapsSection_smul _ _).trans (h' f (mapsSection R J F (β i f ≫ x))))
    have hS' : t.inf S ∈ J Y := Finset.inf_induction (GrothendieckTopology.top_mem _ _)
      (fun _ h _ h' ↦ GrothendieckTopology.intersection_covering _ h h') fun i _ ↦ hS i
    have hx : (b * a) • x = ∑ i ∈ t, α i f ≫ (b • β i f ≫ x) := by
      rw [mul_smul, ← Category.id_comp x, ← Linear.smul_comp, ← h f, Preadditive.sum_comp,
        Finset.smul_sum]
      simp
    rw [← mapsSection_smul, hx]
    refine section_ext _ hS' fun Z g hg ↦ ?_
    rw [map_zero, map_mapsSection, Preadditive.comp_sum, Finset.sum_eq_zero fun i hi ↦ ?_]
    · exact (congrArg _ (map_zero (mapsToEquiv R))).trans (map_zero _)
    · have hi : t.inf S ≤ S i := Finset.inf_le hi
      rw [← Category.assoc, hα, Category.assoc, hSx i g (hi _ hg), comp_zero]
  refine section_ext _ (Presheaf.imageSieve_mem J (toSheafify J
    (((mapsPresheaf R F).obj L).obj (op P))) s) fun Z g ⟨p, hp⟩ ↦ ?_
  obtain ⟨x, rfl⟩ := (mapsToEquiv R).surjective p
  rw [map_smul, map_zero]
  exact (congrArg ((b * a) • ·) hp.symm).trans (key (g ≫ f) x)

/-- The same for objects that come from another category. -/
theorem smul_mapsSheaf_eq_zero_of_iso {A : Type*} [Category* A] [Preadditive A] [Linear R A]
    {E : C ⥤ A ⥤ A} {G : A ⥤ D} [G.Additive] [G.Linear R]
    (e : G ⋙ F.flip ≅ E.flip ⋙ (Functor.whiskeringRight C A D).obj G) {K K' : A} {ι : Type*}
    (t : Finset ι) (α : ι → ∀ {Y : C}, (Y ⟶ X) → ((E.obj Y).obj K ⟶ (E.obj Y).obj K'))
    (β : ι → ∀ {Y : C}, (Y ⟶ X) → ((E.obj Y).obj K' ⟶ (E.obj Y).obj K))
    (hα : ∀ i {Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y),
      (E.map g).app K ≫ α i f = α i (g ≫ f) ≫ (E.map g).app K') {a b : R}
    (h : ∀ {Y : C} (f : Y ⟶ X), ∑ i ∈ t, α i f ≫ β i f = a • 𝟙 _)
    (h' : ∀ {Y : C} (_ : Y ⟶ X)
      (s : (((mapsSheaf J R F).obj L).obj (op (G.obj K'))).obj.obj (op Y)), b • s = 0)
    {Y : C} (f : Y ⟶ X) (s : (((mapsSheaf J R F).obj L).obj (op (G.obj K))).obj.obj (op Y)) :
    (b * a) • s = 0 := by
  let e' (K : A) (Y : C) : (F.obj Y).obj (G.obj K) ≅ G.obj ((E.obj Y).obj K) := (e.app K).app Y
  have he (K : A) {Y Z : C} (g : Z ⟶ Y) : (F.map g).app (G.obj K) ≫ (e' K Y).hom =
    (e' K Z).hom ≫ G.map ((E.map g).app K) := (e.hom.app K).naturality g
  refine smul_mapsSheaf_eq_zero_of_comp t (fun i Y f ↦ (e' K Y).hom ≫ G.map (α i f) ≫ (e' K' Y).inv)
    (fun i Y f ↦ (e' K' Y).hom ≫ G.map (β i f) ≫ (e' K Y).inv) (fun i Y Z f g ↦ ?_) (fun f ↦ ?_)
      h' f s
  · rw [← cancel_mono (e' K' Y).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, he, Iso.inv_hom_id_assoc,
      reassoc_of% he K g, ← Functor.map_comp, hα]
  · simp only [Category.assoc, Iso.inv_hom_id_assoc, ← G.map_comp_assoc, ← Preadditive.comp_sum,
      ← Preadditive.sum_comp, ← G.map_sum, h, G.map_smul, G.map_id]
    simp

end

section

variable {K K' L : Sheaf J (ModuleCat.{0} R)}
  (θ : (Over.forget X).op ⋙ K.obj ⟶ (Over.forget X).op ⋙ K'.obj) {Y : C} (f : Y ⟶ X)

/-- A map between the restrictions of two sheaves to `X` gives maps between their restrictions to
the objects over `X`, extended by zero. -/
def sliceMap : ((extendedRestriction J R).obj Y).obj K ⟶ ((extendedRestriction J R).obj Y).obj K' :=
  (restrictedMapsEquiv Y K _).symm
    (Functor.whiskerLeft (Over.map f).op θ ≫ restrictedMapsEquiv Y K' _ (𝟙 _))

theorem restrictedApp_sliceMap_comp (ψ : ((extendedRestriction J R).obj Y).obj K' ⟶ L) {Z : C}
    (h : Z ⟶ Y) (s : K.obj.obj (op Z)) :
    restrictedApp (restrictedMapsEquiv Y K L (sliceMap θ f ≫ ψ)) h s =
      restrictedApp (restrictedMapsEquiv Y K' L ψ) h (restrictedApp θ (h ≫ f) s) := by
  have h₁ : restrictedMapsEquiv Y K _ (sliceMap θ f) =
      Functor.whiskerLeft (Over.map f).op θ ≫ restrictedMapsEquiv Y K' _ (𝟙 _) :=
    LinearEquiv.apply_symm_apply _ _
  have h₂ := (restrictedApp_restrictedMapsEquiv (sliceMap θ f) h s).symm
  rw [h₁] at h₂
  rw [restrictedApp_restrictedMapsEquiv, restrictedApp_restrictedMapsEquiv]
  exact congrArg (ψ.hom.app (op Z)) (h₂.trans
    (restrictedApp_restrictedMapsEquiv (𝟙 _) h (restrictedApp θ (h ≫ f) s)))

/-- Two maps from the restriction of a sheaf to an object are equal if they are on sections. -/
theorem extendedRestriction_hom_ext {φ ψ : ((extendedRestriction J R).obj Y).obj K ⟶ L}
    (h : ∀ {Z : C} (h : Z ⟶ Y) (s : K.obj.obj (op Z)),
      restrictedApp (restrictedMapsEquiv Y K L φ) h s =
        restrictedApp (restrictedMapsEquiv Y K L ψ) h s) : φ = ψ :=
  (restrictedMapsEquiv Y K L).injective (NatTrans.ext (funext fun Z ↦ ModuleCat.hom_ext
    (LinearMap.ext fun s ↦ h Z.unop.hom s)))

/-- The maps over `X` that a map between restrictions gives are compatible. -/
theorem sliceMap_naturality {Z : C} (g : Z ⟶ Y) :
    ((extendedRestriction J R).map g).app K ≫ sliceMap θ f =
      sliceMap θ (g ≫ f) ≫ ((extendedRestriction J R).map g).app K' := by
  refine extendedRestriction_hom_ext fun h s ↦ ?_
  have h₁ := restrictedApp_sliceMap_comp θ f (𝟙 _) (h ≫ g) s
  have h₂ := restrictedApp_extendedRestriction_map_app g (𝟙 _) h (restrictedApp θ (h ≫ g ≫ f) s)
  rw [Category.comp_id] at h₁ h₂
  rw [restrictedApp_extendedRestriction_map_app, restrictedApp_sliceMap_comp, h₁, h₂,
    Category.assoc]

theorem sliceMap_comp {K'' : Sheaf J (ModuleCat.{0} R)}
    (θ' : (Over.forget X).op ⋙ K'.obj ⟶ (Over.forget X).op ⋙ K''.obj) :
    sliceMap (θ ≫ θ') f = sliceMap θ f ≫ sliceMap θ' f := by
  refine extendedRestriction_hom_ext fun h s ↦ ?_
  have h₁ := restrictedApp_sliceMap_comp (θ ≫ θ') f (𝟙 _) h s
  have h₂ := restrictedApp_sliceMap_comp θ' f (𝟙 _) h (restrictedApp θ (h ≫ f) s)
  rw [Category.comp_id] at h₁ h₂
  rw [restrictedApp_sliceMap_comp, h₁, h₂]
  rfl

theorem sliceMap_sum {ι : Type*} (t : Finset ι)
    (α : ι → ((Over.forget X).op ⋙ K.obj ⟶ (Over.forget X).op ⋙ K'.obj)) :
    sliceMap (∑ i ∈ t, α i) f = ∑ i ∈ t, sliceMap (α i) f :=
  map_sum (AddMonoidHom.mk' (sliceMap (K := K) (K' := K') · f) fun θ θ' ↦
    (congrArg (restrictedMapsEquiv Y K _).symm (Preadditive.add_comp _ _ _
      (Functor.whiskerLeft (Over.map f).op θ) (Functor.whiskerLeft (Over.map f).op θ')
        (restrictedMapsEquiv Y K' _ (𝟙 _)))).trans (map_add _ _ _)) α t

theorem sliceMap_smul_id (a : R) : sliceMap (K := K) (X := X) (a • 𝟙 _) f = a • 𝟙 _ := by
  refine extendedRestriction_hom_ext fun h s ↦ ?_
  have h₁ := restrictedApp_sliceMap_comp (K := K) (X := X) (a • 𝟙 _) f (𝟙 _) h s
  rw [Category.comp_id] at h₁
  rw [h₁, map_smul]
  exact map_smul _ _ _

end

variable [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]
  [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} R)))] {K K' : Sheaf J (ModuleCat.{0} R)}

/-- Let the maps `α i` and `β i` between the restrictions of two sheaves `K` and `K'` to `X` compose
to the multiplication by `a` on `K`. If `b` kills the dual of `K'` over `X`, then `b * a` kills that
of `K`. -/
theorem smul_sheafMaps_eq_zero_of_slice {ι : Type} (t : Finset ι)
    (α : ι → ((Over.forget X).op ⋙ K.obj ⟶ (Over.forget X).op ⋙ K'.obj))
    (β : ι → ((Over.forget X).op ⋙ K'.obj ⟶ (Over.forget X).op ⋙ K.obj)) {a b : R}
    (h : ∑ i ∈ t, α i ≫ β i = a • 𝟙 _) {L : Plus (Sheaf J (ModuleCat.{0} R))}
    (h' : ∀ {Y : C} (_ : Y ⟶ X) (s : (((sheafMaps J R).obj L).obj
      (op ((Plus.singleFunctor _ 0).obj K'))).obj.obj (op Y)), b • s = 0) {Y : C} (f : Y ⟶ X)
    (s : (((sheafMaps J R).obj L).obj (op ((Plus.singleFunctor _ 0).obj K))).obj.obj (op Y)) :
    (b * a) • s = 0 := by
  have key {F : C ⥤ Plus (Sheaf J (ModuleCat.{0} R)) ⥤ Plus (Sheaf J (ModuleCat.{0} R))}
      (hF : F = derivedFamily (extendedRestriction J R))
      (h' : ∀ {Y : C} (_ : Y ⟶ X) (s : (((mapsSheaf J R F).obj L).obj
        (op ((Plus.singleFunctor _ 0).obj K'))).obj.obj (op Y)), b • s = 0)
      (s : (((mapsSheaf J R F).obj L).obj (op ((Plus.singleFunctor _ 0).obj K))).obj.obj (op Y)) :
      (b * a) • s = 0 := by
    subst hF
    refine smul_mapsSheaf_eq_zero_of_iso (derivedFamilySingleIso (extendedRestriction J R)) t
      (fun i _ f ↦ sliceMap (α i) f) (fun i _ f ↦ sliceMap (β i) f)
      (fun i _ _ f g ↦ sliceMap_naturality (α i) f g) (fun f ↦ ?_) h' f s
    rw [← sliceMap_smul_id, ← h, sliceMap_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (sliceMap_comp (α i) f (β i)).symm
  exact key rfl h' s

end WebsterWilliamson
