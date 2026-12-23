import Canon.Lemmas.ClassicalLanglands.Koszul.Iterated

/-!
# Iterated cones of commuting endomorphisms of a functor

The iterated cones of commuting endomorphisms of a functor to complexes form a functor. For the
composite of two functors with endomorphisms it is the cone for the first followed by the iterated
cone for the second.

## Main definitions and results

* `CochainComplex.iteratedConeFunctor`: the iterated cone as a functor.
* `CochainComplex.iteratedConeFunctorIso`: isomorphic functors.
-/

noncomputable section

open CategoryTheory Limits

namespace CochainComplex

variable {B C : Type*} [Category* B] [Category* C] [Preadditive C] [HasBinaryBiproducts C] {n : ℕ}
  {F F' : B ⥤ CochainComplex C ℤ}

omit [HasBinaryBiproducts C] in
/-- The components of commuting endomorphisms of a functor commute. -/
theorem app_comp_app_comm {u : Fin n → (F ⟶ F)} (h : ∀ i j, u i ≫ u j = u j ≫ u i) (M : B)
    (i j : Fin n) : (u i).app M ≫ (u j).app M = (u j).app M ≫ (u i).app M := by
  rw [← NatTrans.comp_app, h, NatTrans.comp_app]

/-- Equal maps induce equal maps of iterated cones. -/
theorem iteratedConeMap_congr {L L' : CochainComplex C ℤ} {f : Fin n → (L ⟶ L)}
    {f' : Fin n → (L' ⟶ L')} (h : ∀ i j, f i ≫ f j = f j ≫ f i)
    (h' : ∀ i j, f' i ≫ f' j = f' j ≫ f' i) {a b : L ⟶ L'} (hab : a = b)
    (ha : ∀ i, f i ≫ a = a ≫ f' i) :
    iteratedConeMap n f f' h h' a ha = iteratedConeMap n f f' h h' b (hab ▸ ha) := by
  subst hab
  rfl

/-- **The iterated cone of commuting endomorphisms of a functor.** -/
@[simps]
def iteratedConeFunctor (u : Fin n → (F ⟶ F)) (h : ∀ i j, u i ≫ u j = u j ≫ u i) :
    B ⥤ CochainComplex C ℤ where
  obj M := iteratedCone n (F.obj M) (fun i => (u i).app M) (app_comp_app_comm h M)
  map a := iteratedConeMap n _ _ (app_comp_app_comm h _) (app_comp_app_comm h _) (F.map a)
    fun i => ((u i).naturality a).symm
  map_id M := (iteratedConeMap_congr _ _ (F.map_id M) _).trans (iteratedConeMap_id n _ _)
  map_comp a b := (iteratedConeMap_congr _ _ (F.map_comp a b) _).trans
    (iteratedConeMap_comp n _ _ _ _ _ _ _ _ _ _)

/-- Isomorphic functors have isomorphic iterated cones. -/
def iteratedConeFunctorIso {u : Fin n → (F ⟶ F)} (h : ∀ i j, u i ≫ u j = u j ≫ u i)
    {u' : Fin n → (F' ⟶ F')} (h' : ∀ i j, u' i ≫ u' j = u' j ≫ u' i) (e : F ≅ F')
    (he : ∀ i, u i ≫ e.hom = e.hom ≫ u' i) : iteratedConeFunctor u h ≅ iteratedConeFunctor u' h' :=
  NatIso.ofComponents
    (fun M => iteratedConeIso n _ _ _ _ (e.app M) fun i => NatTrans.congr_app (he i) M)
    fun {M N} a => by
      refine (iteratedConeMap_comp n _ _ _ _ _ _ _ _ _ _).symm.trans
        (Eq.trans ?_ (iteratedConeMap_comp n _ _ _ _ _ _ _ _ _ _))
      exact iteratedConeMap_congr _ _ (e.hom.naturality a) _

section Composite

open HomComplex

variable {D : Type*} [Category* D] [Preadditive D] [HasBinaryBiproducts D]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the image of a cone with the cone of the image is natural in the functor. -/
theorem app_comp_mapHomologicalComplexIso {H H' : C ⥤ D} [H.Additive] [H'.Additive]
    (τ : H ⟶ H') {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    (NatTrans.mapHomologicalComplex τ _).app (mappingCone φ) ≫
        (mappingCone.mapHomologicalComplexIso φ H').hom =
      (mappingCone.mapHomologicalComplexIso φ H).hom ≫
        mappingCone.map _ _ ((NatTrans.mapHomologicalComplex τ _).app K)
          ((NatTrans.mapHomologicalComplex τ _).app L)
          ((NatTrans.mapHomologicalComplex τ _).naturality φ) := by
  ext n
  simp [mappingCone.mapHomologicalComplexIso,
    mappingCone.mapHomologicalComplexXIso_eq _ _ n (n + 1) rfl, mappingCone.map,
    mappingCone.desc_f _ _ _ _ n (n + 1) rfl]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the image of a cone with the cone of the image is natural. -/
theorem map_map_comp_mapHomologicalComplexIso {H : C ⥤ D} [H.Additive]
    {K L K' L' : CochainComplex C ℤ} (φ : K ⟶ L) (φ' : K' ⟶ L') (a : K ⟶ K')
    (b : L ⟶ L') (comm : φ ≫ b = a ≫ φ') :
    (H.mapHomologicalComplex _).map (mappingCone.map φ φ' a b comm) ≫
        (mappingCone.mapHomologicalComplexIso φ' H).hom =
      (mappingCone.mapHomologicalComplexIso φ H).hom ≫
        mappingCone.map _ _ ((H.mapHomologicalComplex _).map a) ((H.mapHomologicalComplex _).map b)
          (by rw [← Functor.map_comp, ← Functor.map_comp, comm]) := by
  ext n
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    mappingCone.mapHomologicalComplexIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    mappingCone.mapHomologicalComplexXIso_eq _ _ n (n + 1) rfl,
    mappingCone.mapHomologicalComplexXIso'_hom, mappingCone.map,
    mappingCone.desc_f _ _ _ _ n (n + 1) rfl]
  simp only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
    Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_map_f,
    Preadditive.add_comp, Preadditive.comp_add, Category.assoc, ← H.map_comp_assoc,
    mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v, mappingCone.inl_v_snd_v,
    mappingCone.inr_f_snd_v, mappingCone.inl_v_fst_v_assoc, mappingCone.inr_f_fst_v_assoc,
    mappingCone.inl_v_snd_v_assoc, mappingCone.inr_f_snd_v_assoc, zero_comp, comp_zero,
    add_zero, zero_add, Category.comp_id]

variable {H : C ⥤ D} [H.Additive] (u : F ⟶ F) (w : Fin n → (H ⟶ H))

/-- An endomorphism of a functor and endomorphisms of a second one act on the composite. -/
def compEndo : Fin (n + 1) → (F ⋙ H.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
    F ⋙ H.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  Fin.cons (Functor.whiskerRight u _)
    fun i => Functor.whiskerLeft F (NatTrans.mapHomologicalComplex (w i) _)

variable {w} (hw : ∀ i j, w i ≫ w j = w j ≫ w i)
include hw

omit [HasBinaryBiproducts C] [HasBinaryBiproducts D] in
theorem mapHomologicalComplex_comm (i j : Fin n) :
    NatTrans.mapHomologicalComplex (w i) (ComplexShape.up ℤ) ≫
        NatTrans.mapHomologicalComplex (w j) _ =
      NatTrans.mapHomologicalComplex (w j) _ ≫ NatTrans.mapHomologicalComplex (w i) _ := by
  rw [← NatTrans.mapHomologicalComplex_comp, hw, NatTrans.mapHomologicalComplex_comp]

omit [HasBinaryBiproducts C] [HasBinaryBiproducts D] in
theorem compEndo_comm (i j : Fin (n + 1)) :
    compEndo u w i ≫ compEndo u w j = compEndo u w j ≫ compEndo u w i := by
  have h (l : Fin n) :
      compEndo u w 0 ≫ compEndo u w l.succ = compEndo u w l.succ ≫ compEndo u w 0 :=
    NatTrans.ext (funext fun M => (NatTrans.mapHomologicalComplex (w l) _).naturality (u.app M))
  induction i using Fin.cases with
  | zero => induction j using Fin.cases with
    | zero => rfl
    | succ j => exact h j
  | succ i => induction j using Fin.cases with
    | zero => exact (h i).symm
    | succ j => exact NatTrans.ext (funext fun M =>
        NatTrans.congr_app (mapHomologicalComplex_comm hw i j) (F.obj M))

/-- **The cone of the first endomorphism followed by the iterated cone of the others.** -/
def coneCompIteratedConeIso :
    coneFunctor u ⋙ iteratedConeFunctor (fun i => NatTrans.mapHomologicalComplex (w i) _)
      (mapHomologicalComplex_comm hw) ≅ iteratedConeFunctor (compEndo u w) (compEndo_comm u hw) :=
  NatIso.ofComponents (fun M => iteratedConeIso n _ _ _ _
      (mappingCone.mapHomologicalComplexIso (u.app M) H)
        fun i => app_comp_mapHomologicalComplexIso (w i) (u.app M))
    fun {M N} a => by
      refine (iteratedConeMap_comp n _ _ _ _ _ _ _ _ _ _).symm.trans
        (Eq.trans ?_ (iteratedConeMap_comp n _ _ _ _ _ _ _ _ _ _))
      exact iteratedConeMap_congr _ _
        (map_map_comp_mapHomologicalComplexIso _ _ _ _ (u.naturality a).symm) _

end Composite

end CochainComplex

end
