import Canon.Lemmas.SatakeTheory.Existence.OperationSquares
import Canon.Lemmas.SatakeTheory.Existence.Scalars.ScaledFamily
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Scaling

/-!
# Multiplication by scalars of sections of the family of modules

Scalars at the positions of the ends of arrows multiply maps to the sections of the family of
modules along a space: the values are multiplied at all points of the space.

## Main definitions and results

* `SatakeTheory.scaledSections s g h`: multiples of a map to the sections.
* `SatakeTheory.sectionScaling a`: multiples of the simplices of the sections.
* `SatakeTheory.sectionScalar M c`: multiplication of a section by a scalar.
-/

universe u

open CategoryTheory Opposite Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry SSet LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] {K L L' : SSet.{u + 1}} {a : K ⟶ DGAlgebra k}

/-- The family of modules of a map to the sections. -/
@[reducible]
def moduleFamilyOf (s : L ⟶ sectionsOn (moduleFamilyProj k) a) : K ⊗ L ⟶ moduleFamily k :=
  MonoidalClosed.uncurry (s ≫ (coCartesianSections _ _).ι ≫ fst _ _)

/-- The modules of a composite. -/
theorem moduleFamilyOf_comp (f : L' ⟶ L) (s : L ⟶ sectionsOn (moduleFamilyProj k) a) :
    moduleFamilyOf (f ≫ s) = K ◁ f ≫ moduleFamilyOf s :=
  (congrArg MonoidalClosed.uncurry (Category.assoc _ _ _)).trans
    (MonoidalClosed.uncurry_natural_left _ _)

section Sections

variable (s : L ⟶ sectionsOn (moduleFamilyProj k) a)
  (g : L ⟶ (nerve (ScaledSet.{u + 1} k) : SSet.{u + 1}))
  (h : g ≫ ScaledSet.toNFin k = s ≫ coCartesianSectionsProj (moduleFamilyProj k) _)

include h in
/-- Scalars for a map to the sections belong to the positions of its modules. -/
theorem moduleFamilyOf_toNFin : (snd K L ≫ g) ≫ ScaledSet.toNFin k =
    moduleFamilyOf s ≫ moduleFamilyToNFin k := by
  have e := (congrArg (moduleFamilyOf s ≫ ·) (lift_snd (moduleFamilyToAlgebra k)
    (moduleFamilyToNFin k))).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ snd _ _) (uncurry_coCartesianSections_comp (q := moduleFamilyProj k) s)))
  rw [e, Category.assoc, Category.assoc, h, whiskerRight_snd, whiskerLeft_snd]

/-- Multiples of a family of sections. -/
theorem isSectionFamily_scaledMap : IsSectionFamily (moduleFamilyProj k) a
    (s ≫ coCartesianSectionsProj (moduleFamilyProj k) _)
      (scaledMap (moduleFamilyOf s) (snd K L ≫ g) (moduleFamilyOf_toNFin s g h)) where
  comp := (scaledMap_proj _ _ _).trans (uncurry_coCartesianSections_comp s)
  isCoCartesianEdge e y := by
    refine (congrArg (IsCoCartesianEdge _) (scaledMap_app_of_forall _ _
      (moduleFamilyOf_toNFin s g h) ((e, L.σ 0 y) : (K ⊗ L : SSet.{u + 1}) _⦋1⦌)
        fun {i j} hij => ?_)).mpr (isCoCartesianEdge_uncurry_coCartesianSections s e y)
    have key : ∀ G : ComposableArrows (ScaledSet.{u + 1} k) 1,
        G = (nerve (ScaledSet.{u + 1} k)).σ 0 (g.app _ y) →
          (G.map (homOfLE (show i.down ≤ j.down from hij))).scalar = 1 := by
      rintro _ rfl
      exact scalar_eq_one (g.app _ y) _
    exact key _ (σ_naturality_apply g 0 y)

/-- **Multiples of a map to the sections** by scalars of the arrows of its source. -/
def scaledSections : L ⟶ sectionsOn (moduleFamilyProj k) a :=
  (isSectionFamily_scaledMap s g h).value

/-- Their modules. -/
theorem moduleFamilyOf_scaledSections : moduleFamilyOf (scaledSections s g h) =
    scaledMap (moduleFamilyOf s) (snd K L ≫ g) (moduleFamilyOf_toNFin s g h) :=
  (isSectionFamily_scaledMap s g h).uncurry_value

/-- Multiples have the same positions. -/
theorem scaledSections_proj :
    scaledSections s g h ≫ coCartesianSectionsProj (moduleFamilyProj k) _ =
      s ≫ coCartesianSectionsProj (moduleFamilyProj k) _ :=
  (isSectionFamily_scaledMap s g h).value_proj

/-- Multiples are natural in the source. -/
theorem comp_scaledSections (f : L' ⟶ L) (h' : (f ≫ g) ≫ ScaledSet.toNFin k =
    (f ≫ s) ≫ coCartesianSectionsProj (moduleFamilyProj k) _) :
    scaledSections (f ≫ s) (f ≫ g) h' = f ≫ scaledSections s g h := by
  refine coCartesianSections_hom_ext ((moduleFamilyOf_scaledSections _ _ h').trans ?_)
    ((scaledSections_proj _ _ h').trans ?_)
  · refine Eq.trans ?_ ((moduleFamilyOf_comp f _).trans
      (congrArg (K ◁ f ≫ ·) (moduleFamilyOf_scaledSections s g h))).symm
    exact scaledMap_congr _ _ _ (s' := K ◁ f ≫ moduleFamilyOf s) (g' := K ◁ f ≫ snd K L ≫ g)
      ((Category.assoc _ _ _).trans ((congrArg (K ◁ f ≫ ·) (moduleFamilyOf_toNFin s g h)).trans
        (Category.assoc _ _ _).symm)) (moduleFamilyOf_comp f s) (whiskerLeft_snd_assoc _ _ _).symm
  · rw [Category.assoc, Category.assoc]
    exact congrArg (f ≫ ·) (scaledSections_proj s g h).symm

/-- Where all scalars are one, a map to the sections is kept. -/
theorem scaledSections_of_forall (hg : ∀ {d : SimplexCategoryᵒᵖ} (x : L.obj d)
    {i j : Fin (d.unop.len + 1)} (hij : i ≤ j), ((show ComposableArrows (ScaledSet.{u + 1} k)
      d.unop.len from g.app d x).map (homOfLE hij)).scalar = 1) : scaledSections s g h = s := by
  refine coCartesianSections_hom_ext ((moduleFamilyOf_scaledSections _ _ h).trans ?_)
    (scaledSections_proj _ _ h)
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact scaledMap_app_of_forall _ _ (moduleFamilyOf_toNFin s g h) x fun {i j} hij => hg x.2 _

end Sections

/-- Scalars for a simplex of the sections, on the simplex. -/
theorem yonedaEquiv_symm_toNFin {d : SimplexCategoryᵒᵖ}
    {x : (sectionsOn (moduleFamilyProj k) a).obj d}
    {G : ComposableArrows (ScaledSet.{u + 1} k) d.unop.len}
    (hG : G ⋙ ScaledSet.forget k = (coCartesianSectionsProj (moduleFamilyProj k) _).app d x) :
    SSet.yonedaEquiv.symm (show (nerve (ScaledSet.{u + 1} k) : SSet.{u + 1}).obj (op d.unop) from
        G) ≫ ScaledSet.toNFin k =
      SSet.yonedaEquiv.symm x ≫ coCartesianSectionsProj (moduleFamilyProj k) _ :=
  (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm hG).trans
    (SSet.yonedaEquiv_symm_comp _ _).symm)

variable (a) in
/-- **Multiples of the simplices** of the sections of the family of modules along a space. -/
def sectionScaling : Scaling k (F := sectionsOn (moduleFamilyProj k) a)
    (coCartesianSectionsProj (moduleFamilyProj k) _) where
  scale x G hG := SSet.yonedaEquiv (scaledSections _ _ (yonedaEquiv_symm_toNFin hG))
  app_scale x G hG := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (scaledSections_proj _ _ (yonedaEquiv_symm_toNFin hG))).trans ?_)
    exact (SSet.yonedaEquiv_comp _ _).trans (congrArg ((coCartesianSectionsProj
      (moduleFamilyProj k) _).app _) (SSet.yonedaEquiv.apply_symm_apply x))
  map_scale {d d'} θ x G hG := by
    let g : Δ[d.unop.len] ⟶ (nerve (ScaledSet.{u + 1} k) : SSet.{u + 1}) :=
      SSet.yonedaEquiv.symm G
    let s : Δ[d.unop.len] ⟶ sectionsOn (moduleFamilyProj k) a := SSet.yonedaEquiv.symm x
    let f : (Δ[d'.unop.len] : SSet.{u + 1}) ⟶ Δ[d.unop.len] := SSet.stdSimplex.map θ.unop
    have e : (f ≫ g) ≫ ScaledSet.toNFin k =
        (f ≫ s) ≫ coCartesianSectionsProj (moduleFamilyProj k) _ :=
      (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (yonedaEquiv_symm_toNFin hG)).trans
        (Category.assoc _ _ _).symm)
    have key : ∀ (s' : (Δ[d'.unop.len] : SSet.{u + 1}) ⟶ sectionsOn (moduleFamilyProj k) a)
        (g' : (Δ[d'.unop.len] : SSet.{u + 1}) ⟶ (nerve (ScaledSet.{u + 1} k) : SSet.{u + 1}))
        (h : g' ≫ ScaledSet.toNFin k = s' ≫ coCartesianSectionsProj (moduleFamilyProj k) _),
        s' = f ≫ s → g' = f ≫ g →
          f ≫ scaledSections s g (yonedaEquiv_symm_toNFin hG) = scaledSections s' g' h := by
      rintro _ _ h rfl rfl
      exact (comp_scaledSections s g (yonedaEquiv_symm_toNFin hG) f h).symm
    refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (key _ _ (yonedaEquiv_symm_toNFin
      (map_forget θ hG)) (SSet.yonedaEquiv.injective ?_) (SSet.yonedaEquiv.injective ?_)))
    · exact (NatTrans.naturality_apply (scaledSections s g _) θ _).symm.trans rfl
    · exact (SSet.yonedaEquiv.apply_symm_apply _).trans rfl
    · exact (SSet.yonedaEquiv.apply_symm_apply _).trans rfl
  scale_eq_self x G hG h := by
    refine (congrArg SSet.yonedaEquiv (scaledSections_of_forall _ _ (yonedaEquiv_symm_toNFin hG)
      fun {_} y {i j} hij => h _)).trans (SSet.yonedaEquiv.apply_symm_apply x)

section Pullback

variable {K' : SSet.{u + 1}} {a' : K' ⟶ DGAlgebra k} (f : K' ⟶ K) (hf : f ≫ a = a')

/-- The modules of a pullback of sections. -/
theorem moduleFamilyOf_sectionsPullback (s : L ⟶ sectionsOn (moduleFamilyProj k) a) :
    moduleFamilyOf (s ≫ sectionsPullback (moduleFamilyProj k) f hf) = f ▷ L ≫ moduleFamilyOf s := by
  rw [moduleFamilyOf, Category.assoc, reassoc_of% (sectionsPullback_ι (moduleFamilyProj k) f hf),
    whiskerRight_fst, ← Category.assoc, ← Category.assoc, MonoidalClosed.uncurry_pre_app,
    Category.assoc]

/-- Pullback of multiples of a map to the sections. -/
theorem scaledSections_pullback (s : L ⟶ sectionsOn (moduleFamilyProj k) a)
    (g : L ⟶ (nerve (ScaledSet.{u + 1} k) : SSet.{u + 1}))
    (h : g ≫ ScaledSet.toNFin k = s ≫ coCartesianSectionsProj (moduleFamilyProj k) _)
    {s' : L ⟶ sectionsOn (moduleFamilyProj k) a'}
    (hs : s ≫ sectionsPullback (moduleFamilyProj k) f hf = s')
    (h' : g ≫ ScaledSet.toNFin k = s' ≫ coCartesianSectionsProj (moduleFamilyProj k) _) :
    scaledSections s g h ≫ sectionsPullback (moduleFamilyProj k) f hf =
      scaledSections s' g h' := by
  subst hs
  refine coCartesianSections_hom_ext ((moduleFamilyOf_sectionsPullback f hf _).trans ?_) ?_
  · refine (congrArg (f ▷ L ≫ ·) (moduleFamilyOf_scaledSections s g h)).trans
      (Eq.trans ?_ (moduleFamilyOf_scaledSections _ g h').symm)
    refine (scaledMap_congr _ _ _ (s' := f ▷ L ≫ moduleFamilyOf s) (g' := f ▷ L ≫ snd K L ≫ g)
      ((Category.assoc _ _ _).trans ((congrArg (f ▷ L ≫ ·) (moduleFamilyOf_toNFin s g h)).trans
        (Category.assoc _ _ _).symm)) (moduleFamilyOf_sectionsPullback f hf s)
          (whiskerRight_snd_assoc _ _ _).symm).symm
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (scaledSections_proj _ g h').symm)
    rw [sectionsPullback_proj, Category.assoc, sectionsPullback_proj]
    exact scaledSections_proj s g h

/-- **Pullback of sections keeps multiples.** -/
theorem sectionsPullback_scale {d : SimplexCategoryᵒᵖ}
    (x : (sectionsOn (moduleFamilyProj k) a).obj d)
    (G : ComposableArrows (ScaledSet.{u + 1} k) d.unop.len) (hG) (hG') :
    (sectionsPullback (moduleFamilyProj k) f hf).app d ((sectionScaling a).scale x G hG) =
      (sectionScaling a').scale ((sectionsPullback (moduleFamilyProj k) f hf).app d x) G hG' :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (scaledSections_pullback f hf
    _ _ (yonedaEquiv_symm_toNFin hG) (SSet.yonedaEquiv_symm_comp _ _)
      (yonedaEquiv_symm_toNFin hG')))

end Pullback

variable {M N : ((truncation 2).obj (underlying (coCartesianSectionsProj (moduleFamilyProj k)
  (a ▷ NFin.{u + 1})) : SSet.{u + 1})).HomotopyCategory}

variable (M) in
/-- **Multiplication of a section by a scalar**, as on a quasi-coherent sheaf. -/
def sectionScalar (c : k) : M ⟶ M :=
  ((sectionScaling a).onFibre (NFin.pt 1)).scalarMap M fun _ => c

/-- **Multiplication by a scalar commutes with all maps.** -/
theorem sectionScalar_comp (f : M ⟶ N) (c : k) :
    sectionScalar M c ≫ f = f ≫ sectionScalar N c :=
  (sectionScaling a).onFibre_scalarMap_comp f c

variable (M)

/-- Multiplication by one. -/
theorem sectionScalar_one : sectionScalar M 1 = 𝟙 M :=
  ((sectionScaling a).onFibre (NFin.pt 1)).scalarMap_one M

/-- Multiples of multiples. -/
theorem sectionScalar_mul (c d : k) :
    sectionScalar M c ≫ sectionScalar M d = sectionScalar M (c * d) :=
  ((sectionScaling a).onFibre (NFin.pt 1)).scalarMap_mul M _ _

end SatakeTheory

end
