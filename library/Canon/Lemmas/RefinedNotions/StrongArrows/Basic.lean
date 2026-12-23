import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows
import Canon.Lemmas.InfinityCat.SectionKan.PointSections

/-!
# Algebras in the categories of strong arrows

Let `π` be the rows of a symmetric monoidal `(∞, 1 + m)`-category `C`.  The strong arrows of shape
`([j], l)` are the strings of `j` cells of shape `l` in `C`; a map between two of them has a
1-morphism of `C` as component at every vertex of the string and invertible cells between these.
The strong arrows form a symmetric monoidal `(∞, 1)`-category, a functor of `([j], l)`.  The
algebras in these categories and their bimodules form a `Γ`-object in uple simplicial spaces, in
which the directions `[j]` and `l` hold the strings of cells between algebras.

## Main definitions

* `RefinedNotions.arrows π`, `RefinedNotions.arrowsProj π`: the strong arrows, with their map to the nerve
  of the pointed finite sets.
* `RefinedNotions.IsAlgArrowsEmbedding π κ`: the map `κ` embeds a `Γ`-object as the `Γ`-object of
  composite algebras in the categories of strong arrows.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite HigherCat InfinityCat
open CartesianMonoidalCategory (fst snd)
open ComparisonTheorems.TCPresentation.StrongArrows

namespace RefinedNotions

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u})

/-- Restriction along a map `a : L ⟶ K` and the maps of the rows keep the strong arrows. -/
theorem range_strongArrows_comp_le {K L : SSet.{u}} {l l' : Fin m → SimplexCategory} (a : L ⟶ K)
    (f : l' ⟶ l) : Subcomplex.range ((strongArrows π K l).ι ≫ (MonoidalClosed.pre a).app _ ≫
      (ihom L).map (𝒱.map f.op)) ≤ strongArrows π L l' := by
  have hπ : 𝒱.map f.op ≫ π.app (op l') = π.app (op l) :=
    (π.naturality f.op).trans (Category.comp_id _)
  refine le_inf ?_ (le_iInf fun v => ?_)
  · have e : ((MonoidalClosed.pre a).app _ ≫ (ihom L).map (𝒱.map f.op)) ≫
        (ihom L).map (π.app (op l')) =
          (ihom K).map (π.app (op l)) ≫ (MonoidalClosed.pre a).app NFin.{u} := by
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp, hπ]
      exact ((MonoidalClosed.pre a).naturality (π.app (op l))).symm
    have e' : MonoidalClosed.curry (snd K NFin.{u}) ≫ (MonoidalClosed.pre a).app _ =
        MonoidalClosed.curry (snd L NFin.{u}) := by
      rw [MonoidalClosed.curry_pre_app, CartesianMonoidalCategory.whiskerRight_snd]
    rintro Δ _ ⟨⟨x, ⟨z, hz⟩, hx'⟩, rfl⟩
    refine ⟨z, (congrArg (fun φ => φ.app Δ z) e').symm.trans
      ((congrArg (((MonoidalClosed.pre a).app NFin.{u}).app Δ) hz).trans
        (congrArg (fun φ => φ.app Δ x) e).symm)⟩
  · have e : ((MonoidalClosed.pre a).app _ ≫ (ihom L).map (𝒱.map f.op)) ≫ evalVertex _ v =
        evalVertex _ (a.app _ v) ≫ 𝒱.map f.op := by
      rw [Category.assoc, map_evalVertex, ← Category.assoc, SectionKan.pre_evalVertex]
    have e' : 𝒱.map (toZero l).op ≫ 𝒱.map f.op = 𝒱.map (toZero l').op := by
      rw [← 𝒱.map_comp, ← op_comp]
      exact congrArg (fun g => 𝒱.map (Quiver.Hom.op g)) (hom_zeroIndex_ext _ _)
    rintro Δ _ ⟨⟨x, hx, hx'⟩, rfl⟩
    obtain ⟨z, hz⟩ := iInf_le (fun v => (Subcomplex.range (𝒱.map (toZero l).op)).preimage
      (evalVertex (𝒱.obj (op l)) v)) (a.app _ v) Δ hx'
    exact ⟨z, (congrArg (fun φ => φ.app Δ z) e').symm.trans
      ((congrArg ((𝒱.map f.op).app Δ) hz).trans (congrArg (fun φ => φ.app Δ x) e).symm)⟩

/-- The strong arrows are constant over the pointed finite sets. -/
private theorem strongArrows_ι_map {K : SSet.{u}} {l : Fin m → SimplexCategory} (v : K _⦋0⦌) :
    (strongArrows π K l).ι ≫ (ihom K).map (π.app (op l)) =
      ((strongArrows π K l).ι ≫ evalVertex (𝒱.obj (op l)) v ≫ π.app (op l)) ≫
        MonoidalClosed.curry (snd K NFin.{u}) := by
  have hv : MonoidalClosed.curry (snd K NFin.{u}) ≫ evalVertex NFin.{u} v = 𝟙 _ := by
    rw [comp_evalVertex, MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_snd]
  refine Eq.trans ?_ (congrArg (fun z => ((strongArrows π K l).ι ≫ z) ≫ _)
    (map_evalVertex (π.app (op l)) v))
  ext Δ ⟨x, hx⟩
  obtain ⟨z, hz⟩ := hx.1
  change ((ihom K).map (π.app (op l))).app Δ x = (MonoidalClosed.curry (snd K NFin.{u})).app Δ
    ((evalVertex NFin.{u} v).app Δ (((ihom K).map (π.app (op l))).app Δ x))
  rw [← hz]
  exact congrArg (fun φ => (MonoidalClosed.curry (snd K NFin.{u})).app Δ (φ.app Δ z)) hv.symm

/-- The projection of the strong arrows to the pointed finite sets, at a vertex. -/
noncomputable def strongProj (K : SSet.{u}) (l : Fin m → SimplexCategory) (v : K _⦋0⦌) :
    (strongArrows π K l : SSet.{u}) ⟶ NFin.{u} :=
  (strongArrows π K l).ι ≫ evalVertex _ v ≫ π.app (op l)

/-- The projection does not depend on the vertex. -/
theorem strongProj_eq (K : SSet.{u}) (l : Fin m → SimplexCategory) (v w : K _⦋0⦌) :
    strongProj π K l v = strongProj π K l w := by
  have hv : MonoidalClosed.curry (snd K NFin.{u}) ≫ evalVertex NFin.{u} v = 𝟙 _ := by
    rw [comp_evalVertex, MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_snd]
  have h := congrArg (· ≫ evalVertex NFin.{u} v) (strongArrows_ι_map (π := π) (l := l) w)
  refine Eq.trans ?_ (h.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hv).trans
    (Category.comp_id _))))
  exact (congrArg (_ ≫ ·) (map_evalVertex (π.app (op l)) v).symm).trans (Category.assoc _ _ _).symm

/-- The projections commute with the restriction of strong arrows. -/
theorem lift_comp_strongProj {K L : SSet.{u}} {l l' : Fin m → SimplexCategory} (a : L ⟶ K)
    (f : l' ⟶ l) (v : L _⦋0⦌) :
    Subcomplex.lift _ (range_strongArrows_comp_le π a f) ≫ strongProj π L l' v =
      strongProj π K l (a.app _ v) := by
  have hπ : 𝒱.map f.op ≫ π.app (op l') = π.app (op l) :=
    (π.naturality f.op).trans (Category.comp_id _)
  rw [strongProj, strongProj, Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc, ← hπ]
  refine congrArg (_ ≫ ·) ?_
  rw [← Category.assoc ((ihom L).map _), map_evalVertex, Category.assoc, ← Category.assoc,
    SectionKan.pre_evalVertex]

/-- The strong arrows of shape `([j], l)`, as a functor of `([j], l)`: a map `([j'], l') ⟶ ([j], l)`
restricts strings of `j` cells to strings of `j'` cells and acts on the cells through the rows. -/
noncomputable def arrows : (SimplexCategory × (Fin m → SimplexCategory))ᵒᵖ ⥤ SSet.{u} where
  obj a := (strongArrows π (stdSimplex.{u}.obj a.unop.1) a.unop.2 : SSet.{u})
  map f := Subcomplex.lift _ (range_strongArrows_comp_le π (stdSimplex.{u}.map f.unop.1) f.unop.2)
  map_id a := by
    have h : SSet.stdSimplex.{u}.map (𝟙 a.unop.1) = 𝟙 _ := SSet.stdSimplex.{u}.map_id _
    simp [← cancel_mono (Subcomplex.ι _), Subcomplex.lift_ι, h]
  map_comp f g := by
    have h : SSet.stdSimplex.{u}.map (g.unop.1 ≫ f.unop.1) = _ := SSet.stdSimplex.{u}.map_comp _ _
    simp [← cancel_mono (Subcomplex.ι _), Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, h,
      MonoidalClosed.pre_map]

/-- The map from the strong arrows to the nerve of the pointed finite sets, natural in the shape. -/
noncomputable def arrowsProj : arrows π ⟶ (Functor.const _).obj NFin.{u} where
  app a := strongProj π _ _ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
  naturality _ _ f := (lift_comp_strongProj π (stdSimplex.{u}.map f.unop.1) f.unop.2 _).trans
    ((strongProj_eq π _ _ _ _).trans (Category.comp_id _).symm)

/-- The functor sending a simplicial set `V` to the functor on Segal's category `Γ` whose value at
`⟨k⟩` is the `n`-uple simplicial space of maps from the nerves of the opposites of the categories
`Δⁿ_{/I}` to the simplicial set that contains the `k`-th power of a symmetric monoidal
infinity-category with total space `V`. -/
noncomputable def powerMaps (n : ℕ) : SSet.{u} ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  MonoidalClosed.internalHom.flip ⋙
    (Functor.whiskeringLeft _ _ _).obj gammaUnder.{u}.rightOp ⋙
      (Functor.whiskeringRight _ _ _).obj (tensorRight (NDelta.{u} n) ⋙
        MonoidalClosed.internalHom.flip ⋙
          (Functor.whiskeringLeft _ _ _).obj (NDelta.overFunctor.{u} n).op)

/-- The functor sending a multi-index `(I, [j], l)` of length `n + 1 + m` to `([j], l)`. -/
abbrev arrowIndex (n m : ℕ) :
    (Fin (n + 1 + m) → SimplexCategory) ⥤ SimplexCategory × (Fin m → SimplexCategory) :=
  Functor.prod' (takeFunctor (n + 1) m ⋙
    Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) (Fin.last n)) (dropFunctor (n + 1) m)

/-- The `Γ`-object of all maps into the simplicial sets that contain the powers of the categories of
strong arrows: at a multi-index `(I, [j], l)`, the maps from the nerve of the opposite of `Δⁿ_{/I}`
into the powers of the strong arrows of shape `([j], l)`. -/
noncomputable def arrowsAmbient (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m) :=
  (arrows π ⋙ powerMaps n).flip ⋙ Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj
    (Functor.prod' (arrowIndex n m).op (takeFunctor (n + 1) m ⋙ initFunctor n).op)

/-- The space of composite algebras of shape `I` in the `k`-th power of the symmetric monoidal
infinity-category `q`, among all maps: its vertices are the composite algebras, its edges the
equivalences between them. -/
noncomputable def algebraSpace {V : SSet.{u}} (q : V ⟶ NFin.{u}) (n : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) : ((ihom (NDelta.over.{u} I)).obj
      ((ihom (gammaUnder.{u}.obj (op k))).obj V ⊗ NDelta.{u} n)).Subcomplex :=
  Subcomplex.range ((core (compositeAlg (deltaPower.proj q n k) I : SSet.{u})).ι ≫
    (compositeAlg (deltaPower.proj q n k) I).ι ≫
      (ihom (NDelta.over.{u} I)).map (deltaPower q n k).ι)

/-- A map `κ` from a functor `Z` on Segal's category `Γ` to the `Γ`-object of all maps into the
powers of the categories of strong arrows *embeds `Z` as the `Γ`-object of composite algebras of
strong arrows* if it is injective at every level and its image at `⟨k⟩` and at a multi-index
`(I, [j], l)` is the space of composite algebras of shape `I` in the `k`-th power of the category of
strong arrows of shape `([j], l)`. -/
def IsAlgArrowsEmbedding {Z : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (κ : Z ⟶ arrowsAmbient π n) : Prop :=
  ∀ (k : SegalGamma) (K : Fin (n + 1 + m) → SimplexCategory),
    Mono ((κ.app k).app (op K)) ∧ Subcomplex.range ((κ.app k).app (op K)) =
      algebraSpace ((arrowsProj π).app (op ((arrowIndex n m).obj K))) n k
        ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))

end RefinedNotions
