import Canon.Other.Proofs.HigherCategory.Morita.RelativeTensor
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.ActiveInert

/-!
# Cylinders of a section over the maps into a multi-simplex

A functor from the product of an arrow with a category to the active maps over `k` gives, with a
section, a cylinder in the value at the unit cell; the bar maps are those of the bar cylinders.
The bar cylinder of `φ` is the cylinder of the cellular maps actively under `φ`, and along a
cellular map `g` the bar cylinder of `φ'` is a restriction of that of `φ' ≫ g`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ} {k' k : MultiSimplex n}

/-- Composites of cellular maps are cellular. -/
theorem IsCellular.comp {l : MultiSimplex n} {g : k' ⟶ l} {f : l ⟶ k} (hg : IsCellular g)
    (hf : IsCellular f) : IsCellular (g ≫ f) := fun i t ↦ by
  show ((f i).toOrderHom ((g i).toOrderHom t.succ) : ℕ) ≤
    (f i).toOrderHom ((g i).toOrderHom t.castSucc) + 1
  rcases eq_or_lt_of_le ((g i).toOrderHom.monotone (Fin.castSucc_le_succ t)) with e | h
  · exact (congrArg (fun x ↦ ((f i).toOrderHom x : ℕ)) e.symm).le.trans (Nat.le_succ _)
  · have hlt : ((g i).toOrderHom t.castSucc : ℕ) < (l i).len := by
      have := ((g i).toOrderHom t.succ).isLt
      rw [Fin.lt_def] at h
      omega
    have := hf i ⟨_, hlt⟩
    rwa [show (g i).toOrderHom t.succ = (⟨_, hlt⟩ : Fin (l i).len).succ from Fin.ext (by
      have := hg i t
      rw [Fin.lt_def] at h
      simp only [Fin.val_succ]
      omega)]

/-- Composition with a map, on the maps into multi-simplices and active maps. -/
def activeOverMap (g : k' ⟶ k) : ActiveOver k' ⥤ ActiveOver k where
  obj ψ := ⟨(Over.map g).obj ψ.obj⟩
  map f := ⟨(Over.map g).map f.1, f.2⟩

/-- Composition with a cellular map, from one bar index to another. -/
def barPostcomp {g : k' ⟶ k} (hg : IsCellular g) (φ' : one n ⟶ k') :
    BarIndex φ' ⥤ BarIndex (φ' ≫ g) :=
  ObjectProperty.lift _ ((barShape φ').ι ⋙ activeOverMap g) fun β ↦
    ⟨β.property.1.comp hg, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) β.property.2)⟩

/-- The bar index as the cellular maps actively under `φ`. -/
def barUnder (φ : one n ⟶ k) :
    (BarIndex φ)ᵒᵖ ⥤ (activeUnder (op (Over.mk φ))).FullSubcategory where
  obj β := ⟨CostructuredArrow.mk (Y := op ((barInclusion φ).obj β.unop))
    (Over.homMk (endsMap β.unop.obj.obj.left) β.unop.property.2 :
      Over.mk φ ⟶ β.unop.obj.obj).op, fun _ ↦ ⟨rfl, rfl⟩⟩
  map {β β'} f := ObjectProperty.homMk (CostructuredArrow.homMk ((barInclusion φ).op.map f)
    (Quiver.Hom.unop_inj (Over.OverMorphism.ext
      (endsMap_comp (g := f.unop.hom.1.left) f.unop.hom.2))))

instance (φ : one n ⟶ k) : (barUnder φ).Faithful where
  map_injective h := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext
    (congrArg (fun f ↦ f.hom.left.unop.hom) h)))

instance (φ : one n ⟶ k) : (barUnder φ).Full where
  map_surjective {β β'} f := by
    have h := IsActive.of_comp (f := f.hom.left.unop.hom.left) ((barUnder φ).obj β').property
      ((show IsActive (((barUnder φ).obj β').obj.hom.unop.left ≫ f.hom.left.unop.hom.left) by
        rw [← Over.comp_left, show ((barUnder φ).obj β').obj.hom.unop ≫ f.hom.left.unop.hom =
          ((barUnder φ).obj β).obj.hom.unop from congrArg Quiver.Hom.unop
          (CostructuredArrow.w f.hom)]
        exact ((barUnder φ).obj β).property))
    exact ⟨(ObjectProperty.homMk ⟨f.hom.left.unop.hom, h⟩ : β'.unop ⟶ β.unop).op, rfl⟩

instance (φ : one n ⟶ k) : (barUnder φ).EssSurj :=
  ⟨fun X ↦ ⟨op ⟨⟨X.obj.left.unop.obj⟩, X.obj.left.unop.property,
      (congrArg (· ≫ X.obj.left.unop.obj.hom) (eq_endsMap X.property).symm).trans
        (Over.w X.obj.hom.unop)⟩,
    ⟨eqToIso (ObjectProperty.FullSubcategory.ext (congrArg (fun f ↦ CostructuredArrow.mk f)
      (Quiver.Hom.unop_inj (Over.OverMorphism.ext (eq_endsMap X.property).symm))))⟩⟩⟩

instance (φ : one n ⟶ k) : (barUnder φ).IsEquivalence where

/-- The cellular maps actively under `d`, as active maps over `k`. -/
def activeSource (d : (Over k)ᵒᵖ) :
    (activeUnder d).FullSubcategory ⥤ (ActiveOver k)ᵒᵖ where
  obj X := op ⟨X.obj.left.unop.obj⟩
  map {X Y} f :=
    let q : (⟨Y.obj.left.unop.obj⟩ : ActiveOver k) ⟶ ⟨X.obj.left.unop.obj⟩ :=
      ⟨f.hom.left.unop.hom, IsActive.of_comp (f := f.hom.left.unop.hom.left) Y.property
        (show IsActive (Y.obj.hom.unop.left ≫ f.hom.left.unop.hom.left) from
          congrArg (fun h ↦ IsActive (h.unop.left)) (CostructuredArrow.w f.hom) ▸ X.property)⟩
    q.op

/-- The maps out of `d`, as a natural transformation to the constant diagram. -/
def activeTransform (d : (Over k)ᵒᵖ) :
    activeSource d ⟶ (Functor.const _).obj (op (⟨d.unop⟩ : ActiveOver k)) where
  app X := Quiver.Hom.op (⟨X.obj.hom.unop, X.property⟩ : (⟨d.unop⟩ : ActiveOver k) ⟶ _)
  naturality _ _ f := Quiver.Hom.unop_inj (InducedWideCategory.Hom.ext
    ((congrArg Quiver.Hom.unop (CostructuredArrow.w f.hom)).trans (Category.id_comp _).symm))

/-- The cellular maps actively under `d`, with `d` as cone point. -/
def activeCylinder (d : (Over k)ᵒᵖ) :
    Fin 2 × (activeUnder d).FullSubcategory ⥤ (ActiveOver k)ᵒᵖ :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (activeTransform d))

/-- A map from a unit cell has no endomorphisms but the identity among active maps. -/
instance subsingleton_end_unitCell {k : MultiSimplex n} (φ : one n ⟶ k) :
    Subsingleton ((op ⟨Over.mk φ⟩ : (ActiveOver k)ᵒᵖ) ⟶ op ⟨Over.mk φ⟩) :=
  ⟨fun f g ↦ Quiver.Hom.unop_inj (InducedWideCategory.Hom.ext (Over.OverMorphism.ext
    ((eq_endsMap f.unop.2).trans (eq_endsMap g.unop.2).symm)))⟩

end MultiSimplex

open MultiSimplex

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k' k : MultiSimplex n}
  {K K' : Type} [SmallCategory K] [SmallCategory K']

/-- The map on the nerve of the active maps given by a section. -/
def NerveSection.activePush (s : NerveSection (nerveMap (Over.forget k).op) F) :
    SSet.uliftFunctor.{u, 0}.obj (nerve (ActiveOver k)ᵒᵖ) ⟶ F.obj (op (one n)) :=
  NerveSection.pushforwardNerve (G := activeProjection k)
    (s.pullback (nerveMap (wideSubcategoryInclusion (activeOver k)).op)) (endsTransform k)

/-- The cylinder in the value at the unit cell of a diagram of active maps over `k`. -/
def NerveSection.cylinderMap (s : NerveSection (nerveMap (Over.forget k).op) F)
    (T : Fin 2 × K ⥤ (ActiveOver k)ᵒᵖ) :
    SSet.uliftFunctor.{u, 0}.obj (nerve K) ⊗ Δ[1] ⟶ F.obj (op (one n)) :=
  nerveCylinder _ ≫ NerveSection.pushforwardNerve (G := T ⋙ activeProjection k)
    (s.pullback (nerveMap (T ⋙ (wideSubcategoryInclusion (activeOver k)).op)))
    (Functor.whiskerLeft T (endsTransform k))

/-- The cylinder of a diagram is the map of the active maps on it. -/
theorem NerveSection.cylinderMap_eq (s : NerveSection (nerveMap (Over.forget k).op) F)
    (T : Fin 2 × K ⥤ (ActiveOver k)ᵒᵖ) :
    s.cylinderMap T =
      nerveCylinder _ ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap T) ≫ s.activePush :=
  rfl

theorem cylinderMap_barCylinder (s : NerveSection (nerveMap (Over.forget k).op) F)
    (φ : one n ⟶ k) : s.cylinderMap (barCylinder φ) = barMap s φ :=
  rfl

/-- Cylinders of restricted diagrams are restricted cylinders. -/
theorem NerveSection.whiskerRight_cylinderMap (s : NerveSection (nerveMap (Over.forget k).op) F)
    (T : Fin 2 × K ⥤ (ActiveOver k)ᵒᵖ) (Φ : K' ⥤ K) :
    SSet.uliftFunctor.{u, 0}.map (nerveMap Φ) ▷ Δ[1] ≫ s.cylinderMap T =
      s.cylinderMap ((𝟭 (Fin 2)).prod Φ ⋙ T) :=
  rfl

/-- The cylinders of a pulled back section are those of the composed diagrams. -/
theorem NerveSection.cylinderMap_pullback (s : NerveSection (nerveMap (Over.forget k).op) F)
    (g : k' ⟶ k) (T : Fin 2 × K ⥤ (ActiveOver k')ᵒᵖ) :
    NerveSection.cylinderMap (k := k') (s.pullback (nerveMap (Over.map g).op)) T =
      s.cylinderMap (T ⋙ (activeOverMap g).op) :=
  rfl

theorem barCylinder_eq (φ : one n ⟶ k) :
    barCylinder φ = (𝟭 (Fin 2)).prod (barUnder φ) ⋙ activeCylinder (op (Over.mk φ)) := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
  · obtain ⟨i, x⟩ := x
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, f⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => rfl

theorem barCylinder_comp_activeOverMap {g : k' ⟶ k} (hg : IsCellular g) (φ' : one n ⟶ k') :
    barCylinder φ' ⋙ (activeOverMap g).op =
      (𝟭 (Fin 2)).prod (barPostcomp hg φ').op ⋙ barCylinder (φ' ≫ g) := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
  · obtain ⟨i, x⟩ := x
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, f⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => rfl

end Canon
