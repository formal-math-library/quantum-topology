import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Cylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitTransitivity
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ConstantCylinder

/-!
# Bar constructions and injective maps

For an injective map `g` and the maps skipping no value of `g`, composition with `g` is final from
a bar index, and the cellular maps form a full subcategory along which a diagram is left extended
if at each of these maps the value is the colimit over the cellular maps actively under it. Then
the bar construction of a pullback along `g` has the colimit of that of the section.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Limits

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ} {k' k : MultiSimplex n}

/-- The maps into `k` from a class with the end points of `φ`. -/
def underShape (P : ObjectProperty (Over k)) (φ : one n ⟶ k) : ObjectProperty (ActiveOver k) :=
  fun ξ ↦ P ξ.obj ∧ endsMap ξ.obj.left ≫ ξ.obj.hom = φ

/-- These maps, with `φ` as cone point. -/
def underCylinder (P : ObjectProperty (Over k)) (φ : one n ⟶ k) :
    Fin 2 × (underShape P φ).FullSubcategoryᵒᵖ ⥤ (ActiveOver k)ᵒᵖ :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (NatTrans.op
    ({ app := fun ξ ↦
        (⟨Over.homMk (endsMap ξ.obj.obj.left) ξ.property.2, fun _ ↦ ⟨rfl, rfl⟩⟩ :
          (⟨Over.mk φ⟩ : ActiveOver k) ⟶ ξ.obj)
       naturality := fun _ _ h ↦ InducedWideCategory.Hom.ext (Over.OverMorphism.ext
        ((Category.id_comp _).trans (endsMap_comp h.hom.2).symm)) } :
      (Functor.const (underShape P φ).FullSubcategory).obj (⟨Over.mk φ⟩ : ActiveOver k) ⟶
        (underShape P φ).ι)))

variable {P : ObjectProperty (Over k)} {φ : one n ⟶ k} (hP : cellularOver k ≤ P)

/-- The bar index among these maps. -/
def barToUnder : (BarIndex φ)ᵒᵖ ⥤ (underShape P φ).FullSubcategoryᵒᵖ :=
  (ObjectProperty.ιOfLE (P := barShape φ) (P' := underShape P φ)
    fun _ hψ ↦ ⟨hP _ hψ.1, hψ.2⟩).op

instance : (barToUnder hP (φ := φ)).Full :=
  (ObjectProperty.fullyFaithfulιOfLE (fun _ hψ ↦ (⟨hP _ hψ.1, hψ.2⟩ : underShape P φ _) :
    barShape φ ≤ underShape P φ)).op.full

instance : (barToUnder hP (φ := φ)).Faithful :=
  (ObjectProperty.fullyFaithfulιOfLE (fun _ hψ ↦ (⟨hP _ hψ.1, hψ.2⟩ : underShape P φ _) :
    barShape φ ≤ underShape P φ)).op.faithful

theorem injective_barToUnder : Function.Injective (barToUnder hP (φ := φ)).obj := fun x y h ↦ by
  obtain ⟨⟨x, _⟩⟩ := x
  obtain ⟨⟨y, _⟩⟩ := y
  obtain rfl : x = y := congrArg (fun z ↦ z.unop.obj) h
  rfl

/-- The bar index over one of these maps as the cellular maps actively under it. -/
def commaToActiveUnder (d : (underShape P φ).FullSubcategoryᵒᵖ) :
    CostructuredArrow (barToUnder hP) d ⥤
      (activeUnder (op d.unop.obj.obj)).FullSubcategory where
  obj x := ⟨CostructuredArrow.mk (Y := op ((barInclusion φ).obj x.left.unop))
    (x.hom.unop.hom.1).op, x.hom.unop.hom.2⟩
  map f := ObjectProperty.homMk (CostructuredArrow.homMk ((barInclusion φ).op.map f.left)
    (Quiver.Hom.unop_inj (congrArg (fun h ↦ h.unop.hom.1) (CostructuredArrow.w f))))

instance (d : (underShape P φ).FullSubcategoryᵒᵖ) : (commaToActiveUnder hP d).Faithful where
  map_injective h := CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
    (InducedWideCategory.Hom.ext (congrArg (fun f ↦ f.hom.left.unop.hom) h))))

instance (d : (underShape P φ).FullSubcategoryᵒᵖ) : (commaToActiveUnder hP d).Full where
  map_surjective {x y} f := by
    have hw : ((commaToActiveUnder hP d).obj y).obj.hom.unop ≫ f.hom.left.unop.hom =
        ((commaToActiveUnder hP d).obj x).obj.hom.unop :=
      congrArg Quiver.Hom.unop (CostructuredArrow.w f.hom)
    have ha : IsActive (((commaToActiveUnder hP d).obj y).obj.hom.unop.left ≫
        f.hom.left.unop.hom.left) :=
      (congrArg (fun h : d.unop.obj.obj ⟶ x.left.unop.obj.obj ↦ IsActive h.left) hw).mpr
        ((commaToActiveUnder hP d).obj x).property
    let v : y.left.unop ⟶ x.left.unop := ObjectProperty.homMk
      ⟨f.hom.left.unop.hom, IsActive.of_comp ((commaToActiveUnder hP d).obj y).property ha⟩
    exact ⟨CostructuredArrow.homMk v.op (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
      (InducedWideCategory.Hom.ext hw))), rfl⟩

instance (d : (underShape P φ).FullSubcategoryᵒᵖ) : (commaToActiveUnder hP d).EssSurj where
  mem_essImage X := by
    have hu : IsActive X.obj.hom.unop.left := X.property
    let γ : BarIndex φ := ⟨⟨X.obj.left.unop.obj⟩, X.obj.left.unop.property,
      (congrArg (· ≫ X.obj.left.unop.obj.hom) (endsMap_comp hu).symm).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (endsMap _ ≫ ·) (Over.w X.obj.hom.unop)).trans d.unop.property.2))⟩
    let v : d.unop ⟶ (ObjectProperty.ιOfLE (P := barShape φ) (P' := underShape P φ)
        fun ψ hψ ↦ ⟨hP _ hψ.1, hψ.2⟩).obj γ :=
      ObjectProperty.homMk (⟨X.obj.hom.unop, hu⟩ : d.unop.obj ⟶ γ.obj)
    exact ⟨CostructuredArrow.mk (S := barToUnder hP) (Y := op γ) v.op, ⟨Iso.refl _⟩⟩

instance (d : (underShape P φ).FullSubcategoryᵒᵖ) : (commaToActiveUnder hP d).IsEquivalence where

/-- The nerve of the cellular maps actively under `d` is weakly contractible: every one maps
uniquely to the span. -/
theorem isWeakEquivalence_terminalFrom_nerve_activeUnder (d : (Over k)ᵒᵖ) :
    IsWeakEquivalence (terminal.from (nerve (activeUnder d).FullSubcategory)) := by
  let h := d.unop.hom
  let x : (cellularOver k).FullSubcategory :=
    ⟨Over.mk (spanIncl h), isCellular_of_isInert (isInert_spanIncl h)⟩
  let e : d.unop ⟶ x.obj := Over.homMk (toSpan h) (toSpan_comp h)
  let X₀ : (activeUnder d).FullSubcategory :=
    ⟨CostructuredArrow.mk (Y := op x) e.op, isActive_toSpan h⟩
  have hu : ∀ X : (activeUnder d).FullSubcategory, ∃! v : X₀ ⟶ X, True := fun X ↦ by
    have ha : IsActive X.obj.hom.unop.left := X.property
    have he := fun i ↦ ha.comp_apply_ends X.obj.left.unop.obj.hom i
    have hw : X.obj.hom.unop.left ≫ X.obj.left.unop.obj.hom = h := Over.w X.obj.hom.unop
    obtain ⟨v, hv⟩ := exists_comp_spanIncl h X.obj.left.unop.obj.hom
      (fun i ↦ ((he i).1.trans
        (congrArg (fun f : d.unop.left ⟶ k ↦ (f i).toOrderHom 0) hw)).ge)
      fun i ↦ ((he i).2.trans
        (congrArg (fun f : d.unop.left ⟶ k ↦ (f i).toOrderHom (Fin.last _)) hw)).le
    let q : X.obj.left.unop ⟶ x := ObjectProperty.homMk (Over.homMk v hv)
    refine ⟨ObjectProperty.homMk (CostructuredArrow.homMk q.op (Quiver.Hom.unop_inj
      (Over.OverMorphism.ext (comp_spanIncl_cancel (g := h) ?_)))), trivial, fun w _ ↦ ?_⟩
    · show (X.obj.hom.unop.left ≫ v) ≫ spanIncl h = toSpan h ≫ spanIncl h
      rw [Category.assoc, hv, toSpan_comp]
      exact Over.w X.obj.hom.unop
    · exact ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj
        (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (comp_spanIncl_cancel (g := h)
          ((Over.w w.hom.left.unop.hom).trans hv.symm))))))
  choose v hv hv' using hu
  exact isWeakEquivalence_terminalFrom_nerve_of_natTrans ((Functor.const _).obj X₀) X₀
    { app := fun X ↦ v X
      naturality := fun X X' f ↦ (Category.id_comp (v X')).trans (hv' X' (v X ≫ f) trivial).symm }
    (𝟙 _)

theorem commaProj_comp_underCylinder (d : (underShape P φ).FullSubcategoryᵒᵖ) :
    NerveSection.commaProj (barToUnder hP) d ⋙ (underShape P φ).ι.op =
      (𝟭 (Fin 2)).prod (commaToActiveUnder hP d) ⋙ activeCylinder (op d.unop.obj.obj) := by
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

theorem barCylinder_eq_underCylinder :
    barCylinder φ = (𝟭 (Fin 2)).prod (barToUnder hP) ⋙ underCylinder P φ := by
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

variable {g : k' ⟶ k} {φ' : one n ⟶ k'}

/-- Composition with `g` from a bar index to the maps skipping no value of `g`. -/
def barToNoSkip (hg : ∀ i, Function.Injective (g i).toOrderHom) :
    (BarIndex φ')ᵒᵖ ⥤ (underShape (noSkipOver g) (φ' ≫ g)).FullSubcategoryᵒᵖ :=
  (ObjectProperty.lift (underShape (noSkipOver g) (φ' ≫ g))
    ((barShape φ').ι ⋙ activeOverMap g) fun β ↦
      ⟨noSkipOver_comp hg β.property.1,
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) β.property.2)⟩).op

/-- These maps as arrows under `φ`. -/
def underToComma :
    (underShape P φ).FullSubcategoryᵒᵖ ⥤ CostructuredArrow P.ι.op (op (Over.mk φ)) where
  obj ξ := CostructuredArrow.mk (Y := op (⟨ξ.unop.obj.obj, ξ.unop.property.1⟩ : P.FullSubcategory))
    (Over.homMk (endsMap ξ.unop.obj.obj.left) ξ.unop.property.2 :
      Over.mk φ ⟶ ξ.unop.obj.obj).op
  map {ξ ξ'} f :=
    let q : (⟨ξ'.unop.obj.obj, ξ'.unop.property.1⟩ : P.FullSubcategory) ⟶
        ⟨ξ.unop.obj.obj, ξ.unop.property.1⟩ := ObjectProperty.homMk f.unop.hom.1
    CostructuredArrow.homMk q.op (Quiver.Hom.unop_inj (Over.OverMorphism.ext
      (endsMap_comp (g := f.unop.hom.1.left) f.unop.hom.2)))

instance : (underToComma (P := P) (φ := φ)).Faithful where
  map_injective h := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext
    (congrArg (fun f ↦ f.left.unop.hom) h)))

instance : (underToComma (P := P) (φ := φ)).Full where
  map_surjective {ξ ξ'} f := by
    have hw : (underToComma.obj ξ').hom.unop ≫ f.left.unop.hom =
        (underToComma.obj ξ).hom.unop := congrArg Quiver.Hom.unop (CostructuredArrow.w f)
    have he : IsActive (endsMap ξ'.unop.obj.obj.left) := fun _ ↦ ⟨rfl, rfl⟩
    have ha : IsActive (endsMap ξ'.unop.obj.obj.left ≫ f.left.unop.hom.left) :=
      (congrArg (fun h ↦ IsActive h.left) hw).mpr fun _ ↦ ⟨rfl, rfl⟩
    let v : ξ'.unop ⟶ ξ.unop := ObjectProperty.homMk ⟨f.left.unop.hom, IsActive.of_comp he ha⟩
    exact ⟨v.op, rfl⟩

/-- For injective `g`, composition with `g` is final into the maps skipping no value of `g`. -/
theorem isWeakEquivalence_nerve_barToNoSkip (hg : ∀ i, Function.Injective (g i).toOrderHom)
    (l : (underShape (noSkipOver g) (φ' ≫ g)).FullSubcategoryᵒᵖ) :
    IsWeakEquivalence
      (terminal.from (nerve (StructuredArrow l (barToNoSkip hg (φ' := φ'))))) :=
  isWeakEquivalence_terminalFrom_nerve_of_isEquivalence
    (StructuredArrow.post l (barToNoSkip hg) underToComma)
    (isWeakEquivalence_nerve_barPush_of_injective hg (underToComma.obj l))

theorem barCylinder_comp_activeOverMap_noSkip (hg : ∀ i, Function.Injective (g i).toOrderHom) :
    barCylinder φ' ⋙ (activeOverMap g).op =
      (𝟭 (Fin 2)).prod (barToNoSkip hg) ⋙ underCylinder (noSkipOver g) (φ' ≫ g) := by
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

end MultiSimplex

/-- The end of a cylinder of a diagram with constant end. -/
theorem NerveSection.ι₁_cylinderMap {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    {k : MultiSimplex n} {K : Type} [SmallCategory K]
    (s : NerveSection (nerveMap (Over.forget k).op) F)
    (T : Fin 2 × K ⥤ (MultiSimplex.ActiveOver k)ᵒᵖ) (p : (MultiSimplex.ActiveOver k)ᵒᵖ)
    (hobj : ∀ x, T.obj (1, x) = p) [Subsingleton (p ⟶ p)] :
    SSet.ι₁ ≫ s.cylinderMap T = SSet.const (s.activePush.app _ ⟨ComposableArrows.mk₀ p⟩) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  refine Eq.trans (app_eq_map_const s.activePush ((SSet.uliftFunctor.{u, 0}.map (nerveMap T)).app m
    ((nerveCylinder K).app m ((SSet.ι₁ : _ ⟶ _ ⊗ Δ[1]).app m σ))) p (fun i ↦ hobj _) ?_) ?_
  · intro i j f
    have : ∀ {a b : (MultiSimplex.ActiveOver k)ᵒᵖ}, a = p → b = p → ∀ u v : a ⟶ b, u = v := by
      rintro a b rfl rfl u v
      exact Subsingleton.elim u v
    exact this (hobj _) (hobj _) _ _
  · rfl

open MultiSimplex in
/-- The start of the cylinder on the maps with given end points from a class. -/
theorem NerveSection.ι₀_cylinderMap_underCylinder {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    {k : MultiSimplex n} (s : NerveSection (nerveMap (Over.forget k).op) F)
    (P : ObjectProperty (Over k)) (φ : one n ⟶ k) :
    SSet.ι₀ ≫ s.cylinderMap (underCylinder P φ) =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (underShape P φ).ι.op) ≫ s.activePush := by
  rw [s.cylinderMap_eq, underCylinder, ← Category.assoc (nerveCylinder _),
    ← Category.assoc SSet.ι₀, ι₀_nerveCylinder_mk₁]

open MultiSimplex in
/-- For injective `g`, if at every map skipping no value of `g` with the end points of `φ' ≫ g`
the cylinder of the cellular maps actively under it is sent to a colimit, then the bar
constructions at `φ' ≫ g` and of the pullback along `g` at `φ'` are colimits at the same time. -/
theorem isColimitCylinder_barMap_pullback_iff
    {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k' k : MultiSimplex n} {Y : SSet.{u}}
    [SSet.Quasicategory Y]
    (s : NerveSection (nerveMap (Over.forget k).op) F) (G : F.obj (op (one n)) ⟶ Y)
    {g : k' ⟶ k} (hg : ∀ i, Function.Injective (g i).toOrderHom) (φ' : one n ⟶ k')
    (hξ : ∀ ξ : ActiveOver k, underShape (noSkipOver g) (φ' ≫ g) ξ →
      SSet.IsColimitCylinder (s.cylinderMap (activeCylinder (op ξ.obj)) ≫ G)
        ((s.activePush ≫ G).app _ ⟨ComposableArrows.mk₀ (op ξ)⟩)) :
    SSet.IsColimitCylinder (barMap s (φ' ≫ g) ≫ G)
        ((s.activePush ≫ G).app _ ⟨ComposableArrows.mk₀ (op (⟨Over.mk (φ' ≫ g)⟩ : ActiveOver k))⟩) ↔
      SSet.IsColimitCylinder
        (barMap (k := k') (s.pullback (nerveMap (Over.map g).op)) φ' ≫ G)
        ((s.activePush ≫ G).app _
            ⟨ComposableArrows.mk₀ (op (⟨Over.mk (φ' ≫ g)⟩ : ActiveOver k))⟩) := by
  let φ := φ' ≫ g
  let hle := cellularOver_le_noSkipOver g
  let j : (BarIndex φ)ᵒᵖ ⥤ (underShape (noSkipOver g) φ).FullSubcategoryᵒᵖ := barToUnder hle
  let T := underCylinder (noSkipOver g) φ
  let c := s.cylinderMap T ≫ G
  let z := (s.activePush ≫ G).app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (op (⟨Over.mk φ⟩ : ActiveOver k))⟩
  have hc : SSet.ι₁ ≫ c = SSet.const z := by
    rw [← Category.assoc, s.ι₁_cylinderMap T (op ⟨Over.mk φ⟩) fun _ ↦ rfl, SSet.const_comp]
    rfl
  have hj : SSet.IsColimitCylinder (SSet.uliftFunctor.{u, 0}.map (nerveMap j) ▷ Δ[1] ≫ c) z ↔
      SSet.IsColimitCylinder c z := by
    refine SSet.IsColimitCylinder.precomp_iff hc _ fun H H' h ↦ ?_
    have e₀ : SSet.ι₀ ≫ c = SSet.uliftFunctor.{u, 0}.map (nerveMap (underShape _ φ).ι.op) ≫
        s.activePush ≫ G := by
      rw [← Category.assoc, NerveSection.ι₀_cylinderMap_underCylinder, Category.assoc]
    revert H H' h
    rw [e₀]
    intro H H' h
    refine isColimitCocone_reindex_of_leftExtended j (injective_barToUnder hle) _
      (fun d x ↦ isColimitCylinder_const
        (isWeakEquivalence_terminalFrom_nerve_of_isEquivalence (commaToActiveUnder hle d)
          (isWeakEquivalence_terminalFrom_nerve_activeUnder _)) x) (fun d ↦ ?_) H H' h
    have hd := (hξ d.unop.obj d.unop.property).precomp
      (SSet.uliftFunctor.{u, 0}.map (nerveMap (commaToActiveUnder hle d)))
      fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final _
        (fun l ↦ isWeakEquivalence_nerve_structuredArrow_of_isEquivalence _ l) H H'
    rw [← Category.assoc, NerveSection.whiskerRight_cylinderMap,
      ← commaProj_comp_underCylinder] at hd
    exact hd
  have hΦ : SSet.IsColimitCylinder
      (SSet.uliftFunctor.{u, 0}.map (nerveMap (barToNoSkip hg (φ' := φ'))) ▷ Δ[1] ≫ c) z ↔
      SSet.IsColimitCylinder c z :=
    SSet.IsColimitCylinder.precomp_iff hc _ fun H H' ↦
      SSet.coconeSpace_o.isColimitCocone_reindex_final _
        (isWeakEquivalence_nerve_barToNoSkip hg) H H'
  rw [← Category.assoc, NerveSection.whiskerRight_cylinderMap,
    ← barCylinder_eq_underCylinder] at hj
  rw [← Category.assoc, NerveSection.whiskerRight_cylinderMap,
    ← barCylinder_comp_activeOverMap_noSkip] at hΦ
  exact hj.trans hΦ.symm

end Canon
