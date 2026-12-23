import Canon.CobordismLurie.AnyUniverse.Proofs.Descent.SymmetricMonoidal
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Duals

/-!
# Subdiagrams of maps of diagrams

A map of `Γ`-objects is one diagram of spaces on a larger index category.  Its subdiagrams onto
which countable diagrams retract have such ends.  So when the two `Γ`-objects are symmetric monoidal
complete n-fold Segal spaces, or have duals, these subdiagrams are maps of such `Γ`-objects.

## Main definitions

* `CobordismLurie.AnyUniverse.mapEnd`, `CobordismLurie.AnyUniverse.mapArrow`: the ends of a diagram
  on `MapIndex n` and the map between them.
* `CobordismLurie.AnyUniverse.mapDiagram`: the diagram of a map of `Γ`-objects.

## Main results

* `CobordismLurie.AnyUniverse.RetractsCountable.slice`
* `CobordismLurie.AnyUniverse.RetractsCountable.isSymmetricMonoidalComplete_curry`,
  `CobordismLurie.AnyUniverse.RetractsCountable.hasDuals_curry`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismLurie.AnyUniverse

section Restrict

variable {C C' : Type} [SmallCategory C] [SmallCategory C'] [CountableCategory C]
  [CountableCategory C']

/-- **Retraction of countable subfunctors passes to restrictions along functors.** -/
theorem RetractsCountable.restrict (a : C' ⥤ C) {F : C ⥤ Type u} {Y : Subfunctor F}
    (hY : RetractsCountable Y) {Y' : Subfunctor (a ⋙ F)} (h : ∀ c, Y'.obj c = Y.obj (a.obj c)) :
    RetractsCountable Y' := by
  intro Z hZ
  let Z' : Subfunctor F :=
    { obj := fun c ↦
        Set.range fun p : Σ (c' : C') (_ : a.obj c' ⟶ c), Z.obj c' ↦ F.map p.2.1 p.2.2.1
      map := by
        rintro c d f _ ⟨⟨c', g, x⟩, rfl⟩
        exact ⟨⟨c', g ≫ f, x⟩, Functor.map_comp_apply F g f _⟩ }
  have hZ' : ∀ c, (Z'.obj c).Countable := fun c ↦ by
    have := fun c' ↦ Set.countable_coe_iff.2 (hZ c')
    exact Set.countable_range _
  have hm : ∀ c (x : Z.obj c), x.1 ∈ Z'.obj (a.obj c) := fun c x ↦
    ⟨⟨c, 𝟙 _, x⟩, Functor.map_id_apply F _ _⟩
  obtain ⟨r, hr⟩ := hY Z' hZ'
  refine ⟨{ app := fun c ↦ ↾fun x ↦ ⟨(r.app (a.obj c) ⟨x.1, hm c x⟩).1, ?_⟩
            naturality := fun c d f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_ },
    fun c x hx ↦ hr (a.obj c) ⟨x.1, hm c x⟩ ((h c).symm ▸ hx)⟩
  · rw [h]
    exact (r.app (a.obj c) ⟨x.1, hm c x⟩).2
  · exact (congrArg Subtype.val (NatTrans.naturality_apply r (a.map f) ⟨x.1, hm c x⟩) :)

end Restrict

section Slice

variable {D : Type} [SmallCategory D] {P : Fin 2 × D ⥤ SSet.{u}}

/-- The walking arrow is countable. -/
instance countableCategory_fin_two : CountableCategory (Fin 2) where
  countableObj := inferInstance
  countableHom a b := inferInstanceAs (Countable (ULift (PLift (a ≤ b))))

/-- One end of a subdiagram of a map of diagrams. -/
def SubDiagram.slice (Y : SubDiagram P) (b : Fin 2) : SubDiagram (Prod.sectR b D ⋙ P) where
  obj c := Y.obj ((b, c.1), c.2)
  map {c c'} f := Y.map (U := ((b, c.1), c.2)) (V := ((b, c'.1), c'.2)) ((𝟙 b, f.1), f.2)

/-- Countable diagrams retract onto the ends when they do onto the subdiagram. -/
theorem RetractsCountable.slice [CountableCategory D] {Y : SubDiagram P} (hY : RetractsCountable Y)
    (b : Fin 2) : RetractsCountable (Y.slice b) :=
  hY.restrict (C' := D × SimplexCategoryᵒᵖ) ((Prod.sectR b D).prod (𝟭 _)) fun _ ↦ rfl

end Slice

section Gamma

variable {n : ℕ} {U : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} {S : SubDiagram U}

/-- Retracting subdiagrams keep symmetric monoidal complete n-fold Segal spaces. -/
theorem RetractsCountable.isSymmetricMonoidalComplete_curry (hS : RetractsCountable S)
    (h : IsSymmetricMonoidalComplete (Functor.curry.obj U)) :
    IsSymmetricMonoidalComplete (Functor.curry.obj S.diagram) := by
  have hK : ∀ d, SSet.KanComplex (U.obj d) := fun d ↦ (h.2 d.1).2.1 d.2.unop
  exact ⟨hS.isSymmetricMonoidal_curry hK h.1, fun m ↦ ⟨hS.isNFoldSegal_curry hK (h.2 m).1,
    fun k ↦ hS.kanComplex hK (m, op k),
    fun i ↦ hS.satisfiesCSS_curry hK (h.2 m).1 ((h.2 m).2.2 i)⟩⟩

/-- Retracting subdiagrams keep duals. -/
theorem RetractsCountable.hasDuals_curry (hS : RetractsCountable S)
    (h : HasDuals (Functor.curry.obj U)) : HasDuals (Functor.curry.obj S.diagram) :=
  ⟨RetractsCountable.admitsAdjoints hasSupportedLevels_barAt hS h.1, fun j hj hjn ↦
    RetractsCountable.admitsAdjoints (hasSupportedLevels_valueAt (1 : ℕ)) hS (h.2 j hj hjn)⟩

end Gamma

section Parts

variable {n : ℕ}

/-- The indices of a map of `Γ`-objects. -/
abbrev MapIndex (n : ℕ) : Type := Fin 2 × (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)

/-- The source (`b = 0`) and target (`b = 1`) of a map of `Γ`-objects. -/
def mapEnd (b : Fin 2) : (MapIndex n ⥤ SSet.{u}) ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  (Functor.whiskeringLeft _ _ _).obj (Prod.sectR b _) ⋙ Functor.curry

/-- The step from the source to the target. -/
def mapStep (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    ((0, d) : MapIndex n) ⟶ (1, d) :=
  (homOfLE (Fin.zero_le 1), 𝟙 d)

/-- The map of `Γ`-objects. -/
def mapArrow (P : MapIndex n ⥤ SSet.{u}) : (mapEnd 0).obj P ⟶ (mapEnd 1).obj P :=
  Functor.curry.map
    { app := fun d ↦ P.map (mapStep d)
      naturality := fun _ _ f ↦ (P.map_comp _ _).symm.trans
        ((congrArg P.map (Prod.ext (Subsingleton.elim _ _)
          ((Category.comp_id f).trans (Category.id_comp f).symm))).trans (P.map_comp _ _)) }

/-- The map of `Γ`-objects is natural in the diagram. -/
theorem mapArrow_naturality {P Q : MapIndex n ⥤ SSet.{u}} (f : P ⟶ Q) :
    mapArrow P ≫ (mapEnd 1).map f = (mapEnd 0).map f ≫ mapArrow Q :=
  NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun k ↦ f.naturality (mapStep (m, k))))

end Parts

section MapDiagram

variable {n : ℕ} {E D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (π : E ⟶ D)

/-- A map of `Γ`-objects as one diagram. -/
def mapDiagram : MapIndex n ⥤ SSet.{u} :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (Functor.uncurry.map π))

/-- The diagram of a map on its source. -/
theorem mapDiagram_map_source {d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} (f : d ⟶ d') :
    (mapDiagram π).map ((𝟙 0, f) : ((0, d) : MapIndex n) ⟶ (0, d')) =
      (Functor.uncurry.obj E).map f := by
  change ((ComposableArrows.mk₁ (Functor.uncurry.map π)).map (𝟙 0)).app _ ≫
    (Functor.uncurry.obj E).map f = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The diagram of a map on its target. -/
theorem mapDiagram_map_target {d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} (f : d ⟶ d') :
    (mapDiagram π).map ((𝟙 1, f) : ((1, d) : MapIndex n) ⟶ (1, d')) =
      (Functor.uncurry.obj D).map f := by
  change ((ComposableArrows.mk₁ (Functor.uncurry.map π)).map (𝟙 1)).app _ ≫
    (Functor.uncurry.obj D).map f = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The source of the diagram of a map is the source of the map. -/
def mapDiagram.sourceIso : (mapEnd 0).obj (mapDiagram π) ≅ E :=
  Functor.curry.mapIso (NatIso.ofComponents (F := Prod.sectR 0 _ ⋙ mapDiagram π)
    (fun _ ↦ Iso.refl _) fun f ↦ (Category.comp_id _).trans
      ((mapDiagram_map_source π f).trans (Category.id_comp _).symm)) ≪≫
    (Functor.currying.unitIso.app E).symm

/-- The target of the diagram of a map is the target of the map. -/
def mapDiagram.targetIso : (mapEnd 1).obj (mapDiagram π) ≅ D :=
  Functor.curry.mapIso (NatIso.ofComponents (F := Prod.sectR 1 _ ⋙ mapDiagram π)
    (fun _ ↦ Iso.refl _) fun f ↦ (Category.comp_id _).trans
      ((mapDiagram_map_target π f).trans (Category.id_comp _).symm)) ≪≫
    (Functor.currying.unitIso.app D).symm

/-- The arrow of the diagram of a map is the map. -/
theorem mapArrow_mapDiagram : mapArrow (mapDiagram π) ≫ (mapDiagram.targetIso π).hom =
    (mapDiagram.sourceIso π).hom ≫ π := by
  refine NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun k ↦ ?_))
  have h : (mapDiagram π).map (mapStep (m, k)) = (π.app m).app k := by
    change ((Functor.uncurry.map π).app (m, k)) ≫ (Functor.uncurry.obj D).map (𝟙 (m, k)) = _
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  refine Eq.trans (b := (mapDiagram π).map (mapStep (m, k))) ?_ (h.trans ?_)
  · exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)
  · exact ((congrArg (· ≫ _) (Category.comp_id _)).trans (Category.id_comp _)).symm

end MapDiagram

end CobordismLurie.AnyUniverse

end
