/-
Composition of a dicategory object and the companion systems of its bicategories of morphisms.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.CompanionSystem
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.CompositionCells
import Canon.Lemmas.StatementNotions.Tricategory.BifunctorCompanions

/-!
# Composition and companions in a dicategory object

Composition in a dicategory object is compatible with the companion systems of the bicategories of
morphisms: two companions side by side are the companion of the composite.

## Main definitions

* `StatementNotions.HomBicategory.besideIso`: two isomorphisms of 2-cells side by side.
* `StatementNotions.HomBicategory.companionBeside`: two companions side by side are a companion.
* `StatementNotions.HomBicategory.bifunctorCompanions`: the compatibility of composition.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory
open scoped CategoryTheory.Prod

namespace StatementNotions.HomBicategory

open CellClasses

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c : ZeroCell C}
  {D E D' E' D'' E'' : HomBicategory C a b} {F H F' H' F'' H'' : HomBicategory C b c}

section

variable {f : D ⟶ E} {f' : D' ⟶ E'} {g : F ⟶ H} {g' : F' ⟶ H'}

/-- Two 2-morphisms side by side are the source of an interchange. -/
theorem beside_val (f : D ⟶ E) (g : F ⟶ H) (w : C.tgt₀ (C.tgt₁ f.1) = C.src₀ (C.src₁ g.1)) :
    (beside f g).1 = C.switchSrc.toFunctor.obj ⟨f.1, g.1, w⟩ :=
  compV_left_above f.2.2 g.2.1 (composableR f F) (composableL E g) _
    ((composableR f F).trans (congrArg C.src₀ g.2.1.symm))

/-- Two isomorphisms of 2-cells side by side, the left one above. -/
def besideIso (p : f.1 ≅ f'.1) (q : g.1 ≅ g'.1)
    (w : IsEqUpTo (C.t₀.toFunctor.map (C.t₁.toFunctor.map p.hom))
      (C.s₀.toFunctor.map (C.s₁.toFunctor.map q.hom))) : (beside f g).1 ≅ (beside f' g').1 :=
  eqToIso (beside_val f g w.left) ≪≫
    C.switchSrc.toFunctor.mapIso (StrictPullback.isoMk (x := ⟨f.1, g.1, w.left⟩)
      (y := ⟨f'.1, g'.1, w.right⟩) p q (w.comm _ _)) ≪≫
    eqToIso (beside_val f' g' w.right).symm

variable {φ : Tight D D'} {ψ : Tight E E'} {θ : Tight F F'} {χ : Tight H H'}

/-- Over isomorphisms of 1-cells, in terms of them. -/
theorem besideIso_hom {p : f.1 ≅ f'.1} {q : g.1 ≅ g'.1} (hp : IsOver φ.1.hom ψ.1.hom p.hom)
    (hq : IsOver θ.1.hom χ.1.hom q.hom) (w) : (besideIso p q w).hom = besideOver hp hq :=
  eq_of_isEqUpTo ((isEqUpTo_eqToIso_trans _ _ _).trans
    (IsEqUpTo.map (isEqUpTo_strictPullback (F := C.t₁.toFunctor) (G := C.s₁.toFunctor)
      ((isEqUpTo_strictPullback (F := (C.t₁ ≫ C.t₀).toFunctor) (G := C.s₀.toFunctor)
        (isEqUpTo_refl p.hom) hq.1).map C.whiskerR.toFunctor)
      ((isEqUpTo_strictPullback (F := C.t₀.toFunctor) (G := (C.s₁ ≫ C.s₀).toFunctor)
        hp.2 (isEqUpTo_refl q.hom)).map C.whiskerL.toFunctor)) C.vcomp.toFunctor))

end

/-- An identity is over identities. -/
theorem isOver_refl_id (f : D ⟶ E) : IsOver (Tight.refl D).1.hom (Tight.refl E).1.hom (𝟙 f.1) :=
  isOver_id f

/-- Identities side by side. -/
theorem besideOver_id (f : D ⟶ E) (g : F ⟶ H) :
    besideOver (isOver_refl_id f) (isOver_refl_id g) = 𝟙 (beside f g).1 :=
  (congrArg C.vcomp.toFunctor.map (StrictPullback.hom_ext (C.whiskerR.toFunctor.map_id _)
    (C.whiskerL.toFunctor.map_id _))).trans (C.vcomp.toFunctor.map_id _)

/-- Composites side by side. -/
theorem besideOver_comp {f : D ⟶ E} {f' : D' ⟶ E'} {f'' : D'' ⟶ E''} {g : F ⟶ H} {g' : F' ⟶ H'}
    {g'' : F'' ⟶ H''} {p : f.1 ⟶ f'.1} {p' : f'.1 ⟶ f''.1} {q : g.1 ⟶ g'.1} {q' : g'.1 ⟶ g''.1}
    {φ : Tight D D'} {ψ : Tight E E'} {θ : Tight F F'} {χ : Tight H H'} {φ' : Tight D' D''}
    {ψ' : Tight E' E''} {θ' : Tight F' F''} {χ' : Tight H' H''} (hp : IsOver φ.1.hom ψ.1.hom p)
    (hq : IsOver θ.1.hom χ.1.hom q) (hp' : IsOver φ'.1.hom ψ'.1.hom p')
    (hq' : IsOver θ'.1.hom χ'.1.hom q') : besideOver hp hq ≫ besideOver hp' hq' =
      besideOver (φ := φ.trans φ') (ψ := ψ.trans ψ') (θ := θ.trans θ') (χ := χ.trans χ')
        (hp.comp hp') (hq.comp hq') := by
  refine stack_comp _ _ _ ?_ ?_
  · exact (C.whiskerR.toFunctor.map_comp _ _).symm
  · exact (C.whiskerL.toFunctor.map_comp _ _).symm

/-- The isomorphism from an identity to a companion is over isomorphisms over identities. -/
theorem Tight.isOver_refl_arrow (φ : Tight D D') :
    IsOver (Tight.refl D).1.hom φ.1.hom φ.arrow.hom :=
  φ.isOver_arrow

/-- Two companions side by side, in place of identities. -/
def companionsBeside (φ : Tight D D') (θ : Tight F F') :
    (beside (𝟙 D) (𝟙 F)).1 ≅ (beside φ.companion θ.companion).1 :=
  besideIso φ.arrow θ.arrow ((φ.isOver_refl_arrow.right (Tight.refl F)).trans
    (θ.isOver_refl_arrow.1.map C.s₀.toFunctor).symm)

/-- They are two morphisms side by side. -/
theorem companionsBeside_hom (φ : Tight D D') (θ : Tight F F') : (companionsBeside φ θ).hom =
    besideOver φ.isOver_refl_arrow θ.isOver_refl_arrow :=
  besideIso_hom _ _ _

/-- Identities compose to an identity. -/
theorem Tight.refl_hcomp (D : HomBicategory C a b) (F : HomBicategory C b c) :
    (Tight.refl D).hcomp (Tight.refl F) = Tight.refl (HomBicategory.hcomp D F) :=
  Subtype.ext (Iso.ext (C.hcomp.toFunctor.map_id _))

/-- They are over an identity and the composite. -/
theorem isOver_companionsBeside (φ : Tight D D') (θ : Tight F F') :
    IsOver (Iso.refl (HomBicategory.hcomp D F).1).hom (φ.hcomp θ).1.hom
      (companionsBeside φ θ).hom := by
  rw [companionsBeside_hom]
  exact (isOver_besideOver φ.isOver_refl_arrow θ.isOver_refl_arrow).congr
    (congrArg (fun ξ => ξ.1.hom) (Tight.refl_hcomp D F)) rfl

/-- Composites of composites. -/
theorem Tight.trans_hcomp (φ : Tight D D') (φ' : Tight D' D'') (θ : Tight F F')
    (θ' : Tight F' F'') : (φ.trans φ').hcomp (θ.trans θ') = (φ.hcomp θ).trans (φ'.hcomp θ') :=
  Subtype.ext (Iso.ext (C.hcomp.toFunctor.map_comp
    (X := ⟨D.1, F.1, HomBicategory.composable D F⟩)
    (Y := ⟨D'.1, F'.1, HomBicategory.composable D' F'⟩)
    (Z := ⟨D''.1, F''.1, HomBicategory.composable D'' F''⟩) ⟨φ.1.hom, θ.1.hom, _⟩
      ⟨φ'.1.hom, θ'.1.hom, _⟩))

/-- Two companions side by side are the companion of the composite. -/
def companionBeside (φ : Tight D D') (θ : Tight F F') :
    beside φ.companion θ.companion ≅ (φ.hcomp θ).companion :=
  ofCellIso ((companionsBeside φ θ).symm ≪≫ toCellIso ((composition C a b c).mapId (D, F)) ≪≫
    (φ.hcomp θ).arrow) (((isOver_companionsBeside φ θ).inv.comp
      ((isOver_val (D := HomBicategory.hcomp D F) (E := HomBicategory.hcomp D F)
        ((composition C a b c).mapId (D, F)).hom).comp (φ.hcomp θ).isOver_arrow)).congr
          (by simp) (by simp))

/-- This comparison corresponds to that of composition at identities. -/
theorem corresponds_companionBeside (φ : Tight D D') (θ : Tight F F') :
    Corresponds (besideOver φ.isOver_refl_arrow θ.isOver_refl_arrow) (φ.hcomp θ).arrow.hom
      ((composition C a b c).mapId (D, F)).hom (companionBeside φ θ).hom := by
  rw [← companionsBeside_hom]
  show (toCellIso ((composition C a b c).mapId (D, F))).hom ≫ _ = (companionsBeside φ θ).hom ≫
    (companionsBeside φ θ).inv ≫ _
  rw [Iso.hom_inv_id_assoc]
  rfl

/-- Companions of identities side by side. -/
theorem companionBeside_id (D : HomBicategory C a b) (F : HomBicategory C b c) :
    ((composition C a b c).mapId (D, F)).hom ≫ (companionUnit (HomBicategory.hcomp D F)).hom =
      besideMap (companionUnit D).hom (companionUnit F).hom ≫
        (companionBeside (Tight.refl D) (Tight.refl F)).hom ≫
          eqToHom (congrArg Tight.companion (Tight.refl_hcomp D F)) := by
  have k₁ := ((corresponds_companionUnit D).besideMap (corresponds_companionUnit F)
    (isOver_id (𝟙 D)) (Tight.refl D).isOver_refl_arrow (isOver_id (𝟙 F))
      (Tight.refl F).isOver_refl_arrow).comp ((corresponds_companionBeside (Tight.refl D)
        (Tight.refl F)).comp (corresponds_eqToHom (Tight.refl_hcomp D F)))
  have k₂ := (corresponds_self ((composition C a b c).mapId (D, F)).hom).comp
    (corresponds_companionUnit (HomBicategory.hcomp D F))
  exact k₂.unique (k₁.congr (besideOver_id _ _) rfl ((congrArg (· ≫ _)
    ((composition C a b c).map₂_id (𝟙 (D, F)))).trans (Category.id_comp _)))

/-- A morphism of 2-cells is over unique isomorphisms of 1-cells. -/
theorem IsOver.unique {f : D ⟶ E} {f' : D' ⟶ E'} {p : f.1 ⟶ f'.1} {φ φ' : Tight D D'}
    {ψ ψ' : Tight E E'} (h : IsOver φ.1.hom ψ.1.hom p) (h' : IsOver φ'.1.hom ψ'.1.hom p) :
    φ = φ' ∧ ψ = ψ' :=
  ⟨Subtype.ext (Iso.ext (eq_of_isEqUpTo (h.1.symm.trans h'.1))),
    Subtype.ext (Iso.ext (eq_of_isEqUpTo (h.2.symm.trans h'.2)))⟩

/-- Equal morphisms side by side. -/
theorem besideOver_congr {f : D ⟶ E} {f' : D' ⟶ E'} {g : F ⟶ H} {g' : F' ⟶ H'} {p p' : f.1 ⟶ f'.1}
    {q q' : g.1 ⟶ g'.1} {φ φ' : Tight D D'} {ψ ψ' : Tight E E'} {θ θ' : Tight F F'}
    {χ χ' : Tight H H'} (hp : IsOver φ.1.hom ψ.1.hom p) (hq : IsOver θ.1.hom χ.1.hom q)
    (hp' : IsOver φ'.1.hom ψ'.1.hom p') (hq' : IsOver θ'.1.hom χ'.1.hom q') (e : p = p')
    (e' : q = q') : besideOver hp hq = besideOver hp' hq' := by
  subst e e'
  obtain ⟨rfl, rfl⟩ := hp.unique hp'
  obtain ⟨rfl, rfl⟩ := hq.unique hq'
  rfl

/-- Isomorphisms side by side are one. -/
theorem isIso_besideOver {f : D ⟶ E} {f' : D' ⟶ E'} {g : F ⟶ H} {g' : F' ⟶ H'} (p : f.1 ≅ f'.1)
    (q : g.1 ≅ g'.1) {φ : Tight D D'} {ψ : Tight E E'} {θ : Tight F F'} {χ : Tight H H'}
    (hp : IsOver φ.1.hom ψ.1.hom p.hom) (hq : IsOver θ.1.hom χ.1.hom q.hom) :
    IsIso (besideOver hp hq) :=
  besideIso_hom hp hq ((hp.right θ).trans (hq.1.map C.s₀.toFunctor).symm) ▸ inferInstance

/-- A pseudofunctor at two identities. -/
theorem mapComp_id_id {A B : Type*} [Bicategory A] [Bicategory B] (T : A ⥤ᵖ B) (x : A) :
    (T.mapComp (𝟙 x) (𝟙 x)).hom ≫ (T.mapId x).hom ▷ T.map (𝟙 x) ≫ 𝟙 (T.obj x) ◁ (T.mapId x).hom ≫
      (λ_ (𝟙 (T.obj x))).hom = T.map₂ (λ_ (𝟙 x)).hom ≫ (T.mapId x).hom := by
  rw [T.map₂_left_unitor, leftUnitor_naturality]
  simp only [Category.assoc]

/-- Companions of composites side by side. -/
theorem companionBeside_comp (φ : Tight D D') (φ' : Tight D' D'') (θ : Tight F F')
    (θ' : Tight F' F'') : ((composition C a b c).mapComp (φ.companion ×ₘ θ.companion)
        (φ'.companion ×ₘ θ'.companion)).hom ≫
        (companionBeside φ θ).hom ▷ beside φ'.companion θ'.companion ≫
        (φ.hcomp θ).companion ◁ (companionBeside φ' θ').hom ≫
        (companionComp (φ.hcomp θ) (φ'.hcomp θ')).hom =
      besideMap (companionComp φ φ').hom (companionComp θ θ').hom ≫
        (companionBeside (φ.trans φ') (θ.trans θ')).hom ≫
        eqToHom (congrArg Tight.companion (Tight.trans_hcomp φ φ' θ θ')) := by
  have sφ := φ.isOver_shift φ'
  have sθ := θ.isOver_shift θ'
  have ss := isOver_besideOver sφ sθ
  have aa := isOver_besideOver φ.isOver_refl_arrow θ.isOver_refl_arrow
  have ah := (φ.hcomp θ).isOver_arrow
  have sh := (φ.hcomp θ).isOver_shift (φ'.hcomp θ')
  have k₁ := corresponds_mapComp φ.isOver_refl_arrow sφ θ.isOver_refl_arrow sθ
  have k₂ := (corresponds_companionBeside φ θ).whiskerRight (aa.composable ss) (ah.composable ss)
  have t : Corresponds (besideOver sφ sθ) ((φ.hcomp θ).shift (φ'.hcomp θ')).hom
      ((composition C a b c).mapId (D, F)).hom (companionBeside φ' θ').hom :=
    ((corresponds_mapId φ θ).trans (corresponds_companionBeside φ' θ')).congr
      ((besideOver_comp _ _ _ _).trans (besideOver_congr _ _ _ _ rfl rfl)) rfl rfl
  have k₃ := t.whiskerLeft (ah.composable ss) (ah.composable sh)
  have k₄ := corresponds_companionComp (φ.hcomp θ) (φ'.hcomp θ')
  have l₁ := (corresponds_companionComp φ φ').besideMap (corresponds_companionComp θ θ')
    (isOver_companionPair φ φ') (φ.trans φ').isOver_refl_arrow (isOver_companionPair θ θ')
      (θ.trans θ').isOver_refl_arrow
  have l₂ := corresponds_companionBeside (φ.trans φ') (θ.trans θ')
  have l₃ := corresponds_eqToHom (Tight.trans_hcomp φ φ' θ θ')
  have := isIso_besideOver (φ := Tight.refl D) (ψ := φ.trans φ') (θ := Tight.refl F)
    (χ := θ.trans θ') (companionPair φ φ') (companionPair θ θ') (isOver_companionPair φ φ')
      (isOver_companionPair θ θ')
  refine ((l₁.comp (l₂.comp l₃)).unique ((k₁.comp (k₂.comp (k₃.comp k₄))).congr
    (besideOver_congr _ _ _ _ rfl rfl) rfl ?_)).symm
  exact (mapComp_id_id (composition C a b c) (D, F)).trans
    (congrArg (_ ≫ ·) (Category.comp_id _).symm)

/-- A pseudofunctor and the exchange of identities. -/
theorem mapComp_exchange {A B : Type*} [Bicategory A] [Bicategory B] (T : A ⥤ᵖ B) {x y : A}
    (k : x ⟶ y) : T.map k ◁ (T.mapId y).hom ≫ (ρ_ (T.map k)).hom ≫ (λ_ (T.map k)).inv =
      (T.mapComp k (𝟙 y)).inv ≫ T.map₂ ((ρ_ k).hom ≫ (λ_ k).inv) ≫ (T.mapComp (𝟙 x) k).hom ≫
        (T.mapId x).hom ▷ T.map k := by
  have e := mapId_naturality T (𝟙 k)
  rw [PrelaxFunctor.map₂_id, Category.id_comp, Category.id_comp] at e
  exact e.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

/-- The square of two isomorphisms side by side. -/
theorem companionCell_beside {f : D ⟶ E} {f' : D' ⟶ E'} {g : F ⟶ H} {g' : F' ⟶ H'} {p : f.1 ≅ f'.1}
    {q : g.1 ≅ g'.1} {φ : Tight D D'} {ψ : Tight E E'} {θ : Tight F F'} {χ : Tight H H'}
    (hp : IsOver φ.1.hom ψ.1.hom p.hom) (hq : IsOver θ.1.hom χ.1.hom q.hom)
    {r : (beside f g).1 ≅ (beside f' g').1} (hr : r.hom = besideOver hp hq)
    (h : IsOver (φ.hcomp θ).1.hom (ψ.hcomp χ).1.hom r.hom) :
    beside f g ◁ (companionBeside ψ χ).hom ≫
        (companionCell (φ.hcomp θ) (ψ.hcomp χ) r h).hom =
      ((composition C a b c).mapComp (f ×ₘ g) (ψ.companion ×ₘ χ.companion)).inv ≫
        besideMap (companionCell φ ψ p hp).hom (companionCell θ χ q hq).hom ≫
        ((composition C a b c).mapComp (φ.companion ×ₘ θ.companion) (f' ×ₘ g')).hom ≫
        (companionBeside φ θ).hom ▷ beside f' g' := by
  have aψ := isOver_besideOver ψ.isOver_refl_arrow χ.isOver_refl_arrow
  have aφ := isOver_besideOver φ.isOver_refl_arrow θ.isOver_refl_arrow
  have i := isOver_id (beside f g)
  have k₁ := (corresponds_companionBeside ψ χ).whiskerLeft (d := 𝟙 (beside f g).1)
    (i.composable (aψ.congr (congrArg (fun ξ => ξ.1.hom) (Tight.refl_hcomp E H)) rfl))
    (i.composable (ψ.hcomp χ).isOver_arrow)
  have k₂ := corresponds_companionCell h
  have l₁ := Corresponds.symm (corresponds_mapComp (isOver_refl_id f) ψ.isOver_refl_arrow
    (isOver_refl_id g) χ.isOver_refl_arrow)
  have l₂ := (corresponds_companionCell hp).besideMap (corresponds_companionCell hq)
    (φ := Tight.refl D) (θ := Tight.refl F)
    (isOver_companionBelow f ψ) (φ.isOver_refl_arrow.stack hp) (isOver_companionBelow g χ)
    (θ.isOver_refl_arrow.stack hq)
  have l₃ := corresponds_mapComp φ.isOver_refl_arrow hp θ.isOver_refl_arrow hq
  have l₄ := (corresponds_companionBeside φ θ).whiskerRight (d := besideOver hp hq)
    (aφ.composable (isOver_besideOver hp hq))
    ((φ.hcomp θ).isOver_arrow.composable (isOver_besideOver hp hq))
  have := isIso_besideOver ψ.arrow χ.arrow ψ.isOver_refl_arrow χ.isOver_refl_arrow
  exact (k₁.comp k₂).unique ((l₁.comp (l₂.comp (l₃.comp l₄))).congr
    (congrArg C.vcomp.toFunctor.map (StrictPullback.hom_ext (besideOver_id f g) rfl))
    (congrArg C.vcomp.toFunctor.map (StrictPullback.hom_ext rfl hr.symm))
    (mapComp_exchange (composition C a b c) (f ×ₘ g)).symm)

open Classical in
/-- Two cores side by side. -/
def Core.beside {f : D ⟶ E} {f' : D' ⟶ E'} {g : F ⟶ H} {g' : F' ⟶ H'} :
    Core f f' → Core g g' → Core (HomBicategory.beside f g) (HomBicategory.beside f' g')
  | some p, some q =>
    if w : IsEqUpTo (C.t₀.toFunctor.map (C.t₁.toFunctor.map p.hom))
        (C.s₀.toFunctor.map (C.s₁.toFunctor.map q.hom)) then some (besideIso p q w)
    else none
  | _, _ => none

/-- Two isomorphisms side by side. -/
theorem Core.beside_some {f : D ⟶ E} {f' : D' ⟶ E'} {g : F ⟶ H} {g' : F' ⟶ H'} (p : f.1 ≅ f'.1)
    (q : g.1 ≅ g'.1) (w : IsEqUpTo (C.t₀.toFunctor.map (C.t₁.toFunctor.map p.hom))
      (C.s₀.toFunctor.map (C.s₁.toFunctor.map q.hom))) :
    Core.beside (some p) (some q) = some (besideIso p q w) :=
  dif_pos w

/-- Cores side by side are over the composites. -/
theorem Core.IsOver.beside {f : D ⟶ E} {f' : D' ⟶ E'} {g : F ⟶ H} {g' : F' ⟶ H'} {φ : Tight D D'}
    {ψ : Tight E E'} {θ : Tight F F'} {χ : Tight H H'} {p : Core f f'} {q : Core g g'}
    (hp : p.IsOver φ ψ) (hq : q.IsOver θ χ) : (p.beside q).IsOver (φ.hcomp θ) (ψ.hcomp χ) := by
  obtain ⟨e, o⟩ := hp
  obtain ⟨e', o'⟩ := hq
  match p, q, e, e', o, o' with
  | some p, some q, _, _, o, o' =>
    have w := (o.right θ).trans (o'.1.map C.s₀.toFunctor).symm
    rw [Core.beside_some p q w]
    exact ⟨rfl, besideIso_hom o o' w ▸ isOver_besideOver o o'⟩

variable (C a b c) in
/-- Composition is compatible with the companion systems. -/
instance bifunctorCompanions : BifunctorCompanions (companions C a b) (companions C b c)
    (companions C a c) (composition C a b c) where
  tight := Tight.hcomp
  tight_refl := Tight.refl_hcomp
  tight_trans := Tight.trans_hcomp
  iso := companionBeside
  iso_id := companionBeside_id
  iso_comp := companionBeside_comp
  core := Core.beside
  isOver_core := Core.IsOver.beside
  cell_core {a b a' b' c d c' d' f f' g g' φ ψ θ χ p q} hp hq := by
    have hpq := hp.beside hq
    obtain ⟨e, o⟩ := hp
    obtain ⟨e', o'⟩ := hq
    match p, q, e, e', o, o' with
    | some p, some q, _, _, o, o' =>
      have w := (o.right θ).trans (o'.1.map C.s₀.toFunctor).symm
      have key (r : Core (beside f g) (beside f' g')) (hr : r = some (besideIso p q w))
          (h : r.IsOver (φ.hcomp θ) (ψ.hcomp χ)) :
          ∃ h', (companionCell (φ.hcomp θ) (ψ.hcomp χ) (r.get h.fst) h.snd).hom =
            (companionCell (φ.hcomp θ) (ψ.hcomp χ) (besideIso p q w) h').hom := by
        subst hr
        exact ⟨_, rfl⟩
      obtain ⟨h', k⟩ := key _ (Core.beside_some p q w) hpq
      exact (congrArg (_ ≫ ·) k).trans (companionCell_beside o o' (besideIso_hom o o' w) h')

end StatementNotions.HomBicategory
