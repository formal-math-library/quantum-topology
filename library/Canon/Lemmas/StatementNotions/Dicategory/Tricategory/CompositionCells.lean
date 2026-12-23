/-
Correspondence of 3-morphisms of a dicategory object and horizontal composition.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.CompanionLaws
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.SideBySide
import Canon.StatementNotions.Dicategory.Composition

/-!
# Composition and isomorphisms of 2-cells

Two morphisms of 2-cells of a dicategory object over isomorphisms of 1-cells make a morphism of the
composites. The comparisons of composition correspond along such morphisms.

## Main definitions

* `StatementNotions.HomBicategory.Tight.hcomp`: the composite of isomorphisms of 1-cells.
* `StatementNotions.HomBicategory.besideOver`: two morphisms of 2-cells side by side.

## Main results

* `StatementNotions.HomBicategory.corresponds_mapId`,
  `StatementNotions.HomBicategory.corresponds_mapComp`: the comparisons correspond.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory
open scoped CategoryTheory.Prod

namespace StatementNotions.HomBicategory

open CellClasses

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c : ZeroCell C}
  {D E G D' E' G' D'' E'' : HomBicategory C a b} {F H I F' H' I' F'' H'' : HomBicategory C b c}

/-- Isomorphisms of 1-cells over identities are composable. -/
theorem Tight.composable (φ : Tight D D') (θ : Tight F F') :
    IsEqUpTo (C.t₀.toFunctor.map φ.1.hom) (C.s₀.toFunctor.map θ.1.hom) :=
  isEqUpTo_of_isEqToHom φ.2.2 θ.2.1 (HomBicategory.composable D F)

/-- The composite of isomorphisms of 1-cells over identities. -/
def Tight.hcomp (φ : Tight D D') (θ : Tight F F') :
    Tight (HomBicategory.hcomp D F) (HomBicategory.hcomp D' F') :=
  ⟨C.hcomp.toFunctor.mapIso (StrictPullback.isoMk (x := ⟨D.1, F.1, HomBicategory.composable D F⟩)
    (y := ⟨D'.1, F'.1, HomBicategory.composable D' F'⟩) φ.1 θ.1 ((φ.composable θ).comm _ _)),
    (isEqUpTo_map (congrArg Hom.toFunctor C.hcomp_source) _).isEqToHom φ.2.1,
    (isEqUpTo_map (congrArg Hom.toFunctor C.hcomp_target) _).isEqToHom θ.2.2⟩

section

variable {f : D ⟶ E} {f' : D' ⟶ E'} {g : F ⟶ H} {g' : F' ⟶ H'} {p : f.1 ⟶ f'.1} {q : g.1 ⟶ g'.1}
  {φ : Tight D D'} {ψ : Tight E E'} {θ : Tight F F'} {χ : Tight H H'}

/-- A morphism of 2-cells is composable with an isomorphism of 1-cells on its right. -/
theorem IsOver.right (hp : IsOver φ.1.hom ψ.1.hom p) (θ : Tight F F') :
    IsEqUpTo (C.t₀.toFunctor.map (C.t₁.toFunctor.map p)) (C.s₀.toFunctor.map θ.1.hom) :=
  (hp.2.map C.t₀.toFunctor).trans (ψ.composable θ)

/-- A morphism of 2-cells is composable with an isomorphism of 1-cells on its left. -/
theorem IsOver.left (φ : Tight D D') (hq : IsOver θ.1.hom χ.1.hom q) :
    IsEqUpTo (C.t₀.toFunctor.map φ.1.hom) (C.s₀.toFunctor.map (C.s₁.toFunctor.map q)) :=
  (φ.composable θ).trans (hq.1.map C.s₀.toFunctor).symm

/-- With an isomorphism of 1-cells on the right it is over the composites. -/
theorem IsOver.sideR (hp : IsOver φ.1.hom ψ.1.hom p) (θ : Tight F F') :
    IsOver (φ.hcomp θ).1.hom (ψ.hcomp θ).1.hom
      (HomBicategory.sideR p θ.1.hom (hp.right θ)) :=
  ⟨(isEqUpTo_map (congrArg Hom.toFunctor C.whiskerR_source) _).trans
    (isEqUpTo_mapH hp.1 (isEqUpTo_refl _) ((hp.1.map C.t₀.toFunctor).trans (φ.composable θ))
      (φ.composable θ)),
    (isEqUpTo_map (congrArg Hom.toFunctor C.whiskerR_target) _).trans
      (isEqUpTo_mapH hp.2 (isEqUpTo_refl _) (hp.right θ) (ψ.composable θ))⟩

/-- With an isomorphism of 1-cells on the left it is over the composites. -/
theorem IsOver.sideL (φ : Tight D D') (hq : IsOver θ.1.hom χ.1.hom q) :
    IsOver (φ.hcomp θ).1.hom (φ.hcomp χ).1.hom
      (HomBicategory.sideL φ.1.hom q (hq.left φ)) :=
  ⟨(isEqUpTo_map (congrArg Hom.toFunctor C.whiskerL_source) _).trans
    (isEqUpTo_mapH (isEqUpTo_refl _) hq.1 (hq.left φ) (φ.composable θ)),
    (isEqUpTo_map (congrArg Hom.toFunctor C.whiskerL_target) _).trans
      (isEqUpTo_mapH (isEqUpTo_refl _) hq.2 ((φ.composable χ).trans
        (hq.2.map C.s₀.toFunctor).symm) (φ.composable χ))⟩

/-- Two morphisms of 2-cells over isomorphisms of 1-cells, side by side. -/
def besideOver (hp : IsOver φ.1.hom ψ.1.hom p) (hq : IsOver θ.1.hom χ.1.hom q) :
    (beside f g).1 ⟶ (beside f' g').1 :=
  stack (sideR p θ.1.hom (hp.right θ)) (sideL ψ.1.hom q (hq.left ψ))
    ((hp.sideR θ).composable (hq.sideL ψ))

/-- They are over the composites. -/
theorem isOver_besideOver (hp : IsOver φ.1.hom ψ.1.hom p) (hq : IsOver θ.1.hom χ.1.hom q) :
    IsOver (φ.hcomp θ).1.hom (ψ.hcomp χ).1.hom (besideOver hp hq) :=
  (hp.sideR θ).stack (hq.sideL ψ)

end

/-! ### Corresponding 3-morphisms -/

section

variable {f f₁ : D ⟶ E} {f' f₁' : D' ⟶ E'} {g g₁ : F ⟶ H} {g' g₁' : F' ⟶ H'} {p : f.1 ⟶ f'.1}
  {p₁ : f₁.1 ⟶ f₁'.1} {q : g.1 ⟶ g'.1} {q₁ : g₁.1 ⟶ g₁'.1} {x : f ⟶ f₁} {y : f' ⟶ f₁'} {x' : g ⟶ g₁}
  {y' : g' ⟶ g₁'}

/-- Corresponding 3-morphisms with a 1-morphism on the right. -/
theorem Corresponds.whiskerRMap (k : Corresponds p p₁ x y) {θ : F.1 ⟶ F'.1} (w w') :
    Corresponds (sideR p θ w) (sideR p₁ θ w') (HomBicategory.whiskerRMap x F)
      (HomBicategory.whiskerRMap y F') := by
  refine (C.whiskerR.toFunctor.map_comp _ _).symm.trans
    (.trans (congrArg C.whiskerR.toFunctor.map ?_) (C.whiskerR.toFunctor.map_comp _ _))
  exact StrictPullback.hom_ext k ((Category.id_comp θ).trans (Category.comp_id θ).symm)

/-- Corresponding 3-morphisms with a 1-morphism on the left. -/
theorem Corresponds.whiskerLMap (k : Corresponds q q₁ x' y') {φ : D.1 ⟶ D'.1} (w w') :
    Corresponds (sideL φ q w) (sideL φ q₁ w') (HomBicategory.whiskerLMap D x')
      (HomBicategory.whiskerLMap D' y') := by
  refine (C.whiskerL.toFunctor.map_comp _ _).symm.trans
    (.trans (congrArg C.whiskerL.toFunctor.map ?_) (C.whiskerL.toFunctor.map_comp _ _))
  exact StrictPullback.hom_ext ((Category.id_comp φ).trans (Category.comp_id φ).symm) k

/-- Corresponding 3-morphisms side by side. -/
theorem Corresponds.besideMap {φ : Tight D D'} {ψ : Tight E E'} {θ : Tight F F'} {χ : Tight H H'}
    (k : Corresponds p p₁ x y) (k' : Corresponds q q₁ x' y') (hp : IsOver φ.1.hom ψ.1.hom p)
    (hp₁ : IsOver φ.1.hom ψ.1.hom p₁) (hq : IsOver θ.1.hom χ.1.hom q)
    (hq₁ : IsOver θ.1.hom χ.1.hom q₁) : Corresponds (besideOver hp hq) (besideOver hp₁ hq₁)
      (HomBicategory.besideMap x x') (HomBicategory.besideMap y y') :=
  ((k.whiskerRMap (hp.right θ) (hp₁.right θ)).whiskerRight ((hp.sideR θ).composable (hq.sideL ψ))
    ((hp₁.sideR θ).composable (hq.sideL ψ))).comp ((k'.whiskerLMap (hq.left ψ)
      (hq₁.left ψ)).whiskerLeft ((hp₁.sideR θ).composable (hq.sideL ψ))
        ((hp₁.sideR θ).composable (hq₁.sideL ψ)))

end

/-- Interchanges correspond. -/
theorem corresponds_interchange {x₀ x₁ x₂ y₁ y₂ z x₀' x₁' x₂' y₁' y₂' z' : HomBicategory C a b}
    {p : x₀ ⟶ x₁} {q : x₁ ⟶ x₂} {w : x₀ ⟶ x₂} {r : x₂ ⟶ y₂} {s : y₂ ⟶ z} {v : x₂ ⟶ z} {t : x₁ ⟶ y₁}
    {u : y₁ ⟶ y₂} {c : w ≅ p ≫ q} {d : v ≅ r ≫ s} {S : q ≫ r ≅ t ≫ u} {p' : x₀' ⟶ x₁'}
    {q' : x₁' ⟶ x₂'} {w' : x₀' ⟶ x₂'} {r' : x₂' ⟶ y₂'} {s' : y₂' ⟶ z'} {v' : x₂' ⟶ z'}
    {t' : x₁' ⟶ y₁'} {u' : y₁' ⟶ y₂'} {c' : w' ≅ p' ≫ q'} {d' : v' ≅ r' ≫ s'}
    {S' : q' ≫ r' ≅ t' ≫ u'} {φ₀ : x₀.1 ⟶ x₀'.1} {φ₁ : x₁.1 ⟶ x₁'.1} {φ₂ : x₂.1 ⟶ x₂'.1}
    {ψ₁ : y₁.1 ⟶ y₁'.1} {ψ₂ : y₂.1 ⟶ y₂'.1} {χ : z.1 ⟶ z'.1} {π : p.1 ⟶ p'.1} {κ : q.1 ⟶ q'.1}
    {ω : w.1 ⟶ w'.1} {ρ : r.1 ⟶ r'.1} {σ : s.1 ⟶ s'.1} {ν : v.1 ⟶ v'.1} {τ : t.1 ⟶ t'.1}
    {υ : u.1 ⟶ u'.1} (hπ : IsOver φ₀ φ₁ π) (hκ : IsOver φ₁ φ₂ κ) (hω : IsOver φ₀ φ₂ ω)
    (hρ : IsOver φ₂ ψ₂ ρ) (hσ : IsOver ψ₂ χ σ) (hν : IsOver φ₂ χ ν) (hτ : IsOver φ₁ ψ₁ τ)
    (hυ : IsOver ψ₁ ψ₂ υ) (kc : Corresponds ω (stack π κ (hπ.composable hκ)) c.hom c'.hom)
    (kd : Corresponds ν (stack ρ σ (hρ.composable hσ)) d.hom d'.hom)
    (kS : Corresponds (stack κ ρ (hκ.composable hρ)) (stack τ υ (hτ.composable hυ)) S.hom S'.hom) :
    Corresponds (stack ω ν (hω.composable hν)) (stack (stack π τ (hπ.composable hτ))
      (stack υ σ (hυ.composable hσ)) ((hπ.stack hτ).composable (hυ.stack hσ)))
        (interchange c d S).hom (interchange c' d' S').hom := by
  rw [interchange_hom, interchange_hom]
  have hpq := hπ.stack hκ
  have hrs := hρ.stack hσ
  have hqr := hκ.stack hρ
  have htu := hτ.stack hυ
  have hus := hυ.stack hσ
  have k₁ := kc.whiskerRight (d := ν) (hω.composable hν) (hpq.composable hν)
  have k₂ := kd.whiskerLeft (d := stack π κ (hπ.composable hκ)) (hpq.composable hν)
    (hpq.composable hrs)
  have k₃ := corresponds_associator π κ (stack ρ σ (hρ.composable hσ)) (hπ.composable hκ)
    (hκ.composable hrs) (hpq.composable hrs) (hπ.composable (hκ.stack hrs))
  have k₄ := Corresponds.symm (corresponds_associator κ ρ σ (hκ.composable hρ) (hρ.composable hσ)
    (hqr.composable hσ) (hκ.composable hrs))
  have k₅ := kS.whiskerRight (d := σ) (hqr.composable hσ) (htu.composable hσ)
  have k₆ := corresponds_associator τ υ σ (hτ.composable hυ) (hυ.composable hσ)
    (htu.composable hσ) (hτ.composable hus)
  have k₇ := (k₄.comp (k₅.comp k₆)).whiskerLeft (d := π) (hπ.composable (hκ.stack hrs))
    (hπ.composable (hτ.stack hus))
  have k₈ := Corresponds.symm (corresponds_associator π τ (stack υ σ (hυ.composable hσ))
    (hπ.composable hτ) (hτ.composable hus) ((hπ.stack hτ).composable hus)
      (hπ.composable (hτ.stack hus)))
  exact k₁.comp (k₂.comp (k₃.comp (k₇.comp k₈)))

/-- The comparisons of composites correspond. -/
theorem corresponds_mapComp {f : D ⟶ E} {g : E ⟶ G} {f' : D' ⟶ E'} {g' : E' ⟶ G'} {k : F ⟶ H}
    {l : H ⟶ I} {k' : F' ⟶ H'} {l' : H' ⟶ I'} {p : f.1 ⟶ f'.1} {q : g.1 ⟶ g'.1} {r : k.1 ⟶ k'.1}
    {s : l.1 ⟶ l'.1} {φ : Tight D D'} {ψ : Tight E E'} {χ : Tight G G'} {θ : Tight F F'}
    {κ : Tight H H'} {ω : Tight I I'} (hp : IsOver φ.1.hom ψ.1.hom p)
    (hq : IsOver ψ.1.hom χ.1.hom q) (hr : IsOver θ.1.hom κ.1.hom r)
    (hs : IsOver κ.1.hom ω.1.hom s) :
    Corresponds (besideOver (hp.stack hq) (hr.stack hs))
      (stack (besideOver hp hr) (besideOver hq hs) ((isOver_besideOver hp hr).composable
        (isOver_besideOver hq hs))) ((composition C a b c).mapComp (f ×ₘ k) (g ×ₘ l)).hom
        ((composition C a b c).mapComp (f' ×ₘ k') (g' ×ₘ l')).hom :=
  corresponds_interchange (hp.sideR θ) (hq.sideR θ) ((hp.stack hq).sideR θ) (hr.sideL χ)
    (hs.sideL χ) ((hr.stack hs).sideL χ) (hr.sideL ψ) (hq.sideR κ)
    (sideR_dewhiskerR _ _ _ _ _).symm (sideL_dewhiskerL _ _ _ _ _).symm
    (stack_switch hq hr _ _ _ _ _ _).symm

/-- The comparisons of identities correspond. -/
theorem corresponds_mapId (φ : Tight D D') (θ : Tight F F') :
    Corresponds (besideOver (isOver_idMap φ.1.hom) (isOver_idMap θ.1.hom))
      (C.id₂.toFunctor.map (φ.hcomp θ).1.hom) ((composition C a b c).mapId (D, F)).hom
        ((composition C a b c).mapId (D', F')).hom := by
  have hl := (isOver_idMap θ.1.hom).sideL φ
  have i := isOver_idMap (φ.hcomp θ).1.hom
  have k₁ : Corresponds (sideR _ _ ((isOver_idMap φ.1.hom).right θ))
      (C.id₂.toFunctor.map (φ.hcomp θ).1.hom) (expandR D F).hom (expandR D' F').hom :=
    (sideR_expandR _ (φ.composable θ)).symm
  have k₂ : Corresponds (sideL _ _ ((isOver_idMap θ.1.hom).left φ))
      (C.id₂.toFunctor.map (φ.hcomp θ).1.hom) (expandL D F).hom (expandL D' F').hom :=
    (sideL_expandL _ (φ.composable θ)).symm
  exact (k₁.whiskerRight (((isOver_idMap φ.1.hom).sideR θ).composable hl) (i.composable hl)).comp
    ((corresponds_leftUnitor _ hl.1 (i.composable hl)).comp k₂)

end StatementNotions.HomBicategory
