/-
The associator of a dicategory object at companions.
-/
import Canon.CategoryTheory.Tricategory.Algebraic
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.AssociatorPentagon

/-!
# The associator at companions

The associators of three 2-morphisms of a dicategory object side by side are natural for all
isomorphisms of 2-cells. So their squares at three marked 2-morphisms are canonical.

## Main definitions

* `StatementNotions.HomBicategory.markedArrow`: the morphism from an identity to a marked 2-morphism.

## Main results

* `StatementNotions.HomBicategory.assocBeside_naturality`: naturality.
* `StatementNotions.HomBicategory.isCanonical_companionCell`: a criterion for canonical squares.
* `StatementNotions.HomBicategory.markedArrow_comp_assocCell`: the associator satisfies it.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory
open AlgebraicTricategory
open scoped CategoryTheory.Prod

namespace StatementNotions.HomBicategory

open CellClasses

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d : ZeroCell C}

section

variable {A A' A₁ A₁' : HomBicategory C a b} {B B' B₁ B₁' : HomBicategory C b c}
  {D D' D₁ D₁' : HomBicategory C c d} {f : A ⟶ A'} {g : B ⟶ B'} {h : D ⟶ D'} {f₁ : A₁ ⟶ A₁'}
  {g₁ : B₁ ⟶ B₁'} {h₁ : D₁ ⟶ D₁'} {φ : Tight A A₁} {φ' : Tight A' A₁'} {ψ : Tight B B₁}
  {ψ' : Tight B' B₁'} {χ : Tight D D₁} {χ' : Tight D' D₁'}

/-- The associator of a 2-morphism with two 1-morphisms on its right is natural. -/
theorem assocR_naturality (p : Square φ φ' f f₁) (ψ : Tight B B₁) (χ : Tight D D₁) :
    ((p.sideR ψ).sideR χ).1 ≫ (assocR f₁ B₁ D₁).1 =
      (assocR f B D).1 ≫ (p.sideR (ψ.hcomp χ)).1 :=
  naturality_of_isTwoIso C.whiskerAssocR_isTwoIso
    (x := ⟨⟨f.1, B.1, Operations.tgt_left (composableR f B)⟩, D.1, composable B D⟩)
    (y := ⟨⟨f₁.1, B₁.1, Operations.tgt_left (composableR f₁ B₁)⟩, D₁.1, composable B₁ D₁⟩)
    { fst := { fst := p.1, snd := ψ.1.hom, w := (p.2.right ψ).comm _ _ }
      snd := χ.1.hom
      w := (ψ.composable χ).comm _ _ }

/-- The associator of a 2-morphism between two 1-morphisms is natural. -/
theorem assocM_naturality (φ : Tight A A₁) (q : Square ψ ψ' g g₁) (χ : Tight D D₁) :
    ((q.sideL φ).sideR χ).1 ≫ (assocM A₁ g₁ D₁).1 =
      (assocM A g D).1 ≫ ((q.sideR χ).sideL φ).1 :=
  naturality_of_isTwoIso C.whiskerAssocM_isTwoIso
    (x := ⟨⟨A.1, g.1, composableL A g⟩, D.1, Operations.tgt_left (composableR g D)⟩)
    (y := ⟨⟨A₁.1, g₁.1, composableL A₁ g₁⟩, D₁.1, Operations.tgt_left (composableR g₁ D₁)⟩)
    { fst := { fst := φ.1.hom, snd := q.1, w := (q.2.left φ).comm _ _ }
      snd := χ.1.hom
      w := (q.2.right χ).comm _ _ }

/-- The associator of a 2-morphism with two 1-morphisms on its left is natural. -/
theorem assocL_naturality (φ : Tight A A₁) (ψ : Tight B B₁) (r : Square χ χ' h h₁) :
    (r.sideL (φ.hcomp ψ)).1 ≫ (assocL A₁ B₁ h₁).1 =
      (assocL A B h).1 ≫ ((r.sideL ψ).sideL φ).1 :=
  naturality_of_isTwoIso C.whiskerAssocL_isTwoIso
    (x := ⟨⟨A.1, B.1, composable A B⟩, h.1, composableL B h⟩)
    (y := ⟨⟨A₁.1, B₁.1, composable A₁ B₁⟩, h₁.1, composableL B₁ h₁⟩)
    { fst := { fst := φ.1.hom, snd := ψ.1.hom, w := (φ.composable ψ).comm _ _ }
      snd := r.1
      w := (r.2.left ψ).comm _ _ }

variable (p : Square φ φ' f f₁) (q : Square ψ ψ' g g₁) (r : Square χ χ' h h₁)

/-- The composites of the first two first correspond. -/
theorem corresponds_besideLeftIso : Corresponds ((p.beside q).beside r).1
    (((p.sideR ψ).sideR χ).stack (((q.sideL φ').sideR χ).stack (r.sideL (φ'.hcomp ψ')))).1
    (besideLeftIso f g h).hom (besideLeftIso f₁ g₁ h₁).hom :=
  (Square.whiskerRight ((p.sideR ψ).dewhiskerR (q.sideL φ') χ) (r.sideL (φ'.hcomp ψ'))).comp
    (((p.sideR ψ).sideR χ).associator ((q.sideL φ').sideR χ) (r.sideL (φ'.hcomp ψ')))

/-- The composites of the last two first correspond. -/
theorem corresponds_besideRightIso : Corresponds (p.beside (q.beside r)).1
    ((p.sideR (ψ.hcomp χ)).stack (((q.sideR χ).sideL φ').stack ((r.sideL ψ').sideL φ'))).1
    (besideRightIso f g h).hom (besideRightIso f₁ g₁ h₁).hom :=
  (p.sideR (ψ.hcomp χ)).whiskerLeft ((q.sideR χ).dewhiskerL φ' (r.sideL ψ'))

/-- The associators of three 2-morphisms side by side are natural. -/
theorem assocBeside_naturality : ((p.beside q).beside r).1 ≫ (assocBeside f₁ g₁ h₁).1 =
    (assocBeside f g h).1 ≫ (p.beside (q.beside r)).1 := by
  have l := (corresponds_besideLeftIso p q r).trans (corresponds_assocBeside f₁ g₁ h₁)
  have l' := (corresponds_assocBeside f g h).trans (corresponds_besideRightIso p q r)
  refine (cancel_mono (toCellIso (besideRightIso f₁ g₁ h₁)).hom).1 (Eq.trans (Eq.symm l)
    (Eq.trans (congrArg (_ ≫ ·) ?_) l'))
  rw [Square.stack_comp_stack, Square.stack_comp_stack]
  refine Square.stack_congr (assocR_naturality p ψ χ) ?_
  refine Eq.trans (Square.stack_comp_stack _ _ _ _) (Eq.trans (Square.stack_congr
    (p' := (assocM A' g D).trans ((q.sideR χ).sideL φ'))
    (q' := (assocL A' B' h).trans ((r.sideL ψ').sideL φ')) (assocM_naturality φ' q χ)
      (assocL_naturality φ' ψ' r)) (Square.stack_comp_stack _ _ _ _).symm)

end

/-! ### Marked 2-morphisms -/

section

variable {D E D' E' : HomBicategory C a b} {f : D ⟶ E} {g : D' ⟶ E'}

/-- The morphism from an identity to a marked 2-morphism. -/
def markedArrow (f : D ⟶ E) [mf : (companions C a b).Marked f] :
    Square (Tight.refl D) (mf.tight : Tight D E) (𝟙 D) f :=
  ⟨(mf.tight : Tight D E).arrow.hom ≫ mf.iso.inv.1,
    ((mf.tight : Tight D E).isOver_refl_arrow.comp (isOver_val mf.iso.inv)).congr
      (Category.comp_id _) (Category.comp_id _)⟩

/-- The marking corresponds to an identity. -/
theorem corresponds_marked (f : D ⟶ E) [mf : (companions C a b).Marked f] :
    Corresponds (markedArrow f).1 (mf.tight : Tight D E).arrow.hom (𝟙 (𝟙 D)) mf.iso.hom := by
  have : (mf.iso.inv ≫ mf.iso.hom).1 = 𝟙 (mf.tight : Tight D E).companion.1 :=
    congrArg Subtype.val mf.iso.inv_hom_id
  exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
    ((congrArg _ this.symm).trans (Category.assoc _ _ _).symm))

/-- The square of an isomorphism that carries the arrow of one marked 2-morphism to that of another
is canonical. -/
theorem isCanonical_companionCell [mf : (companions C a b).Marked f]
    [mg : (companions C a b).Marked g] {φ : (companions C a b).Tight D D'}
    {ψ : (companions C a b).Tight E E'} {p : (companions C a b).Core f g} {q : f.1 ≅ g.1}
    (hq : p = some q) (h : (companions C a b).IsOver φ ψ p)
    (e : (markedArrow f).1 ≫ q.hom = C.id₂.toFunctor.map φ.1.hom ≫ (markedArrow g).1) :
    (companions C a b).IsCanonical ((companions C a b).cell φ ψ p h).hom := by
  subst hq
  let σ : Tight D D' := φ
  let τ : Tight E E' := ψ
  let tf : Tight D E := mf.tight
  let tg : Tight D' E' := mg.tight
  have hq : IsOver σ.1.hom τ.1.hom q.hom := h.snd
  have hf : IsOver (Tight.refl D).1.hom tf.1.hom (markedArrow f).1 := (markedArrow f).2
  have hg : IsOver (Tight.refl D').1.hom tg.1.hom (markedArrow g).1 := (markedArrow g).2
  have iσ := isOver_idMap σ.1.hom
  have hσ := σ.isOver_refl_arrow
  have sτ := tf.isOver_shift τ
  have sg := σ.isOver_shift tg
  have sg' := (iσ.comp hg).congr (ψ' := (σ.trans tg).1.hom) (Category.comp_id _) rfl
  have t : tf.trans τ = σ.trans tg := by
    have l : IsOver (f := 𝟙 D) ((Tight.refl D).trans σ).1.hom (tf.trans τ).1.hom
      ((markedArrow f).1 ≫ q.hom) := hf.comp hq
    rw [e] at l
    exact (l.unique (φ := (Tight.refl D).trans σ) (φ' := σ.trans (Tight.refl D'))
      (ψ' := σ.trans tg) (iσ.comp hg)).2
  refine ⟨⟨t, ?_⟩⟩
  show (companionCell σ τ q hq).hom ≫ (𝟙 σ.companion ▷ g ≫ σ.companion ◁ mg.iso.hom ≫
      (companionComp σ tg).hom) = (mf.iso.hom ▷ τ.companion ≫ tf.companion ◁ 𝟙 τ.companion ≫
        (companionComp tf τ).hom) ≫ eqToHom (congrArg Tight.companion t)
  have k₁ := (corresponds_marked f).whiskerRight (d := (tf.shift τ).hom) (hf.composable sτ)
    (tf.isOver_refl_arrow.composable sτ)
  have k₂ := corresponds_companionComp tf τ
  have k₃ := corresponds_eqToHom t
  have m₁ := (corresponds_rightUnitor (markedArrow f).1 hf.2 (hf.composable
    (isOver_idMap tf.1.hom))).comp (Corresponds.symm (corresponds_leftUnitor (markedArrow f).1 hf.1
      ((isOver_idMap (𝟙 D.1)).composable hf)))
  have c : C.id₂.toFunctor.map (𝟙 D.1) ≫ σ.arrow.hom = σ.arrow.hom :=
    (congrArg (· ≫ _) (C.id₂.toFunctor.map_id D.1)).trans (Category.id_comp _)
  have m₂ := (m₁.trans (corresponds_companionCell hq)).congr
    (stack_comp _ ((isOver_id f).composable τ.isOver_arrow) (hf.composable sτ) (Category.comp_id _)
      rfl)
    (stack_comp _ (σ.isOver_arrow.composable hq) (hσ.composable sg') c e) rfl
  have m₃ := (((corresponds_id (f := 𝟙 D) (f' := 𝟙 D') (C.id₂.toFunctor.map σ.1.hom)).trans
    (corresponds_marked g)).whiskerLeft (h := 𝟙 D) (h' := σ.companion) (d := σ.arrow.hom)
      (hσ.composable sg') (hσ.composable sg))
  have m₄ := corresponds_companionComp σ tg
  have i : IsIso (markedArrow f).1 :=
    (tf.arrow ≪≫ (toCellIso mf.iso).symm).isIso_hom
  have u := (m₂.comp (m₃.comp m₄)).unique ((k₁.comp (k₂.comp k₃)).congr rfl rfl
    (by simp [unitors_equal]))
  rw [id_whiskerRight, whiskerLeft_id, Category.id_comp]
  exact u.trans ((congrArg (fun z => (mf.iso.hom ▷ τ.companion ≫ z) ≫ eqToHom _)
    (Category.id_comp _)).trans (Category.assoc _ _ _)).symm

end

/-! ### Marked 2-morphisms side by side -/

section

variable {A A' : HomBicategory C a b} {B B' : HomBicategory C b c} {D D' : HomBicategory C c d}
  (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') [mf : (companions C a b).Marked f]
  [mg : (companions C b c).Marked g] [mh : (companions C c d).Marked h]

/-- Two marked 2-morphisms side by side are marked. -/
instance markedBeside : (companions C a c).Marked (beside f g) :=
  inferInstanceAs ((companions C a c).Marked ((composition C a b c).map (f ×ₘ g)))

/-- The arrow of two marked 2-morphisms side by side. -/
theorem mapId_comp_markedArrow : ((composition C a b c).mapId (A, B)).hom.1 ≫
    (markedArrow (beside f g)).1 = ((markedArrow f).beside (markedArrow g)).1 := by
  let tf : Tight A A' := mf.tight
  let tg : Tight B B' := mg.tight
  have k := (((corresponds_marked f).besideMap (corresponds_marked g) (markedArrow f).2
    tf.isOver_refl_arrow (markedArrow g).2 tg.isOver_refl_arrow).comp
      (corresponds_companionBeside tf tg)).congr rfl rfl ((congrArg (· ≫ _)
        ((composition C a b c).map₂_id (𝟙 (A, B)))).trans (Category.id_comp _))
  have k' := (Category.id_comp _).symm.trans (corresponds_marked (beside f g))
  exact (cancel_mono (toCellIso (markedBeside f g).iso).hom).1
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) k'.symm).trans k))

omit mf mg mh in
/-- Morphisms side by side after 3-morphisms side by side. -/
theorem besideMap_comp_beside {A₁ A₁' : HomBicategory C a b} {B₁ B₁' : HomBicategory C b c}
    {f f' : A ⟶ A'} {g g' : B ⟶ B'} {f₁ : A₁ ⟶ A₁'} {g₁ : B₁ ⟶ B₁'} {φ φ' : Tight A A₁}
    {ψ ψ' : Tight A' A₁'} {θ θ' : Tight B B₁} {χ χ' : Tight B' B₁'} (p : Square φ ψ f f₁)
    (p' : Square φ' ψ' f' f₁) (q : Square θ χ g g₁) (q' : Square θ' χ' g' g₁) {x : f ⟶ f'}
    {y : g ⟶ g'} (hp : x.1 ≫ p'.1 = p.1) (hq : y.1 ≫ q'.1 = q.1) :
    (besideMap x y).1 ≫ (p'.beside q').1 = (p.beside q).1 := by
  have k : Corresponds p.1 p'.1 x (𝟙 f₁) := hp.trans (Category.comp_id _).symm
  have k' : Corresponds q.1 q'.1 y (𝟙 g₁) := hq.trans (Category.comp_id _).symm
  have op : IsOver φ'.1.hom ψ'.1.hom p.1 :=
    hp ▸ ((isOver_val x).comp p'.2).congr (Category.id_comp _) (Category.id_comp _)
  have oq : IsOver θ'.1.hom χ'.1.hom q.1 :=
    hq ▸ ((isOver_val y).comp q'.2).congr (Category.id_comp _) (Category.id_comp _)
  have e : (besideMap (𝟙 f₁) (𝟙 g₁)).1 = 𝟙 (beside f₁ g₁).1 :=
    congrArg Subtype.val ((composition C a b c).map₂_id (f₁ ×ₘ g₁))
  have l : (besideMap x y).1 ≫ _ = besideOver op oq ≫ _ := k.besideMap k' op p'.2 oq q'.2
  rw [e, Category.comp_id] at l
  exact l.trans (besideOver_congr op oq p.2 q.2 rfl rfl)

/-- The arrow of three marked 2-morphisms side by side, the first two first. -/
theorem source_comp_markedArrow :
    (besideMap ((composition C a b c).mapId (A, B)).hom (𝟙 (𝟙 D)) ≫
      ((composition C a c d).mapId (HomBicategory.hcomp A B, D)).hom).1 ≫
        (markedArrow (beside (beside f g) h)).1 =
      (((markedArrow f).beside (markedArrow g)).beside (markedArrow h)).1 := by
  have k := mapId_comp_markedArrow (beside f g) h
  have k' := besideMap_comp_beside ((markedArrow f).beside (markedArrow g))
    (markedArrow (beside f g)) (markedArrow h) (markedArrow h)
    (x := ((composition C a b c).mapId (A, B)).hom) (y := 𝟙 (𝟙 D)) (mapId_comp_markedArrow f g)
    (Category.id_comp _)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) k).trans k')

/-- The arrow of three marked 2-morphisms side by side, the last two first. -/
theorem target_comp_markedArrow :
    (besideMap (𝟙 (𝟙 A)) ((composition C b c d).mapId (B, D)).hom ≫
      ((composition C a b d).mapId (A, HomBicategory.hcomp B D)).hom).1 ≫
        (markedArrow (beside f (beside g h))).1 =
      ((markedArrow f).beside ((markedArrow g).beside (markedArrow h))).1 := by
  have k := mapId_comp_markedArrow f (beside g h)
  have k' := besideMap_comp_beside (markedArrow f) (markedArrow f) ((markedArrow g).beside
    (markedArrow h)) (markedArrow (beside g h)) (x := 𝟙 (𝟙 A))
    (y := ((composition C b c d).mapId (B, D)).hom) (Category.id_comp _)
    (mapId_comp_markedArrow g h)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) k).trans k')

/-- The associator carries the arrow of three marked 2-morphisms to that of the other brackets. -/
theorem markedArrow_comp_assocCell :
    (markedArrow (beside (beside f g) h)).1 ≫ (assocCell f g h).hom =
      C.id₂.toFunctor.map (assocTight A B D).1.hom ≫ (markedArrow (beside f (beside g h))).1 := by
  have k := assocBeside_naturality (markedArrow f) (markedArrow g) (markedArrow h)
  rw [← source_comp_markedArrow, ← target_comp_markedArrow] at k
  let σ : beside (beside (𝟙 A) (𝟙 B)) (𝟙 D) ≅ 𝟙 (HomBicategory.hcomp (HomBicategory.hcomp A B) D) :=
    AlgebraicTricategory.compHomIso (composition C) ((composition C a b c).mapId (A, B))
      (Iso.refl (𝟙 D)) ≪≫ (composition C a c d).mapId (HomBicategory.hcomp A B, D)
  have i : σ.hom.1 ≫ C.id₂.toFunctor.map (assocTight A B D).1.hom =
      (assocBeside (𝟙 A) (𝟙 B) (𝟙 D)).1 ≫
          (besideMap (𝟙 (𝟙 A)) ((composition C b c d).mapId (B, D)).hom ≫
            ((composition C a b d).mapId (A, HomBicategory.hcomp B D)).hom).1 :=
    corresponds_assocCell_id A B D
  have k' : (σ.hom.1 ≫ (markedArrow (beside (beside f g) h)).1) ≫ (assocBeside f g h).1 = _ := k
  refine (cancel_epi (toCellIso σ).hom).1 ?_
  refine (Category.assoc _ _ _).symm.trans (k'.trans ((Category.assoc _ _ _).symm.trans ?_))
  exact (congrArg (· ≫ (markedArrow (beside f (beside g h))).1) i.symm).trans (Category.assoc _ _ _)

end

end StatementNotions.HomBicategory
