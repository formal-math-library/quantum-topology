import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.Supplements.CobordismAction.EndomorphismCells
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LiftHomotopy

/-!
# Homotopy coherent families of objects

A homotopy coherent transformation from a constant diagram to an `n`-uple simplicial space is
determined by a family of objects: it is homotopic to the strict transformation that takes these
objects to their degenerate cells.  On a chain of multi-indices the homotopy is the value of the
transformation on the chain with the multi-index `(0, …, 0)` in front.

## Main definitions

* `Supplements.objectValue φ`: the family of objects of a coherent transformation.
* `Supplements.straightening C L`: the homotopy to it from the strict transformation.

## Main results

* `Supplements.AreEquivalent.lifts_objectFamilies`: the spaces of lifts of a coherent
  transformation are those of its family of objects.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace Supplements

section Family

variable {n m : ℕ} {C : NUpleSimplicialSpace.{0} n} {L P : SSet.{0}}

/-- The homotopy to a coherent transformation from the strict one of its objects. -/
def straightenFamily (φ : CoherentFamily ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj L) C P) :
    CoherentFamily ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj L ⋙ tensorRight Δ[1]) C P :=
  fun m σ => lift (fst (L ⊗ Δ[1]) (Δ[m] ⊗ P) ≫ fst L Δ[1]) (lift
    (lift (snd (L ⊗ Δ[1]) (Δ[m] ⊗ P) ≫ fst Δ[m] P) (fst (L ⊗ Δ[1]) (Δ[m] ⊗ P) ≫ snd L Δ[1]) ≫
      simplexCone m) (snd (L ⊗ Δ[1]) (Δ[m] ⊗ P) ≫ snd Δ[m] P)) ≫
        φ (m + 1) (σ.precomp (toZero σ.left.unop).op)

/-- The homotopy is coherent. -/
theorem isCoherent_straightenFamily
    {φ : CoherentFamily ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj L) C P}
    (h : φ.IsCoherent) : (straightenFamily φ).IsCoherent := by
  intro k m θ σ
  have key := h.eq_of_eq (shiftHom θ) (σ.precomp (toZero σ.left.unop).op)
    (nerve_map_shiftHom_precomp θ σ (toZero σ.left.unop).op) (𝟙 _)
    (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))
    (Category.comp_id (𝟙 _)).symm (Category.id_comp _).symm
  ext q ⟨⟨l, s⟩, t, u⟩
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app key q)
    ⟨l, (simplexCone k).app q (t, s), u⟩
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (whiskerRight_simplexCone.{0} θ) q)
    ((t, s) : (Δ[k] ⊗ Δ[1] : SSet.{0}).obj q)
  have e₃ : (toZero (σ.obj (θ.toOrderHom 0)).unop).op =
      (toZero σ.left.unop).op ≫ σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) :=
    Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)
  refine Eq.trans (congrArg (fun f : op (zeroIndex n) ⟶ σ.obj (θ.toOrderHom 0) =>
    (C.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))).app q
      ((φ (k + 1) (ComposableArrows.precomp ((nerve _).map θ.op σ) f)).app q
        ⟨l, (simplexCone k).app q (t, s), u⟩)) e₃) (e₁.trans ?_)
  exact congrArg (fun v => (φ (m + 1) (σ.precomp (toZero σ.left.unop).op)).app q ⟨l, v, u⟩) e₂.symm

/-- The family of objects of a coherent transformation from a constant diagram. -/
def objectValue (φ : CoherentFamily ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj L) C Δ[0]) :
    L ⟶ C.core :=
  lift (𝟙 L) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫
      φ 0 (ComposableArrows.mk₀ (op (zeroIndex n)))

/-- The homotopy starts at the strict transformation of the objects. -/
theorem straightenFamily_zero
    {φ : CoherentFamily ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj L) C Δ[0]}
    (h : φ.IsCoherent) (σ : ComposableArrows (Fin n → SimplexCategory)ᵒᵖ m) :
    SSet.ι₀ ▷ (Δ[m] ⊗ Δ[0]) ≫ straightenFamily φ m σ =
      fst L (Δ[m] ⊗ Δ[0]) ≫ objectValue φ ≫ C.map (toZero σ.right.unop).op := by
  have key := h.eq_of_eq (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0) (σ.precomp (toZero σ.left.unop).op)
    (τ := ComposableArrows.mk₀ (op (zeroIndex n))) (ComposableArrows.ext₀ rfl) (𝟙 _)
    ((toZero σ.left.unop).op ≫ σ.hom) (Category.comp_id (𝟙 _)).symm
    ((Category.id_comp _).trans (precomp_map_zero_succ σ _ m (Nat.lt_succ_self _))).symm
  have e₃ : (toZero σ.right.unop).op = (toZero σ.left.unop).op ≫ σ.hom :=
    Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)
  ext q ⟨l, t, u⟩
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app key q)
    ⟨l, (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : L ⟶ Δ[0]).app q l, u⟩
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (whiskerLeft_const_zero_simplexCone.{0} m L) q) ((t, l) : (Δ[m] ⊗ L : SSet.{0}).obj q)
  have hu : u = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : L ⟶ Δ[0]).app q l :=
    SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  refine Eq.trans (congrArg (fun v =>
    (φ (m + 1) (σ.precomp (toZero σ.left.unop).op)).app q ⟨l, v, u⟩) e₂) (e₁.symm.trans ?_)
  exact congrArg₂ (fun f v => (C.map f).app q
    ((φ 0 (ComposableArrows.mk₀ (op (zeroIndex n)))).app q
      ⟨l, (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : L ⟶ Δ[0]).app q l, v⟩)) e₃.symm hu

/-- The homotopy ends at the coherent transformation. -/
theorem straightenFamily_one
    {φ : CoherentFamily ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj L) C P}
    (h : φ.IsCoherent) (σ : ComposableArrows (Fin n → SimplexCategory)ᵒᵖ m) :
    SSet.ι₁ ▷ (Δ[m] ⊗ P) ≫ straightenFamily φ m σ = φ m σ := by
  have key := h.eq_of_eq (SimplexCategory.δ (0 : Fin (m + 2))) (σ.precomp (toZero σ.left.unop).op)
    (τ := σ) rfl (toZero σ.left.unop).op (𝟙 _) (Category.comp_id _).symm
    ((Category.id_comp _).trans (σ.map_id _)).symm
  ext q ⟨l, t, u⟩
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app key q) ⟨l, t, u⟩
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (whiskerLeft_const_one_simplexCone.{0} m L) q) ((t, l) : (Δ[m] ⊗ L : SSet.{0}).obj q)
  have e₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (C.map_id σ.right) q)
    ((φ m σ).app q ⟨l, t, u⟩)
  exact (congrArg (fun v => (φ (m + 1) (σ.precomp (toZero σ.left.unop).op)).app q ⟨l, v, u⟩)
    e₂).trans (e₁.symm.trans e₃)

end Family

/-- The homotopies to coherent transformations from the strict ones of their objects, for a functor
of constant diagrams. -/
def straightening {J : Type} [SmallCategory J] {n : ℕ} (C : NUpleSimplicialSpace.{0} n)
    (L : J ⥤ SSet.{0}) : transformationVertices C (L ⋙ Functor.const _) ⟶
      transformationVertices C (cylinders (L ⋙ Functor.const _)) where
  app _ := ↾fun φ => ⟨straightenFamily φ.1, isCoherent_straightenFamily φ.2⟩
  naturality _ _ _ := rfl

open HigherFusion in
/-- The spaces of lifts of coherent transformations from constant diagrams are those of their
families of objects. -/
theorem AreEquivalent.lifts_objectFamilies {E D : NUpleSimplicialSpace.{0} 3} (p : E ⟶ D)
    (hE : ∀ k, SSet.KanComplex (E.obj k)) (hD : ∀ k, SSet.KanComplex (D.obj k))
    {S A : BoxCell ⥤ NUpleSimplicialSpace.{0} 3} (i : S ⟶ A) (r : A ⟶ paramShape)
    {T : BoxCellᵒᵖ ⥤ Type} (z : T ⟶ transformationVertices E paramShape)
    (x : T ⟶ boxParam.op ⋙ E.core)
    (h : ∀ J t, objectValue (z.app J t).1 = SSet.yonedaEquiv.symm (x.app J t)) :
    AreEquivalent (CategoryOfElements.map z ⋙ lifts p i r)
      (CategoryOfElements.map (x ≫ objectFamilies E) ⋙ lifts p i r) := by
  refine (AreEquivalent.lifts_of_homotopy p hE hD i r
    (z ≫ straightening E (boxParam ⋙ SSet.stdSimplex)) ?_ ?_).symm
  · ext J t
    refine Subtype.ext (funext fun m => funext fun σ => ?_)
    refine (straightenFamily_zero (z.app J t).2 σ).trans ?_
    rw [h]
    rfl
  · ext J t
    exact Subtype.ext (funext fun m => funext fun σ => straightenFamily_one (z.app J t).2 σ)

end Supplements

end
