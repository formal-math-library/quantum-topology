import Canon.Lemmas.HigherCat.LevelComponents
import Canon.Lemmas.Supplements.CobordismAction.Proofs.EndomorphismFamilies

/-!
# The 2-endomorphisms of homotopic families of objects

Two homotopic maps from a space `X` to the objects of a 3-fold Segal space give equivalent families
of 2-endomorphisms: both are restrictions of the cells over the paths of the homotopy.

## Main results

* `Supplements.areEquivalent_endomorphismFamilies_of_homotopy`
* `Supplements.areEquivalent_endomorphismCellsOf`: the same for the cells over boxes.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

/-- Lifts over families of transformations restrict along levelwise weak equivalences of diagrams
to equivalent spaces of lifts. -/
theorem exists_isWeakEquivalence_lifts {J K : Type} [SmallCategory J] [SmallCategory K]
    {E D : K ⥤ SSet.{0}} (p : E ⟶ D) {S A B S' A' B' : J ⥤ K ⥤ SSet.{0}} {i : S ⟶ A} {i' : S' ⟶ A'}
    {r : A ⟶ B} {r' : A' ⟶ B'} {s : S' ⟶ S} {a : A' ⟶ A} {b : B' ⟶ B}
    (hE : ∀ k, SSet.KanComplex (E.obj k)) (hD : ∀ k, SSet.KanComplex (D.obj k))
    (hs : ∀ j k, IsWeakEquivalence ((s.app j).app k))
    (ha : ∀ j k, IsWeakEquivalence ((a.app j).app k)) (h : i' ≫ a = s ≫ i) (h' : r' ≫ b = a ≫ r)
    {F : Jᵒᵖ ⥤ Type} {f : F ⟶ transformationVertices E B} {g : F ⟶ transformationVertices E B'}
    (e : g = f ≫ transformationVertices.precomp E b) :
    ∃ t : CategoryOfElements.map f ⋙ lifts p i r ⟶ CategoryOfElements.map g ⋙ lifts p i' r',
      ∀ x, IsWeakEquivalence (t.app x) := by
  subst e
  exact ⟨Functor.whiskerLeft (CategoryOfElements.map f) (lifts.restrict p s a b h h'), fun x =>
    isWeakEquivalence_liftSpace_restrict p _ _ (b.app x.1.unop) hE hD (hs _) (ha _)
      (congrArg (fun t => t.app x.1.unop) h) (congrArg (fun t => t.app x.1.unop) h') rfl⟩

/-- The interval, as a shape of families of cells. -/
def intervalShape : (Fin 3 → SimplexCategory) × SimplexCategory ⥤ NUpleSimplicialSpace.{0} 3 :=
  (Functor.const _).obj (NUpleSimplicialSpace.const 3 Δ[1])

/-- The ends of the cylinder of a shape. -/
def cylinderEnd (B : (Fin 3 → SimplexCategory) × SimplexCategory ⥤ NUpleSimplicialSpace.{0} 3)
    (i : Fin 2) : B ⟶ B ⊗ intervalShape :=
  lift (𝟙 B) { app J := { app K := SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) } }

/-- The ends of a cylinder are levelwise weak equivalences. -/
theorem isWeakEquivalence_cylinderEnd
    (B : (Fin 3 → SimplexCategory) × SimplexCategory ⥤ NUpleSimplicialSpace.{0} 3) (i : Fin 2)
    (J) (K) : IsWeakEquivalence (((cylinderEnd B i).app J).app K) :=
  .of_comp_right (isWeakEquivalence_fst_stdSimplex_one _) (isWeakEquivalence_id _)

variable {X : SSet.{0}}

/-- The transformation that a family of paths of objects gives. -/
def pathFamily {C : NUpleSimplicialSpace.{0} 3} (H : X ⊗ Δ[1] ⟶ C.core) {p : SimplexCategory}
    (x : X.obj (op p)) :
    NUpleSimplicialSpace.const 3 (SSet.stdSimplex.obj p) ⊗ NUpleSimplicialSpace.const 3 Δ[1] ⟶
      C where
  app K := (SSet.yonedaEquiv.symm x ▷ Δ[1] ≫ H) ≫ (degenerateCells C).app K
  naturality _ _ f := (congrArg ((SSet.yonedaEquiv.symm x ▷ Δ[1] ≫ H) ≫ ·)
    ((degenerateCells C).naturality f)).trans (Category.assoc _ _ _).symm

/-- The families of paths of objects over the parameters of families of cells. -/
def pathFamilies {C : NUpleSimplicialSpace.{0} 3} (H : X ⊗ Δ[1] ⟶ C.core) :
    (CategoryTheory.Prod.snd (Fin 3 → SimplexCategory) _).op ⋙ X ⟶
      transformationVertices C (familyParam ⊗ intervalShape) where
  app J := ↾fun x => coherentNat.ofNatTrans (pathFamily H x)
  naturality J K f := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Eq.trans (congrArg coherentNat.ofNatTrans (NatTrans.ext (funext fun L => ?_)))
      (coherentNat.precomp_ofNatTrans _ _).symm
    change (SSet.yonedaEquiv.symm (X.map f.unop.2.op x) ▷ Δ[1] ≫ H) ≫
      (degenerateCells C).app L = (SSet.stdSimplex.map f.unop.2 ▷ Δ[1]) ≫
        (SSet.yonedaEquiv.symm x ▷ Δ[1] ≫ H) ≫ (degenerateCells C).app L
    rw [← SSet.yonedaEquiv_symm_naturality_left (X := X) f.unop.2 x, comp_whiskerRight]
    rfl

/-- The families of objects of a space. -/
def simplexFamilies {C : NUpleSimplicialSpace.{0} 3} (v : X ⟶ C.core) :
    (CategoryTheory.Prod.snd (Fin 3 → SimplexCategory) _).op ⋙ X ⟶
      transformationVertices C familyParam where
  app J := ↾fun x => ((familyCells C).obj (⟨op J.unop.2, v.app _ x⟩, op J.unop.1)).2
  naturality J K f := by
    apply ConcreteCategory.hom_ext
    intro x
    let g : X.elementsMk _ x ⟶ X.elementsMk _ (X.map f.unop.2.op x) := ⟨f.unop.2.op, rfl⟩
    exact ((familyCells C).map (Prod.mkHom ((CategoryOfElements.map v).map g) f.unop.1.op)).2.symm

/-- The ends of a family of paths. -/
theorem pathFamilies_precomp {C : NUpleSimplicialSpace.{0} 3} (H : X ⊗ Δ[1] ⟶ C.core) (i : Fin 2) :
    pathFamilies H ≫ transformationVertices.precomp C (cylinderEnd familyParam i) =
      simplexFamilies (lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H) := by
  refine NatTrans.ext (funext fun J => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine (coherentNat.precomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans ?_)
  refine NatTrans.ext (funext fun K => ?_)
  exact congrArg (· ≫ (degenerateCells C).app K) (SSet.yonedaEquiv_symm_comp (X := X) (Y := C.core)
    x (lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H))

/-- The simplices of `X` with a multi-index. -/
def simplexCells (X : SSet.{0}) : X.Elements × (Fin 3 → SimplexCategory)ᵒᵖ ⥤
    ((CategoryTheory.Prod.snd (Fin 3 → SimplexCategory) _).op ⋙ X).Elements where
  obj a := ⟨op (a.2.unop, a.1.1.unop), a.1.2⟩
  map f := ⟨Quiver.Hom.op (f.2.unop, f.1.1.unop), f.1.2⟩

variable {E D : NUpleSimplicialSpace.{0} 3}

/-- The families of 2-endomorphisms over the paths of a homotopy restrict to those at its ends. -/
theorem exists_restrict_endomorphismFamilies (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k)) (H : X ⊗ Δ[1] ⟶ E.core) (p : E ⟶ D) (i : Fin 2) :
    ∃ a : simplexCells X ⋙ CategoryOfElements.map (pathFamilies H) ⋙
        lifts p (loopedFamilyShape.ι ▷ intervalShape) (familyShape.param ▷ intervalShape) ⟶
      Functor.uncurry.obj (endomorphismFamilies
        (lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H) p),
      ∀ d, IsWeakEquivalence (a.app d) := by
  obtain ⟨a, ha⟩ := exists_isWeakEquivalence_lifts (i := loopedFamilyShape.ι ▷ intervalShape)
    (r := familyShape.param ▷ intervalShape) (i' := loopedFamilyShape.ι) (r' := familyShape.param)
    (s := cylinderEnd loopedFamilyShape i) (a := cylinderEnd familyShape i)
    (b := cylinderEnd familyParam i) p hE hD (isWeakEquivalence_cylinderEnd _ _)
    (isWeakEquivalence_cylinderEnd _ _) rfl rfl (pathFamilies_precomp H i).symm
  let e := uncurryCompCurryIso (CategoryOfElements.map
    (lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H))
    (familyCells E ⋙ lifts p loopedFamilyShape.ι familyShape.param)
  exact ⟨Functor.whiskerLeft (simplexCells X) a ≫ e.inv,
    fun _ => (ha _).comp (isWeakEquivalence_id _)⟩

/-- **Homotopic families of objects have equivalent 2-endomorphisms.** -/
theorem areEquivalent_endomorphismFamilies_of_homotopy (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k)) (H : X ⊗ Δ[1] ⟶ E.core) (p : E ⟶ D) :
    AreEquivalent (Functor.uncurry.obj (endomorphismFamilies (SSet.ι₀ ≫ H) p))
      (Functor.uncurry.obj (endomorphismFamilies (SSet.ι₁ ≫ H) p)) :=
  let ⟨a, ha⟩ := exists_restrict_endomorphismFamilies hE hD H p 0
  let ⟨b, hb⟩ := exists_restrict_endomorphismFamilies hE hD H p 1
  .of_span (fun _ => kanComplex_liftSpace _ hE hD _) a b ha hb

/-- Homotopic families of objects have equivalent cells of 2-endomorphisms over boxes. -/
theorem areEquivalent_endomorphismCellsOf [ModObj smallRotations X]
    {E D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hE : ∀ k, SSet.KanComplex ((E.obj (1 : ℕ)).obj k))
    (hD : ∀ k, SSet.KanComplex ((D.obj (1 : ℕ)).obj k)) (H : X ⊗ Δ[1] ⟶ (E.obj (1 : ℕ)).core)
    (π : E ⟶ D) :
    AreEquivalent (endomorphismCellsOf (SSet.ι₀ ≫ H) π) (endomorphismCellsOf (SSet.ι₁ ≫ H) π) :=
  (areEquivalent_endomorphismFamilies hE hD _ π).trans
    (((areEquivalent_endomorphismFamilies_of_homotopy hE hD H (π.app (1 : ℕ))).restrict
      (boxSimplices X)).trans (areEquivalent_endomorphismFamilies hE hD _ π).symm)

end Supplements

end
