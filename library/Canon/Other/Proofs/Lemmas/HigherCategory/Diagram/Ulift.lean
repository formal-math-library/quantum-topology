import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightAnodyne

/-!
# Diagrams of simplicial sets in a larger universe

Lifting diagrams of simplicial sets to a larger universe preserves small colimits, tensors,
pushout-products, homotopies, and weak equivalences between Kan complexes.

## Main results

* `Canon.mapSpace.nonempty_arrowIso_ulift_box`
* `Canon.IsWeakEquivalence.ulift`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

universe u

namespace SSet

open CartesianMonoidalCategory (fst snd lift)

/-- A product in a larger universe. -/
def tensorUliftIso (X Y : SSet.{0}) :
    uliftFunctor.{u, 0}.obj (X ⊗ Y) ≅ uliftFunctor.{u, 0}.obj X ⊗ uliftFunctor.{u, 0}.obj Y :=
  NatIso.ofComponents fun _ ↦ Equiv.toIso
    { toFun z := (⟨z.down.1⟩, ⟨z.down.2⟩)
      invFun z := ⟨(z.1.down, z.2.down)⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The larger universe keeps small colimits of diagrams. -/
instance preservesColimitsOfSize_uliftFunctor :
    PreservesColimitsOfSize.{0, 0} uliftFunctor.{u, 0} :=
  inferInstanceAs (PreservesColimitsOfSize.{0, 0}
    ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{u, 0}))

/-- A subcomplex in a larger universe. -/
def uliftSubcomplexIso {X : SSet.{0}} {X' : SSet.{u}} (e : uliftFunctor.{u, 0}.obj X ≅ X')
    (A : X.Subcomplex) (A' : X'.Subcomplex)
    (h : ∀ m (x : X.obj m), x ∈ A.obj m ↔ e.hom.app m ⟨x⟩ ∈ A'.obj m) :
    uliftFunctor.{u, 0}.obj (A : SSet.{0}) ≅ (A' : SSet.{u}) :=
  NatIso.ofComponents
    (fun m ↦ Equiv.toIso
      { toFun x := ⟨e.hom.app m ⟨x.down.1⟩, (h m _).1 x.down.2⟩
        invFun x := ⟨⟨(e.inv.app m x.1).down, (h m _).2 (by
          convert x.2 using 1
          exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id m) x.1)⟩⟩
        left_inv x := ULift.ext _ _ (Subtype.ext (congrArg ULift.down
          (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id m) ⟨x.down.1⟩)))
        right_inv x := Subtype.ext
          (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id m) x.1) })
    fun g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
      (NatTrans.naturality_apply e.hom g ⟨x.down.1⟩)

/-- The inclusion of a subcomplex in a larger universe. -/
def uliftSubcomplexArrowIso {X : SSet.{0}} {X' : SSet.{u}} (e : uliftFunctor.{u, 0}.obj X ≅ X')
    (A : X.Subcomplex) (A' : X'.Subcomplex)
    (h : ∀ m (x : X.obj m), x ∈ A.obj m ↔ e.hom.app m ⟨x⟩ ∈ A'.obj m) :
    Arrow.mk (uliftFunctor.{u, 0}.map A.ι) ≅ Arrow.mk A'.ι :=
  Arrow.isoMk (uliftSubcomplexIso e A A' h) e rfl

/-- A horn inclusion in a larger universe. -/
def hornUliftArrowIso {n : ℕ} (i : Fin (n + 1)) :
    Arrow.mk (uliftFunctor.{u, 0}.map (Λ[n, i] : Subcomplex Δ[n]).ι) ≅
      Arrow.mk (Λ[n, i] : Subcomplex Δ[n]).ι :=
  uliftSubcomplexArrowIso (stdSimplexUliftIso n) _ _ fun _ _ ↦ Iff.rfl

/-- A boundary inclusion in a larger universe. -/
def boundaryUliftArrowIso (n : ℕ) :
    Arrow.mk (uliftFunctor.{u, 0}.map (∂Δ[n] : Subcomplex Δ[n]).ι) ≅
      Arrow.mk (∂Δ[n] : Subcomplex Δ[n]).ι :=
  uliftSubcomplexArrowIso (stdSimplexUliftIso n) _ _ fun _ _ ↦ Iff.rfl

end SSet

namespace Canon

variable {J : Type} [SmallCategory J]

namespace mapSpace

variable {X X' : J ⥤ SSet.{0}} {B L : SSet.{0}}

/-- A tensor in a larger universe. -/
noncomputable def tensorRightUliftIso {Y : J ⥤ SSet.{u}}
    (a : X ⋙ SSet.uliftFunctor.{u, 0} ≅ Y) {L' : SSet.{u}}
    (c : SSet.uliftFunctor.{u, 0}.obj L ≅ L') :
    (X ⋙ tensorRight L) ⋙ SSet.uliftFunctor.{u, 0} ≅ Y ⋙ tensorRight L' :=
  NatIso.ofComponents (fun j ↦ SSet.tensorUliftIso (X.obj j) L ≪≫ tensorIso (a.app j) c)
    fun {i j} g ↦ by
      refine SSet.hom_ext fun m ↦ ?_
      ext z
      have key : ∀ x : (X.obj i).obj m, (a.hom.app j).app m ⟨(X.map g).app m x⟩ =
          (Y.map g).app m ((a.hom.app i).app m ⟨x⟩) := fun x ↦
        ConcreteCategory.congr_hom (NatTrans.congr_app (a.hom.naturality g) m) ⟨x⟩
      exact Prod.ext (key z.down.1) rfl

/-- The pushout-product in a larger universe. -/
theorem nonempty_arrowIso_ulift_box {f : X ⟶ X'} {i : B ⟶ L} {Y Y' : J ⥤ SSet.{u}} {g : Y ⟶ Y'}
    {B' L' : SSet.{u}} {i' : B' ⟶ L'}
    (e : Arrow.mk (Functor.whiskerRight f SSet.uliftFunctor.{u, 0}) ≅ Arrow.mk g)
    (e' : Arrow.mk (SSet.uliftFunctor.{u, 0}.map i) ≅ Arrow.mk i') :
    Nonempty (Arrow.mk (Functor.whiskerRight (box f i) SSet.uliftFunctor.{u, 0}) ≅
      Arrow.mk (box g i')) := by
  let U := (Functor.whiskeringRight J _ _).obj SSet.uliftFunctor.{u, 0}
  let a : X ⋙ SSet.uliftFunctor.{u, 0} ≅ Y := Arrow.leftFunc.mapIso e
  let a' : X' ⋙ SSet.uliftFunctor.{u, 0} ≅ Y' := Arrow.rightFunc.mapIso e
  let c : SSet.uliftFunctor.{u, 0}.obj B ≅ B' := Arrow.leftFunc.mapIso e'
  let c' : SSet.uliftFunctor.{u, 0}.obj L ≅ L' := Arrow.rightFunc.mapIso e'
  have hf : ∀ j m (x : (X.obj j).obj m), (g.app j).app m ((a.hom.app j).app m ⟨x⟩) =
      (a'.hom.app j).app m ⟨(f.app j).app m x⟩ := fun j m x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (Arrow.w e.hom) j) m) ⟨x⟩
  have hi : ∀ m (b : B.obj m), i'.app m (c.hom.app m ⟨b⟩) = c'.hom.app m ⟨i.app m b⟩ := fun m b ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (Arrow.w e'.hom) m) ⟨b⟩
  have w₁ : U.map (Functor.whiskerLeft X ((tensoringRight SSet.{0}).map i)) ≫
      (tensorRightUliftIso a c').hom = (tensorRightUliftIso a c).hom ≫
        Functor.whiskerLeft Y ((tensoringRight SSet.{u}).map i') := by
    refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun m ↦ ?_)
    ext z
    refine Prod.ext rfl ?_
    exact (hi m z.down.2).symm
  have w₂ : U.map (Functor.whiskerRight f (tensorRight B)) ≫
      (tensorRightUliftIso a' c).hom = (tensorRightUliftIso a c).hom ≫
        Functor.whiskerRight g (tensorRight B') := by
    refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun m ↦ ?_)
    ext z
    refine Prod.ext ?_ rfl
    exact (hf j m z.down.1).symm
  have h := ((IsPushout.of_hasPushout (Functor.whiskerLeft X ((tensoringRight SSet.{0}).map i))
    (Functor.whiskerRight f (tensorRight B))).map U).of_iso (tensorRightUliftIso a c)
    (tensorRightUliftIso a c') (tensorRightUliftIso a' c) (Iso.refl _) w₁ w₂
    (inl' := (tensorRightUliftIso a c').inv ≫ U.map (pushout.inl _ _))
    (inr' := (tensorRightUliftIso a' c).inv ≫ U.map (pushout.inr _ _))
    (by simp) (by simp)
  refine ⟨Arrow.isoMk h.isoPushout (tensorRightUliftIso a' c') ?_⟩
  refine ((IsPushout.of_hasPushout _ _).map U).hom_ext ?_ ?_
  · change U.map (pushout.inl _ _) ≫ h.isoPushout.hom ≫ box g i' =
      U.map (pushout.inl _ _) ≫ U.map (box f i) ≫ _
    rw [← U.map_comp_assoc]
    simp only [box]
    rw [pushout.inl_desc]
    have := h.inl_isoPushout_hom
    rw [Category.assoc, Iso.inv_comp_eq] at this
    rw [reassoc_of% this, pushout.inl_desc]
    refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun m ↦ ?_)
    ext z
    refine Prod.ext ?_ rfl
    exact hf j m z.down.1
  · change U.map (pushout.inr _ _) ≫ h.isoPushout.hom ≫ box g i' =
      U.map (pushout.inr _ _) ≫ U.map (box f i) ≫ _
    rw [← U.map_comp_assoc]
    simp only [box]
    rw [pushout.inr_desc]
    have := h.inr_isoPushout_hom
    rw [Category.assoc, Iso.inv_comp_eq] at this
    rw [reassoc_of% this, pushout.inr_desc]
    refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun m ↦ ?_)
    ext z
    refine Prod.ext rfl ?_
    exact hi m z.down.2

/-- Maps of diagrams which lie in one component are joined by a homotopy in a larger universe. -/
theorem exists_homotopy_ulift {Z : J ⥤ SSet.{0}} (hZ : IsInjectivelyFibrant Z) {v w : X ⟶ Z}
    (h : SSet.π₀.mk (ofHom v) = SSet.π₀.mk (ofHom w)) :
    ∃ H : (X ⋙ SSet.uliftFunctor.{u, 0}) ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶
        Z ⋙ SSet.uliftFunctor.{u, 0},
      (∀ j, SSet.ι₀ ≫ H.app j = SSet.uliftFunctor.{u, 0}.map (v.app j)) ∧
        ∀ j, SSet.ι₁ ≫ H.app j = SSet.uliftFunctor.{u, 0}.map (w.app j) := by
  obtain ⟨H, h₀, h₁⟩ := exists_homotopy_of_π₀_eq hZ h
  refine ⟨(tensorRightUliftIso (Iso.refl _) (SSet.stdSimplexUliftIso.{u} 1)).inv ≫
    Functor.whiskerRight H _, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [← h₀ j, SSet.uliftFunctor.map_comp]
    rfl
  · rw [← h₁ j, SSet.uliftFunctor.map_comp]
    rfl

/-- Maps of diagrams which lie in one component restrict homotopically in a larger universe. -/
theorem isHomotopic_precomp_ulift {Z : J ⥤ SSet.{0}} (hZ : IsInjectivelyFibrant Z) {v w : X ⟶ Z}
    (h : SSet.π₀.mk (ofHom v) = SSet.π₀.mk (ofHom w)) (T : J ⥤ SSet.{u}) :
    IsHomotopic (precomp (Functor.whiskerRight v SSet.uliftFunctor.{u, 0}) T)
      (precomp (Functor.whiskerRight w SSet.uliftFunctor.{u, 0}) T) := by
  obtain ⟨H, h₀, h₁⟩ := exists_homotopy_ulift hZ h
  exact IsHomotopic.of_homotopy _ (ι₀_precompHomotopy h₀ T) (ι₁_precompHomotopy h₁ T)

end mapSpace

/-- Homotopic maps to a Kan complex stay homotopic in a larger universe. -/
theorem IsHomotopic.ulift {A Z : SSet.{0}} [SSet.KanComplex Z] {v w : A ⟶ Z}
    (h : IsHomotopic v w) :
    IsHomotopic (SSet.uliftFunctor.{u, 0}.map v) (SSet.uliftFunctor.{u, 0}.map w) := by
  obtain ⟨H, rfl, rfl⟩ := h.exists_homotopy
  refine IsHomotopic.of_homotopy ((tensorIso (Iso.refl _) (SSet.stdSimplexUliftIso.{u} 1)).inv ≫
    (SSet.tensorUliftIso A Δ[1]).inv ≫ SSet.uliftFunctor.{u, 0}.map H) ?_ ?_
  · rw [SSet.uliftFunctor.map_comp]
    rfl
  · rw [SSet.uliftFunctor.map_comp]
    rfl

/-- A weak equivalence of Kan complexes stays one in a larger universe. -/
theorem IsWeakEquivalence.ulift {A B : SSet.{0}} [SSet.KanComplex A] [SSet.KanComplex B]
    {f : A ⟶ B} (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (SSet.uliftFunctor.{u, 0}.map f) := by
  obtain ⟨g, hfg, hgf⟩ := hf.exists_homotopy_inverse
  refine .of_isHomotopic (g := SSet.uliftFunctor.{u, 0}.map g) ?_ ?_
  · simpa using hfg.ulift
  · simpa using hgf.ulift

end Canon
