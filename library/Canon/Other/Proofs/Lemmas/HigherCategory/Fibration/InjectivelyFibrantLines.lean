import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.PreTrivial

/-!
# Injectively fibrant diagrams along equivalences and lines

An injectively fibrant diagram stays one along an equivalence of indices, and so do the lines of
one on a product at the indices of the second factor.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace Canon

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

/-- Injective fibrancy passes along isomorphisms. -/
theorem IsInjectivelyFibrant.of_diagramIso {X Y : J ⥤ SSet.{u}}
    (hX : IsInjectivelyFibrant X) (e : X ≅ Y) : IsInjectivelyFibrant Y := by
  intro A B i hi hw u
  obtain ⟨v, hv⟩ := hX i hi hw (u ≫ e.inv)
  exact ⟨v ≫ e.hom, by rw [reassoc_of% hv, e.inv_hom_id, Category.comp_id]⟩

/-- Restriction along an equivalence preserves injective fibrancy. -/
theorem IsInjectivelyFibrant.comp_equivalence {X : I ⥤ SSet.{u}} (hX : IsInjectivelyFibrant X)
    (e : J ≌ I) : IsInjectivelyFibrant (e.functor ⋙ X) := by
  intro A B i hi hw u
  let adj := (e.congrLeft (E := SSet.{u})).toAdjunction
  have : Mono (Functor.whiskerLeft e.inverse i) := by
    have : ∀ j, Mono (i.app j) := fun j ↦ inferInstance
    have : ∀ j, Mono ((Functor.whiskerLeft e.inverse i).app j) := fun j ↦ this _
    exact NatTrans.mono_of_mono_app _
  obtain ⟨v, hv⟩ := hX (Functor.whiskerLeft e.inverse i) this (fun j ↦ hw _)
    ((adj.homEquiv A X).symm u)
  exact ⟨adj.homEquiv B X v, (adj.homEquiv A X).symm.injective
    ((adj.homEquiv_naturality_left_symm _ _).trans
      ((congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ _)).trans hv))⟩

/-- The line at an index of the second factor of an injectively fibrant diagram on a product is
injectively fibrant. -/
theorem IsInjectivelyFibrant.flip_obj {X : J ⥤ K ⥤ SSet.{u}}
    (hX : IsInjectivelyFibrant (Functor.uncurry.obj X)) (k : K) :
    IsInjectivelyFibrant (X.flip.obj k) := by
  intro A B i hi hw u
  let C : J × K ⥤ SSet.{u} :=
    CategoryTheory.Prod.snd J K ⋙ coyoneda.obj (op k) ⋙ uliftFunctor.{u, 0} ⋙
      Functor.const SimplexCategoryᵒᵖ
  let s : (A : J ⥤ SSet.{u}) → J × K ⥤ SSet.{u} := fun A ↦
    { obj := fun p ↦ A.obj p.1 ⊗ C.obj p
      map := fun f ↦ A.map f.1 ⊗ₘ C.map f
      map_id := fun p ↦ by
        rw [prod_id_fst, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          id_tensorHom_id]
      map_comp := fun f g ↦ by
        rw [prod_comp_fst, Functor.map_comp, Functor.map_comp,
          MonoidalCategory.tensorHom_comp_tensorHom] }
  let si : s A ⟶ s B :=
    { app := fun p ↦ i.app p.1 ▷ C.obj p
      naturality := fun p q f ↦ by
        simp [s, ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom] }
  have : Mono si := by
    have : ∀ p, Mono (si.app p) := fun p ↦ ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
      ((cancel_mono (i.app p.1)).1 (by simpa [si] using w =≫ fst _ _))
      (by simpa [si] using w =≫ snd _ _)⟩
    exact NatTrans.mono_of_mono_app _
  let t : s A ⟶ Functor.uncurry.obj X :=
    { app := fun p ↦
        { app := fun l ↦ ↾fun z : (A.obj p.1).obj l × ULift.{u} (k ⟶ p.2) ↦
            ((X.obj p.1).map z.2.down).app l ((u.app p.1).app l z.1)
          naturality := fun l l' g ↦ ConcreteCategory.hom_ext _ _
            fun z : (A.obj p.1).obj l × ULift.{u} (k ⟶ p.2) ↦ by
              refine Eq.trans ?_ (NatTrans.naturality_apply ((X.obj p.1).map z.2.down) g _)
              exact congrArg (((X.obj p.1).map z.2.down).app l')
                (NatTrans.naturality_apply (u.app p.1) g z.1) }
      naturality := fun p q f ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
        fun z : (A.obj p.1).obj l × ULift.{u} (k ⟶ p.2) ↦ by
          change ((X.obj q.1).map (z.2.down ≫ f.2)).app l
              ((u.app q.1).app l ((A.map f.1).app l z.1)) =
            ((X.obj q.1).map f.2).app l (((X.map f.1).app p.2).app l
              (((X.obj p.1).map z.2.down).app l ((u.app p.1).app l z.1)))
          rw [Functor.map_comp]
          refine Eq.trans ?_ (congrArg (((X.obj q.1).map f.2).app l) (ConcreteCategory.congr_hom
            (NatTrans.congr_app ((X.map f.1).naturality z.2.down) l) ((u.app p.1).app l z.1)).symm)
          refine congrArg (fun w ↦
              ((X.obj q.1).map f.2).app l (((X.obj q.1).map z.2.down).app l w)) ?_
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality f.1) l) z.1 }
  obtain ⟨v, hv⟩ := hX si this (fun p ↦ IsWeakEquivalence.whiskerRight (hw p.1) _) t
  refine ⟨{ app := fun j ↦ lift (𝟙 _) (SSet.const (X := B.obj j)
              (Y := discreteSSet (ULift.{u} (k ⟶ k))) ⟨𝟙 k⟩) ≫ v.app (j, k)
            naturality := fun j j' f ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
              fun b ↦ ?_ }, NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦
                ConcreteCategory.hom_ext _ _ fun a ↦ ?_)⟩
  · have e := ConcreteCategory.congr_hom
      (NatTrans.congr_app (v.naturality (Prod.mkHom f (𝟙 k) : ((j, k) : J × K) ⟶ (j', k))) l)
      (show (B.obj j).obj l × ULift.{u} (k ⟶ k) from (b, ⟨𝟙 k⟩))
    refine Eq.trans ?_ (e.trans ?_)
    · exact congrArg ((v.app (j', k)).app l)
        (Prod.ext rfl (ULift.ext _ _ (Category.comp_id (𝟙 k)).symm))
    · change (((X.map f).app k ≫ (X.obj j').map (𝟙 k))).app l _ = _
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hv (j, k)) l)
      (show (A.obj j).obj l × ULift.{u} (k ⟶ k) from (a, ⟨𝟙 k⟩))).trans ?_
    change ((X.obj j).map (𝟙 k)).app l _ = _
    rw [CategoryTheory.Functor.map_id]
    rfl

end Canon
