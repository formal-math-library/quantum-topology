import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectivelyFibrantLines
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.ExponentialRestriction

/-!
# Lines of an injectively fibrant diagram restricted jointly

In an injectively fibrant diagram on a product, the line at an index maps to the lines at a
family of indices under it. When the corepresented diagrams of these embed disjointly, maps into
the line extend along levelwise acyclic monomorphisms with prescribed restrictions.

## Main results

* `Canon.IsInjectivelyFibrant.exists_lift_jointRestriction`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {J K : Type} [SmallCategory J] [SmallCategory K] {V W : Type}

/-- The maps out of some indices. -/
private def homsFrom (c : V → K) : K ⥤ Type where
  obj m := Σ v, (c v ⟶ m)
  map f := ↾fun z ↦ ⟨z.1, z.2 ≫ f⟩

/-- The maps out of some indices, as a constant diagram on a product. -/
private abbrev homsShape (c : V → K) : J × K ⥤ SSet.{u} :=
  CategoryTheory.Prod.snd J K ⋙ homsFrom c ⋙ uliftFunctor.{u, 0} ⋙
    Functor.const SimplexCategoryᵒᵖ

variable {X : J ⥤ K ⥤ SSet.{u}}

/-- Maps into the lines at some indices, as one map out of the copies. -/
private def copiesDesc (c : V → K) {A : J ⥤ SSet.{u}} (ψ : ∀ v, A ⟶ X.flip.obj (c v)) :
    homsShape.{u} (J := J) c ⊗ (CategoryTheory.Prod.fst J K ⋙ A) ⟶ Functor.uncurry.obj X where
  app q :=
    { app := fun l ↦ ↾fun z : ULift.{u} (Σ v, (c v ⟶ q.2)) × (A.obj q.1).obj l ↦
        ((X.obj q.1).map z.1.down.2).app l (((ψ z.1.down.1).app q.1).app l z.2)
      naturality := fun l l' g ↦ ConcreteCategory.hom_ext _ _
        fun z : ULift.{u} (Σ v, (c v ⟶ q.2)) × (A.obj q.1).obj l ↦ by
          refine Eq.trans ?_ (NatTrans.naturality_apply ((X.obj q.1).map z.1.down.2) g _)
          exact congrArg (((X.obj q.1).map z.1.down.2).app l')
            (NatTrans.naturality_apply ((ψ z.1.down.1).app q.1) g z.2) }
  naturality q r f := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun z : ULift.{u} (Σ v, (c v ⟶ q.2)) × (A.obj q.1).obj l ↦ by
      change ((X.obj r.1).map (z.1.down.2 ≫ f.2)).app l
          (((ψ z.1.down.1).app r.1).app l ((A.map f.1).app l z.2)) =
        ((X.obj r.1).map f.2).app l (((X.map f.1).app q.2).app l
          (((X.obj q.1).map z.1.down.2).app l (((ψ z.1.down.1).app q.1).app l z.2)))
      rw [Functor.map_comp]
      refine Eq.trans ?_ (congrArg (((X.obj r.1).map f.2).app l) (ConcreteCategory.congr_hom
        (NatTrans.congr_app ((X.map f.1).naturality z.1.down.2) l) _)).symm
      exact congrArg (fun w ↦ ((X.obj r.1).map f.2).app l (((X.obj r.1).map z.1.down.2).app l w))
        (ConcreteCategory.congr_hom (NatTrans.congr_app ((ψ z.1.down.1).naturality f.1) l) z.2)

/-- The map of maps out of indices given by maps of indices. -/
private def homsAlong {c : V → K} {d : W → K} (t : V → W) (g : ∀ v, d (t v) ⟶ c v) :
    homsFrom c ⟶ homsFrom d where
  app _ := ↾fun z ↦ ⟨t z.1, g z.1 ≫ z.2⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z ↦
    congrArg (Sigma.mk (t z.1)) (Category.assoc (g z.1) z.2 f).symm

/-- In an injectively fibrant diagram on a product, maps into the line at an index extend along a
levelwise acyclic monomorphism with prescribed restrictions to lines under it whose corepresented
diagrams embed disjointly. -/
theorem IsInjectivelyFibrant.exists_lift_jointRestriction
    (hX : IsInjectivelyFibrant (Functor.uncurry.obj X)) {c : V → K} {d : K} (g : ∀ v, d ⟶ c v)
    (hg : ∀ m, Function.Injective fun z : Σ v, (c v ⟶ m) ↦ g z.1 ≫ z.2)
    {A B : J ⥤ SSet.{u}} (i : A ⟶ B) [Mono i] (hi : IsLevelwiseWeakEquivalence i)
    (φ : A ⟶ X.flip.obj d) (ψ : ∀ v, B ⟶ X.flip.obj (c v))
    (w : ∀ v, φ ≫ X.flip.map (g v) = i ≫ ψ v) :
    ∃ L : B ⟶ X.flip.obj d, i ≫ L = φ ∧ ∀ v, L ≫ X.flip.map (g v) = ψ v := by
  let α : homsShape.{u} (J := J) c ⟶ homsShape (fun _ : Unit ↦ d) :=
    Functor.whiskerLeft _ (Functor.whiskerRight (homsAlong (fun _ ↦ ()) g) _)
  have : Mono α := by
    have : ∀ q, Mono (α.app q) := fun q ↦
      have : ∀ l, Mono ((α.app q).app l) := fun l ↦ (mono_iff_injective _).2
        fun (a b : ULift.{u} (Σ v, (c v ⟶ q.2))) h ↦ ULift.ext _ _ (hg q.2
          (congrArg (fun s : ULift.{u} (Σ _ : Unit, (d ⟶ q.2)) ↦ s.down.2) h :))
      NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  let i' := Functor.whiskerLeft (CategoryTheory.Prod.fst J K) i
  have : Mono i' := by
    have : ∀ q, Mono (i'.app q) := fun q ↦ inferInstanceAs (Mono (i.app q.1))
    exact NatTrans.mono_of_mono_app _
  have sq : CommSq (curry (copiesDesc (fun _ : Unit ↦ d) fun _ ↦ φ)) i'
      ((MonoidalClosed.pre α).app (Functor.uncurry.obj X)) (curry (copiesDesc c ψ)) := ⟨by
    refine uncurry_injective ?_
    rw [uncurry_pre_app, uncurry_natural_left, uncurry_curry, uncurry_curry]
    refine NatTrans.ext (funext fun q ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun z : ULift.{u} (Σ v, (c v ⟶ q.2)) × (A.obj q.1).obj l ↦ ?_)
    change ((X.obj q.1).map (g z.1.down.1 ≫ z.1.down.2)).app l ((φ.app q.1).app l z.2) =
      ((X.obj q.1).map z.1.down.2).app l (((ψ z.1.down.1).app q.1).app l ((i.app q.1).app l z.2))
    rw [Functor.map_comp]
    exact congrArg (((X.obj q.1).map z.1.down.2).app l)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (w z.1.down.1) q.1) l)
        z.2)⟩
  have := isInjectiveFibration_pre α hX i' inferInstance fun q ↦ hi q.1
  let v := uncurry sq.lift
  have hv₁ : (_ ◁ i') ≫ v = copiesDesc (fun _ : Unit ↦ d) fun _ ↦ φ := by
    rw [← uncurry_natural_left, sq.fac_left, uncurry_curry]
  have hv₂ : (α ▷ _) ≫ v = copiesDesc c ψ := by
    rw [← uncurry_pre_app, sq.fac_right, uncurry_curry]
  let one : ∀ (j : J) (l : SimplexCategoryᵒᵖ), (B.obj j).obj l →
      ULift.{u} (Σ _ : Unit, (d ⟶ d)) × (B.obj j).obj l := fun _ _ b ↦ (⟨⟨(), 𝟙 d⟩⟩, b)
  refine ⟨{ app := fun j ↦
              lift (SSet.const (X := B.obj j)
                (Y := discreteSSet (ULift.{u} (Σ _ : Unit, (d ⟶ d)))) ⟨⟨(), 𝟙 d⟩⟩) (𝟙 _) ≫
              v.app (j, d)
            naturality := fun j j' f ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
              fun b ↦ ?_ }, ?_, fun e ↦ ?_⟩
  · refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (v.naturality (Prod.mkHom f (𝟙 d) : ((j, d) : J × K) ⟶ (j', d))) l) (one j l b)).trans ?_)
    · exact congrArg ((v.app (j', d)).app l) (Prod.ext (ULift.ext _ _
        (congrArg (Sigma.mk ()) (Category.comp_id (𝟙 d)).symm)) rfl)
    · change (((X.map f).app d ≫ (X.obj j').map (𝟙 d))).app l _ = _
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
  · refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun a ↦ ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hv₁ (j, d)) l)
      (show ULift.{u} (Σ _ : Unit, (d ⟶ d)) × (A.obj j).obj l from (⟨⟨(), 𝟙 d⟩⟩, a))).trans ?_
    change ((X.obj j).map (𝟙 d)).app l _ = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  · refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun b ↦ ?_)
    have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (v.naturality (Prod.mkHom (𝟙 j) (g e) : ((j, d) : J × K) ⟶ (j, c e))) l) (one j l b)
    have e₂ : ((X.map (𝟙 j)).app d ≫ (X.obj j).map (g e)) = (X.flip.map (g e)).app j := by
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      rfl
    refine Eq.trans ?_ (((ConcreteCategory.congr_hom (NatTrans.congr_app e₂ l) _).symm.trans
      e₁.symm).trans ?_)
    · rfl
    refine ((congrArg ((v.app (j, c e)).app l) ?_).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hv₂ (j, c e)) l)
        (show ULift.{u} (Σ v, (c v ⟶ c e)) × (B.obj j).obj l from (⟨⟨e, 𝟙 _⟩⟩, b)))).trans ?_
    · exact Prod.ext (ULift.ext _ _ (congrArg (Sigma.mk ())
        ((Category.id_comp _).trans (Category.comp_id _).symm)))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_id j) l) b :)
    · change ((X.obj j).map (𝟙 (c e))).app l _ = _
      rw [CategoryTheory.Functor.map_id]
      rfl

end Canon
