import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.ExponentialRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.BaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.FibrewiseComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.MorphismFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.EdgeFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Restriction

/-!
# Edges between two objects as a fibre of a power

The fibre of the power of a simplicial space by the interval over the power by its two ends, at two
objects, has at every simplex the families of edges between them. So in an injectively fibrant
Segal space the constant families make the space of edges between the objects weakly equivalent to
every level of this fibre.

## Main definitions

* `Canon.SimplicialSpace.powerLevelIso`
* `Canon.SimplicialSpace.edgePower`
* `Canon.SimplicialSpace.endsPower`

## Main results

* `Canon.SimplicialSpace.isWeakEquivalence_edgeFibre`
* `Canon.SimplicialSpace.isDiscretelyFibrant_edgeFibre`
* `Canon.SimplicialSpace.isIso_lift_pre_of_bijective`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.SimplicialSpace

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {L L' : SimplicialSpace.{u}}

/-- The levels of a power as spaces of maps out of products. -/
noncomputable def powerLevelIso (P : SSet.{u}) (p : SimplexCategoryᵒᵖ) (L : SimplicialSpace.{u}) :
    (L.power P).obj p ≅
      mapSpace (discreteSpace (P ⊗ SSet.stdSimplex.obj p.unop)) L :=
  (evalStd p.unop _).symm ≪≫ powerIso P _ L

/-- A map of simplicial spaces read at a level is postcomposition. -/
theorem evalStd_inv_postcomp (F : L ⟶ L') (p : SimplexCategoryᵒᵖ) :
    F.app p ≫ (evalStd p.unop L').inv =
      (evalStd p.unop L).inv ≫ discretePostcomp F (SSet.stdSimplex.obj p.unop) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact SSet.hom_ext fun _ ↦ rfl

/-- The levels of a power are natural in the shape. -/
theorem powerLevelIso_pre {P Q : SSet.{u}} (c : P ⟶ Q) (p : SimplexCategoryᵒᵖ)
    (L : SimplicialSpace.{u}) :
    ((MonoidalClosed.pre (discreteSpaceMap c)).app L).app p ≫ (powerLevelIso P p L).hom =
      (powerLevelIso Q p L).hom ≫
        mapSpace.precomp (discreteSpaceMap (c ▷ SSet.stdSimplex.obj p.unop)) L := by
  simp only [powerLevelIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, evalStd_inv_postcomp, Category.assoc]
  refine congrArg (_ ≫ ·) (SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    NatTrans.ext (funext fun a ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ ?_))
  rintro ⟨⟨f, t⟩, s⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (uncurry_pre_app L
      (show discreteSpace (SSet.stdSimplex.obj p.unop) ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶
        L.power Q from φ) (discreteSpaceMap c)) a) m)
    (show P.obj a × ((SSet.stdSimplex.obj p.unop).obj a × (SSet.stdSimplex.obj l.unop).obj m) from
      (f, (t, s)))

/-- The values of a point of a power read at a level. -/
theorem powerLevelIso_curry_apply {P : SSet.{u}} {A : SimplicialSpace.{u}}
    (g : discreteSpace P ⊗ A ⟶ L) (p : SimplexCategoryᵒᵖ) {l c m : SimplexCategoryᵒᵖ}
    (o : (A.obj p).obj l) (f : P.obj c) (t : (SSet.stdSimplex.{u}.obj p.unop).obj c)
    (s : (SSet.stdSimplex.{u}.obj l.unop).obj m) :
    (((((curry g).app p ≫ (powerLevelIso P p L).hom).app l o)).app c).app m
        (show (P.obj c × (SSet.stdSimplex.{u}.obj p.unop).obj c) ×
          (SSet.stdSimplex.{u}.obj l.unop).obj m from ((f, t), s)) =
      (g.app c).app m (f, (A.map (SSet.stdSimplex.objEquiv t).op).app m
        ((A.obj p).map (SSet.stdSimplex.objEquiv s).op o)) := by
  rw [powerLevelIso, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, evalStd_inv_postcomp,
    Category.assoc]
  let φ : discreteSpace (SSet.stdSimplex.obj p.unop) ⋙
      tensorRight (SSet.stdSimplex.obj l.unop) ⟶ A :=
    (evalStd p.unop A).inv.app l o
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    ((uncurry_natural_left φ (curry g)).trans (congrArg (_ ≫ ·) (uncurry_curry g))) c) m)
    (show P.obj c × ((SSet.stdSimplex.obj p.unop).obj c × (SSet.stdSimplex.obj l.unop).obj m) from
      (f, (t, s)))

variable (L) in
/-- An edge restricted along the simplices of the interval, as a point of the power. -/
noncomputable def edgePower :
    (Functor.const SimplexCategoryᵒᵖ).obj (L _⦋1⦌) ⟶ L.power (Δ[1] : SSet.{u}) :=
  curry
    { app := fun a ↦
        { app := fun m ↦ ↾fun z : (Δ[1] : SSet.{u}).obj a × (L _⦋1⦌).obj m ↦
            (L.map (SSet.stdSimplex.objEquiv z.1).op).app m z.2
          naturality := fun m _ g ↦ ConcreteCategory.hom_ext _ _
            fun z : (Δ[1] : SSet.{u}).obj a × (L _⦋1⦌).obj m ↦
              NatTrans.naturality_apply (L.map (SSet.stdSimplex.objEquiv z.1).op) g z.2 }
      naturality := fun a _ f ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _
        fun z : (Δ[1] : SSet.{u}).obj a × (L _⦋1⦌).obj m ↦
          ConcreteCategory.congr_hom (NatTrans.congr_app
            (L.map_comp (SSet.stdSimplex.objEquiv z.1).op f) m) z.2 }

/-- The values of a restricted edge read at a level. -/
theorem powerLevelIso_edgePower_apply (p : SimplexCategoryᵒᵖ) {l c m : SimplexCategoryᵒᵖ}
    (σ : (L _⦋1⦌).obj l) (f : (Δ[1] : SSet.{u}).obj c)
    (t : (SSet.stdSimplex.{u}.obj p.unop).obj c) (s : (SSet.stdSimplex.{u}.obj l.unop).obj m) :
    (((((edgePower L).app p ≫ (powerLevelIso _ p L).hom).app l σ)).app c).app m
        (show ((Δ[1] : SSet.{u}).obj c × (SSet.stdSimplex.{u}.obj p.unop).obj c) ×
          (SSet.stdSimplex.{u}.obj l.unop).obj m from ((f, t), s)) =
      (L.map (SSet.stdSimplex.objEquiv f).op).app m
        ((L _⦋1⦌).map (SSet.stdSimplex.objEquiv s).op σ) := by
  rw [edgePower]
  exact powerLevelIso_curry_apply _ p _ f t s

variable (x y : (L _⦋0⦌) _⦋0⦌)

/-- Two objects as a point of the power by the ends of the interval. -/
noncomputable def endsPower :
    SimplicialSpace.point ⟶ L.power ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u}) :=
  curry (fst _ _ ≫ (discreteHomEquiv _ L).symm (endsMap x y))

variable {x y}

/-- In a discretely fibrant Segal space the edges between two objects are weakly equivalent, by
constant families, to the levels of the fibre of the power by the interval over the objects. -/
theorem isWeakEquivalence_edgeFibre (hF : L.IsDiscretelyFibrant) (hS : L.IsSegalSpace)
    {M : SimplicialSpace.{u}} {a : M ⟶ L.power (Δ[1] : SSet.{u})} {b : M ⟶ SimplicialSpace.point}
    (sq : IsPullback a b
      ((MonoidalClosed.pre (discreteSpaceMap (∂Δ[1] : SSet.Subcomplex.{u} _).ι)).app L)
      (endsPower x y))
    (ρ : (Functor.const SimplexCategoryᵒᵖ).obj (edgesBetween x y : SSet.{u}) ⟶ M)
    (hρ : ρ ≫ a = (Functor.const SimplexCategoryᵒᵖ).map (edgesBetween x y).ι ≫ edgePower L)
    (p : SimplexCategoryᵒᵖ) : IsWeakEquivalence (ρ.app p) := by
  let A : SSet.{u} := SSet.stdSimplex.obj p.unop
  let o : SimplicialSpace.point.{u}.obj p ≅ (Δ[0] : SSet.{u}) :=
    { hom := SSet.stdSimplex.isTerminalObj₀.from _
      inv := { app := fun _ ↦ ↾fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      inv_hom_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hw : (endsPower x y).app p ≫ (powerLevelIso _ p L).hom =
      o.hom ≫ SSet.const (endsPoint x y A) := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun w ↦
      NatTrans.ext (funext fun c ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨⟨f, t⟩, s⟩
    exact (powerLevelIso_curry_apply _ p w f t s).trans rfl
  have sq' : IsPullback (a.app p ≫ (powerLevelIso _ p L).hom)
      (b.app p ≫ o.hom)
      (mapSpace.precomp (discreteSpaceMap ((∂Δ[1] : SSet.Subcomplex.{u} _).ι ▷ A)) L)
      (SSet.const (endsPoint x y A)) :=
    (sq.map ((evaluation _ _).obj p)).of_iso (Iso.refl _) (powerLevelIso _ p L) o
      (powerLevelIso _ p L) (Category.id_comp _).symm (Category.id_comp _).symm
      (powerLevelIso_pre _ p L) hw
  let e := sq'.isoIsPullback _ _
    (isPullback_preimage_ofSimplex (mapSpace.precomp
      (discreteSpaceMap ((∂Δ[1] : SSet.Subcomplex.{u} _).ι ▷ A)) L) (endsPoint x y A))
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso e.hom)).1 ?_
  have he : ρ.app p ≫ e.hom = constFamily x y p := by
    refine (cancel_mono (endsFixed x y A).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (ρ.app p ≫ ·)
      (sq'.isoIsPullback_hom_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (NatTrans.congr_app hρ p)).trans ?_)))
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun σ : (edgesBetween x y : SSet.{u}).obj l ↦
        NatTrans.ext (funext fun c ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨⟨f, t⟩, s⟩
    exact (powerLevelIso_edgePower_apply p σ.1 f t s).trans (constFamily_app p σ f t s).symm
  exact he ▸ isWeakEquivalence_constFamily hF hS x y p

/-- In an injectively fibrant simplicial space the fibre of the power by the interval over two
objects is discretely fibrant. -/
theorem isDiscretelyFibrant_edgeFibre (hL : IsInjectivelyFibrant L)
    {M : SimplicialSpace.{u}} {a : M ⟶ L.power (Δ[1] : SSet.{u})} {b : M ⟶ SimplicialSpace.point}
    (sq : IsPullback a b
      ((MonoidalClosed.pre (discreteSpaceMap (∂Δ[1] : SSet.Subcomplex.{u} _).ι)).app L)
      (endsPower x y)) : M.IsDiscretelyFibrant :=
  have := mono_discreteSpaceMap (∂Δ[1] : SSet.Subcomplex.{u} _).ι
  ((IsDiscreteFibration.of_isInjectiveFibration
    (isInjectiveFibration_pre
      (discreteSpaceMap (∂Δ[1] : SSet.Subcomplex.{u} _).ι) hL)).of_isPullback
      sq).isDiscretelyFibrant isDiscretelyFibrant_point

/-- Restriction of powers to two disjoint parts covering the shape is an isomorphism onto the
product. -/
theorem isIso_lift_pre_of_bijective {A₀ A₁ P : SSet.{u}} (g₀ : A₀ ⟶ P) (g₁ : A₁ ⟶ P)
    (hg : ∀ l, Function.Bijective (Sum.elim (g₀.app l) (g₁.app l))) (Z : SimplicialSpace.{u}) :
    IsIso (lift ((MonoidalClosed.pre (discreteSpaceMap g₀)).app Z)
      ((MonoidalClosed.pre (discreteSpaceMap g₁)).app Z)) := by
  let T := Z.power A₀ ⊗ Z.power A₁
  let u₀ : discreteSpace A₀ ⊗ T ⟶ Z := uncurry (fst (Z.power A₀) (Z.power A₁))
  let u₁ : discreteSpace A₁ ⊗ T ⟶ Z := uncurry (snd (Z.power A₀) (Z.power A₁))
  let e := fun l ↦ Equiv.ofBijective _ (hg l)
  have eN : ∀ {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l') (a : P.obj l),
      (e l').symm (P.map f a) = Sum.map (A₀.map f) (A₁.map f) ((e l).symm a) := fun {l l'} f a ↦ by
    rw [Equiv.symm_apply_eq]
    obtain ⟨s, rfl⟩ := (e l).surjective a
    rw [Equiv.symm_apply_apply]
    cases s with
    | inl b => exact (NatTrans.naturality_apply g₀ f b).symm
    | inr b => exact (NatTrans.naturality_apply g₁ f b).symm
  let F₀ : ∀ a m, A₀.obj a → (T.obj a).obj m → (Z.obj a).obj m := fun a m b w ↦
    (u₀.app a).app m (show A₀.obj a × (T.obj a).obj m from (b, w))
  let F₁ : ∀ a m, A₁.obj a → (T.obj a).obj m → (Z.obj a).obj m := fun a m b w ↦
    (u₁.app a).app m (show A₁.obj a × (T.obj a).obj m from (b, w))
  have nat : ∀ {A : SSet.{u}} (v : discreteSpace A ⊗ T ⟶ Z) {a a' : SimplexCategoryᵒᵖ}
      (f : a ⟶ a') {m : SimplexCategoryᵒᵖ} (b : A.obj a) (w : (T.obj a).obj m),
      (v.app a').app m (show A.obj a' × (T.obj a').obj m from (A.map f b, (T.map f).app m w)) =
        (Z.map f).app m ((v.app a).app m (show A.obj a × (T.obj a).obj m from (b, w))) :=
    fun {A} v {a a'} f {m} b w ↦
      let z : A.obj a × (T.obj a).obj m := (b, w)
      ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality f) m) z
  have natm : ∀ {A : SSet.{u}} (v : discreteSpace A ⊗ T ⟶ Z) (a : SimplexCategoryᵒᵖ)
      {m m' : SimplexCategoryᵒᵖ} (f : m ⟶ m') (b : A.obj a) (w : (T.obj a).obj m),
      (v.app a).app m' (show A.obj a × (T.obj a).obj m' from (b, (T.obj a).map f w)) =
        (Z.obj a).map f ((v.app a).app m (show A.obj a × (T.obj a).obj m from (b, w))) :=
    fun {A} v a {m m'} f b w ↦
      let z : A.obj a × (T.obj a).obj m := (b, w)
      NatTrans.naturality_apply (v.app a) f z
  let d : discreteSpace P ⊗ T ⟶ Z :=
    { app := fun a ↦
        { app := fun m ↦ ↾fun z : P.obj a × (T.obj a).obj m ↦
            Sum.elim (F₀ a m · z.2) (F₁ a m · z.2) ((e a).symm z.1)
          naturality := fun m m' f ↦ ConcreteCategory.hom_ext _ _
            fun z : P.obj a × (T.obj a).obj m ↦ by
              change Sum.elim (F₀ a m' · ((T.obj a).map f z.2)) (F₁ a m' · ((T.obj a).map f z.2))
                  ((e a).symm z.1) =
                (Z.obj a).map f (Sum.elim (F₀ a m · z.2) (F₁ a m · z.2) ((e a).symm z.1))
              cases (e a).symm z.1 with
              | inl b => exact natm u₀ a f b z.2
              | inr b => exact natm u₁ a f b z.2 }
      naturality := fun a a' f ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _
        fun z : P.obj a × (T.obj a).obj m ↦ by
          change Sum.elim (F₀ a' m · ((T.map f).app m z.2)) (F₁ a' m · ((T.map f).app m z.2))
              ((e a').symm (P.map f z.1)) =
            (Z.map f).app m (Sum.elim (F₀ a m · z.2) (F₁ a m · z.2) ((e a).symm z.1))
          rw [eN]
          cases (e a).symm z.1 with
          | inl b => exact nat u₀ f b z.2
          | inr b => exact nat u₁ f b z.2 }
  have h₀ : discreteSpaceMap g₀ ▷ T ≫ d = u₀ := NatTrans.ext (funext fun a ↦ SSet.hom_ext fun m ↦
    ConcreteCategory.hom_ext _ _ fun z : A₀.obj a × (T.obj a).obj m ↦
      congrArg (Sum.elim (F₀ a m · z.2) (F₁ a m · z.2)) ((e a).symm_apply_apply (Sum.inl z.1)))
  have h₁ : discreteSpaceMap g₁ ▷ T ≫ d = u₁ := NatTrans.ext (funext fun a ↦ SSet.hom_ext fun m ↦
    ConcreteCategory.hom_ext _ _ fun z : A₁.obj a × (T.obj a).obj m ↦
      congrArg (Sum.elim (F₀ a m · z.2) (F₁ a m · z.2)) ((e a).symm_apply_apply (Sum.inr z.1)))
  refine ⟨curry d, uncurry_injective ?_, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [uncurry_natural_left, uncurry_curry]
    refine NatTrans.ext (funext fun a ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _
      fun z : P.obj a × ((Z.power P).obj a).obj m ↦ ?_)
    obtain ⟨⟨b | b, hb⟩⟩ := (⟨(hg a).2 z.1⟩ : Nonempty _)
    · obtain ⟨_, w⟩ := z
      subst hb
      let W : (T.obj a).obj m :=
        ((lift ((MonoidalClosed.pre (discreteSpaceMap g₀)).app Z)
          ((MonoidalClosed.pre (discreteSpaceMap g₁)).app Z)).app a).app m w
      refine (congrArg (Sum.elim (F₀ a m · W) (F₁ a m · W))
        ((e a).symm_apply_apply (Sum.inl b)) :).trans ?_
      let z' : A₀.obj a × ((Z.power P).obj a).obj m := (b, w)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        ((congrArg uncurry (CartesianMonoidalCategory.lift_fst
          ((MonoidalClosed.pre (discreteSpaceMap g₀)).app Z)
          ((MonoidalClosed.pre (discreteSpaceMap g₁)).app Z))).symm.trans
          (uncurry_natural_left _ _)).symm a) m) z').trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
          ((congrArg uncurry (Category.id_comp _).symm).trans
            (uncurry_pre_app Z (𝟙 _) (discreteSpaceMap g₀))) a) m) z')
    · obtain ⟨_, w⟩ := z
      subst hb
      let W : (T.obj a).obj m :=
        ((lift ((MonoidalClosed.pre (discreteSpaceMap g₀)).app Z)
          ((MonoidalClosed.pre (discreteSpaceMap g₁)).app Z)).app a).app m w
      refine (congrArg (Sum.elim (F₀ a m · W) (F₁ a m · W))
        ((e a).symm_apply_apply (Sum.inr b)) :).trans ?_
      let z' : A₁.obj a × ((Z.power P).obj a).obj m := (b, w)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        ((congrArg uncurry (CartesianMonoidalCategory.lift_snd
          ((MonoidalClosed.pre (discreteSpaceMap g₀)).app Z)
          ((MonoidalClosed.pre (discreteSpaceMap g₁)).app Z))).symm.trans
          (uncurry_natural_left _ _)).symm a) m) z').trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
          ((congrArg uncurry (Category.id_comp _).symm).trans
            (uncurry_pre_app Z (𝟙 _) (discreteSpaceMap g₁))) a) m) z')
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    exact uncurry_injective ((uncurry_pre_app _ _ _).trans
      ((congrArg (_ ≫ ·) (uncurry_curry d)).trans h₀))
  · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
    exact uncurry_injective ((uncurry_pre_app _ _ _).trans
      ((congrArg (_ ≫ ·) (uncurry_curry d)).trans h₁))

end Canon.SimplicialSpace
