import Canon.Lemmas.SatakeTheory.DisjointAction.RestrictedObjects
import Canon.Lemmas.SatakeTheory.DisjointAction.RestrictedPoints

/-!
# Restricted points are chains of restricted objects

Let the points over operations and animated algebras be the chains of objects over the reduced
quotients.  Then the points over the operations of another category that satisfy a condition on
their objects are the chains of objects that satisfy it.

## Main definitions and results

* `SatakeTheory.DisjointAction.RestrictedObject.ofPair`: functors to restricted objects.
* `SatakeTheory.DisjointAction.exists_isPullback_restrictedChains`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral

noncomputable section

namespace SatakeTheory.DisjointAction

namespace RestrictedObject

variable {k : Type u} [CommRing k] {B B' : Type (u + 1)} [Category.{0} B] [Category.{0} B']
  {C : Type (u + 1)} [Category.{u} C] {F : B' ⥤ B} {p : C ⥤ B × CommAlgCat.{u} k}
  {Q : ∀ (ρ : B') (c : C), (p.obj c).1 = F.obj ρ → Prop} {D : Type*} [Category* D]

/-- A functor to restricted objects from its operations and its objects. -/
def ofPair (ρ : D ⥤ B') (γ : D ⥤ C) (h : γ ⋙ p ⋙ CategoryTheory.Prod.fst _ _ = ρ ⋙ F)
    (hQ : ∀ i, Q (ρ.obj i) (γ.obj i) (Functor.congr_obj h i)) : D ⥤ RestrictedObject F p Q where
  obj i := ⟨ρ.obj i, γ.obj i, Functor.congr_obj h i, hQ i⟩
  map f := ⟨ρ.map f, γ.map f, Functor.congr_hom h f⟩
  map_id i := Hom.ext (ρ.map_id i) (γ.map_id i)
  map_comp f g := Hom.ext (ρ.map_comp f g) (γ.map_comp f g)

variable (F p Q) in
/-- The objects lie over the images of the operations. -/
theorem toObject_comp : toObject F p Q ⋙ p ⋙ CategoryTheory.Prod.fst _ _ =
    (toBase F p Q ⋙ CategoryTheory.Prod.fst _ _) ⋙ F :=
  CategoryTheory.Functor.ext (fun a => a.over) fun _ _ f => f.over

/-- Functors to restricted objects are determined by their operations and their objects. -/
theorem functor_ext {G G' : D ⥤ RestrictedObject F p Q}
    (h₁ : G ⋙ toBase F p Q ⋙ CategoryTheory.Prod.fst _ _ =
      G' ⋙ toBase F p Q ⋙ CategoryTheory.Prod.fst _ _)
    (h₂ : G ⋙ toObject F p Q = G' ⋙ toObject F p Q) : G = G' := by
  have key : ∀ {ρ ρ' : D ⥤ B'} {γ γ' : D ⥤ C} (h h' hQ hQ'), ρ = ρ' → γ = γ' →
      (ofPair ρ γ h hQ : D ⥤ RestrictedObject F p Q) = ofPair ρ' γ' h' hQ' := by
    rintro _ _ _ _ _ _ _ _ rfl rfl
    rfl
  exact key (congrArg (G ⋙ ·) (toObject_comp F p Q)) (congrArg (G' ⋙ ·) (toObject_comp F p Q))
    (fun i => (G.obj i).property) (fun i => (G'.obj i).property) h₁ h₂

variable {T : SSet.{u + 1}} (r : T ⟶ nerve B') (g : T ⟶ nerve C)
  (h : g ≫ smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _) = r ≫ nerveMap F)
  (hQ : ∀ (t : T _⦋0⦌) (h : (p.obj (g.app _ t : ComposableArrows C 0).left).1 =
    F.obj (r.app _ t : ComposableArrows B' 0).left), Q _ _ h)

/-- A map to chains of restricted objects from its operations and its objects. -/
def nerveOfPair : T ⟶ nerve (RestrictedObject F p Q) where
  app d := ↾fun t => ofPair (r.app d t : ComposableArrows B' _) (g.app d t : ComposableArrows C _)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h d) t) fun i => by
      let v : (⦋0⦌ : SimplexCategory) ⟶ d.unop := SimplexCategory.const _ _ i
      have e₁ : (r.app _ (T.map v.op t) : ComposableArrows B' 0).left =
          (r.app d t : ComposableArrows B' _).obj i :=
        congrArg (fun z : ComposableArrows B' 0 => z.left) (NatTrans.naturality_apply r v.op t)
      have e₂ : (g.app _ (T.map v.op t) : ComposableArrows C 0).left =
          (g.app d t : ComposableArrows C _).obj i :=
        congrArg (fun z : ComposableArrows C 0 => z.left) (NatTrans.naturality_apply g v.op t)
      have e := Functor.congr_obj (ConcreteCategory.congr_hom (NatTrans.congr_app h d) t) i
      exact (condition_congr e₁ e₂ (e₂ ▸ e₁ ▸ e) e).1 (hQ _ _)
  naturality d d' f := by
    refine ConcreteCategory.hom_ext _ _ fun t =>
      functor_ext (D := Fin (d'.unop.len + 1)) (F := F) (p := p) (Q := Q) ?_ ?_
    · exact NatTrans.naturality_apply r f t
    · exact NatTrans.naturality_apply g f t

end RestrictedObject

variable {k : Type u} [CommRing k] {O K : Type (u + 1)} [Category.{0} O] [Category.{0} K]
  {π : O ⥤ FinPtd.{u + 1}} {π' : K ⥤ FinPtd.{u + 1}} {F : Operation π' ⥤ Operation π}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {Q : ∀ (ρ : Operation π') (c : C), (p.obj c).1 = F.obj ρ → Prop}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  {P : Set ((pullback (nerveMap F) ω : SSet.{u + 1}) _⦋0⦌)}
  (hP : ∀ (v : (pullback (nerveMap F) ω : SSet.{u + 1}) _⦋0⦌)
    (h : (p.obj ((pullback.snd _ _ ≫ c).app _ v : ComposableArrows C 0).left).1 =
      F.obj ((pullback.fst _ _ : pullback (nerveMap F) ω ⟶ _).app _ v :
        ComposableArrows (Operation π') 0).left), v ∈ P ↔ Q _ _ h)

include hc hP in
/-- **Restricted points are the chains of restricted objects** over the reduced quotients. -/
theorem exists_isPullback_restrictedChains :
    ∃ c' : restrictedPoints F ω P ⟶ nerve (RestrictedObject F p Q),
      IsPullback c' (lift (restrictedPoints.toOperation F ω P) (restrictedPoints.toWhole F ω P ≫ a))
        (lift (smallNerveMap (RestrictedObject.toBase F p Q ⋙ CategoryTheory.Prod.fst _ _))
          (nerveMap (RestrictedObject.toBase F p Q ⋙ CategoryTheory.Prod.snd _ _)))
        (nerve (Operation π') ◁ animatedAlgebras.reducedPiZero k) := by
  have hcω : c ≫ smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _) = ω := by
    have h := congrArg (· ≫ fst _ _) hc.w
    simpa using h
  have hca : c ≫ nerveMap (p ⋙ CategoryTheory.Prod.snd _ _) =
      a ≫ animatedAlgebras.reducedPiZero k := by
    have h := congrArg (· ≫ snd _ _) hc.w
    simpa using h
  let R := RestrictedObject F p Q
  let q := RestrictedObject.toBase F p Q
  let r := restrictedPoints.toOperation F ω P
  let w := restrictedPoints.toWhole F ω P
  have hw : w ≫ ω = r ≫ nerveMap F := restrictedPoints.toWhole_comp F ω P
  let c' : restrictedPoints F ω P ⟶ nerve R := RestrictedObject.nerveOfPair r (w ≫ c)
    ((Category.assoc _ _ _).trans ((congrArg (w ≫ ·) hcω).trans hw)) fun t h =>
      (hP t.1 h).1 ((vertex_mem_fullSubcomplex_iff _).1 t.2)
  have h₁ : c' ≫ smallNerveMap (q ⋙ CategoryTheory.Prod.fst _ _) = r := rfl
  have h₂ : c' ≫ nerveMap (RestrictedObject.toObject F p Q) = w ≫ c := rfl
  have h₃ : nerveMap (q ⋙ CategoryTheory.Prod.snd _ _) =
      nerveMap (RestrictedObject.toObject F p Q) ≫
        nerveMap (p ⋙ CategoryTheory.Prod.snd _ _) := rfl
  refine ⟨c', IsPullback.mk' ?_ (fun T φ φ' e₁ e₂ => ?_) fun T α β e => ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simpa using h₁
    · rw [Category.assoc, lift_snd, h₃, ← Category.assoc, h₂, Category.assoc, hca]
      simp [w]
  · have f₁ : φ ≫ r = φ' ≫ r := by
      have h := congrArg (· ≫ fst _ _) e₂
      simpa using h
    have f₂ : φ ≫ w ≫ a = φ' ≫ w ≫ a := by
      have h := congrArg (· ≫ snd _ _) e₂
      simp only [Category.assoc, lift_snd] at h
      simpa only [w, Category.assoc] using h
    have f₃ : φ ≫ w ≫ c = φ' ≫ w ≫ c := congrArg
      (· ≫ nerveMap (RestrictedObject.toObject F p Q)) e₁
    refine (cancel_mono (InfinityCat.fullSubcomplex _ P).ι).1 (pullback.hom_ext ?_ ?_)
    · exact (Category.assoc _ _ _).trans (f₁.trans (Category.assoc _ _ _).symm)
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine hc.hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simpa [w] using f₃
      · have h := congrArg (· ≫ nerveMap F) f₁
        simp only [Category.assoc, lift_fst]
        simpa [← hw, w] using h
      · simpa [w] using f₂
  · let α' := α ≫ nerveMap (RestrictedObject.toObject F p Q)
    have f₁ : α ≫ smallNerveMap (q ⋙ CategoryTheory.Prod.fst _ _) = β ≫ fst _ _ := by
      have h := congrArg (· ≫ fst _ _) e
      simpa using h
    have f₂ : α' ≫ nerveMap (p ⋙ CategoryTheory.Prod.snd _ _) =
        (β ≫ snd _ _) ≫ animatedAlgebras.reducedPiZero k := by
      have h := congrArg (· ≫ snd _ _) e
      simp only [Category.assoc, lift_snd, whiskerLeft_snd] at h
      exact h.trans (Category.assoc _ _ _).symm
    have f₃ : α' ≫ smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _) =
        (β ≫ fst _ _) ≫ nerveMap F := by
      rw [← f₁]
      exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
        congrArg (fun G => (α.app d x : ComposableArrows R _) ⋙ G)
          (RestrictedObject.toObject_comp F p Q)
    obtain ⟨t, t₁, h⟩ : ∃ t : T ⟶ W, t ≫ c = α' ∧
        t ≫ lift ω a = lift ((β ≫ fst _ _) ≫ nerveMap F) (β ≫ snd _ _) :=
      hc.exists_lift _ _ (CartesianMonoidalCategory.hom_ext _ _ (by simpa using f₃)
        (by simpa using f₂))
    have t₂ : t ≫ ω = (β ≫ fst _ _) ≫ nerveMap F := by
      have h := congrArg (· ≫ fst _ _) h
      simpa using h
    have t₃ : t ≫ a = β ≫ snd _ _ := by
      have h := congrArg (· ≫ snd _ _) h
      simpa using h
    let m : T ⟶ pullback (nerveMap F) ω := pullback.lift (β ≫ fst _ _) t t₂.symm
    have m₁ : m ≫ pullback.fst _ _ = α ≫ smallNerveMap (q ⋙ CategoryTheory.Prod.fst _ _) :=
      (pullback.lift_fst _ _ _).trans f₁.symm
    have m₂ : m ≫ pullback.snd _ _ = t := pullback.lift_snd _ _ _
    have hm : Subcomplex.range m ≤ InfinityCat.fullSubcomplex _ P :=
      range_le_fullSubcomplex m fun y => by
        let x : R := (α.app _ y : ComposableArrows R 0).left
        have y₁ : ((pullback.fst _ _ : pullback (nerveMap F) ω ⟶ _).app _ (m.app _ y) :
            ComposableArrows (Operation π') 0).left = x.operation :=
          congrArg (fun z : ComposableArrows (Operation π') 0 => z.left)
            (ConcreteCategory.congr_hom (NatTrans.congr_app m₁ _) y)
        have y₂ : ((pullback.snd _ _ ≫ c : pullback (nerveMap F) ω ⟶ _).app _ (m.app _ y) :
            ComposableArrows C 0).left = x.object :=
          congrArg (fun z : ComposableArrows C 0 => z.left)
            (ConcreteCategory.congr_hom (NatTrans.congr_app
              ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) m₂).trans t₁)) _) y)
        exact (hP _ (y₂ ▸ y₁ ▸ x.over)).2
          ((RestrictedObject.condition_congr y₁ y₂ _ x.over).2 x.property)
    have l := Subcomplex.lift_ι m hm
    refine ⟨Subcomplex.lift m hm, ?_, ?_⟩
    · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
        RestrictedObject.functor_ext (D := Fin (d.unop.len + 1)) (F := F) (p := p) (Q := Q) ?_ ?_
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app m₁ d) x
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) m₂).trans t₁)) d) x
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, ← Category.assoc, l, m₁, f₁]
      · rw [Category.assoc, lift_snd, ← Category.assoc, ← Category.assoc, l, m₂, t₃]

end SatakeTheory.DisjointAction

end
