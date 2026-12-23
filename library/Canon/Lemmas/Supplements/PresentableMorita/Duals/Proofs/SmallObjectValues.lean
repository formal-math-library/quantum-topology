import Canon.Lemmas.InfinityCat.CatElements.JointEquivalenceMap
import Canon.Lemmas.InfinityCat.CatElements.ReachedElements
import Canon.Lemmas.InfinityCat.CatInftyTimes.SingleMember
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.ReachedObjects
import Canon.Lemmas.Supplements.PresentableMorita.Duals.SmallObjects
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.OppositeFunctor

/-!
# Objects of small infinity-categories and their opposites under functors

## Main results

* `Supplements.IsOpposite.exists_isReached`: an object is reached by the opposite of a functor if
  it is reached by the functor.
* `Supplements.exists_isReached_single`: the same for an infinity-category as a family.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace Supplements

/-- **Opposites of functors reach the same objects.** -/
theorem IsOpposite.exists_isReached {T : CatInfty.{u} ⟶ CatInfty.{u}} (hT : IsOpposite T)
    {y : CatInfty.{u} _⦋0⦌} (c' : (CatInfty.obj (T.app _ y)).obj _⦋0⦌) :
    ∃ c : (CatInfty.obj y).obj _⦋0⦌, ∀ {x : CatInfty.{u} _⦋0⦌} (e : Edge x y),
      CatInfty.IsReached e c → CatInfty.IsReached (e.map T) c' := by
  obtain ⟨ε, hε, hn⟩ := hT.exists_functor
  refine ⟨opObjEquiv ((ε y).app _ c'), fun {x} e ⟨a, ha⟩ => ?_⟩
  obtain ⟨a', ha'⟩ := (hε x).exists_areIsoObjects (opObjEquiv.symm a)
  have := (CatInfty.obj y).property
  have : Quasicategory (CatInfty.obj y).obj := this
  have := (hε x).1
  have : Quasicategory (CatInfty.obj y).obj.op := (hε y).2.1
  refine ⟨a', AreIsoObjects.of_map (hε y) (((hn e).areIsoObjects a').trans
    ((ha'.map (SSet.opFunctor.map (CatInfty.functor e).hom)).trans ?_))⟩
  exact ha.op

/-- The functors that a diagram `D'` gives edges reach the objects that those of `D` reach, and are
jointly equivalences to products if those are. -/
structure KeepsReached {A : SSet.{u + 1}} (D D' : A ⟶ CatInfty.{u}) : Prop where
  isEquivalence_pi {n : ℕ} {x : A _⦋0⦌} {y : Fin n → A _⦋0⦌} (e : ∀ i, Edge x (y i)) :
    InfinityCat.IsEquivalence (Limits.Pi.lift fun i => (CatInfty.functor ((e i).map D)).hom) →
      InfinityCat.IsEquivalence (Limits.Pi.lift fun i => (CatInfty.functor ((e i).map D')).hom)
  exists_isReached {y : A _⦋0⦌} (c' : (CatInfty.obj (D'.app _ y)).obj _⦋0⦌) :
    ∃ c : (CatInfty.obj (D.app _ y)).obj _⦋0⦌, ∀ {x : A _⦋0⦌} (e : Edge x y),
      CatInfty.IsReached (e.map D) c → CatInfty.IsReached (e.map D') c'

/-- A diagram reaches what it reaches. -/
theorem KeepsReached.refl {A : SSet.{u + 1}} (D : A ⟶ CatInfty.{u}) : KeepsReached D D :=
  ⟨fun _ h => h, fun c => ⟨c, fun _ h => h⟩⟩

/-- Opposites reach the same objects. -/
theorem IsOpposite.keepsReached {T : CatInfty.{u} ⟶ CatInfty.{u}} (hT : IsOpposite T)
    {A B : SSet.{u + 1}} (R : A ⟶ B) (Q : B ⟶ CatInfty.{u}) :
    KeepsReached (R ≫ Q) (R ≫ Q ≫ T) where
  isEquivalence_pi e h := CatInfty.isEquivalence_pi_lift_map hT.isEquivalence
    (fun i => (e i).map (R ≫ Q)) h
  exists_isReached {y} c' := by
    obtain ⟨c, hc⟩ := hT.exists_isReached (y := (R ≫ Q).app _ y) c'
    exact ⟨c, fun e he => hc (e.map (R ≫ Q)) he⟩

section Single

open CoherentNerve (ofNerve nerveEdge_map arrowOfEdge_ofNerve)

variable {X Y : CatObj.{0}} (f : X ⟶ Y)

/-- A functor as one of families with one member in the next universe, on the products. -/
def singleFunctor : CatFamily.productObj (CatFamily.uliftObj.{1} (CatFamily.singleObj X)) ⟶
    CatFamily.productObj (CatFamily.uliftObj.{1} (CatFamily.singleObj Y)) :=
  (CoherentNerve.underlying CatFamily.product).map (CatFamily.ulift.{1}.functor.map
    ((CoherentNerve.underlying CatFamily.single).map f))

/-- The edge of a functor, as one of products of families. -/
theorem app_single_ofNerve : (CatInftyTimes.raise.{0} ≫ CatInftyTimes.product).app (op ⦋1⦌)
    ⟨CatInftyTimes.single.app (op ⦋1⦌) ((ofNerve CatObj.{0}).app _ (ComposableArrows.mk₁ f))⟩ =
      (ofNerve CatObj.{1}).app (op ⦋1⦌) (ComposableArrows.mk₁ (singleFunctor f)) := by
  have h₁ : CatInftyTimes.single.app (op ⦋1⦌)
      ((ofNerve CatObj.{0}).app _ (ComposableArrows.mk₁ f)) =
        (ofNerve CatFamily.{0}).app (op ⦋1⦌) (ComposableArrows.mk₁
          ((CoherentNerve.underlying CatFamily.single).map f)) := nerveEdge_map CatFamily.single f
  have h₂ := CatFamily.ulift.{1}.onSimplex_mk₁ ((CoherentNerve.underlying CatFamily.single).map f)
  exact (congrArg (fun s => CatInftyTimes.product.app (op ⦋1⦌) (CatInftyTimes.raise.{0}.app _ ⟨s⟩))
    h₁).trans ((congrArg (CatInftyTimes.product.app (op ⦋1⦌)) h₂).trans
      (nerveEdge_map CatFamily.product _))

/-- The values of the functor of families. -/
theorem value_singleFunctor (a : X.carrier _⦋0⦌) :
    CatObj.value (singleFunctor f) (fun _ => ⟨a⟩ : Fin 1 → ULift.{1} (X.carrier _⦋0⦌)) =
      (fun _ => ⟨CatObj.value f a⟩ : Fin 1 → ULift.{1} (Y.carrier _⦋0⦌)) := by
  rfl

/-- A functor of families with one member reaches the same objects. -/
theorem exists_reaches_singleFunctor
    (c' : (CatFamily.productObj (CatFamily.uliftObj.{1} (CatFamily.singleObj Y))).carrier _⦋0⦌) :
    ∃ c : Y.carrier _⦋0⦌, ∀ {X : CatObj.{0}} (f : X ⟶ Y) (a : X.carrier _⦋0⦌),
      AreIsoObjects Y.carrier (CatObj.value f a) c → ∃ a',
        AreIsoObjects (CatFamily.productObj (CatFamily.uliftObj.{1}
          (CatFamily.singleObj Y))).carrier (CatObj.value (singleFunctor f) a') c' := by
  let c₀ : Fin 1 → ULift.{1} (Y.carrier _⦋0⦌) := c'
  refine ⟨(c₀ 0).down, fun {X} f a ha => ⟨(fun _ => ⟨a⟩ : Fin 1 → ULift.{1} (X.carrier _⦋0⦌)), ?_⟩⟩
  have : Quasicategory Y.carrier := Y.toQCat.property
  obtain ⟨g, hg⟩ := ha.exists_edge
  let δ : SSet.uliftFunctor.{1}.obj Y.carrier ⟶
      (CatFamily.productObj (CatFamily.uliftObj.{1} (CatFamily.singleObj Y))).carrier :=
    { app d := ↾fun z => (fun _ => z : Fin 1 → ULift.{1} (Y.carrier.obj d))
      naturality _ _ _ := rfl }
  have h₁ := (areIsoObjects_of_isInvertibleEdge ((isInvertibleEdge_iff_edge _).1
    (SSet.Ulift.isInvertibleEdge_edgeUp.{1} ((isInvertibleEdge_iff_edge g).2 hg)))).map δ
  have hc : δ.app (op ⦋0⦌) ⟨(c₀ 0).down⟩ = c' := funext fun i : Fin 1 => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  rw [value_singleFunctor]
  exact hc ▸ h₁

/-- **An infinity-category as a family with one member**: functors reach the same objects. -/
theorem exists_isReached_single {y : CatInfty.{0} _⦋0⦌}
    (c' : (CatInfty.obj ((CatInftyTimes.raise.{0} ≫ CatInftyTimes.product).app _
      ⟨CatInftyTimes.single.app _ y⟩)).obj _⦋0⦌) :
    ∃ c : (CatInfty.obj y).obj _⦋0⦌, ∀ {x : CatInfty.{0} _⦋0⦌} (e : Edge x y),
      CatInfty.IsReached e c → CatInfty.IsReached
        ((Ulift.edgeUp (e.map CatInftyTimes.single)).map
          (CatInftyTimes.raise.{0} ≫ CatInftyTimes.product)) c' := by
  obtain ⟨Y, rfl⟩ := CoherentNerve.exists_eq_vertexOf y
  obtain ⟨c, hc⟩ := exists_reaches_singleFunctor (Y := Y) c'
  refine ⟨c, fun {x} e ⟨a, ha⟩ => ?_⟩
  obtain ⟨X, rfl⟩ := CoherentNerve.exists_eq_vertexOf x
  obtain ⟨f, hf⟩ := CoherentNerve.exists_nerveEdge_eq e
  have hf' : (CatInfty.functor e).hom = f := Arrow.mk_injective (T := CatObj.{0}) _ _
    ((CatTransfer.arrowOfEdge_edge e).symm.trans ((congrArg _ hf.symm).trans
      (arrowOfEdge_ofNerve f)))
  obtain ⟨a', ha'⟩ := hc f a (hf' ▸ ha)
  refine CatObj.Reaches.isReached ⟨_, singleFunctor f, a', ?_, ha'⟩
  exact (congrArg (fun s => Straightening.arrowOfEdge (C := CatObj.{1})
    ((CatInftyTimes.raise.{0} ≫ CatInftyTimes.product).app (op ⦋1⦌)
      ⟨CatInftyTimes.single.app (op ⦋1⦌) s⟩)) hf.symm).trans
    ((congrArg _ (app_single_ofNerve f)).trans (arrowOfEdge_ofNerve _))

end Single

end Supplements

end
