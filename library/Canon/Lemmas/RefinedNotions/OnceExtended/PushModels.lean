import Canon.Lemmas.CircleCore.CommonModels
import Canon.Lemmas.CircleCore.States.TransparentCells
import Canon.Lemmas.RefinedNotions.OnceExtended.InjectiveModels
import Canon.Lemmas.RefinedNotions.OnceExtended.Pull

/-!
# Maps between the strict loops of two models

A symmetric monoidal functor on the strict loops of `A` may have two strict models that are
restrictions of strict functors on `A`. Then a map between the strict loops of their targets carries
the one to the other, and it is an equivalence on the states on a closed curve.

## Main results

* `RefinedNotions.OnceExtended.exists_map_strictLoops`: the map of strict loops.
* `RefinedNotions.OnceExtended.exists_push`: it is an equivalence on states.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open AdditionalLemmas AdditionalLemmas.CircleCore AdditionalLemmas.Discs
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace RefinedNotions.OnceExtended

section Sections

variable {n : ℕ} {A P W : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- **A trivial fibration has a section with given values on the image of a map.** -/
theorem exists_section_extending {g : A ⟶ W} {g' : A ⟶ P} {p : P ⟶ W}
    (hp : (MorphismProperty.monomorphisms _).rlp (Functor.uncurry.map p)) (h : g' ≫ p = g)
    (hg : ∀ {m K L} (x y : ((A.obj m).obj K).obj L),
      ((g.app m).app K).app L x = ((g.app m).app K).app L y →
        ((g'.app m).app K).app L x = ((g'.app m).app K).app L y) :
    ∃ q : W ⟶ P, q ≫ p = 𝟙 W ∧ g ≫ q = g' := by
  let G := Functor.uncurry.map g
  let G' := Functor.uncurry.map g'
  have hG {d l} (x y : ((Functor.uncurry.obj A).obj d).obj l)
      (e : (G.app d).app l x = (G.app d).app l y) : (G'.app d).app l x = (G'.app d).app l y :=
    hg x y e
  let I := subdiagram (Functor.uncurry.obj W) (fun d => SSet.Subcomplex.range (G.app d))
    fun {_ _} φ l _ hy => by
      obtain ⟨x, rfl⟩ := hy
      exact ⟨_, congrArg (fun t => t.app l x) (G.naturality φ)⟩
  let ι : I ⟶ Functor.uncurry.obj W := subdiagramι _ _ _
  have hι (d l) (y : (I.obj d).obj l) : ∃ x, (G.app d).app l x = y.1 := y.2
  have : Mono ι :=
    have (d : _) : Mono (ι.app d) := inferInstanceAs (Mono (SSet.Subcomplex.ι _))
    NatTrans.mono_of_mono_app _
  let κ : I ⟶ Functor.uncurry.obj P :=
    { app d :=
        { app l := ↾fun y => (G'.app d).app l (hι d l y).choose
          naturality l l' θ := ConcreteCategory.hom_ext (C := Type u) _ _ fun y => by
            refine Eq.trans (hG _ (((Functor.uncurry.obj A).obj d).map θ (hι d l y).choose) ?_)
              (NatTrans.naturality_apply (G'.app d) θ _)
            refine (hι d l' _).choose_spec.trans
              (Eq.trans ?_ (NatTrans.naturality_apply (G.app d) θ _).symm)
            exact congrArg _ (hι d l y).choose_spec.symm }
      naturality d d' φ := NatTrans.ext (funext fun l =>
        ConcreteCategory.hom_ext (C := Type u) _ _ fun y => by
          refine Eq.trans (hG _ (((Functor.uncurry.obj A).map φ).app l (hι d l y).choose) ?_)
            (congrArg (fun t => t.app l (hι d l y).choose) (G'.naturality φ))
          refine (hι d' l _).choose_spec.trans
            (Eq.trans ?_ (congrArg (fun t => t.app l (hι d l y).choose) (G.naturality φ)).symm)
          exact congrArg (((Functor.uncurry.obj W).map φ).app l) (hι d l y).choose_spec.symm) }
  have sq : CommSq κ ι (Functor.uncurry.map p) (𝟙 _) := ⟨by
    refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun l =>
      ConcreteCategory.hom_ext (C := Type u) _ _ fun y => ?_))
    exact (congrArg (fun t => ((t.app d.1).app d.2).app l (hι d l y).choose) h).trans
      (hι d l y).choose_spec⟩
  obtain ⟨⟨q, hq, hq'⟩⟩ := (hp ι ‹_›).sq_hasLift sq
  refine ⟨Functor.currying.functor.preimage q, Functor.currying.functor.map_injective ?_,
    Functor.currying.functor.map_injective ?_⟩
  · rw [Functor.map_comp, Functor.map_preimage]
    exact hq'
  · rw [Functor.map_comp, Functor.map_preimage]
    refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun l =>
      ConcreteCategory.hom_ext (C := Type u) _ _ fun x => ?_))
    let y : (I.obj d).obj l := ⟨(G.app d).app l x, x, rfl⟩
    exact (congrArg (fun t => (t.app d).app l y) hq).trans (hG _ _ (hι d l y).choose_spec)

end Sections

section Loops

variable {n : ℕ} {A Q R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}

/-- All arrows over `⟨0⟩` have the unit at both ends. -/
theorem hasUnitEnd_zero {k l} (T : (((R.obj (0 : ℕ)).curry _⦋1⦌).obj k).obj l) (i : Fin 2) :
    HasUnitEnd R (0 : ℕ) T i := by
  refine ⟨(((R.obj (0 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app k).app l T, ?_⟩
  rw [SegalGamma.hom_zero_ext (SegalGamma.unitHom (0 : ℕ)) (𝟙 _), R.map_id, curryMap_id]
  rfl

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  {F : (symmMonoidalFun (strictLoops A) D).Obj} {j : D ⟶ strictLoops Q} {j' : D ⟶ strictLoops R}
  {g : A ⟶ Q} {f : A ⟶ R}

/-- **Two strict models on strict loops are related by a map of strict loops**, if the first one
identifies no cells but those of the unit. -/
theorem exists_map_strictLoops (h : IsStrictModel F j (strictLoopsMap g))
    (h' : IsStrictModel F j' (strictLoopsMap f))
    (hg : ∀ {m K L} (x y : ((A.obj m).obj K).obj L),
      ((g.app m).app K).app L x = ((g.app m).app K).app L y →
        x = y ∨ IsUnitCell A x ∧ IsUnitCell A y) :
    ∃ φ : strictLoops Q ⟶ strictLoops R, strictLoopsMap g ≫ φ = strictLoopsMap f ∧
      ∀ m K, IsWeakEquivalence ((φ.app m).app K) := by
  obtain ⟨P, i, g', p, p', hP, hp, hp', hi, e, hi', e'⟩ := h.exists_refinement h'
  obtain ⟨q, hq, hq'⟩ := exists_section_extending hp e fun {m K L} x y hxy => by
    obtain hxy | ⟨hx, hy⟩ := hg x.1 y.1 (congrArg Subtype.val hxy)
    · rw [Subtype.ext hxy]
    · have key {x : (((strictLoops A).obj m).obj K).obj L} (hx : IsUnitCell A x.1) :
          ∃ y, (((strictLoops A).map (SegalGamma.unitHom m)).app K).app L y = x := by
        obtain ⟨y, hy⟩ := hx
        exact ⟨⟨y, fun i => hasUnitEnd_zero y i⟩, Subtype.ext hy⟩
      obtain ⟨x', rfl⟩ := key hx
      obtain ⟨y', rfl⟩ := key hy
      have hn (z) := congrArg (fun t => (t.app K).app L z) (g'.naturality (SegalGamma.unitHom m))
      obtain ⟨c⟩ := hP.point K L
      exact (hn x').trans ((congrArg _ ((c.eq_default _).trans (c.eq_default _).symm)).trans
        (hn y').symm)
  refine ⟨q ≫ p', ?_, fun m K => ?_⟩
  · rw [← Category.assoc, hq', e']
  · refine IsWeakEquivalence.comp (.of_comp_right (hP.isWeakEquivalence_app h hi m K) ?_)
      (hP.isWeakEquivalence_app h' hi' m K)
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, hq]
    exact isWeakEquivalence_id _

end Loops

section Curves

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {m : SegalGamma}
  (h₀ : ∀ K L, Subsingleton ((((strictLoops R).obj (0 : ℕ)).obj K).obj L)) (e : (R.obj (0 : ℕ)).Obj)

include h₀ in
/-- A state begins at the identity of the unit, if there is one unit among the strict loops. -/
theorem toLoops_source {s : ((grids R).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj} :
    Fillings.toLoops (s := s) ≫ (loopCells R m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      AdditionalLemmas.toPoint _ ≫ (loopCells R m).objPoint (unitLoop e) := by
  ext k l T
  obtain ⟨x, hx⟩ := T.2.2.1
  apply Subtype.ext
  have h₁ := congrArg (fun t => (t.app k).app l x)
    (grids_map_gamma R (SegalGamma.unitHom m) (op ⦋1⦌) (op ⦋0⦌))
  have h₂ : ((gridsMap (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ 0)).app k).app l T.1 =
      ((((R.obj m).curry.obj (op ⦋1⦌)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k).app l
        T.1 :=
    congrArg (fun t => (t.app k).app l T.1)
      (grids_map_right R m (op ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
  refine h₂.symm.trans (hx.symm.trans (h₁.trans ?_))
  let E := ((R.obj (0 : ℕ)).curry _⦋1⦌).obj (op ((consFunctor n).obj (⦋0⦌, k.unop)))
  have h (y z : E.obj l) : y = z := congrArg Subtype.val ((h₀ _ l).elim
    ⟨y, hasUnitEnd_zero y⟩ ⟨z, hasUnitEnd_zero z⟩)
  have h₃ := objPoint_comp_curryMap ((curryMap (R.map (SegalGamma.unitHom m))).app (op ⦋1⦌))
    (((R.obj (0 : ℕ)).map (toZero _).op).app _ e)
  have h₄ := objPoint_comp_curryMap (loopCellsι R m) (unitLoop e)
  refine Eq.trans ?_ (congrArg (fun q => (q.app k).app l
    (((AdditionalLemmas.toPoint (Fillings s)).app k).app l T)) (h₃.trans h₄.symm))
  exact congrArg _ (h _ _)

/-- A state on a closed curve ends at the curve. -/
theorem toLoops_target {s : ((grids R).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj} {c : (loopCells R m).Obj}
    (hs : s = curve c.1) :
    Fillings.toLoops (s := s) ≫ (loopCells R m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      AdditionalLemmas.toPoint _ ≫ (loopCells R m).objPoint c := by
  subst hs
  exact Fillings.toLoops_target c

/-- The states on a closed curve as arrows in the strict loops. -/
def toLoopArrows {s : ((grids R).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj} {c : (loopCells R m).Obj}
    (hs : s = curve c.1) : Fillings s ⟶ (loopCells R m).homSpace (unitLoop e) c :=
  toHomSpace Fillings.toLoops (toLoops_source h₀ e) (toLoops_target hs)

/-- The states on a closed curve are strict arrows. -/
theorem exists_iso_strictHom {s : ((grids R).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj} {c : (loopCells R m).Obj}
    (hs : s = curve c.1) : ∃ i : Fillings s ≅ strictHom (loopCells R m) (unitLoop e) c,
      toLoopArrows h₀ e hs = i.hom ≫ strictToHom _ _ _ := by
  subst hs
  have h : ∀ i, Fillings.toLoops ≫ arrowEnd (loopCells R m) i =
      CircleCore.toPoint (Fillings (curve c.1)) ≫ (loopCells R m).objPoint (![unitLoop e, c] i) :=
    Fin.forall_fin_two.2 ⟨toLoops_source h₀ e, toLoops_target rfl⟩
  have := isIso_strictHomLift _ h
    (fun k l T T' h => Subtype.ext (congrArg (fun t => t.1) h :)) fun k l T hT =>
      ⟨⟨T.1, isFilling_of_mem_strictCells e c hT⟩, rfl⟩
  exact ⟨asIso (strictHomLift _ h), toHomSpace_eq _ _ _⟩

end Curves

section States

variable {n : ℕ} {A Q R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {m : SegalGamma}
  {g : A ⟶ Q} {f : A ⟶ R} {φ : strictLoops Q ⟶ strictLoops R}

/-- Maps of strict loops keep the identity of the unit. -/
theorem objMap_unitLoop (h₀ : ∀ K L, Subsingleton ((((strictLoops R).obj (0 : ℕ)).obj K).obj L))
    (φ : strictLoops Q ⟶ strictLoops R) (e : (Q.obj (0 : ℕ)).Obj) (e' : (R.obj (0 : ℕ)).Obj) :
    objMap (φ.app m) (unitLoop e) = unitLoop e' := by
  let x {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (e : (R.obj (0 : ℕ)).Obj) :
      ((strictLoops R).obj (0 : ℕ)).Obj :=
    ⟨((R.obj (0 : ℕ)).map (toZero _).op).app _ e, fun i => hasUnitEnd_zero _ i⟩
  have h {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (e : (R.obj (0 : ℕ)).Obj) :
      unitLoop e = objMap ((strictLoops R).map (SegalGamma.unitHom m)) (x e) := rfl
  rw [h, h]
  refine (congrArg (fun t => objMap t (x e)) (φ.naturality (SegalGamma.unitHom m))).trans ?_
  exact congrArg (objMap ((strictLoops R).map (SegalGamma.unitHom m))) ((h₀ _ _).elim _ _)

/-- States on a closed curve are equivalent to arrows in the strict loops. -/
theorem isWeakEquivalence_toLoopArrows
    (h₀ : ∀ K L, Subsingleton ((((strictLoops R).obj (0 : ℕ)).obj K).obj L))
    (hR : IsInjectivelyFibrant (Functor.uncurry.obj (strictLoops R))) (e : (R.obj (0 : ℕ)).Obj)
    {s : ((grids R).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj} {c : (loopCells R m).Obj} (hs : s = curve c.1)
    (k) : HigherCat.IsWeakEquivalence ((toLoopArrows h₀ e hs).app k) := by
  obtain ⟨i, hi⟩ := exists_iso_strictHom h₀ e hs
  rw [hi]
  exact (isWeakEquivalence_of_isIso (i.hom.app k)).comp
    (isWeakEquivalence_strictToHom (isInjectivelyFibrant_obj hR m) k)

/-- States on a closed curve form an injectively fibrant diagram. -/
theorem isInjectivelyFibrant_fillings
    (h₀ : ∀ K L, Subsingleton ((((strictLoops R).obj (0 : ℕ)).obj K).obj L))
    (hR : IsInjectivelyFibrant (Functor.uncurry.obj (strictLoops R))) (e : (R.obj (0 : ℕ)).Obj)
    {s : ((grids R).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj} {c : (loopCells R m).Obj}
    (hs : s = curve c.1) : IsInjectivelyFibrant (Fillings s) := by
  obtain ⟨i, -⟩ := exists_iso_strictHom h₀ e hs
  exact isInjectivelyFibrant_of_iso (isInjectivelyFibrant_strictHom (isInjectivelyFibrant_obj hR m))
    i.symm

/-- **Pushing states along an equivalence of strict loops is an equivalence.** -/
theorem isWeakEquivalence_pushFill
    (hQ₀ : ∀ K L, Subsingleton ((((strictLoops Q).obj (0 : ℕ)).obj K).obj L))
    (hR₀ : ∀ K L, Subsingleton ((((strictLoops R).obj (0 : ℕ)).obj K).obj L))
    (hQ : IsInjectivelyFibrant (Functor.uncurry.obj (strictLoops Q)))
    (hR : IsInjectivelyFibrant (Functor.uncurry.obj (strictLoops R)))
    (hφ : strictLoopsMap g ≫ φ = strictLoopsMap f)
    (hφ' : ∀ m K, HigherCat.IsWeakEquivalence ((φ.app m).app K)) (e : (A.obj (0 : ℕ)).Obj)
    (p : (loopCells A m).Obj) (hs : IsClosed (k := op (zeroIndex n)) (l := op ⦋0⦌) (curve p.1))
    (k) : HigherCat.IsWeakEquivalence ((pushFill φ hφ hs).app k) := by
  let e₁ := objMap (g.app (0 : ℕ)) e
  let e₂ := objMap (f.app (0 : ℕ)) e
  have h₁ := objMap_gridsHom_curve g p
  have h₂ := objMap_gridsHom_curve f p
  have hp : objMap (φ.app m) (objMap (loopCellsMap g) p) = objMap (loopCellsMap f) p :=
    congrArg (fun t => objMap (t.app m) p) hφ
  have h : toLoopArrows hQ₀ e₁ h₁ ≫
      homSpaceMapOfEq (φ.app m) (objMap_unitLoop hR₀ φ e₁ e₂) hp =
        pushFill φ hφ hs ≫ toLoopArrows hR₀ e₂ h₂ := toHomSpace_comp _ _ _ _ _ _ _ _ rfl
  have h' := (isWeakEquivalence_toLoopArrows hQ₀ hQ e₁ h₁ k).comp
    (isWeakEquivalence_homSpaceMapOfEq_app (φ.app m) (objMap_unitLoop hR₀ φ e₁ e₂) hp
      (kanComplex_obj (isInjectivelyFibrant_obj hQ m))
      (kanComplex_obj (isInjectivelyFibrant_obj hR m)) (hφ' m) k)
  exact .of_comp_right (isWeakEquivalence_toLoopArrows hR₀ hR e₂ h₂ k)
    ((congrArg (fun t => HigherCat.IsWeakEquivalence (t.app k)) h).mp h')

end States

section Three

variable {A Q R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {F : (symmMonoidalFun (strictLoops A) D).Obj} {j : D ⟶ strictLoops Q} {j' : D ⟶ strictLoops R}
  {g : A ⟶ Q} {f : A ⟶ R}

/-- **States of two strict models on strict loops are equivalent**, by a map of strict loops. -/
theorem exists_push (h : IsStrictModel F j (strictLoopsMap (n := 1) g))
    (h' : IsStrictModel F j' (strictLoopsMap (n := 1) f))
    (hg : ∀ {m K L} (x y : ((A.obj m).obj K).obj L),
      ((g.app m).app K).app L x = ((g.app m).app K).app L y →
        x = y ∨ IsUnitCell A x ∧ IsUnitCell A y) (e : (A.obj (0 : ℕ)).Obj) :
    ∃ (φ : strictLoops Q ⟶ strictLoops R) (hφ : strictLoopsMap (n := 1) g ≫ φ = strictLoopsMap f),
      ∀ {m} (p : (loopCells (n := 1) A m).Obj)
        (hs : IsClosed (n := 1) (k := op (zeroIndex 1)) (l := op ⦋0⦌) (curve p.1)),
          (hoCat.map (pushFill (n := 1) φ hφ hs)).IsEquivalence := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_map_strictLoops (n := 1) h h' hg
  have hQ K L : Subsingleton ((((strictLoops (n := 1) Q).obj (0 : ℕ)).obj K).obj L) :=
    (h.point K L).some.instSubsingleton
  have hR K L : Subsingleton ((((strictLoops (n := 1) R).obj (0 : ℕ)).obj K).obj L) :=
    (h'.point K L).some.instSubsingleton
  exact ⟨φ, hφ, fun {m} p hs => isEquivalence_hoCat_map_of_isWeakEquivalence
    (isInjectivelyFibrant_fillings (n := 1) hQ h.fibrant (objMap (g.app (0 : ℕ)) e)
      (objMap_gridsHom_curve (n := 1) g p))
    (isInjectivelyFibrant_fillings (n := 1) hR h'.fibrant (objMap (f.app (0 : ℕ)) e)
      (objMap_gridsHom_curve (n := 1) f p))
    (isWeakEquivalence_pushFill (n := 1) hQ hR h.fibrant h'.fibrant hφ hφ' e p hs)⟩

end Three

end RefinedNotions.OnceExtended

end
