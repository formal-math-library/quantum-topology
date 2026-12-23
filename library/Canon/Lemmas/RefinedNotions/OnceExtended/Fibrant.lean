import Canon.Lemmas.CircleCore.CommonModels
import Canon.Lemmas.CircleCore.Fillings.StrictStates
import Canon.Lemmas.RefinedNotions.OnceExtended.StrictLoops

/-!
# Strict loops in an injectively fibrant target

Let `R` be an injectively fibrant functor from Segal's category with a single cell over `⟨0⟩` in
every level. Then the arrows with the unit at both ends are again an injectively fibrant functor,
and a retract of the loops at the unit.

## Main definitions

* `RefinedNotions.OnceExtended.strictToLoops`: the arrows with the unit at both ends, as loops.

## Main results

* `RefinedNotions.OnceExtended.isInjectivelyFibrant_strictLoops`
* `RefinedNotions.OnceExtended.exists_loops_retraction`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open AdditionalLemmas AdditionalLemmas.CircleCore AdditionalLemmas.Discs
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace RefinedNotions.OnceExtended

variable {n : ℕ}

/-- A multi-index with labels is a first index and the others with labels. -/
def firstIndex (n : ℕ) : SimplexCategoryᵒᵖ × (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ≌
    SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ :=
  ((prod.associativity _ _ _).symm.trans
    ((Prod.braiding _ _).prod CategoryTheory.Equivalence.refl)).trans
      ((prod.associativity _ _ _).trans (CategoryTheory.Equivalence.refl.prod
        ((prodOpEquiv SimplexCategory).symm.trans (consFunctor n).asEquivalence.op)))

variable (R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2))

/-- The cells of `R` by their number of steps in the first direction. -/
abbrev byFirstIndex :
    SimplexCategoryᵒᵖ ⥤ SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  Functor.curry.obj ((firstIndex _).functor ⋙ Functor.uncurry.obj R)

/-- The arrows with the unit at both ends are arrows. -/
def strictLoopsι : Functor.uncurry.obj (strictLoops R) ⟶ (byFirstIndex R).obj (op ⦋1⦌) where
  app _ := SSet.Subcomplex.ι _
  naturality _ _ _ := rfl

instance : Mono (strictLoopsι R) :=
  have (d : _) (l : _) : Mono (((strictLoopsι R).app d).app l) :=
    (mono_iff_injective _).2 Subtype.val_injective
  have (d : _) : Mono ((strictLoopsι R).app d) := NatTrans.mono_of_mono_app _
  NatTrans.mono_of_mono_app _

variable {R} (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))

/-- Every diagram maps to the cells of the unit. -/
def toUnit (B : SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    B ⟶ (byFirstIndex R).obj (op ⦋0⦌) where
  app d :=
    { app l := ↾fun _ => ((R.map (SegalGamma.unitHom d.1)).app _).app l (h₀ _ l).some.default
      naturality l l' θ := by
        ext x
        refine Eq.trans ?_ (NatTrans.naturality_apply ((R.map (SegalGamma.unitHom d.1)).app _) θ _)
        exact congrArg _ ((h₀ _ l').some.eq_default _).symm }
  naturality d d' φ := by
    ext l x
    let K := op ((consFunctor (n + 1)).obj (⦋0⦌, d.2.unop))
    let K' := op ((consFunctor (n + 1)).obj (⦋0⦌, d'.2.unop))
    let ψ : K ⟶ K' := ((consFunctor (n + 1)).map ((𝟙 ⦋0⦌, φ.2.unop) :
      (⦋0⦌, d'.2.unop) ⟶ (⦋0⦌, d.2.unop))).op
    let c := (h₀ K l).some.default
    have h₁ : ((R.map φ.1).app K).app l (((R.map (SegalGamma.unitHom d.1)).app K).app l c) =
        ((R.map (SegalGamma.unitHom d'.1)).app K).app l c := by
      rw [SegalGamma.hom_zero_ext (SegalGamma.unitHom d'.1) (SegalGamma.unitHom d.1 ≫ φ.1),
        R.map_comp]
      rfl
    have h₂ := congrArg (fun t => t.app l c) ((R.map (SegalGamma.unitHom d'.1)).naturality ψ)
    refine Eq.trans ?_ (congrArg (((R.obj d'.1).map ψ).app l) h₁).symm
    exact (congrArg _ ((h₀ K' l).some.eq_default _).symm).trans h₂

/-- The ends of an arrow with the unit at both ends. -/
theorem strictLoopsι_comp_end (i : Fin 2) :
    strictLoopsι R ≫ (byFirstIndex R).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op = toUnit h₀ _ := by
  ext d l T
  obtain ⟨x, hx⟩ := T.2 i
  refine Eq.trans ?_ (hx.symm.trans (congrArg _ ((h₀ _ l).some.eq_default x)))
  exact congrArg (fun t => (((R.obj d.1).curry.map
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app d.2).app l ((t.app _).app l T.1)) (R.map_id d.1)

include h₀ in
/-- **The arrows with the unit at both ends form an injectively fibrant functor.** -/
theorem isInjectivelyFibrant_strictLoops (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) :
    IsInjectivelyFibrant (Functor.uncurry.obj (strictLoops R)) := by
  have hZ : IsInjectivelyFibrant (Functor.uncurry.obj (byFirstIndex R)) :=
    isInjectivelyFibrant_of_iso (isInjectivelyFibrant_comp hR (firstIndex _))
      (Functor.currying.counitIso.app _).symm
  intro A B i _ hi f
  let s (i : Fin 2) : op ⦋1⦌ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
  have := hasLiftingProperty_toFaces (s := s) hZ i hi
  let b : B ⟶ faces (byFirstIndex R) s :=
    faces.lift (fun _ => toUnit h₀ B) fun {j j' d} t t' h => by
      have e := congrArg (fun f => f.unop.toOrderHom 0) h
      obtain rfl : j = j' := e
      rw [show t = t' from Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
  have sq : CommSq (f ≫ strictLoopsι R) i (toFaces (byFirstIndex R) s) b :=
    ⟨faces.hom_ext fun j => (congrArg (f ≫ ·) (strictLoopsι_comp_end h₀ j)).trans rfl⟩
  obtain ⟨⟨w, hw, hw'⟩⟩ := (inferInstance : sq.HasLift).exists_lift
  have hw'' (d l) (x : (B.obj d).obj l) (j : Fin 2) : HasUnitEnd R d.1 ((w.app d).app l x) j := by
    refine ⟨(h₀ _ l).some.default, ?_⟩
    have h := congrArg (fun t => (t.app d).app l x) (congrArg (· ≫ faces.proj _ s j) hw')
    refine h.symm.trans ?_
    exact congrArg (fun t => (((R.obj d.1).curry.map (s j)).app d.2).app l
      ((t.app _).app l ((w.app d).app l x))) (R.map_id d.1)
  refine ⟨{ app d := SSet.Subcomplex.lift (w.app d) (by rintro l _ ⟨x, rfl⟩; exact hw'' d l x)
            naturality d d' φ := ?_ }, ?_⟩
  · ext l x
    exact Subtype.ext (congrArg (fun t => t.app l x) (w.naturality φ))
  · rw [← cancel_mono (strictLoopsι R)]
    exact hw

/-- Functors keep strict maps to arrows, with names for the images of the ends. -/
theorem isStrict_mapOfEq {X Y : NUpleSimplicialSpace.{u} (n + 1)} (φ : X ⟶ Y) {x y : X.Obj}
    {x' y' : Y.Obj} (hx : objMap φ x = x') (hy : objMap φ y = y') {k} {W : SSet.{u}}
    {a : W ⟶ (X.curry _⦋1⦌).obj k} {s : W ⟶ (X.homSpace x y).obj k} (h : IsStrict s a) :
    IsStrict (s ≫ (homSpaceMapOfEq φ hx hy).app k)
      (a ≫ ((curryMap φ).app (op ⦋1⦌)).app k) := by
  subst hx hy
  exact h.map φ

section Loops

variable (hR : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (e : (R.obj (0 : ℕ)).Obj)

/-- Reading arrows with the unit at both ends as loops is natural in the labels. -/
theorem loopCellsToHom_naturality {m m' : SegalGamma} (γ : m ⟶ m') :
    (strictLoops R).map γ ≫ loopCellsToHom hR e =
      loopCellsToHom hR e ≫ homSpaceMapOfEq (R.map γ) (objMap_map_gammaBase R e γ)
        (objMap_map_gammaBase R e γ) := by
  ext k : 2
  have h₁ := (isStrict_loopCellsToHom (m := m') hR e k).precomp (((strictLoops R).map γ).app k)
  have h₂ := isStrict_mapOfEq (R.map γ) (objMap_map_gammaBase R e γ) (objMap_map_gammaBase R e γ)
    (isStrict_loopCellsToHom (m := m) hR e k)
  have h₃ : ((strictLoops R).map γ).app k ≫ (loopCellsι R m').app k =
      (loopCellsι R m).app k ≫ ((curryMap (R.map γ)).app (op ⦋1⦌)).app k := rfl
  exact h₁.eq ((congrArg (IsStrict _) h₃).mpr h₂)

/-- Maps to the arrows from an object to itself, as maps to the looping. -/
def toLooping {W : NUpleSimplicialSpace.{u} n} {X : NUpleSimplicialSpace.{u} (n + 1)} {x : X.Obj}
    (f : W ⟶ X.homSpace x x) : W ⟶ iteratedLooping 1 X x :=
  f

theorem comp_toLooping {V W : NUpleSimplicialSpace.{u} n} {X : NUpleSimplicialSpace.{u} (n + 1)}
    {x : X.Obj} (g : V ⟶ W) (f : W ⟶ X.homSpace x x) :
    g ≫ toLooping f = toLooping (g ≫ f) :=
  rfl

theorem toLooping_comp {W : NUpleSimplicialSpace.{u} n} {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    {x : X.Obj} {y : Y.Obj} (f : W ⟶ X.homSpace x x) (g : X ⟶ Y) (h : objMap g x = y) :
    toLooping f ≫ iteratedLoopingMap 1 g h = toLooping (f ≫ homSpaceMapOfEq g h h) :=
  rfl

/-- **The arrows with the unit at both ends as loops**, with constant paths. -/
def strictToLoops : strictLoops R ⟶ loopGamma 1 R e where
  app m := toLooping (loopCellsToHom (m := m) hR e)
  naturality _ _ γ := (comp_toLooping _ _).trans ((congrArg toLooping
    (loopCellsToHom_naturality hR e γ)).trans (toLooping_comp _ _ _).symm)

variable {e} in
/-- Reading arrows with the unit at both ends as loops loses nothing. -/
theorem mono_strictToLoops_app (m : SegalGamma) (k) :
    Mono (((strictToLoops hR e).app m).app k) := by
  have h : Mono ((loopCellsToHom (m := m) hR e).app k) := by
    obtain ⟨b, w, h⟩ := isStrict_loopCellsToHom (m := m) hR e k
    have h' : (loopCellsToHom (m := m) hR e).app k ≫ hoPullback.fst _ _ = (loopCellsι R m).app k :=
      (congrArg (· ≫ hoPullback.fst _ _) h).trans (hoPullback.lift_fst _)
    have (l : _) : Mono (((loopCellsι R m).app k).app l) :=
      (mono_iff_injective _).2 Subtype.val_injective
    have : Mono ((loopCellsι R m).app k) := NatTrans.mono_of_mono_app _
    exact mono_of_mono_fac h'
  exact h

/-- The arrows with the unit at both ends are equivalent to the loops. -/
theorem isWeakEquivalence_strictToLoops (hR' : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (m : SegalGamma) (K) : IsWeakEquivalence (((strictToLoops hR e).app m).app K) :=
  isWeakEquivalence_loopCellsToHom (m := m) hR e hR' K

/-- **The arrows with the unit at both ends are a retract of the loops** at the unit, by an
equivalence. -/
theorem exists_loops_retraction (hR' : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) :
    ∃ q : loopGamma 1 R e ⟶ strictLoops R, strictToLoops hR e ≫ q = 𝟙 _ ∧
      ∀ m K, IsWeakEquivalence ((q.app m).app K) := by
  have h := isWeakEquivalence_strictToLoops hR e hR'
  obtain ⟨q, hq⟩ := exists_extension_gamma (isInjectivelyFibrant_strictLoops h₀ hR')
    (strictToLoops hR e) (mono_strictToLoops_app hR) h (𝟙 _)
  refine ⟨q, hq, fun m K => (h m K).of_comp_left ?_⟩
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, hq]
  exact isWeakEquivalence_id _

end Loops

end RefinedNotions.OnceExtended

end
