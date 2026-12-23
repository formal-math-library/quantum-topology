import Canon.HigherCat.LoopGamma
import Canon.Lemmas.AdditionalLemmas.PinnedSection
import Canon.Lemmas.RefinedNotions.OnceExtended.EmptyBord
import Canon.Lemmas.RefinedNotions.OnceExtended.StrictLoops

/-!
# Closed bordisms as loops at the empty manifold

A bordism with the unit at both ends has empty ends, over intervals that may be any. Such a bordism
is a loop at the framed empty manifold: the path at an end moves the intervals to the unit
intervals.

## Main definitions

* `RefinedNotions.OnceExtended.slide`: the map from the closed bordisms to the loops at the framed
  empty manifold.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open MonoidalCategory Bundle
open AdditionalLemmas
open CartesianMonoidalCategory (lift comp_lift lift_fst lift_snd lift_map hom_ext)

noncomputable section

namespace RefinedNotions.OnceExtended

/-- The path of empty bordisms that starts over the intervals of a bordism and ends over the unit
intervals. -/
def sweep (m : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    (Δ[1] : SSet.{0}) ⊗ ((PBordFrGamma 3 3).obj m).obj K ⟶ ((PBordFrGamma 3 3).obj m).obj K :=
  (β_ _ _).hom ≫ (PBordStrGamma.intervalsMap (EuclideanSpace ℝ (Fin 3))
      (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 m K ▷ Δ[1]) ≫ IntN.contraction 3 K ≫
    PBordStrGamma.emptyMap _ _ 3 m K

theorem sweep_naturality (m : SegalGamma) {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} (φ : K ⟶ K') :
    sweep m K ≫ ((PBordFrGamma 3 3).obj m).map φ =
      (Δ[1] ◁ ((PBordFrGamma 3 3).obj m).map φ) ≫ sweep m K' := by
  ext L p
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  exact Set.eq_empty_of_forall_notMem fun z hz => hz.1

theorem sweep_map {m m' : SegalGamma} (γ : m ⟶ m') (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    sweep m K ≫ ((PBordFrGamma 3 3).map γ).app K =
      (Δ[1] ◁ ((PBordFrGamma 3 3).map γ).app K) ≫ sweep m' K := by
  ext L p
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 hz
  obtain ⟨-, h⟩ := Set.mem_iUnion.1 hβ'
  exact h

/-- A path as a map to the space of paths, evaluated at an end. -/
theorem curry_ev {X Z : SSet.{0}} (h : Δ[1] ⊗ X ⟶ Z) (i : Fin 2) :
    MonoidalClosed.curry h ≫ pathSpace.ev Z i =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 X) ≫ h := by
  have h1 : MonoidalClosed.curry h ≫
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (pathSpace Z)) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 X) ≫
        (Δ[1] ◁ MonoidalClosed.curry h) := by
    ext : 1 <;> simp [SSet.comp_const]
  rw [pathSpace.ev, ← Category.assoc, h1, Category.assoc, ← MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_curry]

/-- The path of an empty bordism starts at it. -/
theorem sweep_zero {m : SegalGamma} {K L} (p : (((PBordFrGamma 3 3).obj m).obj K).obj L)
    (hp : p.1.2 = fun _ => ∅) :
    (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ sweep m K).app L p = p := by
  refine Subtype.ext (Prod.ext ?_ hp.symm)
  funext i
  exact IntSimplex.contract_eq_self (fun j => Nat.cast_zero) _

/-- The path of an empty bordism ends at the empty bordism over the unit intervals. -/
theorem sweep_one (m : SegalGamma) (K) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ sweep m K =
      SSet.const (PBordStrGamma.emptySimplex _ _ 3 m fun _ => IntSimplex.unitFamily _ _) := by
  ext L p
  refine Subtype.ext (Prod.ext ?_ ?_)
  · funext i
    exact IntSimplex.contract_eq_unit (fun j => Nat.cast_one) _
  · funext β
    refine (Set.eq_empty_of_forall_notMem fun z hz => ?_ : _ = ∅).symm
    exact hz

/-- The end `i` of a closed bordism moves to the empty manifold. -/
def endPath (m : SegalGamma) (i : Fin 2) (k) :
    (Δ[1] : SSet.{0}) ⊗ (loopCells (PBordFrGamma 3 3) m).obj k ⟶
      (curry ((PBordFrGamma 3 3).obj m) _⦋0⦌).obj k :=
  (Δ[1] ◁ ((loopCellsι (PBordFrGamma 3 3) m ≫
    (curry ((PBordFrGamma 3 3).obj m)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app k)) ≫ sweep m _

/-- The ends of closed bordisms, moved to the empty manifold. -/
def endPaths (m : SegalGamma) : loopCells (PBordFrGamma 3 3) m ⟶
    (curry ((PBordFrGamma 3 3).obj m) _⦋0⦌ ⊗ curry ((PBordFrGamma 3 3).obj m) _⦋0⦌) ⋙
      ihom Δ[1] where
  app k := MonoidalClosed.curry (lift (endPath m 0 k) (endPath m 1 k))
  naturality k k' φ := by
    have h (i : Fin 2) : endPath m i k ≫ (curry ((PBordFrGamma 3 3).obj m) _⦋0⦌).map φ =
        (Δ[1] ◁ (loopCells (PBordFrGamma 3 3) m).map φ) ≫ endPath m i k' := by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sweep_naturality m _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      refine congrArg (· ≫ sweep m _) ?_
      refine (whiskerLeft_comp _ _ _).symm.trans (Eq.trans ?_ (whiskerLeft_comp _ _ _))
      exact congrArg (Δ[1] ◁ ·) ((loopCellsι (PBordFrGamma 3 3) m ≫
        (curry ((PBordFrGamma 3 3).obj m)).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).naturality φ).symm
    refine (MonoidalClosed.curry_natural_left _ _).symm.trans (Eq.trans ?_
      (MonoidalClosed.curry_natural_right _ _))
    refine congrArg MonoidalClosed.curry (hom_ext _ _ ?_ ?_)
    · exact (congrArg (_ ≫ ·) (lift_fst _ _)).trans ((h 0).symm.trans
        ((congrArg (· ≫ _) (lift_fst (endPath m 0 k) (endPath m 1 k))).symm))
    · exact (congrArg (_ ≫ ·) (lift_snd _ _)).trans ((h 1).symm.trans
        ((congrArg (· ≫ _) (lift_snd (endPath m 0 k) (endPath m 1 k))).symm))

/-- An end of a closed bordism is empty. -/
theorem isEmpty_of_hasUnitEnd {m : SegalGamma} {k l}
    {T : ((curry ((PBordFrGamma 3 3).obj m) _⦋1⦌).obj k).obj l} {i : Fin 2}
    (h : HasUnitEnd (PBordFrGamma 3 3) m T i) :
    ((((curry ((PBordFrGamma 3 3).obj m)).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app k).app l T).1.2 = fun _ => ∅ := by
  obtain ⟨x, hx⟩ := h
  rw [← hx]
  funext β
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨β', -⟩ := Set.mem_iUnion.1 hz
  exact β'.elim0

/-- The end of a path of images. -/
theorem lift_const_whiskerLeft {X Y : SSet.{0}} (ψ : X ⟶ Y) (v : (Δ[1] : SSet.{0}) _⦋0⦌) :
    lift (SSet.const v) (𝟙 X) ≫ (Δ[1] ◁ ψ) = ψ ≫ lift (SSet.const v) (𝟙 Y) := by
  ext : 1 <;> simp [SSet.comp_const]

/-- The ends of closed bordisms. -/
abbrev closedEnd (m : SegalGamma) (i : Fin 2) :
    loopCells (PBordFrGamma 3 3) m ⟶ curry ((PBordFrGamma 3 3).obj m) _⦋0⦌ :=
  loopCellsι (PBordFrGamma 3 3) m ≫
    (curry ((PBordFrGamma 3 3).obj m)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op

theorem lift_const_endPath (m : SegalGamma) (i : Fin 2) (k) (v : (Δ[1] : SSet.{0}) _⦋0⦌) :
    lift (SSet.const v) (𝟙 _) ≫ endPath m i k =
      (closedEnd m i).app k ≫ lift (SSet.const v) (𝟙 _) ≫ sweep m _ :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sweep m _)
    (lift_const_whiskerLeft ((closedEnd m i).app k) v)).trans (Category.assoc _ _ _))

/-- The path of an end starts at it. -/
theorem endPath_zero (m : SegalGamma) (i : Fin 2) (k) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ endPath m i k =
      (closedEnd m i).app k := by
  rw [lift_const_endPath]
  ext l T
  exact sweep_zero (((closedEnd m i).app k).app l T) (isEmpty_of_hasUnitEnd (T.2 i))

/-- The path of an end ends at the empty manifold. -/
theorem endPath_one (m : SegalGamma) (i : Fin 2) (k) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ endPath m i k =
      (AdditionalLemmas.toPoint _ ≫ objPoint ((PBordFrGamma 3 3).obj m)
        (gammaBase (PBordFrGamma 3 3) emptyBord m)).app k := by
  rw [lift_const_endPath]
  refine (congrArg ((closedEnd m i).app k ≫ ·) (sweep_one m _)).trans ((SSet.comp_const _ _).trans
    (Eq.trans (congrArg SSet.const ?_) (SSet.comp_const _ _).symm))
  refine Subtype.ext (Prod.ext (funext fun i => IntSimplex.ext (funext fun _ => funext fun _ => rfl)
    (funext fun _ => funext fun _ => rfl)) (funext fun β => Eq.symm ?_))
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨β', -⟩ := Set.mem_iUnion.1 hz.1
  exact β'.elim0

/-- Closed bordisms as loops at the empty manifold. -/
def slideApp (m : SegalGamma) : loopCells (PBordFrGamma 3 3) m ⟶
    homSpace ((PBordFrGamma 3 3).obj m) (gammaBase (PBordFrGamma 3 3) emptyBord m)
      (gammaBase (PBordFrGamma 3 3) emptyBord m) :=
  hoPullbackFunctorMk (loopCellsι (PBordFrGamma 3 3) m) (AdditionalLemmas.toPoint _) (endPaths m)
    (fun k => by
      refine Eq.trans ?_ ((curry_ev _ 0).trans ((comp_lift _ _ _).trans
        (congrArg₂ lift (endPath_zero m 0 k) (endPath_zero m 1 k)))).symm
      exact hom_ext _ _ rfl rfl)
    (fun k => by
      refine Eq.trans ?_ ((curry_ev _ 1).trans ((comp_lift _ _ _).trans
        (congrArg₂ lift (endPath_one m 0 k) (endPath_one m 1 k)))).symm
      exact hom_ext _ _ rfl rfl)

/-- The paths of the ends are compatible with changes of labels. -/
theorem endPath_map {m m' : SegalGamma} (γ : m ⟶ m') (i : Fin 2) (k) :
    endPath m i k ≫ ((curryMap ((PBordFrGamma 3 3).map γ)).app (op ⦋0⦌)).app k =
      (Δ[1] ◁ ((strictLoops (PBordFrGamma 3 3)).map γ).app k) ≫ endPath m' i k := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sweep_map γ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ sweep m' _) ?_
  refine (whiskerLeft_comp _ _ _).symm.trans (Eq.trans ?_ (whiskerLeft_comp _ _ _))
  refine congrArg (Δ[1] ◁ ·) ?_
  exact congrArg (fun t => (loopCellsι (PBordFrGamma 3 3) m ≫ t).app k)
    (curryMap_naturality ((PBordFrGamma 3 3).map γ) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)

/-- A square of maps into levelwise homotopy fibre products, by components. -/
theorem hoPullbackFunctorMk_comp_map {J : Type*} [Category J] {T T' F G H F' G' H' : J ⥤ SSet.{0}}
    {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'}
    {a : T ⟶ F} {b : T ⟶ G} {p : T ⟶ H ⋙ ihom Δ[1]} {h₀ h₁}
    {a' : T' ⟶ F'} {b' : T' ⟶ G'} {p' : T' ⟶ H' ⋙ ihom Δ[1]} {h₀' h₁'}
    {t : T ⟶ T'} {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'} {hf hg}
    (ha : ∀ j, t.app j ≫ a'.app j = a.app j ≫ α.app j)
    (hb : ∀ j, t.app j ≫ b'.app j = b.app j ≫ β.app j)
    (hp : ∀ j, t.app j ≫ p'.app j = p.app j ≫ (ihom Δ[1]).map (γ.app j)) :
    t ≫ hoPullbackFunctorMk (f := f') (g := g') a' b' p' h₀' h₁' =
      hoPullbackFunctorMk (f := f) (g := g) a b p h₀ h₁ ≫ hoPullbackFunctor.map α β γ hf hg :=
  NatTrans.ext (funext fun j => (hoPullback.comp_mk _ _ _ _ (h₀' j) (h₁' j)).trans
    ((hoPullback.mk_congr _ _ (ha j) (hb j) (hp j)).trans
      (hoPullback.mk_map _ _ _ (h₀ j) (h₁ j) _ _ _ (congr_app hf j) (congr_app hg j)).symm))

/-- A square of maps into spaces of arrows, by components. -/
theorem hoPullbackFunctorMk_comp_homSpaceMapOfEq {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)}
    (φ : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj} (hx : objMap φ x = x') (hy : objMap φ y = y')
    {T T' : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    {a : T ⟶ curry X _⦋1⦌} {p : T ⟶ (curry X _⦋0⦌ ⊗ curry X _⦋0⦌) ⋙ ihom Δ[1]} {h₀ h₁}
    {a' : T' ⟶ curry Y _⦋1⦌} {p' : T' ⟶ (curry Y _⦋0⦌ ⊗ curry Y _⦋0⦌) ⋙ ihom Δ[1]} {h₀' h₁'}
    {t : T ⟶ T'} (ha : ∀ j, t.app j ≫ a'.app j = a.app j ≫ ((curryMap φ).app (op ⦋1⦌)).app j)
    (hp : ∀ j, t.app j ≫ p'.app j = p.app j ≫ (ihom Δ[1]).map
      ((((curryMap φ).app (op ⦋0⦌)).app j) ⊗ₘ (((curryMap φ).app (op ⦋0⦌)).app j))) :
    t ≫ (hoPullbackFunctorMk a' (AdditionalLemmas.toPoint _) p' h₀' h₁' : T' ⟶ Y.homSpace x' y') =
      (hoPullbackFunctorMk a (AdditionalLemmas.toPoint _) p h₀ h₁ : T ⟶ X.homSpace x y) ≫
        homSpaceMapOfEq φ hx hy :=
  hoPullbackFunctorMk_comp_map ha (fun _ => rfl) hp

/-- The loops of closed bordisms are natural in the labels. -/
theorem slideApp_map {m m' : SegalGamma} (γ : m ⟶ m') :
    (strictLoops (PBordFrGamma 3 3)).map γ ≫ slideApp m' =
      slideApp m ≫ homSpaceMapOfEq ((PBordFrGamma 3 3).map γ)
        (objMap_map_gammaBase (PBordFrGamma 3 3) emptyBord γ)
        (objMap_map_gammaBase (PBordFrGamma 3 3) emptyBord γ) := by
  refine hoPullbackFunctorMk_comp_homSpaceMapOfEq ((PBordFrGamma 3 3).map γ) _ _
    (fun j => ?_) (fun j => ?_)
  · rfl
  · refine (MonoidalClosed.curry_natural_left _ _).symm.trans (Eq.trans ?_
      (MonoidalClosed.curry_natural_right _ _))
    refine congrArg MonoidalClosed.curry ((comp_lift _ _ _).trans (Eq.trans ?_
      (lift_map _ _ _ _).symm))
    exact congrArg₂ lift (endPath_map γ 0 j).symm (endPath_map γ 1 j).symm

/-- A map into the loops of a functor at an object, by its values over the finite sets. -/
def toLoopGamma {n : ℕ} {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} {e : (A.obj (0 : ℕ)).Obj}
    (s : ∀ m, D.obj m ⟶ (A.obj m).homSpace (gammaBase A e m) (gammaBase A e m))
    (h : ∀ {m m' : SegalGamma} (γ : m ⟶ m'), D.map γ ≫ s m' =
      s m ≫ homSpaceMapOfEq (A.map γ) (objMap_map_gammaBase A e γ) (objMap_map_gammaBase A e γ)) :
    D ⟶ loopGamma 1 A e where
  app m := s m
  naturality _ _ γ := h γ

/-- **Closed bordisms as loops at the empty manifold**: the ends of a closed bordism are empty, and
their intervals move to the unit intervals. -/
def slide : strictLoops (PBordFrGamma 3 3) ⟶ loopGamma 1 (PBordFrGamma 3 3) emptyBord :=
  toLoopGamma slideApp slideApp_map

end RefinedNotions.OnceExtended

end
