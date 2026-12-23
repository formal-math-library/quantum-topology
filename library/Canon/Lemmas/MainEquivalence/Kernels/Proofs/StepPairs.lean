import Canon.Lemmas.MainEquivalence.Kernels.PairsAlong
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PartChains
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepCuts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepStarts
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.RootedArrow

/-!
# Chains of two steps as pairs

Let two parts of an operation have together all its cuts, and one cut in common.  The chains with
roots over the operation are the pairs of chains over the parts with a common bundle there.  So
chains of two steps are pairs of chains of one step in two ways.

## Main results

* `SatakeTheory.MainEquivalence.isPointEquivalence_pairLift_parts`
* `SatakeTheory.MainEquivalence.exists_firstPair`, `SatakeTheory.MainEquivalence.exists_lastPair`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory.Hecke
  DerivedGeometry SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.CoarseFunctor
  SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (fiberProduct FiberProductPoint)

namespace SatakeTheory.MainEquivalence

section Squares

variable {C : Type*} [Category* C] {a a' a'' b b' b'' : C}

/-- Two squares with a common side from one that compares them. -/
theorem exists_common_side {x : a ⟶ a'} {y : b ⟶ b'} [IsIso y] {m : a' ⟶ b'} {t : a' ⟶ a''}
    {t' : b' ⟶ b''} {m' : a'' ⟶ b''} {x' : a ⟶ a''} {y' : b ⟶ b''} (ht : x ≫ t = x')
    (ht' : y ≫ t' = y') (h : m ≫ t' = t ≫ m') :
    ∃ r : a ⟶ b, x ≫ m = r ≫ y ∧ x' ≫ m' = r ≫ y' := by
  subst ht ht'
  exact ⟨x ≫ m ≫ inv y, by simp, by simp [h]⟩

/-- A side of a square after an isomorphism is determined by the others. -/
theorem eq_of_squares {x : a ⟶ a'} {y : b ⟶ b'} [IsIso y] {m n : a' ⟶ b'} {r r' : a ⟶ b}
    (h : r ≫ y = x ≫ m) (h' : r' ≫ y = x ≫ n) (e : m = n) : r = r' := by
  subst e
  exact (cancel_mono y).1 (h.trans h'.symm)

end Squares

/-- Morphisms of points with tuples of points of the curve are determined by those of the points. -/
theorem hom_ext_tuple {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
    {Z : ClassicalPrestack k} {P Q : (Z.prod (pointsStack X ι)).obj} {m m' : P ⟶ Q}
    (h : FiberProductPoint.Hom.fst m = FiberProductPoint.Hom.fst m') : m = m' := by
  have h₁ := FiberProductPoint.isHomLift_snd m
  have h₂ := FiberProductPoint.isHomLift_snd m'
  exact FiberProductPoint.Hom.ext h (CategoryOfElements.ext _ _ _
    ((IsHomLift.fac' (pointsStack X ι).p _ (FiberProductPoint.Hom.snd m)).trans
      ((congrArg (fun f => eqToHom _ ≫ Z.p.map f ≫ eqToHom _) h).trans
        (IsHomLift.fac' (pointsStack X ι).p _ (FiberProductPoint.Hom.snd m')).symm)))

section Fibres

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H)))
  {n : ℕ} {Y Y₁ Y₂ : HeckeActionOperad.{u + 1}} {P P₁ P₂ : FactorisationOperad.{u + 1}}
  {f : Y ⟶ ModuleFibre.withModule P n} {f₁ : Y₁ ⟶ ModuleFibre.withModule P₁ n}
  {f₂ : Y₂ ⟶ ModuleFibre.withModule P₂ n}
  {o : mapOperation f ⟶ mapOperation f₁} {o' : mapOperation f ⟶ mapOperation f₂}
  {D : GlobalCut (mapOperation f)} {c : GlobalCut (mapOperation f₁)}
  {c' : GlobalCut (mapOperation f₂)} (hD : D = c.lift o) (hD' : D = c'.lift o')
  (hl : ∀ i : Fin n, ModuleOperation.labelMap o i = i)
  (hl' : ∀ i : Fin n, ModuleOperation.labelMap o' i = i)

/-- The bundle with root at a cut and the points. -/
abbrev cutTupleAt {P₁ : FactorisationOperad.{u + 1}} {f₁ : Y₁ ⟶ ModuleFibre.withModule P₁ n}
    (c : GlobalCut (mapOperation f₁)) :
    (rootedCurveFibre L (mapOperation f₁)).toBasedCategory ⥤ᵇ (rootedTuples L n).toBasedCategory :=
  cutTuple L c

/-- The bundle with root at a cut goes to that of a part. -/
def partRoot : rootFunctor L D ⟶ (rootedCurveTransport L o).comp (rootFunctor L c) where
  app a := rootAlong L hD a
  naturality _ _ φ := rootAlong_naturality L hD φ
  isHomLift' a := by
    refine IsHomLift.of_fac' _ _ _ rfl
      (((rootedCurveTransport L o).comp (rootFunctor L c)).w_obj a) ?_
    refine (congrArg BunPoint.Hom.map (RootedGlobalChain.Hom.root_point _ _)).trans
      ((map_algebra_transportHom L o a).trans ?_)
    rw [Category.id_comp]
    exact (eqToHom_trans _ _).symm

/-- The tuple of points goes to that of a part with the same labels. -/
def partTuple : (forgetCurveRoots L (mapOperation f)).comp
      (tupleFunctor X (hopfGroup k H) (mapOperation f)) ⟶ (rootedCurveTransport L o).comp
        ((forgetCurveRoots L (mapOperation f₁)).comp
          (tupleFunctor X (hopfGroup k H) (mapOperation f₁))) where
  app a := ⟨((tupleTransport L o).toNatTrans.app a).1, funext fun i => (congrArg
    (fun j : Fin n => testHom _ ≫ a.1.chain.points (labelAt ((forgetCurveRoots L _).obj a) j))
      (hl i.down).symm).trans (congrFun ((tupleTransport L o).toNatTrans.app a).2 i)⟩
  naturality a b φ :=
    have h := congrArg Subtype.val ((tupleTransport L o).toNatTrans.naturality φ)
    CategoryOfElements.ext _ _ _ h
  isHomLift' a := by
    refine IsHomLift.of_fac' _ _ _ rfl (((rootedCurveTransport L o).comp ((forgetCurveRoots L
      (mapOperation f₁)).comp (tupleFunctor X (hopfGroup k H) (mapOperation f₁)))).w_obj a) ?_
    refine (map_algebra_transportHom L o a).trans ?_
    rw [Category.id_comp]
    exact (eqToHom_trans _ _).symm

/-- The bundle with root at a cut and the points go to those of a part. -/
def partCutTuple : cutTupleAt L D ⟶ (rootedCurveTransport L o).comp (cutTupleAt L c) :=
  prodLiftMap (partRoot L hD) (partTuple L hl)

include hD hD' hl hl' in
/-- Two parts with a common cut have one bundle there. -/
theorem exists_pairTransformation : ∃ θ : (rootedCurveTransport L o).comp (cutTupleAt L c) ⟶
      (rootedCurveTransport L o').comp (cutTupleAt L c'),
    ∀ a, rootAlong L hD a ≫ FiberProductPoint.Hom.fst (θ.toNatTrans.app a) =
      rootAlong L hD' a := by
  refine ⟨invTransformation (partCutTuple L hD hl) ≫ partCutTuple L hD' hl', fun a => ?_⟩
  have := isIso_transformation_app (partCutTuple L hD hl) a
  exact congrArg FiberProductPoint.Hom.fst (IsIso.hom_inv_id_assoc
    ((partCutTuple L hD hl).toNatTrans.app a) ((partCutTuple L hD' hl').toNatTrans.app a))

variable [IsAlgClosed k]
  (hi : Function.Injective (GlobalCut.lift o)) (hi' : Function.Injective (GlobalCut.lift o'))
  (hcut : ∀ D : GlobalCut (mapOperation f), (∃ d : GlobalCut (mapOperation f₁), D = d.lift o) ∨
    ∃ d : GlobalCut (mapOperation f₂), D = d.lift o')
  (hcommon : ∀ (d : GlobalCut (mapOperation f₁)) (d' : GlobalCut (mapOperation f₂)),
    d.lift o = d'.lift o' → d = c)
  (hρ : CoversSteps o o')

include hcut in
/-- Morphisms of chains with the same maps of both parts agree. -/
theorem hom_ext_parts {a b : (rootedCurveFibre L (mapOperation f)).obj} {φ ψ : a ⟶ b}
    (h : (rootedCurveTransport L o).map φ = (rootedCurveTransport L o).map ψ)
    (h' : (rootedCurveTransport L o').map φ = (rootedCurveTransport L o').map ψ) : φ = ψ := by
  refine hom_ext_roots L fun D => ?_
  obtain ⟨d, hd⟩ | ⟨d, hd⟩ := hcut D
  · exact eq_of_squares (rootAlong_naturality L hd φ) (rootAlong_naturality L hd ψ)
      (congrArg (rootFunctor L d).map h)
  · exact eq_of_squares (rootAlong_naturality L hd φ) (rootAlong_naturality L hd ψ)
      (congrArg (rootFunctor L d).map h')

include hl hi hi' hcut hcommon in
/-- Morphisms of both parts that agree at the common cut come from one. -/
theorem exists_map_eq_of_parts {a b : (rootedCurveFibre L (mapOperation f)).obj}
    (m : (rootedCurveTransport L o).obj a ⟶ (rootedCurveTransport L o).obj b)
    (m' : (rootedCurveTransport L o').obj a ⟶ (rootedCurveTransport L o').obj b)
    {t : (rootFunctor L c).obj ((rootedCurveTransport L o).obj a) ⟶
      (rootFunctor L c').obj ((rootedCurveTransport L o').obj a)}
    {t' : (rootFunctor L c).obj ((rootedCurveTransport L o).obj b) ⟶
      (rootFunctor L c').obj ((rootedCurveTransport L o').obj b)}
    (ht : rootAlong L hD a ≫ t = rootAlong L hD' a)
    (ht' : rootAlong L hD b ≫ t' = rootAlong L hD' b)
    (h : (rootFunctor L c).map m ≫ t' = t ≫ (rootFunctor L c').map m') :
    ∃ φ : a ⟶ b, (rootedCurveTransport L o).map φ = m ∧ (rootedCurveTransport L o').map φ = m' := by
  obtain ⟨r, hr, hr'⟩ := exists_common_side ht ht' h
  exact exists_hom_of_parts L (o := o) (fun i => ⟨i, hl i⟩) hi hi' hcut hD hD' hcommon m m' r hr hr'

include hl hl' hi hi' hcut hcommon hρ in
/-- Chains over both parts with a common bundle come from one. -/
theorem exists_point_of_parts {A : (rootedCurveFibre L (mapOperation f₁)).obj}
    {B : (rootedCurveFibre L (mapOperation f₂)).obj}
    (i : (cutTupleAt L c).obj A ⟶ (cutTupleAt L c').obj B)
    (h : (rootedTuples L n).p.IsHomLift
      (𝟙 ((rootedCurveFibre L (mapOperation f₁)).p.obj A)) i) :
    ∃ (a : (rootedCurveFibre L (mapOperation f)).obj) (u : (rootedCurveTransport L o).obj a ⟶ A)
      (v : (rootedCurveTransport L o').obj a ⟶ B),
      (rootedCurveFibre L (mapOperation f₁)).p.IsHomLift
        (𝟙 ((rootedCurveFibre L (mapOperation f₁)).p.obj A)) u ∧
      (rootAlong L hD a ≫ (rootFunctor L c).map u) ≫ FiberProductPoint.Hom.fst i =
        rootAlong L hD' a ≫ (rootFunctor L c').map v := by
  let m : (rootFunctor L c).obj A ⟶ (rootFunctor L c').obj B := FiberProductPoint.Hom.fst i
  let t : (tupleFunctor X (hopfGroup k H) (mapOperation f₁)).obj ((forgetCurveRoots L _).obj A) ⟶
    (tupleFunctor X (hopfGroup k H) (mapOperation f₂)).obj ((forgetCurveRoots L _).obj B) :=
      FiberProductPoint.Hom.snd i
  let β : A.1.chain.algebra ⟶ B.1.chain.algebra := BunPoint.Hom.map (SquareRootPoint.Hom.point m)
  have hβ : IsIso β := by
    have := LanglandsTheory.BunPicard.isIso_of_isHomLift_id (rootedTuples L n) i
      (R := (rootedCurveFibre L (mapOperation f₁)).p.obj A)
    exact inferInstanceAs (IsIso ((rootedTuples L n).p.map i))
  have ht : t.1 = β := by
    have h' : (pointsStack X (ULift.{u} (Fin n))).p.IsHomLift β t :=
      FiberProductPoint.isHomLift_snd i
    exact (IsHomLift.fac' (pointsStack X (ULift.{u} (Fin n))).p β t).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  refine exists_obj_of_parts L (o := o) (o' := o') hD hD' (β := β) m rfl
    (x := fun i => A.1.chain.points (labelAt ((forgetCurveRoots L _).obj A) i))
    (fun i => congrArg (fun i => A.1.chain.points (labelAt ((forgetCurveRoots L _).obj A) i))
      (hl i).symm) (fun i => ?_) (fun i => ⟨i, hl i⟩) (fun i => ⟨i, hl' i⟩) hi hi' hcut hcommon hρ
  refine (congrFun t.2 (ULift.up i)).symm.trans ?_
  exact congrArg₂ (fun (g : A.1.chain.algebra ⟶ B.1.chain.algebra) (i : Fin n) =>
    testHom g ≫ A.1.chain.points (labelAt ((forgetCurveRoots L _).obj A) i)) ht (hl' i).symm

include hl hl' hi hi' hcut hcommon hρ in
/-- **Chains are pairs of chains over two parts with a common bundle.** -/
theorem isPointEquivalence_pairLift_parts
    (θ : (rootedCurveTransport L o).comp (cutTupleAt L c) ⟶
      (rootedCurveTransport L o').comp (cutTupleAt L c'))
    (hθ : ∀ a, rootAlong L hD a ≫ FiberProductPoint.Hom.fst (θ.toNatTrans.app a) =
      rootAlong L hD' a) :
    IsPointEquivalence (pairLift (rootedCurveTransport L o) (rootedCurveTransport L o') θ) where
  bijective_map a b := by
    refine ⟨fun φ ψ e => hom_ext_parts L hcut (congrArg FiberProductPoint.Hom.fst e)
      (congrArg FiberProductPoint.Hom.snd e), fun m => ?_⟩
    obtain ⟨φ, h, h'⟩ := exists_map_eq_of_parts L hD hD' hl hi hi' hcut hcommon
      (FiberProductPoint.Hom.fst m) (FiberProductPoint.Hom.snd m) (hθ a) (hθ b)
      (congrArg FiberProductPoint.Hom.fst (FiberProductPoint.Hom.w m))
    exact ⟨φ, FiberProductPoint.Hom.ext h h'⟩
  reachesPoints w := by
    obtain ⟨a, x, y, hx, h⟩ := exists_point_of_parts L hD hD' hl hl' hi hi' hcut hcommon hρ
      (FiberProductPoint.iso w).hom (FiberProductPoint.isHomLift w)
    let V := rootedCurveFibre L (mapOperation f₁)
    have hd := IsHomLift.domain_eq V.p (𝟙 (V.p.obj (FiberProductPoint.fst w))) x
    have hc := IsHomLift.codomain_eq V.p (𝟙 (V.p.obj (FiberProductPoint.fst w))) x
    have hf := IsHomLift.fac' V.p (𝟙 (V.p.obj (FiberProductPoint.fst w))) x
    refine ⟨a, ⟨x, y, hom_ext_tuple ?_⟩, ?_⟩
    · refine (cancel_epi (rootAlong L hD a)).1 ?_
      exact (Category.assoc _ _ _).symm.trans (h.trans ((congrArg
        (· ≫ (rootFunctor L c').map y) (hθ a).symm).trans (Category.assoc _ _ _)))
    · exact IsHomLift.of_fac' (fiberProduct _ _).p _ _ hd hc hf

end Fibres

section Steps

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H))) (e : Fin 1 → Fin (0 + 1))

/-- Both colours reach the one label. -/
theorem reaches_twoSteps (a : Fin 2) (j : Fin (0 + 1)) :
    ModuleOperation.Reaches (twoSteps.{u} e) a j :=
  ⟨_, (LabelledOperator.act_actUpTo.{u + 1} (e 0) 2 a).trans (if_pos (Fin.castSucc_lt_last a)), 0,
    Subsingleton.elim (α := Fin 1) _ _⟩

/-- **Chains of two steps are pairs of a chain of the last two bundles and one of the first and the
last bundle.** -/
theorem exists_lastPair : ∃ θ : (rootedCurveTransport L (secondStep e)).comp (lastTuple L e) ⟶
      (rootedCurveTransport L (joinedStep e)).comp (lastTuple L e),
    IsPointEquivalence (pairLift _ _ θ) := by
  have hD := finish_eq_lift (secondStep.{u} e) fun _ => rfl
  have hD' := finish_eq_lift (joinedStep.{u} e) fun _ => rfl
  obtain ⟨θ, hθ⟩ := exists_pairTransformation L hD hD' (fun _ => rfl) (fun _ => rfl)
  exact ⟨θ, isPointEquivalence_pairLift_parts L hD hD' (fun _ => rfl) (fun _ => rfl)
    (lift_secondStep_injective e) (lift_joinedStep_injective e) (exists_lift_secondStep_or e)
    (fun d d' h => eq_finish_of_lift_eq e h)
    (coversSteps_of_reaches _ _ fun a _ j => reaches_twoSteps e a j) θ hθ⟩

/-- Chains of two steps are pairs of a chain of the first two bundles, with the second colour
beside it, and one of the first and the last bundle. -/
theorem exists_keptPair :
    ∃ θ : (rootedCurveTransport L (firstStep e)).comp (cutTupleAt L (GlobalCut.start _)) ⟶
        (rootedCurveTransport L (joinedStep e)).comp (firstTuple L e),
      (∀ a, rootAlong L (start_eq_lift (firstStep e) fun _ => rfl) a ≫
        FiberProductPoint.Hom.fst (θ.toNatTrans.app a) = (joinedStart L e).toNatTrans.app a) ∧
      IsPointEquivalence (pairLift _ _ θ) := by
  have hD := start_eq_lift (firstStep.{u} e) fun _ => rfl
  obtain ⟨θ, hθ⟩ := exists_pairTransformation L hD (start_joinedStep e) (fun _ => rfl)
    (fun _ => rfl)
  exact ⟨θ, hθ, isPointEquivalence_pairLift_parts L hD (start_joinedStep e) (fun _ => rfl)
    (fun _ => rfl) (lift_firstStep_injective e) (lift_joinedStep_injective e)
    (exists_lift_firstStep_or e) (fun d d' h => eq_start_of_lift_eq e h)
    (coversSteps_of_reaches _ _ fun a _ j => reaches_twoSteps e a j) θ hθ⟩

/-- A path there and back. -/
private theorem comp_back_eq {C : Type*} [Category* C] {x y a b c d : C} {s : x ⟶ a} {v : a ⟶ b}
    {w : b ⟶ c} {t : c ⟶ d} {ε : d ⟶ b} {v' : b ⟶ a} {θ : a ⟶ y} {s' : x ⟶ y}
    (hε : w ≫ t ≫ ε = 𝟙 b) (hv : v ≫ v' = 𝟙 a) (hθ : s ≫ θ = s') :
    ((s ≫ v ≫ w) ≫ t) ≫ ε ≫ v' ≫ θ = s' := by
  have h : w ≫ t ≫ ε ≫ v' ≫ θ = v' ≫ θ := by
    simpa using congrArg (· ≫ v' ≫ θ) hε
  simp only [Category.assoc, h]
  rw [← Category.assoc v, hv, Category.id_comp, hθ]

/-- **Chains of two steps are pairs of a chain of the first two bundles and one of the first and the
last bundle.** -/
theorem exists_firstPair :
    ∃ θ : (firstChain e L).comp (firstTuple L e) ⟶
        (rootedCurveTransport L (joinedStep e)).comp (firstTuple L e),
      (∀ a, (firstStart L e).toNatTrans.app a ≫ FiberProductPoint.Hom.fst (θ.toNatTrans.app a) =
        (joinedStart L e).toNatTrans.app a) ∧ IsPointEquivalence (pairLift _ _ θ) := by
  obtain ⟨θ, hθ, h⟩ := exists_keptPair L e
  obtain ⟨ε, hε⟩ := exists_pairTransformation L (o := toFirstStep e) (o' := toKeptStep e)
    (start_eq_lift (toFirstStep e) fun a => (act_dropPlace e 2 a).trans
      (if_neg (Fin.not_lt_zero _))) (start_eq_lift (toKeptStep e) fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  refine ⟨_, fun a => ?_, isPointEquivalence_pairLift_along (isPointEquivalence_toKeptStep e L)
    (isPointEquivalence_toFirstStep e L) h (invTransformation (firstPartHom e L)) ε⟩
  refine comp_back_eq ?_ ?_ (hθ a)
  · exact (congrArg (_ ≫ ·) (hε ((firstPart e L).obj a))).trans (@IsIso.inv_hom_id _ _ _ _ _
      (isIso_transformation_app (startTransport L (start_eq_lift (toKeptStep e) fun _ => rfl))
        ((firstPart e L).obj a)))
  · exact (congrArg (fun f => _ ≫ (rootFunctor L (GlobalCut.start (keptStep.{u} e))).map f)
      (@IsIso.inv_inv _ _ _ _ _ (isIso_transformation_app (firstPartHom e L) a))).trans
        (@IsIso.inv_hom_id _ _ _ _ _ (isIso_transformation_app
          (BasedCategory.whiskerRight (firstPartHom e L) (rootFunctor L _)) a))

end Steps

end SatakeTheory.MainEquivalence

end
