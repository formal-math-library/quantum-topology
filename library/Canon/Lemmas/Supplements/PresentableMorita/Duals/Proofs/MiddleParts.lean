import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Composite
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.Middle
import Canon.Lemmas.InfinityCat.Proofs.JointlyCofinal.BaseChangeCone
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ChainRows

/-!
# The middle parts of composite algebras

An algebra of the shape `([1], J)` is a bimodule in algebras of the shape `J`.  The algebra that it
acts on, its middle part, is composite if the whole algebra is, and restriction along maps of `J`
acts on the middle part.

## Main definitions and results

* `Supplements.wideShape`, `Supplements.intervalPair`: the shapes `([1], J)`.
* `Supplements.middleOver`: the objects over the identity of the interval.
* `Supplements.isComposite_middle`
* `Supplements.exists_middleMap`: middle parts are natural in the shape.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat Checks.MoritaMapping
open InfinityCat.KanExtension (cone)

noncomputable section

namespace Supplements

/-- The shapes `([1], J)`. -/
abbrev wideShape (m : ℕ) : (Fin m → SimplexCategory) ⥤ (Fin (m + 1) → SimplexCategory) :=
  (Functor.curry.obj (consFunctor m)).obj ⦋1⦌

variable {m : ℕ} (J : Fin m → SimplexCategory)

/-- A pair of an object over the interval and one over `J`, as an object over `([1], J)`. -/
def intervalPair : interval.{u} ⊗ NDelta.over.{u} J ⟶ NDelta.over.{u} ((wideShape m).obj J) :=
  NDelta.overPair.{u} ((wideShape m).obj J)

instance : IsIso (intervalPair.{u} J) :=
  inferInstanceAs (IsIso (NDelta.overPair.{u} ((wideShape m).obj J)))

/-- The shape of a pair is the pair of the shapes. -/
theorem intervalPair_comp_overProj : intervalPair.{u} J ≫ NDelta.overProj _ =
    interval.{u} ◁ NDelta.overProj _ ≫ intervalBase.{u} m := by
  rw [intervalBase, ← Category.assoc, ← tensorHom_def']
  exact NDelta.overPair_comp_overProj.{u} ((wideShape m).obj J)

/-- Pairs are natural in `J`. -/
theorem intervalPair_comp_overMap {J' : Fin m → SimplexCategory} (f : J' ⟶ J) :
    intervalPair.{u} J' ≫ overMap.{u} ((wideShape m).map f) =
      interval.{u} ◁ overMap.{u} f ≫ intervalPair.{u} J := by
  have h : intervalPair.{u} J' ≫ overMap.{u} ((wideShape m).map f) =
      (overMap.{u} (𝟙 fun _ : Fin 1 => ⦋1⦌) ⊗ₘ overMap.{u} f) ≫ intervalPair.{u} J :=
    NDelta.overPair_comp_map.{u} ((wideShape m).map f)
  rw [h, ← id_tensorHom]
  exact congrArg (fun t => (t ⊗ₘ overMap.{u} f) ≫ intervalPair.{u} J)
    ((NDelta.overFunctor.{u} 1).map_id _)

/-- An edge over a pair is inert exactly when both coordinates are. -/
theorem isInertEdge_intervalPair_iff (x : (interval.{u} ⊗ NDelta.over.{u} J) _⦋1⦌) :
    NDelta.IsInertEdge ((NDelta.overProj.{u} _).app _ ((intervalPair.{u} J).app _ x)) ↔
      NDelta.IsInertEdge ((NDelta.overProj.{u} fun _ : Fin 1 => ⦋1⦌).app _ x.1) ∧
        NDelta.IsInertEdge ((NDelta.overProj.{u} J).app _ x.2) :=
  Fin.forall_fin_succ.trans (and_congr ⟨fun h j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact h, fun h => h 0⟩ Iff.rfl)

/-- The objects over `J` as those over `([1], J)` over the identity of the interval. -/
def middleOver : NDelta.over.{u} J ⟶ NDelta.over.{u} ((wideShape m).obj J) :=
  lift (SSet.const middle) (𝟙 _) ≫ intervalPair J

/-- The first coordinate of their shapes is `[1]`. -/
theorem middleOver_comp_overProj : middleOver.{u} J ≫ NDelta.overProj _ =
    NDelta.overProj J ≫ middleBase.{u} m := by
  rw [middleOver, Category.assoc, intervalPair_comp_overProj, middleBase, ← Category.assoc,
    lift_whiskerLeft, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id,
    Category.id_comp]

/-- The objects over the identity of the interval are natural in `J`. -/
theorem middleOver_comp_overMap {J' : Fin m → SimplexCategory} (f : J' ⟶ J) :
    middleOver.{u} J' ≫ overMap.{u} ((wideShape m).map f) =
      overMap.{u} f ≫ middleOver.{u} J := by
  rw [middleOver, Category.assoc, intervalPair_comp_overMap, middleOver, ← Category.assoc,
    ← Category.assoc, lift_whiskerLeft, comp_lift, SSet.comp_const, Category.comp_id,
    Category.id_comp]

variable {C D : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {r : D ⟶ NDelta.{u} m} {t : D ⟶ C}

/-- Left Kan extensions on the objects over `([1], J)` are left Kan extensions at every object over
the interval. -/
theorem isColimitOver_intervalPair_iff [SSet.InnerFibration p]
    (N : NDelta.over.{u} ((wideShape m).obj J) ⟶ C) (ζ : interval.{u} _⦋0⦌)
    (b : (Over (DeltaN.of.{u} J))ᵒᵖ) :
    NerveCone.IsColimitOver p (nerveMap (cone (DeltaN.cellular _).op
        (ComposableArrows.mk₀ ((DeltaN.overCons.{u} ((wideShape m).obj J)).obj
          (ζ.obj 0, b)))) ≫ N) ↔
      NerveCone.IsColimitOver p (nerveMap (cone (DeltaN.cellular _).op (ComposableArrows.mk₀ b)) ≫
        lift (SSet.const ζ) (𝟙 _) ≫ intervalPair.{u} J ≫ N) := by
  have : SSet.Quasicategory (NDelta.{u} (m + 1)) :=
    inferInstanceAs (SSet.Quasicategory (nerve _))
  have hc (z) : (DeltaN.cellular.{u} ((wideShape m).obj J)).op
      ((DeltaN.overCons.{u} ((wideShape m).obj J)).obj z) ↔ (DeltaN.cellular.{u} J).op z.2 :=
    (DeltaN.cellular_overCons_iff _ z).trans (and_iff_right fun _ => DeltaN.isCellularMap_one _)
  have h : nerveMap (Prod.sectR (ζ.obj 0) _) ≫
      nerveMap (DeltaN.overCons.{u} ((wideShape m).obj J)) =
        lift (SSet.const ζ) (𝟙 _) ≫ intervalPair.{u} J := by
    obtain ⟨a, rfl⟩ : ∃ a, ComposableArrows.mk₀ a = ζ := ⟨_, ComposableArrows.ext₀ rfl⟩
    rfl
  rw [← KanExtension.isColimitOver_cone_comp_iff _ (DeltaN.bijective_overCons_obj.{u} _),
    funext fun z => propext (hc z)]
  refine (KanExtension.isColimitOver_cone_prod_iff _ _ _ _).trans (iff_of_eq ?_)
  exact congrArg (fun F =>
    NerveCone.IsColimitOver p (nerveMap (cone _ (ComposableArrows.mk₀ b)) ≫ F))
      (congrArg (· ≫ N) h)

variable {J}

/-- **The middle part of a composite algebra is composite.** -/
theorem isComposite_middle (hr : IsDeltaMonoidal m r)
    (hg : ∀ (k : Fin m) (E : SSet.{u}) (s : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal r k s → HasGoodRelativeTensorProducts s)
    (sq : IsPullback t r p (middleBase.{u} m))
    {N : NDelta.over.{u} ((wideShape m).obj J) ⟶ C} (hN : DeltaAlg.IsComposite p _ N)
    {M : NDelta.over.{u} J ⟶ D} (hM : M ≫ t = middleOver.{u} J ≫ N)
    (hMr : M ≫ r = NDelta.overProj.{u} J) : DeltaAlg.IsComposite r J M := by
  have := hN.1.isCoCartesianFibration.1
  refine (isComposite_iff_isColimitOver hr hg).2 ⟨isDeltaAlg_overProj_iff.2 ⟨hMr, fun e he => ?_⟩,
    fun b => ?_⟩
  · refine IsCoCartesianEdge.of_isPullback sq ?_
    refine (congrArg (fun φ => IsCoCartesianEdge p (φ.app _ e)) hM).mpr
      (DeltaAlg.IsComposite.isCoCartesianEdge (e := (middleOver.{u} J).app _ e) hN ?_)
    refine (isInertEdge_intervalPair_iff J _).2 ⟨?_, he⟩
    exact (congrArg (fun x => NDelta.IsInertEdge ((NDelta.overProj.{u} _).app _ x))
      (InfinityCat.const_app_one middle e)).mpr
        (isInertEdge_degenerate 1 ((NDelta.overProj.{u} _).app _ middle))
  · refine NerveCone.IsColimitOver.of_isPullback sq ?_
    have h := (isColimitOver_intervalPair_iff J N middle b).1 (hN.isColimitOver _)
    rw [Category.assoc, hM, middleOver, Category.assoc]
    exact h

/-- The middle parts of a family of algebras. -/
theorem exists_middleAlg (hr : IsDeltaMonoidal m r)
    (hg : ∀ (k : Fin m) (E : SSet.{u}) (s : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal r k s → HasGoodRelativeTensorProducts s)
    (sq : IsPullback t r p (middleBase.{u} m)) (J : Fin m → SimplexCategory) :
    ∃ μ : (predAlg p (DeltaAlg.IsComposite p) ((wideShape m).obj J) : SSet.{u}) ⟶
        (predAlg r (DeltaAlg.IsComposite r) J : SSet.{u}),
      MonoidalClosed.uncurry (μ ≫ (predAlg r _ J).ι) ≫ t =
        middleOver.{u} J ▷ _ ≫ MonoidalClosed.uncurry (predAlg p _ _).ι := by
  let Q := predAlg p (DeltaAlg.IsComposite p) ((wideShape m).obj J)
  have hQ := uncurry_predAlg_comp (𝟙 (Q : SSet.{u}))
  have hQ' := mem_predAlg (𝟙 (Q : SSet.{u}))
  rw [Category.id_comp] at hQ hQ'
  have e : (middleOver.{u} J ▷ (Q : SSet.{u}) ≫ MonoidalClosed.uncurry Q.ι) ≫ p =
      (fst _ _ ≫ NDelta.overProj.{u} J) ≫ middleBase.{u} m := by
    rw [Category.assoc, hQ, whiskerRight_fst_assoc, middleOver_comp_overProj, Category.assoc]
  obtain ⟨g, hg⟩ := Checks.MoritaMapping.exists_hom_predAlg (q := r)
    (P := DeltaAlg.IsComposite r) (sq.lift _ _ e)
    (sq.lift_snd _ _ e) fun x => isComposite_middle hr hg sq (hQ' x) (by
      rw [Category.assoc, sq.lift_fst, lift_whiskerRight_assoc, Category.id_comp, ← Category.assoc,
        comp_lift, Category.comp_id, SSet.comp_const]) (by
      rw [Category.assoc, sq.lift_snd, lift_fst_assoc, Category.id_comp])
  exact ⟨g, by rw [hg, sq.lift_fst]⟩

/-- Families of restricted algebras. -/
theorem uncurry_restrAlg {n : ℕ} {E : SSet.{u}} {q : E ⟶ NDelta.{u} n}
    {P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ E) → Prop} (h : PredStable q P)
    {I I' : Fin n → SimplexCategory} (f : I' ⟶ I) :
    MonoidalClosed.uncurry (restrAlg h f ≫ (predAlg q P I').ι) =
      overMap.{u} f ▷ _ ≫ MonoidalClosed.uncurry (predAlg q P I).ι := by
  have h₁ : restrAlg h f ≫ (predAlg q P I').ι = (predAlg q P I).ι ≫
      (MonoidalClosed.pre (overMap.{u} f)).app E :=
    SSet.Subcomplex.lift_ι _ (range_restrAlg_le h f)
  rw [h₁, ← MonoidalClosed.uncurry_pre_app]

/-- **The middle part of a composite algebra**, naturally in the shape. -/
theorem exists_middleMap (hr : IsDeltaMonoidal m r)
    (hg : ∀ (k : Fin m) (E : SSet.{u}) (s : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal r k s → HasGoodRelativeTensorProducts s)
    (sq : IsPullback t r p (middleBase.{u} m)) (h : PredStable p (DeltaAlg.IsComposite p))
    (h' : PredStable r (DeltaAlg.IsComposite r)) :
    ∃ μ : (wideShape m).op ⋙ restrAlgFunctor h ⟶ restrAlgFunctor h', ∀ J,
      MonoidalClosed.uncurry (μ.app J ≫ (predAlg r _ J.unop).ι) ≫ t =
        middleOver.{u} J.unop ▷ _ ≫ MonoidalClosed.uncurry (predAlg p _ _).ι := by
  choose μ hμ using exists_middleAlg hr hg sq
  have key {J J' : Fin m → SimplexCategory} (f : J' ⟶ J) :
      restrAlg h ((wideShape m).map f) ≫ μ J' = μ J ≫ restrAlg h' f := by
    refine (cancel_mono (predAlg r _ J').ι).1 (MonoidalClosed.uncurry_injective (sq.hom_ext ?_ ?_))
    · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, Category.assoc, hμ,
        whisker_exchange_assoc, ← MonoidalClosed.uncurry_natural_left, uncurry_restrAlg,
        ← comp_whiskerRight_assoc, middleOver_comp_overMap, Category.assoc (μ J),
        MonoidalClosed.uncurry_natural_left (μ J), uncurry_restrAlg, whisker_exchange_assoc,
        ← MonoidalClosed.uncurry_natural_left, Category.assoc, hμ, comp_whiskerRight_assoc]
    · rw [uncurry_predAlg_comp, uncurry_predAlg_comp]
  exact ⟨⟨fun J => μ J.unop, fun J J' f => key f.unop⟩, fun J => hμ J.unop⟩

end Supplements

end
