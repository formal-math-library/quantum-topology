import Canon.Lemmas.InfinityCat.CoCartesianInitialExtension
import Canon.Lemmas.InfinityCat.ComparisonMap
import Canon.Lemmas.InfinityCat.FamiliesFromInitial
import Canon.Lemmas.InfinityCat.KanExtension.Decompose
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.MiddleParts
import Canon.Lemmas.PointedMorita.Proofs.CompositeExtension
import Canon.Bridge.Proofs.InfinityCat.Powers.Fibrations

/-!
# Algebras with trivial ends

An algebra `X` of the shape `J` is the middle part of an algebra of the shape `([1], J)` whose two
ends are trivial. Its values are the pushforwards of those of `X` along the maps to the interval.
This is natural in the shape.

## Main definitions and results

* `Supplements.IsPushed`: families of pushforwards along the maps to the interval.
* `Supplements.IsPushed.isComposite`: composite algebras go to composite ones.
* `Supplements.IsPushed.exists_map`: the map of families of algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat Checks.MoritaMapping
open InfinityCat.KanExtension (cone)

noncomputable section

namespace Supplements

variable {m : ℕ} {C D : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {r : D ⟶ NDelta.{u} m} {t : D ⟶ C}

/-- Colimit cones over an inner fibration are kept by pushforward. -/
theorem isColimitOver_of_transformation {K B : Type u} [Category.{0} K] [Category.{0} B]
    {X A : SSet.{u}} {q : X ⟶ nerve B} (hq : InnerFibration q) (Φ : A ⊗ Δ[1] ⟶ X)
    (hΦ : ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ Φ)))
    {a : nerve (Join K (Fin 1)) ⟶ A} (h : NerveCone.IsColimitOver q (a ≫ ι₀ ≫ Φ)) :
    NerveCone.IsColimitOver q (a ≫ ι₁ ≫ Φ) :=
  have := hq
  NerveCone.IsColimitOver.comp_transformation Φ hΦ h

/-- The identity of the interval is initial among the objects over the interval, with the arrows
reversed. -/
def isInitialMiddle : IsInitial (op (Over.mk (𝟙 (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)))) :=
  initialOpOfTerminal Over.mkIdTerminal

/-- A family of objects of `C` that starts with `t` at the identity of the interval and is moved by
pushforward along the maps to the interval. -/
structure IsPushed (p : C ⟶ NDelta.{u} (m + 1)) (r : D ⟶ NDelta.{u} m) (t : D ⟶ C)
    (W : interval.{u} ⊗ D ⟶ C) : Prop where
  comp : W ≫ p = interval.{u} ◁ r ≫ intervalBase.{u} m
  start : lift (SSet.const middle) (𝟙 D) ≫ W = t
  coCartesian (e : interval.{u} _⦋1⦌) (d : D _⦋0⦌) : IsCoCartesianEdge p (W.app _ (e, D.σ 0 d))

/-- Such a family exists. -/
theorem exists_isPushed (hp : IsCoCartesianFibration p) (ht : t ≫ p = r ≫ middleBase.{u} m) :
    ∃ W, IsPushed p r t W := by
  let O : D.Subcomplex := ⊥
  have hO {Z : SSet.{u}} (a b : interval.{u} ⊗ (O : SSet.{u}) ⟶ Z) : a = b := by
    ext _ ⟨_, _, h⟩
    exact h.elim
  have h : lift (SSet.const middle) (𝟙 D) ≫ interval.{u} ◁ r ≫ intervalBase.{u} m =
      r ≫ middleBase.{u} m := by
    rw [← Category.assoc, lift_whiskerLeft, Category.id_comp, middleBase, ← Category.assoc,
      comp_lift, SSet.comp_const, Category.comp_id]
  obtain ⟨w, hw, -, hm, hc⟩ := hp.exists_family_extension (q := p) isInitialMiddle.{u}
    O.ι (interval.{u} ◁ r ≫ intervalBase.{u} m) (snd _ _ ≫ Subcomplex.isInitialBot.to C) t
    (hO _ _) (ht.trans h.symm) (Subcomplex.isInitialBot.hom_ext _ _) fun _ k => k.2.elim
  exact ⟨w, hw, hm, hc⟩

namespace IsPushed

variable {W : interval.{u} ⊗ D ⟶ C} (hW : IsPushed p r t W)
include hW

/-- The family moves its start along every map to the interval. -/
theorem exists_homotopy (f : interval.{u} _⦋0⦌) : ∃ G : D ⊗ Δ[1] ⟶ C, ι₀ ≫ G = t ∧
    ι₁ ≫ G = lift (SSet.const f) (𝟙 D) ≫ W ∧ ∀ d : D _⦋0⦌, IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ G)) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective f
  let e : SSet.Edge middle.{u} (nerveEquiv.symm a) := nerve.edgeMk (isInitialMiddle.to a)
  refine ⟨lift (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (fst _ _) ≫ W, ?_, ?_, fun d => ?_⟩
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ W) ((comp_lift _ _ _).trans
      (congrArg₂ lift (ι₀_snd_edge e D) (ι₀_fst D))))).trans hW.start
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ W) ((comp_lift _ _ _).trans
      (congrArg₂ lift (ι₁_snd_edge e D) (ι₁_fst D))))
  · rw [component_eq_app_σ]
    refine (congrArg (fun x => IsCoCartesianEdge p (W.app _ (x, D.σ 0 d))) ?_).mp
      (hW.coCartesian e.edge d)
    exact (SSet.yonedaEquiv.apply_symm_apply e.edge).symm

/-- The values at an edge are coCartesian if that of `t` is. -/
theorem isCoCartesianEdge (hp : InnerFibration p) (f : interval.{u} _⦋0⦌) {d : D _⦋1⦌}
    (hd : IsCoCartesianEdge p (t.app _ d)) :
    IsCoCartesianEdge p ((lift (SSet.const f) (𝟙 D) ≫ W).app _ d) := by
  obtain ⟨G, h₀, h₁, hG⟩ := hW.exists_homotopy f
  rw [← h₁]
  exact isCoCartesianEdge_app_of_homotopy hp G hG d (h₀ ▸ hd)

variable {J : Fin m → SimplexCategory} {X : NDelta.over.{u} J ⟶ D}
  {N : NDelta.over.{u} ((wideShape m).obj J) ⟶ C}

/-- The algebra with middle part `X` lies over the base. -/
theorem comp_overProj (hX : X ≫ r = NDelta.overProj.{u} _)
    (hN : intervalPair.{u} J ≫ N = interval.{u} ◁ X ≫ W) : N ≫ p = NDelta.overProj.{u} _ := by
  rw [← cancel_epi (intervalPair.{u} J), intervalPair_comp_overProj, ← hX, reassoc_of% hN, hW.comp,
    MonoidalCategory.whiskerLeft_comp_assoc]

omit hW in
/-- Its part over a map to the interval. -/
theorem const_comp (hN : intervalPair.{u} J ≫ N = interval.{u} ◁ X ≫ W) (f : interval.{u} _⦋0⦌) :
    lift (SSet.const f) (𝟙 _) ≫ intervalPair.{u} J ≫ N = X ≫ lift (SSet.const f) (𝟙 D) ≫ W := by
  rw [hN, ← Category.assoc, lift_whiskerLeft, Category.id_comp, ← Category.assoc, comp_lift,
    SSet.comp_const, Category.comp_id]

/-- Its middle part is `X`. -/
theorem middleOver_comp (hN : intervalPair.{u} J ≫ N = interval.{u} ◁ X ≫ W) :
    middleOver.{u} J ≫ N = X ≫ t := by
  rw [middleOver, Category.assoc, const_comp hN, hW.start]

/-- Algebras go to algebras. -/
theorem isDeltaAlg (hp : IsCoCartesianFibration p) (sq : IsPullback t r p (middleBase.{u} m))
    (hX : IsDeltaAlg (NDelta.overProj.{u} _) r X)
    (hN : intervalPair.{u} J ≫ N = interval.{u} ◁ X ≫ W) :
    IsDeltaAlg (NDelta.overProj.{u} _) p N := by
  refine isDeltaAlg_overProj_iff.2 ⟨hW.comp_overProj hX.1 hN, fun e => ?_⟩
  obtain ⟨x, rfl⟩ :=
    (isIso_iff_bijective ((intervalPair.{u} J).app (op ⦋1⦌))).1 inferInstance |>.2 e
  rw [isInertEdge_intervalPair_iff]
  intro hx
  have hval : N.app (op ⦋1⦌) ((intervalPair.{u} J).app _ x) = (interval.{u} ◁ X ≫ W).app _ x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hN (op ⦋1⦌)) x
  rw [hval]
  refine isCoCartesianEdge_app_of_edges hp.1 (interval.{u} ◁ X ≫ W) x.1 x.2 ?_ ?_
  · refine (congrArg (fun d => IsCoCartesianEdge p (W.app _ (x.1, d))) ?_).mp
      (hW.coCartesian x.1 (X.app _ ((NDelta.over.{u} J).δ 1 x.2)))
    exact (σ_naturality_apply X 0 _).symm
  · refine (congrArg (IsCoCartesianEdge p) ?_).mp
      (hW.isCoCartesianEdge hp.1 (interval.{u}.δ 0 x.1) (d := X.app _ x.2)
        (IsCoCartesianEdge.app_of_isPullback sq hp ((isDeltaAlg_overProj_iff.1 hX).2 _ hx.2)))
    exact congrArg (fun d : interval.{u} _⦋1⦌ => W.app _ (d, X.app _ x.2))
      (InfinityCat.const_app_one (interval.{u}.δ 0 x.1) (X.app _ x.2))

/-- **Composite algebras go to composite algebras.** -/
theorem isComposite (hp : IsDeltaMonoidal (m + 1) p)
    (hg : ∀ (k : Fin (m + 1)) (E : SSet.{u}) (s : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k s → HasGoodRelativeTensorProducts s) (hr : IsDeltaMonoidal m r)
    (hgr : ∀ (k : Fin m) (E : SSet.{u}) (s : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal r k s → HasGoodRelativeTensorProducts s)
    (sq : IsPullback t r p (middleBase.{u} m)) (hX : DeltaAlg.IsComposite r J X)
    (hN : intervalPair.{u} J ≫ N = interval.{u} ◁ X ≫ W) : DeltaAlg.IsComposite p _ N := by
  have := hp.isCoCartesianFibration.1
  have := hr.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} (m + 1)) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  have hNa := hW.isDeltaAlg hp.isCoCartesianFibration sq hX.2.2.1 hN
  obtain ⟨N', hN', hc⟩ := DeltaAlg.exists_isComposite hp hg _
    (Checks.OperadicExtension.isDeltaAlg_cellular hNa)
  let M' := sq.lift (middleOver.{u} J ≫ N') (NDelta.overProj.{u} J) (by
    rw [Category.assoc, hc.2.2.1.1, middleOver_comp_overProj])
  have hM't : M' ≫ t = middleOver.{u} J ≫ N' := sq.lift_fst _ _ _
  have hM'r : M' ≫ r = NDelta.overProj.{u} J := sq.lift_snd _ _ _
  have hM' := isComposite_middle hr hgr sq hc hM't hM'r
  -- the cellular objects over the middle
  let F : (Over (DeltaN.of.{u} J))ᵒᵖ ⥤ (Over (DeltaN.of.{u} ((wideShape m).obj J)))ᵒᵖ :=
    Prod.sectR (middle.{u}.obj 0) _ ⋙ DeltaN.overCons.{u} ((wideShape m).obj J)
  let G : (DeltaN.cellular.{u} J).FullSubcategory ⥤
      (DeltaN.cellular.{u} ((wideShape m).obj J)).FullSubcategory :=
    ObjectProperty.lift _ ((DeltaN.cellular.{u} J).ι ⋙ F.unop) fun z =>
      (DeltaN.cellular_overCons_iff ((wideShape m).obj J) (middle.{u}.obj 0, op z.obj)).2
        ⟨fun _ => DeltaN.isCellularMap_one _, z.property⟩
  have hG : nerveMap (DeltaN.cellular.{u} J).ι.op ≫ middleOver.{u} J =
      nerveMap G.op ≫ nerveMap (DeltaN.cellular.{u} ((wideShape m).obj J)).ι.op := rfl
  have hcell : nerveMap (DeltaN.cellular.{u} J).ι.op ≫ M' =
      nerveMap (DeltaN.cellular.{u} J).ι.op ≫ X := sq.hom_ext (by
    rw [Category.assoc, Category.assoc, hM't, ← hW.middleOver_comp hN, reassoc_of% hG, hN',
      reassoc_of% hG]) (by rw [Category.assoc, Category.assoc, hM'r, hX.2.2.1.1])
  obtain ⟨H, hH₀, hH₁, -, hHi⟩ := areNaturallyEquivalentOver_iff.1
    (hM'.areNaturallyEquivalentOver hX (hcell ▸ .refl _ _))
  refine (isComposite_iff_isColimitOver hp hg).2 ⟨hNa, fun b => ?_⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := (DeltaN.bijective_overCons_obj.{u} ((wideShape m).obj J)).2 b
  have h₁ := (isColimitOver_intervalPair_iff J N' middle b).1 (hc.isColimitOver _)
  have h₂ : NerveCone.IsColimitOver p
      ((nerveMap (cone (DeltaN.cellular J).op (ComposableArrows.mk₀ b)) ≫ X) ≫ t) := by
    have h := isColimitOver_of_transformation hp.isCoCartesianFibration.1 (H ≫ t)
      (a := nerveMap (cone (DeltaN.cellular J).op (ComposableArrows.mk₀ b))) (fun k => ?_) ?_
    · rwa [reassoc_of% hH₁, ← Category.assoc] at h
    · rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact isCoCartesianEdge_of_isInvertibleEdge hp.isCoCartesianFibration.1
        ((Edge.mk' _).map t) ((isInvertibleEdge_iff_edge _).1 ((hHi k).map t))
    · rw [reassoc_of% hH₀, hM't, middleOver, Category.assoc]
      exact h₁
  obtain ⟨K, hK₀, hK₁, hK⟩ := hW.exists_homotopy (ComposableArrows.mk₀ a)
  rw [← hK₀] at h₂
  have h₃ := isColimitOver_of_transformation hp.isCoCartesianFibration.1 K hK h₂
  refine (isColimitOver_intervalPair_iff J N (ComposableArrows.mk₀ a) b).2 ?_
  rw [hK₁] at h₃
  exact (congrArg (NerveCone.IsColimitOver p) ((Category.assoc _ _ _).trans
    (congrArg (nerveMap (cone (DeltaN.cellular J).op (ComposableArrows.mk₀ b)) ≫ ·)
      (const_comp hN (ComposableArrows.mk₀ a)).symm))).mp h₃

/-- **Algebras with trivial ends**, naturally in the shape. -/
theorem exists_map (hp : IsDeltaMonoidal (m + 1) p)
    (hg : ∀ (k : Fin (m + 1)) (E : SSet.{u}) (s : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k s → HasGoodRelativeTensorProducts s) (hr : IsDeltaMonoidal m r)
    (hgr : ∀ (k : Fin m) (E : SSet.{u}) (s : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal r k s → HasGoodRelativeTensorProducts s)
    (sq : IsPullback t r p (middleBase.{u} m)) (h : PredStable p (DeltaAlg.IsComposite p))
    (h' : PredStable r (DeltaAlg.IsComposite r)) :
    ∃ τ : ∀ J, (predAlg r (DeltaAlg.IsComposite r) J : SSet.{u}) ⟶
        (predAlg p (DeltaAlg.IsComposite p) ((wideShape m).obj J) : SSet.{u}),
      (∀ J, intervalPair.{u} J ▷ _ ≫ MonoidalClosed.uncurry (τ J ≫ (predAlg p _ _).ι) =
        (α_ _ _ _).hom ≫ interval.{u} ◁ MonoidalClosed.uncurry (predAlg r _ J).ι ≫ W) ∧
      ∀ {J J' : Fin m → SimplexCategory} (f : J' ⟶ J),
        restrAlg h' f ≫ τ J' = τ J ≫ restrAlg h ((wideShape m).map f) := by
  have key (J : Fin m → SimplexCategory) : ∃ τ : (predAlg r (DeltaAlg.IsComposite r) J : SSet.{u}) ⟶
      (predAlg p (DeltaAlg.IsComposite p) ((wideShape m).obj J) : SSet.{u}),
        intervalPair.{u} J ▷ _ ≫ MonoidalClosed.uncurry (τ ≫ (predAlg p _ _).ι) =
          (α_ _ _ _).hom ≫ interval.{u} ◁ MonoidalClosed.uncurry (predAlg r _ J).ι ≫ W := by
    let Q := predAlg r (DeltaAlg.IsComposite r) J
    have hQ := uncurry_predAlg_comp (𝟙 (Q : SSet.{u}))
    have hQ' := mem_predAlg (𝟙 (Q : SSet.{u}))
    rw [Category.id_comp] at hQ hQ'
    let G : NDelta.over.{u} ((wideShape m).obj J) ⊗ (Q : SSet.{u}) ⟶ C :=
      inv (intervalPair.{u} J) ▷ _ ≫ (α_ _ _ _).hom ≫ interval.{u} ◁ MonoidalClosed.uncurry Q.ι ≫ W
    have hG : intervalPair.{u} J ▷ _ ≫ G =
        (α_ _ _ _).hom ≫ interval.{u} ◁ MonoidalClosed.uncurry Q.ι ≫ W := by
      rw [← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp]
    have hv (x : (Q : SSet.{u}) _⦋0⦌) : intervalPair.{u} J ≫ lift (𝟙 _) (SSet.const x) ≫ G =
        interval.{u} ◁ (lift (𝟙 _) (SSet.const x) ≫ MonoidalClosed.uncurry Q.ι) ≫ W := by
      have e : intervalPair.{u} J ≫ lift (𝟙 _) (SSet.const x) =
          lift (𝟙 _) (SSet.const x) ≫ intervalPair.{u} J ▷ (Q : SSet.{u}) := by
        rw [comp_lift, Category.comp_id, SSet.comp_const, lift_whiskerRight, Category.id_comp]
      have e' : lift (𝟙 _) (SSet.const x) ≫ (α_ interval.{u} (NDelta.over.{u} J) Q).hom =
          interval.{u} ◁ lift (𝟙 _) (SSet.const x) := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_
          (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [SSet.comp_const]
      rw [reassoc_of% e, hG, reassoc_of% e', MonoidalCategory.whiskerLeft_comp_assoc]
    obtain ⟨g, hg'⟩ := Checks.MoritaMapping.exists_hom_predAlg (q := p)
      (P := DeltaAlg.IsComposite p) G (by
        rw [← cancel_epi (intervalPair.{u} J ▷ (Q : SSet.{u})), reassoc_of% hG, hW.comp,
          ← MonoidalCategory.whiskerLeft_comp_assoc, hQ, whiskerRight_fst_assoc,
          intervalPair_comp_overProj, MonoidalCategory.whiskerLeft_comp_assoc,
          ← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ interval.{u} ◁ NDelta.overProj.{u} J ≫ intervalBase.{u} m) ?_
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp)
      fun x => hW.isComposite hp hg hr hgr sq (hQ' x) (hv x)
    exact ⟨g, by rw [hg', hG]⟩
  choose τ hτ using key
  refine ⟨τ, hτ, fun {J J'} f => ?_⟩
  refine (cancel_mono (predAlg p _ _).ι).1 (MonoidalClosed.uncurry_injective
    ((cancel_epi (intervalPair.{u} J' ▷ _)).1 ?_))
  rw [Category.assoc, MonoidalClosed.uncurry_natural_left, ← whisker_exchange_assoc, hτ,
    Category.assoc, MonoidalClosed.uncurry_natural_left (τ J), uncurry_restrAlg,
    whisker_exchange_assoc, ← MonoidalClosed.uncurry_natural_left, ← comp_whiskerRight_assoc,
    intervalPair_comp_overMap, comp_whiskerRight_assoc, hτ, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← uncurry_restrAlg h' f,
    MonoidalClosed.uncurry_natural_left, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_naturality_right_assoc]

end IsPushed

end Supplements

end
