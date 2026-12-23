/-
Small colimits of cocontinuous module functors are computed pointwise.
-/
import Canon.Published5.CocontinuousModuleFunctor.Category

/-!
# Colimits of cocontinuous module functors

Let `M` and `N` be bimodule categories in the presentable setting with the same tensor category
`C` acting on the left.

* `Published5.CocontinuousModuleFunctor.nonempty_isColimit_of_pointwise`: a cocone in `Fun_C(M, N)`
  is a colimit cocone when its components at every object of `M` are.
* `Published5.CocontinuousModuleFunctor.exists_pointwise_cocone`: every small diagram in
  `Fun_C(M, N)` has such a cocone.
* `Published5.CocontinuousModuleFunctor.isCocontinuousLinear_evaluation`: evaluation at an object
  of `M` is linear and preserves small colimits.
* `Published5.CocontinuousModuleFunctor.isCocontinuousLinear_of_evaluation`: a functor to
  `Fun_C(M, N)` is linear and preserves small colimits when its composites with the evaluation
  functors do.
-/

namespace Published5

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

universe v w u

variable {k : Type u} [Field k] {C D E : TensCat k}

namespace CocontinuousModuleFunctor

variable {M : BimodCatB C D} {N : BimodCatB C E}

/-- The functors of a diagram in `Fun_C(M, N)` are module functors. -/
instance leftLinear_comp_forget_obj {J : Type w} [Category.{v} J]
    (K : J ⥤ CocontinuousModuleFunctor M N) (j : J) :
    ((K ⋙ forget M N).obj j).LeftLinear C.carrier :=
  (K.obj j).leftLinear

/-- The point of a cocone in `Fun_C(M, N)` is a module functor. -/
instance leftLinear_forget_mapCocone {J : Type w} [Category.{v} J]
    {K : J ⥤ CocontinuousModuleFunctor M N} (t : Cocone K) :
    ((forget M N).mapCocone t).pt.LeftLinear C.carrier :=
  t.pt.leftLinear

/-- A cocone in `Fun_C(M, N)` is a colimit cocone when its components at every object of `M`
are. -/
theorem nonempty_isColimit_of_pointwise {J : Type w} [Category.{v} J]
    {K : J ⥤ CocontinuousModuleFunctor M N} (t : Cocone K)
    (ht : ∀ m : M.carrier,
      IsColimit (((evaluation M.carrier N.carrier).obj m).mapCocone ((forget M N).mapCocone t))) :
    Nonempty (IsColimit t) := by
  have ht' : IsColimit ((forget M N).mapCocone t) := evaluationJointlyReflectsColimits _ ht
  have h (s : Cocone K) : ∃ d : t.pt ⟶ s.pt, (∀ j, t.ι.app j ≫ d = s.ι.app j) ∧
      ∀ d' : t.pt ⟶ s.pt, (∀ j, t.ι.app j ≫ d' = s.ι.app j) → d' = d := by
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : t.pt.functor ⟶ s.pt.functor,
        (∀ j, natTrans (t.ι.app j) ≫ δ = natTrans (s.ι.app j)) ∧
          ∀ δ' : t.pt.functor ⟶ s.pt.functor,
            (∀ j, natTrans (t.ι.app j) ≫ δ' = natTrans (s.ι.app j)) → δ' = δ :=
      ⟨ht'.desc ((forget M N).mapCocone s), ht'.fac ((forget M N).mapCocone s),
        ht'.uniq ((forget M N).mapCocone s)⟩
    have hmod : δ.IsLeftModuleTransformation C.carrier := by
      refine isLeftModuleTransformation_of_isColimit (t := (forget M N).mapCocone t) ht
        (fun j => isLeftModuleTransformation (t.ι.app j)) (G := s.pt.functor) δ fun j => ?_
      have hj := isLeftModuleTransformation (s.ι.app j)
      rwa [← hδ j] at hj
    refine ⟨homMk δ hmod, fun j => natTrans_injective ?_, fun d' hd' => natTrans_injective ?_⟩
    · rw [natTrans_comp, natTrans_homMk]
      exact hδ j
    · rw [natTrans_homMk]
      exact hδ' _ fun j => by rw [← natTrans_comp, hd']
  choose d hd hd' using h
  exact ⟨{ desc := d, fac := hd, uniq := hd' }⟩

/-- Every small diagram in `Fun_C(M, N)` has a cocone whose components at every object of `M` form
a colimit cocone. -/
theorem exists_pointwise_cocone {J : Type u} [SmallCategory J]
    (K : J ⥤ CocontinuousModuleFunctor M N) :
    ∃ t : Cocone K, ∀ m : M.carrier, Nonempty (IsColimit
      (((evaluation M.carrier N.carrier).obj m).mapCocone ((forget M N).mapCocone t))) := by
  obtain ⟨κ, _, _⟩ := N.isLocallyPresentable.exists_cardinal
  have : HasColimitsOfSize.{u, u} N.carrier := inferInstance
  have (c : C.carrier) : PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft N.carrier c) :=
    have := (N.leftAction_bilinear.1 c).2.2
    inferInstance
  have hpt (m : M.carrier) : IsColimit (((evaluation M.carrier N.carrier).obj m).mapCocone
      (colimit.cocone (K ⋙ forget M N))) :=
    isColimitOfPreserves _ (colimit.isColimit _)
  obtain ⟨hQ, hι⟩ := exists_leftLinear_of_isColimit (C := C.carrier) (K := K ⋙ forget M N) hpt
    fun f => isLeftModuleTransformation (K.map f)
  let Q : CocontinuousModuleFunctor M N := @mk k _ C D E M N (colimit (K ⋙ forget M N)) hQ
    (isCocontinuousLinear_colimit _ fun j => (K.obj j).isCocontinuousLinear)
  obtain ⟨l, hl⟩ : ∃ l : ∀ j, K.obj j ⟶ Q, ∀ j, natTrans (l j) = colimit.ι (K ⋙ forget M N) j :=
    ⟨fun j => homMk _ (hι j), fun j => natTrans_homMk _ _⟩
  have hl' {i j : J} (f : i ⟶ j) : K.map f ≫ l j = l i := natTrans_injective <| by
    rw [natTrans_comp, hl, hl]
    exact colimit.w (K ⋙ forget M N) f
  refine ⟨{ pt := Q, ι := { app := l, naturality := fun i j f => by simpa using hl' f } },
    fun m => ⟨IsColimit.ofIsoColimit (hpt m) (Cocone.ext (Iso.refl _) fun j => ?_)⟩⟩
  exact (Category.comp_id _).trans (NatTrans.congr_app (hl j) m).symm

variable (M N) in
/-- Evaluation at an object of `M` is a linear functor from `Fun_C(M, N)` to `N` that preserves
small colimits. -/
theorem isCocontinuousLinear_evaluation (m : M.carrier) :
    IsCocontinuousLinear k (forget M N ⋙ (evaluation M.carrier N.carrier).obj m) := by
  refine ⟨⟨fun {F G η θ} => NatTrans.congr_app (natTrans_add η θ) m⟩,
    ⟨fun {F G} η r => NatTrans.congr_app (natTrans_smul r η) m⟩,
    ⟨fun {J _} => ⟨fun {K} => ?_⟩⟩⟩
  obtain ⟨t, ht⟩ := exists_pointwise_cocone K
  obtain ⟨ht'⟩ := nonempty_isColimit_of_pointwise t fun m => (ht m).some
  exact preservesColimit_of_preserves_colimit_cocone ht' (ht m).some

/-- A functor to `Fun_C(M, N)` is linear and preserves small colimits when its composites with the
evaluations at the objects of `M` do. -/
theorem isCocontinuousLinear_of_evaluation {X : Type (u + 1)} [Category.{u} X] [Preadditive X]
    [Linear k X] (Φ : X ⥤ CocontinuousModuleFunctor M N)
    (h : ∀ m, IsCocontinuousLinear k
      (Φ ⋙ forget M N ⋙ (evaluation M.carrier N.carrier).obj m)) :
    IsCocontinuousLinear k Φ := by
  refine ⟨⟨fun {x y f g} => ?_⟩, ⟨fun {x y} f r => ?_⟩,
    ⟨fun {J _} => ⟨fun {K} => ⟨fun {t} ht => ?_⟩⟩⟩⟩
  · ext m
    have := (h m).1
    rw [natTrans_add]
    exact (Φ ⋙ forget M N ⋙ (evaluation M.carrier N.carrier).obj m).map_add
  · ext m
    have := (h m).2.1
    rw [natTrans_smul]
    exact (Φ ⋙ forget M N ⋙ (evaluation M.carrier N.carrier).obj m).map_smul r f
  · refine nonempty_isColimit_of_pointwise (Φ.mapCocone t) fun m => ?_
    have := (h m).2.2
    exact isColimitOfPreserves (Φ ⋙ forget M N ⋙ (evaluation M.carrier N.carrier).obj m) ht

end CocontinuousModuleFunctor

end Published5
