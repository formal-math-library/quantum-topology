import Canon.InfinityCat.RegularBimodule
import Canon.Models.FoundationalLemmas.FamilyPushforward
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.NerveMapping
import Canon.Lemmas.InfinityCat.SelfTensored
import Canon.InfinityCat.Models.TypeProductsMonoidal

/-!
# Left modules of pairs and a marked entry

In sets with the cartesian product a functor to the finite families, with a natural pointed map
to the cells of the intervals with the marked vertex added, is pushed forward to a section of
`LC^⊗`: its value at an interval is the coCartesian edge that leaves out the marked entry.  It is
a left module as soon as the functor is bijective over inclusions of intervals at the kept
points, and at all points if the last vertex is kept.

## Main results

* `FoundationalLemmas.prodTypes`, `FoundationalLemmas.withoutMarked`: sets with the cartesian
  product over the intervals, and the map of cells that leaves out the marked vertex.
* `FoundationalLemmas.RegularBimodule.exists_pairsModule`: the left module.
* `FoundationalLemmas.RegularBimodule.pushFamily_map_apply`: the maps of a pushforward.
-/

namespace FoundationalLemmas.RegularBimodule

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

/-- An index that goes to a kept index is itself kept, over the same point. -/
theorem exists_kept {J : Type*} [Category J] {A : J ⥤ TypeProd} {G : J ⥤ FinPtd.{1}}
    (π : A ⋙ TypeProd.index ⟶ G) {x y : J} (f : x ⟶ y) {i : Fin (A.obj x).card}
    {i' : Fin (A.obj y).card} {k : Fin (G.obj y).card} (hi : (A.map f).index i = some i')
    (hi' : π.app y i' = some k) : ∃ l, π.app x i = some l ∧ G.map f l = some k :=
  Option.bind_eq_some_iff.1 ((congrFun (π.naturality f) i).symm.trans
    ((congrArg (fun o => Option.bind o (π.app y)) hi).trans hi'))

/-- The maps of a pushforward apply those of the functor to the grouped values. -/
theorem pushFamily_map_apply {J : Type*} [Category J] (A : J ⥤ TypeProd) {G : J ⥤ FinPtd.{1}}
    (π : A ⋙ TypeProd.index ⟶ G) {x y : J} (f : x ⟶ y) (k : Fin (G.obj y).card)
    (v : ∀ l, ((pushFamily A π).map f).index l = some k →
      ∀ i, π.app x i = some l → (A.obj x).mem i) :
    ((pushFamily A π).map f).map k v = fun i' hi' => (A.map f).map i' fun i hi =>
      v (exists_kept π f hi hi').choose
        ((congrFun (index_pushFamily_map A π f) _).trans (exists_kept π f hi hi').choose_spec.2) i
        (exists_kept π f hi hi').choose_spec.1 := by
  obtain ⟨u, rfl⟩ := (bijective_regroup ((toPushFamily A π).app x) ((pushFamily A π).map f) k).2 v
  exact (TypeProd.map_eq_of_eq ((toPushFamily A π).naturality f).symm k u).trans rfl

end FoundationalLemmas.RegularBimodule

namespace FoundationalLemmas

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

/-- Sets with the cartesian product, over the intervals. -/
noncomputable abbrev prodTypes :
    pullback TypeProd.proj (NDelta.cut.{1} 1) ⟶ NDelta.{1} 1 :=
  pullback.snd TypeProd.proj (NDelta.cut.{1} 1)

/-- Sets with the cartesian product form a monoidal infinity-category over the intervals. -/
theorem isDeltaMonoidal_prodTypes : IsDeltaMonoidal 1 prodTypes :=
  isDeltaMonoidal_of_isPullback_cut (IsPullback.of_hasPullback _ _)
    TypeProd.isSymmetricMonoidal_proj

/-- Leaving out the marked vertex, on the pointed sets of cells. -/
noncomputable abbrev withoutMarked :
    DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1 ⟶ DeltaN.cut.{1} 1 :=
  Functor.whiskerRight (NatTrans.op DeltaN.skipMarked.{1} : DeltaN.addMarked.op ⟶ 𝟭 _)
    (DeltaN.cut 1)

namespace RegularBimodule

attribute [local instance] isDeltaMonoidal_prodTypes

variable (A : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd)
  (π : A ⋙ TypeProd.index ⟶ DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1)

/-- A functor with a natural map to the cells with the marked one gives a left module, whose
families with and without the marked entry are the pushforwards. -/
theorem exists_pairsModule
    (hinert : ∀ {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y),
      NDelta.IsInertEdge (ComposableArrows.mk₁ f) → ∀ j,
        (π ≫ withoutMarked).app y j ≠ none → Function.Bijective ((A.map f).map j))
    (hlast : ∀ {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y),
      NDelta.IsLastVertexEdge (ComposableArrows.mk₁ f) → ∀ j,
        π.app y j ≠ none → Function.Bijective ((A.map f).map j)) :
    ∃ S : NDelta.{1} 1 ⟶
        (selfTensored prodTypes : SSet.{1}),
      IsLeftModuleObject prodTypes
          (S ≫ selfTensored.toOperad _) S ∧
        (S ≫ selfTensored.toOperad _) ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) =
          nerveMap (pushFamily A (π ≫ withoutMarked)) ∧
        (S ≫ selfTensored.source _) ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) =
          nerveMap (pushFamily A π) := by
  have sq := IsPullback.of_hasPullback TypeProd.proj (NDelta.cut.{1} 1)
  let θ := pushFamilyMore A π withoutMarked
  let σ : DeltaN.addMarked.{1}.op ⟶ 𝟭 _ := NatTrans.op DeltaN.skipMarked.{1}
  have hθ : nerveHomotopy θ ≫ TypeProd.proj = nerveHomotopy σ ≫ NDelta.cut.{1} 1 := by
    refine (nerveHomotopy_comp_nerveMap_eq_whiskerRight θ TypeProd.index).trans
      (Eq.trans ?_ (nerveHomotopy_comp_nerveMap_eq_whiskerRight σ (DeltaN.cut 1)).symm)
    exact nerveHomotopy_congr (pushFamily_comp_index _ _) (pushFamily_comp_index _ _)
      fun x => heq_of_eq (index_pushFamilyMore_app _ _ _ x)
  let h := sq.lift (nerveHomotopy θ) (nerveHomotopy σ) hθ
  have hfst : h ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) = nerveHomotopy θ :=
    sq.lift_fst _ _ _
  have hsnd : h ≫ pullback.snd TypeProd.proj (NDelta.cut.{1} 1) = nerveHomotopy σ :=
    sq.lift_snd _ _ _
  let k : NDelta.{1} 1 ⟶ (ihom (Δ[1] : SSet.{1})).obj _ :=
    MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ h)
  have hkp : k ≫ (ihom (Δ[1] : SSet.{1})).map (pullback.snd _ _) = NDelta.markedArrow := by
    rw [← MonoidalClosed.curry_natural_right, NDelta.markedArrow]
    exact congrArg MonoidalClosed.curry ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hsnd))
  have h1 : k ≫ arrowEnd _ 1 = ι₁ ≫ h := by
    rw [curry_arrowEnd]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [comp_lift, lift_snd, lift_fst]
    rfl
  have h0 : k ≫ arrowEnd _ 0 = ι₀ ≫ h := by
    rw [curry_arrowEnd]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [comp_lift, lift_snd, lift_fst]
    rfl
  have hb : (ι₁ ≫ h) ≫ pullback.snd TypeProd.proj (NDelta.cut.{1} 1) = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hsnd).trans
      ((ι₁_nerveHomotopy _).trans rfl))
  have hle : Subcomplex.range k ≤ selfTensored (pullback.snd _ _) := by
    refine selfTensored.range_le k ?_ fun y => ?_
    · rw [hkp, ← Category.assoc, h1]
      exact ((congrArg (· ≫ NDelta.markedArrow) hb).trans (Category.id_comp _)).symm
    · obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective y
      have he : ihomEdge (k.app _ (ComposableArrows.mk₀ x)) = SSet.yonedaEquiv
          (lift (SSet.const (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫ h) := by
        refine (ihomEdge_app k _).trans ?_
        rw [MonoidalClosed.uncurry_curry]
        refine congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans ?_)
        rw [comp_lift, lift_snd, lift_fst]
        rfl
      rw [he]
      refine IsCoCartesianEdge.of_isPullback sq ?_
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hfst, component_nerveHomotopy]
      exact isCoCartesianEdge_pushFamilyMore A π withoutMarked x
  let S : NDelta.{1} 1 ⟶
      (selfTensored prodTypes : SSet.{1}) :=
    Subcomplex.lift k hle
  have hB : (S ≫ selfTensored.toOperad _) ≫ pullback.snd TypeProd.proj (NDelta.cut.{1} 1) =
      𝟙 _ := by
    rw [selfTensored.toOperad, Subcomplex.lift_ι_assoc, h1]
    exact hb
  have hBf : (S ≫ selfTensored.toOperad _) ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) =
      nerveMap (pushFamily A (π ≫ withoutMarked)) := by
    rw [selfTensored.toOperad, Subcomplex.lift_ι_assoc, h1]
    exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hfst).trans (ι₁_nerveHomotopy _))
  have hSf : (S ≫ selfTensored.source _) ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) =
      nerveMap (pushFamily A π) := by
    rw [selfTensored.source, Subcomplex.lift_ι_assoc, h0]
    exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) hfst).trans (ι₀_nerveHomotopy _))
  refine ⟨S, ⟨⟨hB, fun e _ he => IsCoCartesianEdge.of_isPullback sq ?_⟩, rfl, fun e he =>
    selfTensored.isCoCartesianEdge_toBase isDeltaMonoidal_prodTypes.isCoCartesianFibration
      (IsCoCartesianEdge.of_isPullback sq ?_)⟩, hBf, hSf⟩
  · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    rw [show (pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app (op ⦋1⦌)
        ((S ≫ selfTensored.toOperad _).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = _ from
      (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) hBf).trans
        (nerveMap_app_mk₁ _ f)]
    exact isCoCartesianEdge_pushFamily_map _ _ f (hinert f he)
  · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    rw [show (pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app (op ⦋1⦌)
        ((selfTensored.source _).app (op ⦋1⦌) (S.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) = _ from
      (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) hSf).trans
        (nerveMap_app_mk₁ _ f)]
    exact isCoCartesianEdge_pushFamily_map _ _ f (hlast f he)

end RegularBimodule

end FoundationalLemmas
