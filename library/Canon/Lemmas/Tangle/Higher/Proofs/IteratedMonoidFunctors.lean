import Canon.FurtherTheorems.TangleHypothesis.Proofs.EvalPoint
import Canon.Tangle.Higher.Monoidal.Proofs.Deloopings

/-!
# Monoidal functors out of tangles as maps of iterated monoids

An `E_m`-monoidal `(∞, k)`-category is an `m`-fold iterated monoid in `(∞, k)`-categories, and its
diagram is its own `m`-fold delooping.  A monoidal functor between two of them is a map of these
diagrams.  For `m ≥ 1` the levels with a `0` among the first `m` indices are contractible, so that
nothing is added when the map is also asked to respect the units.

## Main definitions and results

* `HigherTangle.Tang.monoidalFun.toMonoidMaps C x`: a monoidal functor as a map of deloopings.
* `HigherTangle.exists_monoidMaps`: the monoidal functors to an iterated monoid are all maps of
  iterated monoids.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (toUnit toUnit_unique)
open Canon (IsInjectivelyFibrant mapSpace)
open CobordismLow.Powers (reindexMap)
open CobordismLurie.FunctorCategory (mapsToCoherent isWeakEquivalence_mapsToCoherent
  mapsToCoherent_app_apply)
open FurtherTheorems.TangleHypothesis

noncomputable section

namespace HigherTangle

section Arrow

variable {D : Type} [SmallCategory D]

/-- Maps of diagrams as coherent transformations, restricted along a functor of the shapes. -/
theorem mapsToCoherent_comp_reindex {D' : Type} [SmallCategory D'] (Φ : D' ⥤ D)
    (F Y : D ⥤ SSet.{0}) :
    mapsToCoherent F Y ≫ coherentNat.reindex Φ F Y =
      reindexMap Φ F Y ≫ mapsToCoherent (Φ ⋙ F) (Φ ⋙ Y) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ψ =>
    Subtype.ext (funext fun n => funext fun σ => SSet.hom_ext fun r => ?_)
  ext ⟨y, t, s⟩
  exact (mapsToCoherent_app_apply F Y ψ (σ ⋙ Φ) y t s).trans
    (mapsToCoherent_app_apply (Φ ⋙ F) (Φ ⋙ Y) ((reindexMap Φ F Y).app l ψ) σ y t s).symm

variable {F G : Fin 2 × D ⥤ SSet.{0}}

/-- Restriction to the end of the arrow is a weak equivalence on maps into an injectively fibrant
diagram with contractible levels at the start, when the maps from the start of the source to the end
of the target form a contractible space. -/
theorem isWeakEquivalence_reindexMap_one {Y : Fin 2 × D ⥤ SSet.{0}} (hY : IsInjectivelyFibrant Y)
    (h : ∀ d, IsWeakEquivalence (toUnit (Y.obj ((0 : Fin 2), d))))
    (h' : IsWeakEquivalence (toUnit
      (mapSpace (Prod.sectR (0 : Fin 2) D ⋙ F) (Prod.sectR (1 : Fin 2) D ⋙ Y)))) :
    IsWeakEquivalence (reindexMap (Prod.sectR (1 : Fin 2) D) F Y) := by
  obtain ⟨z, -⟩ := (isWeakEquivalence_toUnit_mapSpace (Prod.sectR (0 : Fin 2) D ⋙ F)
    (isInjectivelyFibrant_sectR hY 0) h).bijective_mapπ₀.2 (SSet.π₀.mk PUnit.unit)
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
  obtain ⟨p, rfl⟩ := ofHom_surjective z
  have := kanComplex_mapSpace (Prod.sectR (0 : Fin 2) D ⋙ F) (isInjectivelyFibrant_sectR hY 1)
  have := kanComplex_mapSpace (Prod.sectR (1 : Fin 2) D ⋙ F) (isInjectivelyFibrant_sectR hY 1)
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have key := isWeakEquivalence_reindexMap_comp (F := F) hY h p (𝟙 _) (by
    rw [Category.comp_id]
    exact isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _
      (isWeakEquivalence_of_isWeakEquivalence_toUnit _ h'))
  rwa [Category.comp_id] at key

/-- The same for coherent transformations into an injectively fibrant diagram. -/
theorem isWeakEquivalence_coherentNat_reindex_one_of_fibrant {Y : Fin 2 × D ⥤ SSet.{0}}
    (hY : IsInjectivelyFibrant Y) (h : ∀ d, IsWeakEquivalence (toUnit (Y.obj ((0 : Fin 2), d))))
    (h' : IsWeakEquivalence (toUnit
      (coherentNat (Prod.sectR (0 : Fin 2) D ⋙ F) (Prod.sectR (1 : Fin 2) D ⋙ Y)))) :
    IsWeakEquivalence (coherentNat.reindex (Prod.sectR (1 : Fin 2) D) F Y) := by
  have hY₁ := isInjectivelyFibrant_sectR hY 1
  have h₁ := isWeakEquivalence_reindexMap_one (F := F) hY h ((isWeakEquivalence_toUnit_iff
    ((isWeakEquivalence_iff _).1 (isWeakEquivalence_mapsToCoherent _ hY₁))).2 h')
  refine ((isWeakEquivalence_iff _).1 (isWeakEquivalence_mapsToCoherent F hY)).of_comp_left ?_
  rw [mapsToCoherent_comp_reindex]
  exact h₁.comp ((isWeakEquivalence_iff _).1 (isWeakEquivalence_mapsToCoherent _ hY₁))

/-- The same for coherent transformations into a diagram of Kan complexes. -/
theorem isWeakEquivalence_coherentNat_reindex_one (hG : ∀ d, SSet.KanComplex (G.obj d))
    (h : ∀ d, IsWeakEquivalence (toUnit (G.obj ((0 : Fin 2), d))))
    (h' : IsWeakEquivalence (toUnit
      (coherentNat (Prod.sectR (0 : Fin 2) D ⋙ F) (Prod.sectR (1 : Fin 2) D ⋙ G)))) :
    IsWeakEquivalence (coherentNat.reindex (Prod.sectR (1 : Fin 2) D) F G) := by
  let Y := Canon.InjectiveReplacement.obj G
  let u : G ⟶ Y := Canon.InjectiveReplacement.unit G
  have hY : IsInjectivelyFibrant Y := isInjectivelyFibrant_injectiveReplacement hG
  have hu (d) : IsWeakEquivalence (u.app d) := (isWeakEquivalence_iff _).1
    (isLevelwiseWeakEquivalence_unit G d)
  have kY := kanComplex_obj hY
  have h₀ := isWeakEquivalence_postcomp (Prod.sectR (0 : Fin 2) D ⋙ F)
    (β := Functor.whiskerLeft (Prod.sectR (1 : Fin 2) D) u) (fun d => hu _) (fun d => hG _)
    fun d => kY _
  have h₁ := isWeakEquivalence_postcomp (Prod.sectR (1 : Fin 2) D ⋙ F)
    (β := Functor.whiskerLeft (Prod.sectR (1 : Fin 2) D) u) (fun d => hu _) (fun d => hG _)
    fun d => kY _
  have h₂ := isWeakEquivalence_coherentNat_reindex_one_of_fibrant (F := F) hY
    (fun d => (isWeakEquivalence_toUnit_iff (hu _)).1 (h d))
    ((isWeakEquivalence_toUnit_iff h₀).1 h')
  refine IsWeakEquivalence.of_comp_right h₁ ?_
  refine (congrArg IsWeakEquivalence
    (coherentNat.postcomp_reindex (Prod.sectR (1 : Fin 2) D) F u)).mp ?_
  exact (isWeakEquivalence_postcomp F hu hG kY).comp h₂

end Arrow

section Tail

open Canon.MultiSimplicialSpace

variable {m k : ℕ}

/-- There is one map out of a product with an empty diagram. -/
theorem isWeakEquivalence_toUnit_mapSpace_of_isEmpty {J : Type} [SmallCategory J]
    {X : J ⥤ SSet.{0}} (hX : ∀ j l, IsEmpty ((X.obj j).obj l)) (Z : J ⥤ SSet.{0}) :
    IsWeakEquivalence (toUnit (mapSpace X Z)) := by
  have : IsIso (toUnit (mapSpace X Z)) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun l => (isIso_iff_bijective _).2 ⟨fun φ ψ _ => ?_,
      fun _ => ⟨⟨fun j => ⟨fun r => ↾fun z => ((hX j r).false z.1).elim, fun r r' f => ?_⟩,
        fun j j' f => ?_⟩, rfl⟩⟩
    · refine NatTrans.ext (funext fun j => SSet.hom_ext fun r => ConcreteCategory.hom_ext _ _
        fun z => ((hX j r).false z.1).elim)
    · exact ConcreteCategory.hom_ext _ _ fun z => ((hX j r).false z.1).elim
    · exact SSet.hom_ext fun r => ConcreteCategory.hom_ext _ _ fun z => ((hX j r).false z.1).elim
  exact isWeakEquivalence_of_isIso _

/-- The transformations from the product of a contractible diagram with one in the last directions
to a diagram that is contractible where the first indices vanish form a contractible space. -/
theorem isWeakEquivalence_toUnit_coherentNat_tail
    {X Z : NUpleSimplicialSpace.{0} (m + k)} (hX : ∀ K, IsWeakEquivalence (toUnit (X.obj K)))
    (hZ : ∀ K, SSet.KanComplex (Z.obj K))
    (h : ∀ l : Fin k → SimplexCategory, IsWeakEquivalence
      (toUnit (Z.obj (op ((Canon.MultiSimplex.innerIncl (zeroIndex m)).obj l)))))
    (W : NUpleSimplicialSpace.{0} k) :
    IsWeakEquivalence (toUnit (coherentNat (X ⊗ ((tailIndex m k).op ⋙ W)) Z)) := by
  let Y := Canon.InjectiveReplacement.obj Z
  let u : Z ⟶ Y := Canon.InjectiveReplacement.unit Z
  have hY : IsInjectivelyFibrant Y := isInjectivelyFibrant_injectiveReplacement hZ
  have hu (K) : IsWeakEquivalence (u.app K) := (isWeakEquivalence_iff _).1
    (isLevelwiseWeakEquivalence_unit Z K)
  let W₀ : NUpleSimplicialSpace.{0} k := (Functor.const _).obj
    ((SimplicialObject.const (Type 0)).obj PEmpty)
  let c : W₀ ⟶ W :=
    { app := fun K => ⟨fun l => ↾fun z => PEmpty.elim z, fun _ _ _ =>
        ConcreteCategory.hom_ext _ _ fun z => PEmpty.elim z⟩
      naturality := fun _ _ _ => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z =>
        PEmpty.elim z }
  have h₁ := (isWeakEquivalence_iff _).1 (isWeakEquivalence_precomp_tail_of_contractible
    (X := X) (fun l => (isWeakEquivalence_iff _).2 (hX l)) hY
    (fun l => (isWeakEquivalence_iff _).2 ((isWeakEquivalence_toUnit_iff (hu _)).1 (h l))) c)
  have h₂ := (isWeakEquivalence_toUnit_iff h₁).2 (isWeakEquivalence_toUnit_mapSpace_of_isEmpty
    (X := X ⊗ ((tailIndex m k).op ⋙ W₀)) (fun K l => ⟨fun z => PEmpty.elim z.2⟩) Y)
  exact (isWeakEquivalence_toUnit_iff (isWeakEquivalence_postcomp _ hu hZ (kanComplex_obj hY))).2
    ((isWeakEquivalence_toUnit_iff ((isWeakEquivalence_iff _).1
      (isWeakEquivalence_mapsToCoherent _ hY))).1 h₂)

end Tail

section Tangles

variable {m k : ℕ}

/-- A monoidal functor out of tangles, given as a map of deloopings with units, as a map of
deloopings: restriction to the end of the arrow. -/
def Tang.monoidalFun.toMonoidMaps (C : NUpleSimplicialSpace.{0} (m + k)) (x : C.Obj) :
    Tang.monoidalFun m k (pointedDiagram C x) ⟶
      coherentHom (tailIndex m k).op (Tang 0 m k) C :=
  coherentHom.map (Prod.sectR (1 : Fin 2) _) rfl (targetIso (Tang.empty 0 m k)).hom
    (targetIso _).inv

/-- For an `E_m`-monoidal `(∞, k)`-category with `m ≥ 1` the restriction of monoidal functors to the
end of the arrow is a weak equivalence at every level. -/
theorem isWeakEquivalence_toMonoidMaps (hm : 1 ≤ m) (C : EnMonoidalCategory.{0} m k)
    (x : C.carrier.Obj) (K : (Fin k → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((Tang.monoidalFun.toMonoidMaps C.carrier x).app K) := by
  have kC := (FurtherNotions.Deloopings.isIteratedMonoid_iff_isKMonoidal.1 C.isIteratedMonoid).1
  have hG : ∀ d, SSet.KanComplex ((pointedDiagram C.carrier x).obj d) := by
    rintro ⟨i, K⟩
    fin_cases i
    · exact kanComplex_tensorUnit
    · exact kC K
  refine (isWeakEquivalence_coherentNat_reindex_one hG ?_ ?_).comp (IsWeakEquivalence.comp ?_ ?_)
  · exact fun d => isWeakEquivalence_of_isIso (𝟙 (𝟙_ SSet.{0}))
  · exact isWeakEquivalence_toUnit_coherentNat_tail
      (X := Prod.sectR (0 : Fin 2) _ ⋙ arrowFunctor (Tang.empty 0 m k))
      (Z := Prod.sectR (1 : Fin 2) _ ⋙ pointedDiagram C.carrier x)
      (fun K => HigherBord.IntN.isWeakEquivalence_toUnit (m + k) K) (fun K => kC K)
      (fun l => C.isIteratedMonoid.2.1 ⟨0, hm⟩ _ (innerIncl_obj_castAdd _ _ _)) _
  · exact isWeakEquivalence_precomp (fun d => isWeakEquivalence_of_isIso _) fun d => kC d
  · exact isWeakEquivalence_postcomp _
      (fun d => isWeakEquivalence_of_isIso ((targetIso _).app d).inv) (fun d => kC d) fun d => kC d

/-- **`E_m`-monoidal functors out of tangles are maps of iterated monoids.**  Let `m ≥ 1` and let
`C` be an `E_m`-monoidal `(∞, k)`-category, that is, an `m`-fold iterated monoid in
`(∞, k)`-categories.  Then the `(∞, k)`-category `Tang.monoidalFun` of monoidal functors from the
tangles to `C` is weakly equivalent, at every level, to that of all homotopy coherent maps of
iterated monoids from the tangles to `C`. -/
theorem exists_monoidMaps (hm : 1 ≤ m) (C : EnMonoidalCategory.{0} m k) (x : C.carrier.Obj) :
    ∃ φ : Tang.monoidalFun m k (pointedDiagram C.carrier x) ⟶
        coherentHom (tailIndex m k).op (Tang 0 m k) C.carrier,
      ∀ K, IsWeakEquivalence (φ.app K) :=
  ⟨_, isWeakEquivalence_toMonoidMaps hm C x⟩

end Tangles

end HigherTangle
