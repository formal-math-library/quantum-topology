/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.CellComplexClass
import Canon.Lemmas.Topology.GSpace.Colimits
import Canon.Lemmas.Topology.GSpace.MapsToContractible
import Canon.Topology.Category.DeltaGenerated.Quillen.Small
import Mathlib.Topology.Category.TopCat.Limits.Products

/-!
# The small object argument for free `G`-cells

Over a compact Hausdorff group `G` the free cells `G × ∂Dⁿ ⟶ G × Dⁿ` admit the small object
argument: they are closed embeddings of compact spaces, so that in a chain of `G`-spaces obtained by
attaching free cells every map from `G × ∂Dⁿ` to the colimit factors through a stage.  This gives a
free `G`-cell complex to which every map from the boundary of a disk extends to the disk.

## Main results

* `Supplements.isCardinalForSmallObjectArgument_freeCell`: the small object argument.
* `Supplements.exists_isFreeCellComplex_extends`: the free `G`-cell complex.
-/

universe u w

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty DeltaGeneratedQuillen Topology

namespace Supplements

/-- A disjoint union of closed embeddings is a closed embedding. -/
theorem isClosedEmbedding_sigmaMap {ι : Type*} {X Y : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, TopologicalSpace (Y i)] {f : ∀ i, X i → Y i} (hf : ∀ i, IsClosedEmbedding (f i)) :
    IsClosedEmbedding (Sigma.map id f : (Σ i, X i) → Σ i, Y i) := by
  refine ⟨(isEmbedding_sigmaMap Function.injective_id).2 fun i => (hf i).isEmbedding,
    isClosed_sigma_iff.2 fun i => ?_⟩
  have h : Sigma.mk i ⁻¹' Set.range (Sigma.map id f : (Σ i, X i) → Σ i, Y i) = Set.range (f i) := by
    ext y
    constructor
    · rintro ⟨⟨j, x⟩, h⟩
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      exact ⟨x, eq_of_heq h⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨i, x⟩, rfl⟩
  exact h ▸ (hf i).isClosed_range

/-- A coproduct of closed embeddings into Hausdorff spaces is a closed T1 inclusion. -/
theorem isClosedT1Inclusion_coproduct {ι : Type u} {X Y : ι → TopCat.{u}} (f : ∀ i, X i ⟶ Y i)
    {c : Cofan X} {d : Cofan Y} (hc : IsColimit c) (hd : IsColimit d) (m : c.pt ⟶ d.pt)
    (hm : ∀ i, c.inj i ≫ m = f i ≫ d.inj i) (hf : ∀ i, IsClosedEmbedding (f i).hom)
    [∀ i, T2Space (Y i)] : IsClosedT1Inclusion m.hom := by
  let e₁ := hc.coconePointUniqueUpToIso (TopCat.sigmaCofanIsColimit.{u, u} X)
  let e₂ := hd.coconePointUniqueUpToIso (TopCat.sigmaCofanIsColimit.{u, u} Y)
  let s : TopCat.of (Σ i, X i) ⟶ TopCat.of (Σ i, Y i) :=
    TopCat.ofHom ⟨_, (isClosedEmbedding_sigmaMap hf).continuous⟩
  have h : m = e₁.hom ≫ s ≫ e₂.inv := by
    refine Cofan.IsColimit.hom_ext hc _ _ fun i => ?_
    have h₁ : c.inj i ≫ e₁.hom = (TopCat.sigmaCofan X).inj i :=
      hc.comp_coconePointUniqueUpToIso_hom _ ⟨i⟩
    have h₂ : (TopCat.sigmaCofan Y).inj i ≫ e₂.inv = d.inj i :=
      hd.comp_coconePointUniqueUpToIso_inv _ ⟨i⟩
    rw [hm, reassoc_of% h₁, ← h₂]
    rfl
  have : T2Space (TopCat.sigmaCofan Y).pt := inferInstanceAs (T2Space (Σ i, Y i))
  have : T2Space d.pt := (TopCat.homeoOfIso e₂).symm.t2Space
  refine isClosedT1Inclusion_of_t1 ?_
  rw [h]
  exact (TopCat.homeoOfIso e₂).symm.isClosedEmbedding.comp
    ((isClosedEmbedding_sigmaMap hf).comp (TopCat.homeoOfIso e₁).isClosedEmbedding)

/-- Attaching cells that are closed embeddings into Hausdorff spaces gives a closed T1
inclusion. -/
theorem isClosedT1Inclusion_of_attachCells {α : Type w} {A B : α → TopCat.{u}}
    {g : ∀ a, A a ⟶ B a} (hg : ∀ a, IsClosedEmbedding (g a).hom) [∀ a, T2Space (B a)]
    {X Y : TopCat.{u}} {f : X ⟶ Y} (c : AttachCells.{u} g f) : IsClosedT1Inclusion f.hom :=
  isClosedT1Inclusion_of_isPushout c.isPushout
    (isClosedT1Inclusion_coproduct (fun i => g (c.π i)) c.isColimit₁ c.isColimit₂ c.m c.hm
      fun i => hg (c.π i))

/-- In a chain over a linear order with finite initial segments whose steps are closed T1
inclusions, every transition is one. -/
theorem isClosedT1Inclusion_map {K : Type w} [LinearOrder K] [SuccOrder K]
    (hfin : ∀ j : K, (Set.Iio j).Finite) {F : K ⥤ TopCat.{u}}
    (hF : ∀ j, ¬IsMax j → IsClosedT1Inclusion (F.map (homOfLE (Order.le_succ j))).hom) (i j : K)
    (hij : i ≤ j) : IsClosedT1Inclusion (F.map (homOfLE hij)).hom := by
  let _ := LocallyFiniteOrder.ofFiniteIcc fun a b : K =>
    ((hfin b).insert b).subset fun x hx => (eq_or_lt_of_le hx.2).imp id id
  refine Succ.rec (P := fun j h => IsClosedT1Inclusion (F.map (homOfLE h)).hom) ?_
    (fun j hj ih => ?_) hij
  · rw [show F.map (homOfLE (le_refl i)) = 𝟙 _ from F.map_id _]
    exact isClosedT1Inclusion_id
  · by_cases hm : IsMax j
    · have key : ∀ k, j = k → ∀ h : i ≤ k, IsClosedT1Inclusion (F.map (homOfLE h)).hom := by
        rintro _ rfl _
        exact ih
      exact key _ (hm.eq_of_le (Order.le_succ j)) _
    · rw [show F.map (homOfLE (hj.trans (Order.le_succ j))) =
        F.map (homOfLE hj) ≫ F.map (homOfLE (Order.le_succ j)) from F.map_comp _ _]
      exact (hF j hm).comp ih

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- For a compact space `A` with an action, the equivariant maps out of `A` commute with the
colimit of a chain of closed T1 inclusions over a linear order with finite initial segments. -/
theorem preservesColimit_coyoneda_topGSpace [LocallyCompactSpace G] {K : Type u} [LinearOrder K]
    [OrderBot K] (hfin : ∀ j : K, (Set.Iio j).Finite) {F : K ⥤ TopGSpace G}
    (hF : ∀ (i k : K) (h : i ≤ k),
      IsClosedT1Inclusion (((F ⋙ toSpace G).map (homOfLE h)).hom))
    (A : TopGSpace G) [CompactSpace A.obj.V] :
    PreservesColimit F (coyoneda.obj (Opposite.op A)) := by
  refine ⟨fun {c} hc => ?_⟩
  have hcT := isColimitOfPreserves (toSpace G) hc
  have hι := isClosedT1Inclusion_ι_of_chain hcT hF
  rw [Types.isColimit_iff_coconeTypesIsColimit]
  refine ⟨⟨?_, ?_⟩⟩
  · intro a b hab
    obtain ⟨i, g, rfl⟩ := Functor.ιColimitType_jointly_surjective _ a
    obtain ⟨j, g', rfl⟩ := Functor.ιColimitType_jointly_surjective _ b
    have h' : g ≫ c.ι.app i = g' ≫ c.ι.app j := hab
    refine Functor.ιColimitType_eq_of_map_eq_map _ g g' (homOfLE (le_max_left i j))
      (homOfLE (le_max_right i j)) ?_
    change g ≫ F.map _ = g' ≫ F.map _
    refine (toSpace G).map_injective (TopCat.ext fun a => (hι (max i j)).1.injective ?_)
    have e1 : (g ≫ F.map (homOfLE (le_max_left i j))) ≫ c.ι.app (max i j) = g ≫ c.ι.app i := by
      rw [Category.assoc, c.w]
    have e2 : (g' ≫ F.map (homOfLE (le_max_right i j))) ≫ c.ι.app (max i j) =
        g' ≫ c.ι.app j := by
      rw [Category.assoc, c.w]
    exact congrArg (fun m => m.hom.hom a) (e1.trans (h'.trans e2.symm))
  · rw [Functor.CoconeTypes.descColimitType_surjective_iff]
    intro z
    obtain ⟨k, hk⟩ := exists_stage_of_isCompact hfin hcT hF
      (isCompact_range z.hom.hom.hom.continuous)
    choose y hy using fun a => hk ⟨a, rfl⟩
    have hcont : Continuous y := by
      rw [(hι k).1.isInducing.continuous_iff]
      have : ((toSpace G).map (c.ι.app k)).hom ∘ y = z.hom.hom.hom := funext hy
      exact this ▸ z.hom.hom.hom.continuous
    refine ⟨k, ObjectProperty.homMk ⟨TopCat.ofHom ⟨y, hcont⟩, fun g => TopCat.ext fun a =>
      (hι k).1.injective ?_⟩, ?_⟩
    · exact (hy _).trans ((Action.hom_apply_smul z g a).trans ((congrArg (c.pt.obj.ρ g).hom
        (hy a).symm).trans (Action.hom_apply_smul (c.ι.app k) g (y a)).symm))
    · exact (toSpace G).map_injective (TopCat.ext fun a => hy a)

variable [IsTopologicalGroup G]

open TopGSpace TopCat

/-- The inclusion `G × ∂Dⁿ ⟶ G × Dⁿ` of a free cell is a closed embedding. -/
theorem isClosedEmbedding_freeCell (n : ℕ) :
    IsClosedEmbedding ((toSpace G).map (freeCell G n)).hom := by
  have : T2Space (disk.{u} n) :=
    inferInstanceAs (T2Space (ULift (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))
  have h : IsClosedEmbedding (diskBoundaryInclusion.{u} n).hom :=
    (diskBoundaryInclusion.{u} n).hom.continuous.isClosedEmbedding fun _ _ h =>
      ULift.down_injective (Subtype.ext (congrArg (fun b : disk.{u} n => b.down.1) h))
  exact IsClosedEmbedding.id.prodMap h

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

variable [CompactSpace G] [T2Space G]

/-- The free cells over a compact Hausdorff group admit the small object argument. -/
theorem isCardinalForSmallObjectArgument_freeCell :
    IsCardinalForSmallObjectArgument.{u} (ofHoms fun n => freeCell G n) Cardinal.aleph0.{u} where
  isSmall := isSmall_ofHoms _
  preservesColimit {A B X Y} i hi f hf := by
    obtain ⟨n⟩ := hi
    have : CompactSpace ((translation G).obj
      (TopCat.of (ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)))).obj.V :=
      inferInstanceAs (CompactSpace (G × ULift (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)))
    refine preservesColimit_coyoneda_topGSpace finite_Iio_aleph0
      (fun i k h => isClosedT1Inclusion_map finite_Iio_aleph0 (fun j hj => ?_) i k h) _
    have (n : ℕ) : T2Space ((toSpace G).obj ((translation G).obj
      (TopCat.of (ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))))) :=
      inferInstanceAs (T2Space (G × ULift (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))
    have h := (hf.attachCells j hj).pushouts_coproducts
    rw [ofHoms_homFamily, ← nonempty_attachCells_iff] at h
    exact isClosedT1Inclusion_of_attachCells isClosedEmbedding_freeCell (h.some.map _ (toSpace G))

/-- Over a compact Hausdorff group there is a free `G`-cell complex to which every map from the
boundary of a disk extends to the disk. -/
theorem exists_isFreeCellComplex_extends (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    ∃ E : TopGSpace G, IsFreeCellComplex G E ∧ ∀ (n : ℕ) (h : C(diskBoundary.{u} n, E.obj.V)),
      ∃ l : C(disk.{u} n, E.obj.V), ∀ a, l (diskBoundaryInclusion n a) = h a := by
  have := isCardinalForSmallObjectArgument_freeCell (G := G)
  let W : MorphismProperty (TopGSpace G) := ofHoms fun n => freeCell G n
  let f : empty G ⟶ point G := emptyHom G (point G)
  let E := SmallObject.obj W Cardinal.aleph0.{u} f
  let ι : empty G ⟶ E := SmallObject.ιObj W Cardinal.aleph0.{u} f
  let π : E ⟶ point G := SmallObject.πObj W Cardinal.aleph0.{u} f
  refine ⟨E, ?_, fun n h => ?_⟩
  · have : IsEmpty (empty G).obj.V := inferInstanceAs (IsEmpty PEmpty)
    have e : emptyHom G E = ι := Action.hom_ext_of_isEmpty _ _
    refine ⟨Cardinal.aleph0.{u}.ord.ToType, inferInstance, inferInstance, inferInstance,
      inferInstance, (nonempty_relativeCellComplex_iff _ _ _).2 ?_⟩
    rw [e]
    exact SmallObject.transfiniteCompositionsOfShape_ιObj W Cardinal.aleph0.{u} f
  · have : HasLiftingProperty ((translation G).map (diskBoundaryInclusion.{u} n)) π :=
      SmallObject.hasRightLiftingProperty_πObj W Cardinal.aleph0.{u} (freeCell G n) ⟨n⟩ f
    have sq : CommSq (translationDesc E h) ((translation G).map (diskBoundaryInclusion.{u} n)) π
        (Action.toTrivialPoint _ continuous_snd) := ⟨rfl⟩
    have := HasLiftingProperty.sq_hasLift sq
    refine ⟨⟨fun b => sq.lift.hom.hom ((1, b) : G × _), sq.lift.hom.hom.hom.continuous.comp
      (continuous_const.prodMk continuous_id : Continuous fun b => ((1, b) : G × _))⟩, fun a => ?_⟩
    exact (congrArg (fun φ : _ ⟶ E => φ.hom.hom ((1, a) : G × _)) sq.fac_left).trans
      (ConcreteCategory.congr_hom E.obj.ρ.map_one (h a))

end Supplements
