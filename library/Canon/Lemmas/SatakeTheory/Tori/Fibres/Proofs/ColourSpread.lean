import Canon.Lemmas.SatakeTheory.Tori.Fibres.ColourTuples
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.SpreadColour

/-!
# Points of representations over operations whose output is a Hecke colour

The points of representations over an operation whose output is a Hecke colour with one cluster of
labels are points of the prestack spread over the power.  Transport along a map of operations with
the same labels keeps them.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.colourSpread`: the points of the spread prestack.
* `SatakeTheory.isTransportedMap_colourSpread`: transport keeps them.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsStatement.HeckeActionOperad LanglandsTheory.ModuleLabels LanglandsTheory.SpectralFibration
open LanglandsSpectral (operationPoints PartTransport exists_partTransport)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The operations of the points of representations over dg algebras. -/
abbrev colourOperations : pullback (representationPoints.toAlgebras X W) (toAnimated k) ⟶
    nerve FactorisationOperation.{u + 1} :=
  pullback.fst _ _ ≫ representationPoints.toOperation X W

/-- The dg algebras of the points of representations over them. -/
abbrev colourAlgebras : pullback (representationPoints.toAlgebras X W) (toAnimated k) ⟶
    DGAlgebra k :=
  pullback.snd _ _

/-- The operations of colours beside the module without labels. -/
abbrev besideModule : FactorisationOperation.{u + 1} ⥤ HeckeOperation.{u} :=
  besideOperation ⋙ KeptOperation.toWhole HeckeActionOperad.algebraEmbedding

/-- The points of representations over dg algebras as spectral points. -/
def spectralPoint : pullback (representationPoints.toAlgebras X W) (toAnimated k) ⟶
    pullback (localSystemPoints.toAlgebras X W) (toAnimated k) :=
  pullback.lift (pullback.fst _ _ ≫ representationPoints.toSpectral X W) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (representationPoints.toSpectral_toAlgebras X W)).trans pullback.condition))

/-- Their operations. -/
theorem spectralPoint_operations :
    spectralPoint X W ≫ dgOperations X W = colourOperations X W ≫ nerveMap besideModule :=
  (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (representationPoints.toSpectral_toOperation X W)).trans (Category.assoc _ _ _).symm))

/-- Their dg algebras. -/
theorem spectralPoint_algebras : spectralPoint X W ≫ dgAlgebrasOf X W = colourAlgebras X W :=
  pullback.lift_snd _ _ _

section Operation

variable {ι : Type u} {κ : FactorisationOperation.{u + 1}}
  (hκ : ∀ i j, (FactorisationOperation.colour κ).cluster i j)
  (hs : (FactorisationOperation.colour κ).isHecke = true)
  (e : (FactorisationOperation.colour κ).Label ≃ ι)

include hκ in
/-- Beside the module the labels still form one cluster. -/
theorem sameCluster_besideModule (i j : Fin (outputSlot (besideModule.obj κ)).labels) :
    (outputSlot (besideModule.obj κ)).SameCluster i j :=
  ((besideOperation.obj κ).sameCluster_iff i j).2 (hκ _ _)

include hs in
/-- Beside the module a Hecke colour still sees graphs. -/
theorem seesGraphs_besideModule : SeesGraphs (outputSlot (besideModule.obj κ)) :=
  ⟨_, ColourOperation.outputSlot_whole' _, hs⟩

/-- The labels beside the module. -/
def besideLabels : Fin (outputSlot (besideModule.obj κ)).labels ≃ ι :=
  (besideOperation.obj κ).labelEquiv.trans e

/-- The points over an operation as spectral points over the same operation beside the module. -/
def besidePoint : operationPoints (colourOperations X W) κ ⟶
    operationPoints (dgOperations X W) (besideModule.obj κ) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spectralPoint X W) (by
    rw [Category.assoc, spectralPoint_operations]
    refine Eq.trans (congrArg (pullback.fst _ _ ≫ ·) ?_) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ nerveMap besideModule) pullback.condition).trans (Category.assoc _ _ _)))
    have h : (nerveMap besideModule).app (op ⦋0⦌) (nerveEquiv.symm κ) =
        nerveEquiv.symm (besideModule.obj κ) := ComposableArrows.ext₀ rfl
    exact ((SSet.const_comp _ _).trans (congrArg SSet.const h)).symm)

/-- The tuple of a point over an operation. -/
def colourTuple : operationPoints (colourOperations X W) κ ⟶ (tuplesDeRham X ι).points :=
  besidePoint X W ≫ operationTuple X W (sameCluster_besideModule hκ) (besideLabels e)

/-- Its algebra. -/
theorem colourTuple_proj : colourTuple X W hκ e ≫ (tuplesDeRham X ι).proj =
    operationPoints.base (colourOperations X W) (colourAlgebras X W) κ ≫ toAnimated k := by
  refine (Category.assoc _ _ _).trans ((congrArg (besidePoint X W ≫ ·)
    (operationTuple_proj X W (sameCluster_besideModule hκ) (besideLabels e))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ toAnimated k) ?_)
  exact (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (spectralPoint_algebras X W)))

/-- It is the tuple of the spectral point. -/
theorem colourTuple_labelledTuples :
    colourTuple X W hκ e ≫ labelledTuples X (sameCluster_besideModule hκ) (besideLabels e) =
      pullback.snd _ _ ≫ spectralPoint X W ≫ dgPointTuples X W := by
  rw [colourTuple, Category.assoc, operationTuple_labelledTuples]
  exact (pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)

/-- **The points of representations over a Hecke colour** as points of the spread prestack. -/
def colourSpread : operationPoints (colourOperations X W) κ ⟶
    Prestack.dgPoints (spreadPrestack X W ι) :=
  besidePoint X W ≫ spreadTuples X W (sameCluster_besideModule hκ) (seesGraphs_besideModule hs)
    (besideLabels e)

/-- They keep the dg algebras. -/
theorem colourSpread_algebra :
    colourSpread X W hκ hs e ≫ Prestack.dgPoints.algebra (spreadPrestack X W ι) =
      operationPoints.base (colourOperations X W) (colourAlgebras X W) κ := by
  rw [colourSpread, Category.assoc, spreadTuples_algebra]
  exact (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (spectralPoint_algebras X W)))

/-- The spectral point and the tuple of a point over an operation, in families. -/
theorem besidePoint_snd {M : SSet.{u + 1}} (c : M ⟶ operationPoints (colourOperations X W) κ) :
    (c ≫ besidePoint X W) ≫ pullback.snd _ _ = (c ≫ pullback.snd _ _) ≫ spectralPoint X W :=
  (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (pullback.lift_snd _ _ _)).trans
    (Category.assoc _ _ _).symm)

include hs in
/-- The graphs of the tuples count. -/
theorem seesGraph_colourTuple {M : SSet.{u + 1}}
    (c : M ⟶ operationPoints (colourOperations X W) κ) :
    SeesGraph ((c ≫ pullback.snd _ _) ≫ spectralPoint X W) (c ≫ colourTuple X W hκ e) := by
  have h := (seesGraph_operationTuple X W (sameCluster_besideModule hκ)
    (seesGraphs_besideModule hs) (besideLabels e)).comp (c ≫ besidePoint X W)
  rwa [← Category.assoc _ _ (dgPointTuples X W), besidePoint_snd, Category.assoc c] at h

/-- These points from the family of their spectral points. -/
theorem comp_colourSpread {M : SSet.{u + 1}} (c : M ⟶ operationPoints (colourOperations X W) κ) :
    spreadPoint ((c ≫ pullback.snd _ _) ≫ spectralPoint X W) (c ≫ colourTuple X W hκ e)
      (seesGraph_colourTuple X W hκ hs e c) = c ≫ colourSpread X W hκ hs e := by
  have e₂ : (c ≫ besidePoint X W) ≫ operationTuple X W (sameCluster_besideModule hκ)
      (besideLabels e) = c ≫ colourTuple X W hκ e := Category.assoc _ _ _
  have h' : SeesGraph ((c ≫ besidePoint X W) ≫ pullback.snd _ _) ((c ≫ besidePoint X W) ≫
      operationTuple X W (sameCluster_besideModule hκ) (besideLabels e)) := by
    rw [besidePoint_snd, e₂]
    exact seesGraph_colourTuple X W hκ hs e c
  exact (spreadPoint_congr _ h' (besidePoint_snd X W c).symm e₂.symm).trans
    ((spreadPoint_comp _ _ (seesGraph_operationTuple X W (sameCluster_besideModule hκ)
      (seesGraphs_besideModule hs) (besideLabels e)) (c ≫ besidePoint X W) h').trans
        (Category.assoc _ _ _))

end Operation

section Transport

variable {X W} {ι : Type u} {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n}
  {x y : SubOperation FactorisationOperad.toFinPtd σ} {f : x ⟶ y}
  (hx : ∀ i j, (FactorisationOperation.colour ((SubOperation.toOperation σ).obj x)).cluster i j)
  (hy : ∀ i j, (FactorisationOperation.colour ((SubOperation.toOperation σ).obj y)).cluster i j)
  (hsx : (FactorisationOperation.colour ((SubOperation.toOperation σ).obj x)).isHecke = true)
  (hsy : (FactorisationOperation.colour ((SubOperation.toOperation σ).obj y)).isHecke = true)
  (ex : (FactorisationOperation.colour ((SubOperation.toOperation σ).obj x)).Label ≃ ι)
  (ey : (FactorisationOperation.colour ((SubOperation.toOperation σ).obj y)).Label ≃ ι)
  (h : ∀ i, ex (FactorisationOperation.labelMap ((SubOperation.toOperation σ).map f) i) = ey i)

/-- The algebra of the tuple does not change along a transport. -/
theorem path_toAlgebras (t : PartTransport (colourOperations X W) (colourAlgebras X W) f) :
    (t.path ≫ spectralPoint X W ≫ dgPointTuples X W) ≫ heckeTuples.toAlgebras X =
      fst _ _ ≫ colourTuple X W hx ex ≫ (tuplesDeRham X ι).proj := by
  rw [colourTuple_proj, ← Category.assoc (fst _ _), ← t.path_base]
  refine Eq.trans ?_ (congrArg (fun a => (t.path ≫ a) ≫ toAnimated k) (spectralPoint_algebras X W))
  refine Eq.trans ?_ ((congrArg (fun a => (t.path ≫ spectralPoint X W) ≫ a)
    pullback.condition).trans (by simp only [Category.assoc]))
  simp only [Category.assoc]
  rfl

include h in
/-- At the end of a transport the tuple is the same. -/
theorem path_labelledTuples (t : PartTransport (colourOperations X W) (colourAlgebras X W) f) :
    ι₁ ≫ t.path ≫ spectralPoint X W ≫ dgPointTuples X W =
      colourTuple X W hx ex ≫ labelledTuples X (sameCluster_besideModule hy) (besideLabels ey) := by
  have key := labelledTuples_transport X (sameCluster_besideModule hx) (besideLabels ex)
    (sameCluster_besideModule hy) (besideModule.map ((SubOperation.toOperation σ).map f))
    (colourTuple X W hx ex) (t.path ≫ spectralPoint X W ≫ dgPointTuples X W)
    (by rw [colourTuple_labelledTuples, reassoc_of% t.ι₀_path]) ?_
  · refine key.trans (congrArg (fun l => _ ≫ labelledTuples X _ l) (funext fun i => ?_))
    exact (congrArg ex (ColourOperation.labelEquiv_outputSlotLabel
      (besideOperation.map ((SubOperation.toOperation σ).map f)) i)).trans (h _)
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst]
      refine Eq.trans (b := t.path ≫ spectralPoint X W ≫ dgOperations X W) ?_ ?_
      · simp only [Category.assoc]
        rfl
      · rw [spectralPoint_operations, ← Category.assoc, t.path_toOperation, Category.assoc,
          LanglandsTheory.Hecke.partEdge_toOperation, yonedaEquiv_symm_comp]
        exact congrArg (fun a => snd _ _ ≫ SSet.yonedaEquiv.symm a) (nerveMap_app_mk₁ _ _)
    · rw [lift_snd, Category.assoc]
      exact path_toAlgebras hx ex t

include h in
/-- Transport keeps the tuple. -/
theorem target_colourTuple (t : PartTransport (colourOperations X W) (colourAlgebras X W) f) :
    t.target ≫ colourTuple X W hy ey = colourTuple X W hx ex := by
  have := mono_labelledTuples X (sameCluster_besideModule hy) (besideLabels ey)
  refine (cancel_mono (labelledTuples X (sameCluster_besideModule hy) (besideLabels ey))).1 ?_
  rw [← path_labelledTuples hx hy ex ey h t, reassoc_of% t.ι₁_path, Category.assoc,
    colourTuple_labelledTuples]

include h in
/-- **Transport between Hecke colours with the same labels** keeps the points of the spread
prestack. -/
theorem isTransportedMap_colourSpread :
    IsTransportedMap (colourAlgebras X W) f (Prestack.dgPoints.algebra (spreadPrestack X W ι))
      (colourSpread X W hx hsx ex) (colourSpread X W hy hsy ey) := by
  obtain ⟨t⟩ := exists_partTransport (LanglandsSpectral.leftFibrations_dgPointsOver X W) f
  let τ := colourTuple X W hx ex
  have hstart : ι₀ ≫ t.path ≫ spectralPoint X W ≫ dgPointTuples X W =
      τ ≫ labelledTuples X (sameCluster_besideModule hx) (besideLabels ex) := by
    rw [colourTuple_labelledTuples, reassoc_of% t.ι₀_path]
  have hend := path_labelledTuples hx hy ex ey h t
  have hsee : SeesGraph (t.path ≫ spectralPoint X W) (fst _ _ ≫ τ) := by
    refine seesPoints_of_labels ?_ fun v => Or.inr ?_
    · rw [Category.assoc, Category.assoc]
      exact (path_toAlgebras hx ex t).symm
    · obtain hv | hv := prod_stdSimplex_one_vertex v <;> rw [hv]
      · refine ⟨_, sameCluster_besideModule hx, besideLabels ex, seesGraphs_besideModule hsx,
          (besideLabels ex).surjective, ?_⟩
        have := ConcreteCategory.congr_hom (NatTrans.congr_app hstart (op ⦋0⦌)) v.1
        exact this
      · refine ⟨_, sameCluster_besideModule hy, besideLabels ey, seesGraphs_besideModule hsy,
          (besideLabels ey).surjective, ?_⟩
        have := ConcreteCategory.congr_hom (NatTrans.congr_app hend (op ⦋0⦌)) v.1
        exact this
  have key {M : SSet.{u + 1}} (i : M ⟶ _ ⊗ Δ[1]) :
      SeesGraph (i ≫ t.path ≫ spectralPoint X W) (i ≫ fst _ _ ≫ τ) := by
    rw [SeesGraph, Category.assoc]
    exact hsee.comp i
  refine ⟨t, spreadPoint (t.path ≫ spectralPoint X W) (fst _ _ ≫ τ) hsee, ?_, ?_, ?_⟩
  · rw [spreadPoint_algebra, Category.assoc]
    exact (congrArg (t.path ≫ ·) (spectralPoint_algebras X W)).trans t.path_base
  · have e : ι₀ ≫ t.path ≫ spectralPoint X W = (𝟙 _ ≫ pullback.snd _ _) ≫ spectralPoint X W := by
      rw [reassoc_of% t.ι₀_path, Category.id_comp]
    have e' : ι₀ ≫ fst _ _ ≫ τ = 𝟙 _ ≫ τ := (ι₀_fst_assoc _ _).trans (Category.id_comp _).symm
    exact (spreadPoint_comp _ _ hsee ι₀ (key ι₀)).symm.trans ((spreadPoint_congr _ _ e e').trans
      ((comp_colourSpread X W hx hsx ex (𝟙 _)).trans (Category.id_comp _)))
  · have e : ι₁ ≫ t.path ≫ spectralPoint X W =
        (t.target ≫ pullback.snd _ _) ≫ spectralPoint X W := by
      rw [reassoc_of% t.ι₁_path, Category.assoc]
    have e' : ι₁ ≫ fst _ _ ≫ τ = t.target ≫ colourTuple X W hy ey :=
      (ι₁_fst_assoc _ _).trans (target_colourTuple hx hy ex ey h t).symm
    exact (spreadPoint_comp _ _ hsee ι₁ (key ι₁)).symm.trans ((spreadPoint_congr _ _ e e').trans
      (comp_colourSpread X W hy hsy ey t.target))

end Transport

section Identity

variable (n : ℕ) (b : Bool)

/-- The labels of a colour with one cluster. -/
theorem cluster_oneOperation
    (i j : (FactorisationOperation.colour (oneOperation.{u} n b)).Label) :
    (FactorisationOperation.colour (oneOperation.{u} n b)).cluster i j :=
  trivial

/-- The labels of a colour with one cluster. -/
def oneLabels : (FactorisationOperation.colour (oneOperation.{u} n b)).Label ≃ Labels.{u} n :=
  Equiv.ulift.symm

/-- The tuples over the identity of the colour, beside the module without labels. -/
abbrev besideTuples : (tuplesDeRham X (Labels.{u} n)).points ⟶ (colourTuples X).left :=
  labelledColourTuples X (κ := besideOperation.obj (oneOperation n b))
    (sameCluster_besideModule (cluster_oneOperation n b)) (besideLabels (oneLabels n b))

/-- They are the tuples over the identity of the colour. -/
theorem besideTuples_toOperationTuples :
    besideTuples X n b ≫ colourTuples.toOperationTuples X = oneColourTuples X n b := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)))
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ rfl
    have h : (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1})).app
        (op ⦋0⦌) (nerveEquiv.symm (besideOperation.obj (oneOperation.{u} n b))) =
          ComposableArrows.mk₀ (oneOperation n b) :=
      ComposableArrows.ext₀ rfl
    exact (SSet.const_comp _ _).trans (congrArg SSet.const h)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)))
    rfl

variable {X n b} in
/-- **Every tuple beside the module over the identity of the colour is one of these.** -/
theorem eq_besideTuples {K : SSet.{u + 1}} {σ : K ⟶ (colourTuples X).left}
    {τ : K ⟶ (tuplesDeRham X (Labels.{u} n)).points}
    (h : σ ≫ colourTuples.toOperationTuples X = τ ≫ oneColourTuples X n b)
    (h' : σ ≫ (colourTuples X).hom ≫ fst _ _ =
      SSet.const (nerveEquiv.symm (besideOperation.obj (oneOperation.{u} n b)))) :
    σ = τ ≫ besideTuples X n b := by
  have ha : oneColourTuples X n b ≫ operationTuples.toAlgebras X = (tuplesDeRham X _).proj :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _)
      (isPullback_oneColourTuples X n b).w).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (lift_snd _ _)).trans (Category.comp_id _))))
  have hc : (τ ≫ besideTuples X n b) ≫ (colourTuples X).hom =
      lift (SSet.const (nerveEquiv.symm (besideOperation.obj (oneOperation.{u} n b))))
        (τ ≫ (tuplesDeRham X (Labels.{u} n)).proj) :=
    (Category.assoc _ _ _).trans ((congrArg (τ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((comp_lift _ _ _).trans (congrArg (lift · _) (SSet.comp_const _ _))))
  refine (isPullback_colourTuples_toOperationTuples X).hom_ext
    (h.trans ((congrArg (τ ≫ ·) (besideTuples_toOperationTuples X n b).symm).trans
      (Category.assoc _ _ _).symm)) (Eq.trans (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) hc.symm)
  · exact (Category.assoc _ _ _).trans (h'.trans (lift_fst _ _).symm)
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (lift_snd _ _).symm)
    rw [← colourTuples.toOperationTuples_toAlgebras, reassoc_of% h, ha]

variable {X W n b} in
/-- **Over the identity of a colour with one cluster** the tuple is that of the point. -/
theorem colourTuple_oneOperation
    {τ : operationPoints (colourOperations X W) (oneOperation.{u} n b) ⟶
      (tuplesDeRham X (Labels.{u} n)).points}
    (hτ : τ ≫ oneColourTuples X n b =
      (pullback.snd _ _ ≫ pullback.fst _ _) ≫ (representationPoints X W).hom) :
    colourTuple X W (cluster_oneOperation n b) (oneLabels n b) = τ := by
  have hρ := sameCluster_besideModule (cluster_oneOperation.{u} n b)
  have hm := mono_labelledTuples X hρ (besideLabels (oneLabels n b))
  refine (cancel_mono (labelledTuples X hρ (besideLabels (oneLabels n b)))).1 ?_
  refine (colourTuple_labelledTuples X W (cluster_oneOperation n b) (oneLabels n b)).trans ?_
  let p : operationPoints (colourOperations X W) (oneOperation.{u} n b) ⟶
    (representationPoints X W).left := pullback.snd _ _ ≫ pullback.fst _ _
  let f := p ≫ besidePoints X W
  have hf : f ≫ pullback.snd _ _ = p :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Category.comp_id _))
  have h₁ : (f ≫ keptPointTuple X W) ≫ colourTuples.toOperationTuples X =
      τ ≫ oneColourTuples X n b := by
    rw [hτ, Category.assoc, keptPointTuple_toOperationTuples, ← Category.assoc, hf]
  have h₂ : (f ≫ keptPointTuple X W) ≫ (colourTuples X).hom ≫ fst _ _ =
      SSet.const (nerveEquiv.symm (besideOperation.obj (oneOperation.{u} n b))) := by
    refine (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) ((pullback.lift_fst_assoc _ _ _ _).trans
      (lift_fst _ _))).trans ((Category.assoc _ _ _).trans
        ((congrArg (p ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)))
    have h : (nerveMap besideOperation).app (op ⦋0⦌) (nerveEquiv.symm (oneOperation.{u} n b)) =
        nerveEquiv.symm (besideOperation.obj (oneOperation n b)) := ComposableArrows.ext₀ rfl
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap besideOperation) ?_).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const h)))
    exact (Category.assoc _ _ _).trans (pullback.condition.symm.trans (SSet.comp_const _ _))
  have h₃ : f ≫ representationPointsToLocalSystemPoints X W ≫ (localSystemPoints X W).hom =
      pullback.snd _ _ ≫ spectralPoint X W ≫ dgPointTuples X W := by
    refine Eq.trans ?_ (congrArg (pullback.snd _ _ ≫ ·)
      (pullback.lift_fst_assoc _ _ _ (localSystemPoints X W).hom)).symm
    simp only [f, p, representationPoints.toSpectral, Category.assoc]
  refine h₃.symm.trans ?_
  rw [representationPointsToLocalSystemPoints_hom, ← Category.assoc, eq_besideTuples h₁ h₂,
    Category.assoc, labelledColourTuples_toHecke]

/-- **Over the identity of a Hecke colour** the points of the spread prestack are those of sheaves
on it. -/
theorem colourSpread_oneOperation :
    colourSpread X W (cluster_oneOperation n true) rfl (oneLabels n true) =
      colourPoints.toDgPoints X W n := by
  have hτ := colourTuple_oneOperation (b := true) (colourPoints.toTuples_powerSection X W n)
  refine dgPoints_hom_ext ?_ ((colourSpread_algebra X W (cluster_oneOperation n true) _ _).trans
    (colourPoints.toDgPoints_algebra X W n).symm)
  refine Eq.trans ?_ (colourPoints.toDgPoints_point X W n).symm
  have e := (Category.id_comp _).symm.trans
    (comp_colourSpread X W (cluster_oneOperation n true) rfl (oneLabels n true) (𝟙 _)).symm
  refine (congrArg (· ≫ (Prestack.dgPoints _).ι ≫ fst _ _) e).trans
    ((dgPointFamily_points _ _ _).trans ?_)
  have hw : ((𝟙 _ ≫ pullback.snd _ _) ≫ spectralPoint X W) ≫ pullback.fst _ _ =
      colourPoints.toPoints X W n ≫ representationPoints.toSpectral X W := by
    rw [Category.id_comp, Category.assoc, spectralPoint, pullback.lift_fst]
    exact (Category.assoc _ _ _).symm
  have hσ : ((𝟙 _ ≫ pullback.snd _ _) ≫ spectralPoint X W) ≫ dgPointTuples X W =
      (colourPoints.toPoints X W n ≫ representationPoints.toSpectral X W) ≫
        (localSystemPoints X W).hom :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (localSystemPoints X W).hom) hw)
  have hτ' : 𝟙 _ ≫ colourTuple X W (cluster_oneOperation n true) (oneLabels n true) =
      colourPoints.toTuples X W n := (Category.id_comp _).trans hτ
  have h := seesGraph_colourTuple X W (cluster_oneOperation n true) rfl (oneLabels n true) (𝟙 _)
  have h' : SeesPoints (T := (tuplesDeRham X _).obj) (incidencePoint X _)
      ((colourPoints.toPoints X W n ≫ representationPoints.toSpectral X W) ≫
        (localSystemPoints X W).hom) (colourPoints.toTuples X W n) := by
    rw [← hσ, ← hτ']
    exact h
  exact (restrictToGraphs_left_congr hσ hτ' h h' _
    (Over.homMk (colourPoints.toPoints X W n ≫ representationPoints.toSpectral X W) rfl) hw).trans
      (congrArg CommaMorphism.left (restrictToGraphs_toSpectral (colourPoints.toPoints X W n)
        (colourPoints.toTuples_powerSection X W n).symm rfl h'))

end Identity

end SatakeTheory

end
