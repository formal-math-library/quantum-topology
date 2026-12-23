import Canon.Lemmas.SatakeTheory.Tori.Fibres.ModuleTuplesDescent
import Canon.Lemmas.SatakeTheory.Tori.Localisation.GraphTuples

/-!
# Spectral points on the formal neighbourhoods of their tuples

A family of spectral points over dg algebras and a family of tuples whose graphs count there give dg
points of the spread prestack.  Over operations with module output they are the restrictions of the
local systems.  Transport from the module to a Hecke colour restricts them along the map of labels.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.spreadPoint`: the dg points of the spread prestack.
* `SatakeTheory.spreadPoint_of_module`: over the module they are restrictions of local systems.
* `SatakeTheory.spreadTuples`, `SatakeTheory.isTransportedMap_spreadTuples`: over a Hecke colour.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsStatement.HeckeActionOperad LanglandsTheory.ModuleLabels LanglandsTheory.SpectralFibration
open LanglandsSpectral (operationPoints PartTransport exists_partTransport)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {ι κ : Type u} {K M : SSet.{u + 1}}

/-- The graphs of a family of tuples count at a family of spectral points. -/
abbrev SeesGraph (P : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k))
    (τ : K ⟶ (tuplesDeRham X ι).points) : Prop :=
  SeesPoints (T := (tuplesDeRham X ι).obj) (incidencePoint X ι) (P ≫ dgPointTuples X W) τ

variable (P : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k))
  (τ : K ⟶ (tuplesDeRham X ι).points) (h : SeesGraph P τ)

/-- The spectral points on the formal neighbourhoods of the tuples. -/
def spreadSystem : K ⟶ (spreadPrestack X W ι).points :=
  (restrictToGraphs h (Over.homMk (U := Over.mk (P ≫ dgPointTuples X W)) (P ≫ pullback.fst _ _)
    (Category.assoc _ _ _))).left

/-- Their tuples. -/
theorem spreadSystem_tuples :
    spreadSystem P τ h ≫ Prestack.Hom.points (spreadProj X W ι) = τ :=
  Over.w (restrictToGraphs h _)

include h in
/-- The tuples lie over the algebras of the spectral points. -/
theorem SeesGraph.proj :
    τ ≫ (tuplesDeRham X ι).proj = (P ≫ pullback.snd _ _) ≫ toAnimated k := by
  refine h.algebras.trans ?_
  refine Eq.trans ?_ ((congrArg (P ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)
  exact (Category.assoc _ _ _).trans (congrArg (P ≫ ·) (Category.assoc _ _ _))

/-- Their algebras. -/
theorem spreadSystem_proj :
    spreadSystem P τ h ≫ (spreadPrestack X W ι).proj = (P ≫ pullback.snd _ _) ≫ toAnimated k := by
  rw [← Prestack.Hom.points_proj (spreadProj X W ι), ← Category.assoc, spreadSystem_tuples]
  exact SeesGraph.proj P τ h

/-- **The dg points of the spread prestack** of a family of spectral points and tuples. -/
def spreadPoint : K ⟶ Prestack.dgPoints (spreadPrestack X W ι) :=
  dgPointFamily (spreadSystem P τ h) (P ≫ pullback.snd _ _) (spreadSystem_proj P τ h)

/-- The dg algebras are those of the spectral points. -/
theorem spreadPoint_algebra :
    spreadPoint P τ h ≫ Prestack.dgPoints.algebra (spreadPrestack X W ι) = P ≫ pullback.snd _ _ :=
  dgPointFamily_algebra _ _ _

/-- The restriction to graphs depends on the spectral points and the tuples alone. -/
theorem restrictToGraphs_left_congr {T : Over (animatedAlgebras k)} {N : Over T.left}
    {i : (Over.map T.hom).obj N ⟶ (schemeDeRham X).obj} {σ σ' : K ⟶ (heckeTuples X).left}
    {τ τ' : K ⟶ T.left} (hσ : σ = σ') (hτ : τ = τ') (h : SeesPoints i σ τ)
    (h' : SeesPoints i σ' τ') (f : Over.mk σ ⟶ localSystemPoints X W)
    (f' : Over.mk σ' ⟶ localSystemPoints X W) (hf : f.left = f'.left) :
    (restrictToGraphs h f).left = (restrictToGraphs h' f').left := by
  subst hσ hτ
  obtain rfl : f = f' := Over.OverMorphism.ext hf
  rfl

/-- The dg points depend on the spectral points and the tuples alone. -/
theorem spreadPoint_congr {P P' : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k)}
    {τ τ' : K ⟶ (tuplesDeRham X ι).points} (h : SeesGraph P τ) (h' : SeesGraph P' τ')
    (e : P = P') (e' : τ = τ') : spreadPoint P τ h = spreadPoint P' τ' h' := by
  subst e e'
  rfl

/-- The dg points are natural in the family. -/
theorem spreadPoint_comp (c : M ⟶ K) (h' : SeesGraph (c ≫ P) (c ≫ τ)) :
    spreadPoint (c ≫ P) (c ≫ τ) h' = c ≫ spreadPoint P τ h := by
  refine dgPoints_hom_ext ?_ ?_
  · rw [Category.assoc, spreadPoint, spreadPoint, dgPointFamily_points, dgPointFamily_points]
    refine Eq.trans ?_ (congrArg CommaMorphism.left (restrictToGraphs_natural h c _))
    exact restrictToGraphs_left_congr (Category.assoc _ _ _) rfl _ _ _ _ (Category.assoc _ _ _)
  · rw [Category.assoc, spreadPoint_algebra, spreadPoint_algebra, Category.assoc]

/-- **With module output they are the restrictions of the local systems.** -/
theorem spreadPoint_of_module (hP : HasModuleOutput (P ≫ dgPointTuples X W))
    (hτ : τ ≫ (tuplesDeRham X ι).proj = (P ≫ pullback.snd _ _) ≫ toAnimated k) :
    spreadPoint P τ h = modulePoint P hP τ hτ ≫ Prestack.dgPointsMap (restrictToTuple X W ι) := by
  have e : moduleWithTuple P hP τ hτ ≫ Prestack.Hom.points (restrictToTuple X W ι) =
      spreadSystem P τ h :=
    congrArg CommaMorphism.left (comap_eq_restrictToGraphs hP h _
      (Over.homMk (U := Over.mk τ) (moduleWithTuple P hP τ hτ) (pullback.lift_snd _ _ _))
      (pullback.lift_fst _ _ _))
  refine Eq.trans ?_ (dgPointFamily_map _ _ (moduleWithTuple_proj P hP τ hτ) _
    ((congrArg (· ≫ _) e).trans (spreadSystem_proj P τ h))).symm
  simp only [e]
  rfl

section Colour

variable (X W) {ρ : HeckeOperation.{u}} (hρ : ∀ i j, (outputSlot ρ).SameCluster i j)
  (hs : SeesGraphs (outputSlot ρ)) (e : Fin (outputSlot ρ).labels ≃ ι)

include hs in
/-- The graphs of the tuples over a Hecke colour count. -/
theorem seesGraph_operationTuple :
    SeesGraph (pullback.snd _ _ : operationPoints (dgOperations X W) ρ ⟶ _)
      (operationTuple X W hρ e) := by
  refine seesPoints_of_labels ?_ fun v => Or.inr ⟨ρ, hρ, e, hs, e.surjective, ?_⟩
  · rw [← operationTuple_labelledTuples X W hρ e, Category.assoc, labelledTuples_toAlgebras]
  · rw [← operationTuple_labelledTuples X W hρ e]
    rfl

/-- **The spectral points over a Hecke colour** as dg points of the spread prestack. -/
def spreadTuples :
    operationPoints (dgOperations X W) ρ ⟶ Prestack.dgPoints (spreadPrestack X W ι) :=
  spreadPoint (pullback.snd _ _) (operationTuple X W hρ e) (seesGraph_operationTuple X W hρ hs e)

/-- They keep the dg algebras. -/
theorem spreadTuples_algebra :
    spreadTuples X W hρ hs e ≫ Prestack.dgPoints.algebra (spreadPrestack X W ι) =
      operationPoints.base (dgOperations X W) (dgAlgebrasOf X W) ρ :=
  spreadPoint_algebra _ _ _

end Colour

section Transport

variable {n : ℕ} {σ : ComposableArrows HeckeActionOperad.{u + 1} n}
  {x y : SubOperation HeckeActionOperad.toFinPtd σ} {f : x ⟶ y}
  (hx : outputSlot ((SubOperation.toOperation σ).obj x) = .module)
  (hy : ∀ i j, (outputSlot ((SubOperation.toOperation σ).obj y)).SameCluster i j)
  (hs : SeesGraphs (outputSlot ((SubOperation.toOperation σ).obj y)))
  (ex : Fin (outputSlot ((SubOperation.toOperation σ).obj x)).labels ≃ ι)
  (ey : Fin (outputSlot ((SubOperation.toOperation σ).obj y)).labels ≃ κ) {φ : κ → ι}
  (hφ : ∀ i, ex (outputSlotLabel ((SubOperation.toOperation σ).map f) i) = φ (ey i))

include hφ in
/-- **Transport from the module to a Hecke colour** restricts the local systems to the formal
neighbourhoods of the tuples, which are restricted along the map of labels. -/
theorem isTransportedMap_spreadTuples :
    IsTransportedMap (dgAlgebrasOf X W) f (Prestack.dgPoints.algebra (spreadPrestack X W κ))
      (moduleTuples X W hx ex ≫
        Prestack.dgPointsMap (tupleChange X W φ ≫ restrictToTuple X W κ))
      (spreadTuples X W hy hs ey) := by
  obtain ⟨t⟩ := exists_partTransport (leftFibrations_dgPointsOver X W) f
  let τ := operationTuple X W (sameCluster_of_module hx) ex ≫
    Prestack.Hom.points (tuplesDiagonal X φ)
  have hτ : τ ≫ (tuplesDeRham X κ).proj = (pullback.snd _ _ ≫ pullback.snd _ _) ≫ toAnimated k :=
    tuple_diagonal_proj _ _ (operationTuple_proj X W _ ex) φ
  have hτ' : (fst _ Δ[1] ≫ τ) ≫ (tuplesDeRham X κ).proj =
      (t.path ≫ pullback.snd _ _) ≫ toAnimated k := by
    rw [Category.assoc, hτ, ← Category.assoc]
    exact congrArg (· ≫ toAnimated k) t.path_base.symm
  have hm : HasModuleOutput (ι₀ ≫ t.path ≫ dgPointTuples X W) := by
    rw [reassoc_of% t.ι₀_path]
    exact HasModuleOutput.of_const hx (operationPoints_tuples X W)
  have hend : ι₁ ≫ t.path ≫ dgPointTuples X W = τ ≫ labelledTuples X hy ey := by
    rw [reassoc_of% t.ι₁_path, ← operationTuple_labelledTuples X W hy ey, ← Category.assoc,
      operationTuple_target _ _ ex ey hφ t]
  have h : SeesGraph t.path (fst _ _ ≫ τ) := by
    refine seesPoints_of_labels ?_ fun v => ?_
    · refine hτ'.trans ((Category.assoc _ _ _).trans ((congrArg (t.path ≫ ·)
        pullback.condition.symm).trans ?_))
      simp only [Category.assoc]
      rfl
    · obtain hv | hv := prod_stdSimplex_one_vertex v <;> rw [hv]
      · exact Or.inl (hm v.1)
      · refine Or.inr ⟨(SubOperation.toOperation σ).obj y, hy, ey, hs, ey.surjective, ?_⟩
        have := ConcreteCategory.congr_hom (NatTrans.congr_app hend (op ⦋0⦌)) v.1
        exact this
  have h₀ : SeesGraph (ι₀ ≫ t.path) (ι₀ ≫ fst _ _ ≫ τ) := by
    rw [SeesGraph, Category.assoc]
    exact h.comp ι₀
  have h₁ : SeesGraph (ι₁ ≫ t.path) (ι₁ ≫ fst _ _ ≫ τ) := by
    rw [SeesGraph, Category.assoc]
    exact h.comp ι₁
  refine ⟨t, spreadPoint t.path (fst _ _ ≫ τ) h, ?_, ?_, ?_⟩
  · rw [spreadPoint_algebra]
    exact t.path_base
  · have hm' := HasModuleOutput.of_const hx (operationPoints_tuples X W)
    have h' : SeesGraph (pullback.snd _ _ : operationPoints (dgOperations X W) _ ⟶ _) τ := by
      rwa [t.ι₀_path, ι₀_fst_assoc] at h₀
    refine (spreadPoint_comp t.path _ h ι₀ h₀).symm.trans (Eq.trans ?_
      ((congrArg (_ ≫ ·) (Prestack.dgPointsMap_comp _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (modulePoint_tupleChange _ _ _ _ φ)))).symm)
    exact (spreadPoint_congr h₀ h' t.ι₀_path (ι₀_fst_assoc _ _)).trans
      (spreadPoint_of_module _ _ h' hm' hτ)
  · have h' : SeesGraph (t.target ≫ pullback.snd _ _)
        (t.target ≫ operationTuple X W hy ey) := by
      rw [SeesGraph, Category.assoc]
      exact (seesGraph_operationTuple X W hy hs ey).comp t.target
    refine (spreadPoint_comp t.path _ h ι₁ h₁).symm.trans (Eq.trans ?_
      (spreadPoint_comp _ _ (seesGraph_operationTuple X W hy hs ey) t.target h'))
    exact spreadPoint_congr h₁ h' t.ι₁_path
      ((ι₁_fst_assoc _ _).trans (operationTuple_target _ _ ex ey hφ t).symm)

end Transport

end SatakeTheory

end
