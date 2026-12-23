import Canon.Lemmas.LanglandsTheory.Hecke.FibreSpaces
import Canon.Lemmas.LanglandsTheory.SpectralFibration.ModuleTransport
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartTransportComposite
import Canon.Lemmas.SatakeTheory.GivenTransport.TransportedMap
import Canon.Lemmas.SatakeTheory.Tori.Fibres.LabelledTuples
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ModulePoints

/-!
# Spectral points over an operation and their tuples

The spectral points over an operation of Hecke actions whose output has one cluster of labels have a
tuple of points of the curve, and those with the module as output are points of the local systems
with this tuple.  Transport along a map of operations restricts the tuple along the map of labels
and keeps the local system up to homotopy.

## Main definitions and results

* `SatakeTheory.operationTuple`, `SatakeTheory.operationTuple_target`: the tuples.
* `SatakeTheory.moduleTuples`, `SatakeTheory.isTransportedMap_moduleTuples`: the local systems with
  tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsStatement.HeckeActionOperad LanglandsTheory.ModuleLabels LanglandsTheory.SpectralFibration
open LanglandsSpectral (operationPoints PartTransport partSpace partEdge exists_partTransport)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  {ι κ : Type u} {ρ : HeckeOperation.{u}}

section Tuples

variable (hρ : ∀ i j, (outputSlot ρ).SameCluster i j) (e : Fin (outputSlot ρ).labels ≃ ι)

/-- The operation of the tuples of the spectral points over an operation. -/
theorem operationPoints_tuples :
    ((pullback.snd _ _ : operationPoints (dgOperations X W) ρ ⟶ _) ≫ dgPointTuples X W) ≫
      (heckeTuples X).hom ≫ fst _ _ = SSet.const (nerveEquiv.symm ρ) := by
  refine Eq.trans ?_ (pullback.condition.symm.trans (SSet.comp_const _ _))
  simp only [Category.assoc]
  rfl

/-- The tuple of points of the curve of a spectral point over an operation. -/
def operationTuple : operationPoints (dgOperations X W) ρ ⟶ (tuplesDeRham X ι).points :=
  (exists_eq_labelledTuples X hρ e _ (operationPoints_tuples X W)).choose

/-- It is the tuple of the spectral point. -/
theorem operationTuple_labelledTuples :
    operationTuple X W hρ e ≫ labelledTuples X hρ e = pullback.snd _ _ ≫ dgPointTuples X W :=
  (exists_eq_labelledTuples X hρ e _ (operationPoints_tuples X W)).choose_spec

/-- Its algebra is that of the spectral point. -/
theorem operationTuple_proj :
    operationTuple X W hρ e ≫ (tuplesDeRham X ι).proj =
      (pullback.snd _ _ ≫ pullback.snd _ _) ≫ toAnimated k := by
  rw [← labelledTuples_toAlgebras X hρ e, ← Category.assoc, operationTuple_labelledTuples]
  refine Eq.trans ?_ ((congrArg (pullback.snd _ _ ≫ ·) pullback.condition).trans
    (Category.assoc _ _ _).symm)
  simp only [Category.assoc]
  rfl

end Tuples

section Module

variable (hρ : outputSlot ρ = .module) (e : Fin (outputSlot ρ).labels ≃ ι)

include hρ in
/-- The labels of the module form one cluster. -/
theorem sameCluster_of_module (i j : Fin (outputSlot ρ).labels) :
    (outputSlot ρ).SameCluster i j := by
  have h : ∀ {Y : HeckeActionOperad.{u + 1}} (s : Slot Y), s = .module →
      ∀ i j, s.SameCluster i j := by
    rintro _ s rfl i j
    trivial
  exact h _ hρ i j

/-- **The spectral points over an operation with module output as local systems with tuples.** -/
def moduleTuples :
    operationPoints (dgOperations X W) ρ ⟶ Prestack.dgPoints (localSystemsWithTuples X W ι) :=
  modulePoint (pullback.snd _ _) (HasModuleOutput.of_const hρ (operationPoints_tuples X W))
    (operationTuple X W (sameCluster_of_module hρ) e) (operationTuple_proj X W _ e)

/-- They keep the dg algebras. -/
theorem moduleTuples_algebra :
    moduleTuples X W hρ e ≫ Prestack.dgPoints.algebra (localSystemsWithTuples X W ι) =
      operationPoints.base (dgOperations X W) (dgAlgebrasOf X W) ρ :=
  modulePoint_algebra _ _ _ _

end Module

variable {X W} {n : ℕ} {σ : ComposableArrows HeckeActionOperad.{u + 1} n}
  {x y : SubOperation HeckeActionOperad.toFinPtd σ} {f : x ⟶ y}
  (hx : ∀ i j, (outputSlot ((SubOperation.toOperation σ).obj x)).SameCluster i j)
  (hy : ∀ i j, (outputSlot ((SubOperation.toOperation σ).obj y)).SameCluster i j)
  (ex : Fin (outputSlot ((SubOperation.toOperation σ).obj x)).labels ≃ ι)
  (ey : Fin (outputSlot ((SubOperation.toOperation σ).obj y)).labels ≃ κ) {φ : κ → ι}
  (hφ : ∀ i, ex (outputSlotLabel ((SubOperation.toOperation σ).map f) i) = φ (ey i))

include hφ in
/-- **Transport along a map of parts restricts the tuple** along the map of labels. -/
theorem operationTuple_target (t : PartTransport (dgOperations X W) (dgAlgebrasOf X W) f) :
    t.target ≫ operationTuple X W hy ey =
      operationTuple X W hx ex ≫ Prestack.Hom.points (tuplesDiagonal X φ) := by
  have := mono_labelledTuples X hy ey
  have h := labelledTuples_transport X hx ex hy ((SubOperation.toOperation σ).map f)
    (operationTuple X W hx ex) (t.path ≫ dgPointTuples X W) (by
      rw [reassoc_of% t.ι₀_path, operationTuple_labelledTuples]) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, ← LanglandsTheory.Hecke.partEdge_toOperation]
        refine Eq.trans ?_ t.path_toOperation
        simp only [Category.assoc]
        rfl
      · rw [lift_snd, operationTuple_proj, ← Category.assoc, ← Category.assoc]
        refine Eq.trans ?_ (congrArg (· ≫ toAnimated k) t.path_base)
        refine Eq.trans ?_ ((congrArg (t.path ≫ ·) pullback.condition).trans
          (Category.assoc _ _ _).symm)
        simp only [Category.assoc]
        rfl)
  refine (cancel_mono (labelledTuples X hy ey)).1 ?_
  rw [Category.assoc, Category.assoc, operationTuple_labelledTuples, tuplesDiagonal_labelledTuples,
    ← reassoc_of% t.ι₁_path, h]
  exact congrArg (fun l => _ ≫ labelledTuples X hy l) (funext hφ)

/-- A homotopy of families of tuples has module output when its ends have. -/
theorem hasModuleOutput_of_ends {K : SSet.{u + 1}} (H : K ⊗ Δ[1] ⟶ (heckeTuples X).left)
    (h₀ : HasModuleOutput (ι₀ ≫ H)) (h₁ : HasModuleOutput (ι₁ ≫ H)) : HasModuleOutput H := by
  intro v
  obtain hv | hv := prod_stdSimplex_one_vertex v <;> rw [hv]
  exacts [h₀ v.1, h₁ v.1]

section Transport

variable (hx : outputSlot ((SubOperation.toOperation σ).obj x) = .module)
  (hy : outputSlot ((SubOperation.toOperation σ).obj y) = .module)

include hφ in
/-- **Transport along a map of parts keeps the local systems** and restricts the tuples along the
map of labels. -/
theorem isTransportedMap_moduleTuples :
    IsTransportedMap (dgAlgebrasOf X W) f
      (Prestack.dgPoints.algebra (localSystemsWithTuples X W κ))
      (moduleTuples X W hx ex ≫ Prestack.dgPointsMap (tupleChange X W φ))
      (moduleTuples X W hy ey) := by
  obtain ⟨t⟩ := exists_partTransport (leftFibrations_dgPointsOver X W) f
  have hm : HasModuleOutput (t.path ≫ dgPointTuples X W) := by
    refine hasModuleOutput_of_ends _ ?_ ?_
    · rw [reassoc_of% t.ι₀_path]
      exact HasModuleOutput.of_const hx (operationPoints_tuples X W)
    · rw [reassoc_of% t.ι₁_path]
      exact (HasModuleOutput.of_const hy (operationPoints_tuples X W)).comp _
  let τ := operationTuple X W (sameCluster_of_module hx) ex ≫
    Prestack.Hom.points (tuplesDiagonal X φ)
  have hτ : τ ≫ (tuplesDeRham X κ).proj = (pullback.snd _ _ ≫ pullback.snd _ _) ≫ toAnimated k :=
    tuple_diagonal_proj _ _ (operationTuple_proj X W _ ex) φ
  have hτ' : (fst _ Δ[1] ≫ τ) ≫ (tuplesDeRham X κ).proj =
      (t.path ≫ pullback.snd _ _) ≫ toAnimated k := by
    rw [Category.assoc, hτ, ← Category.assoc]
    exact congrArg (· ≫ toAnimated k) t.path_base.symm
  refine ⟨t, modulePoint t.path hm (fst _ _ ≫ τ) hτ', ?_, ?_, ?_⟩
  · rw [modulePoint_algebra]
    exact t.path_base
  · refine (modulePoint_comp t.path hm (fst _ _ ≫ τ) hτ' ι₀ (hm.comp ι₀)).symm.trans
      (Eq.trans ?_ (modulePoint_tupleChange _ _ _ _ φ).symm)
    exact modulePoint_congr _ _ _ _ t.ι₀_path (ι₀_fst_assoc _ _)
  · refine (modulePoint_comp t.path hm (fst _ _ ≫ τ) hτ' ι₁ (hm.comp ι₁)).symm.trans
      (Eq.trans ?_ (modulePoint_comp _ _ _ _ t.target
        ((HasModuleOutput.of_const hy (operationPoints_tuples X W)).comp t.target)))
    exact modulePoint_congr _ _ _ _ t.ι₁_path
      ((ι₁_fst_assoc _ _).trans (operationTuple_target _ _ ex ey hφ t).symm)

end Transport

end SatakeTheory

end
