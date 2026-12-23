/-
An essential tube inside a torus that is not null-homotopic.
-/
import Canon.Bridge.Proofs.Manifold3.CoreExterior.Irreducible
import Canon.Bridge.Proofs.Manifold3.GraphFilling.MeridianFibre
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Manifold3.TorusDecomposition.Proofs.CompressedTorus

/-!
# Tori that are not null-homotopic

Where a collapsed manifold has a model with a loop that is essential in the manifold, the model
gives a collared torus with such a loop.  In an irreducible manifold without collared tori that
are injective on fundamental groups the torus is compressible, so it bounds a solid torus or lies
in a cell; the latter kills its loops, so it bounds a solid torus, whose core is essential.

## Main results

* `Geometrisation.exists_tube_of_torus`: the tube with essential core.
-/

noncomputable section

open Set Function Topology Metric
open Canon (SolidTorus IsTube)

namespace Geometrisation

/-- A null-homotopic map is trivial on fundamental groups. -/
private theorem map_eq_one_of_nullhomotopic {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (f : C(A, X)) (h : f.Nullhomotopic) (a : A) (g : FundamentalGroup A a) :
    FundamentalGroup.map f a g = 1 := by
  induction g using Path.Homotopic.Quotient.ind with | mk γ => ?_
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap γ
  exact ((FundamentalGroup.representsLoop_fromPath γ ℓ hℓ).map f).eq_one_iff_nullhomotopic.2
    (h.comp_left ℓ)

/-- **An essential tube.** In an irreducible 3-manifold without collared tori injective on
fundamental groups, a collared torus with a loop that is not null-homotopic in the manifold is the
boundary of a tube with essential core. -/
theorem exists_tube_of_torus {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [PathConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (hirr : Manifold3.IsIrreducible M)
    (hnt : ∀ (c : Canon.Torus × ℝ → M) (hc : IsOpenEmbedding c), ¬ Injective (FundamentalGroup.map
      (⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, M)) (1, 1)))
    {e : Canon.Torus × ℝ → M} (he : IsOpenEmbedding e) {a : Canon.Torus}
    {g : FundamentalGroup Canon.Torus a}
    (hne : FundamentalGroup.map (⟨fun t => e (t, 0), he.continuous.comp (by fun_prop)⟩ :
      C(Canon.Torus, M)) a g ≠ 1) :
    ∃ (τ : SolidTorus → M) (hτ : IsTube τ),
      ¬ (Manifold3.CoreExterior.coreLoop hτ).Nullhomotopic ∧
        τ '' range SolidTorus.boundaryMap = range fun t => e (t, 0) := by
  let f : C(Canon.Torus, M) := ⟨fun t => e (t, 0), he.continuous.comp (by fun_prop)⟩
  have hf : ¬ f.Nullhomotopic := fun h => hne (map_eq_one_of_nullhomotopic f h a g)
  rcases NormalSurfaces.CompressedTorus.exists_tube_or_ball hirr he (1, 1) (hnt e he) with
    ⟨τ, hτ, hτb⟩ | ⟨φ, hφ, hφT⟩
  · refine ⟨τ, hτ, fun hcore => hf ?_, hτb⟩
    have hmem : ∀ t, e (t, 0) ∈ range τ := fun t =>
      (hτb.ge.trans (image_subset_range _ _)) (mem_range_self t)
    let E := hτ.isEmbedding.toHomeomorph
    let q : C(Canon.Torus, closedBall (0 : ℂ) 1 × Circle) :=
      ⟨fun t => ((E.symm ⟨e (t, 0), hmem t⟩).2, (E.symm ⟨e (t, 0), hmem t⟩).1), by fun_prop⟩
    let σ : C(closedBall (0 : ℂ) 1 × Circle, M) :=
      ⟨fun p => τ (p.2, p.1), hτ.isEmbedding.continuous.comp (by fun_prop)⟩
    have hcomp : σ.comp q = f := ContinuousMap.ext fun t =>
      congrArg Subtype.val (E.apply_symm_apply ⟨e (t, 0), hmem t⟩)
    obtain ⟨y, hy⟩ := hcore.comp_left ⟨fun t => (q t).2, by fun_prop⟩
    exact ⟨y, hcomp ▸ (Manifold3.GraphFilling.homotopic_core σ q).trans hy⟩
  · refine absurd ?_ hf
    let ψ : C(EuclideanSpace ℝ (Fin 3), M) := ⟨φ, hφ.continuous⟩
    have hmem : ∀ t, e (t, 0) ∈ range φ := fun t => image_subset_range _ _ (hφT (mem_range_self t))
    let q : C(Canon.Torus, EuclideanSpace ℝ (Fin 3)) :=
      ⟨fun t => hφ.isEmbedding.toHomeomorph.symm ⟨e (t, 0), hmem t⟩,
        hφ.isEmbedding.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩
    have hcomp : ψ.comp q = f := ContinuousMap.ext fun t =>
      congrArg Subtype.val (hφ.isEmbedding.toHomeomorph.apply_symm_apply ⟨e (t, 0), hmem t⟩)
    have h := ((id_nullhomotopic (EuclideanSpace ℝ (Fin 3))).comp_right ψ).comp_left q
    rwa [ContinuousMap.comp_id, hcomp] at h

end Geometrisation
