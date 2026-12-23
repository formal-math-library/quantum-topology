import Canon.Lemmas.MicrolocalSheaf.Manifold.Basic
import Canon.Lemmas.MicrolocalSheaf.Manifold.ClosedEmbedding
import Canon.MicrolocalSheaf.SheafQuantization

/-!
# The kernel of the identity

The sheaf `k_Δ` is the direct image along the diagonal of the constant sheaf. Once the constant
sheaf on `M` has micro-support in the zero section, the micro-support of `k_Δ` lies in the
conormal bundle of the diagonal.

## Main results

* `MicrolocalSheaf.diagonalConstantSheafIso`.
* `MicrolocalSheaf.microSupport_diagonalConstantSheaf_subset`.
-/

universe w w' u

open CategoryTheory TopologicalSpace Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace MicrolocalSheaf

variable (k : Type u) [Ring k] (M : Type u) [TopologicalSpace M] [T2Space M]
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (M × M)))]

omit [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (M × M)))] in
/-- The diagonal of a Hausdorff space is a closed embedding. -/
theorem isClosedEmbedding_diag : Topology.IsClosedEmbedding fun x : M => (x, x) := by
  refine ⟨Topology.IsEmbedding.of_leftInverse (f := Prod.fst) (fun _ => rfl) continuous_fst
    (by fun_prop), ?_⟩
  have : (range fun x : M => (x, x)) = diagonal M := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [this]
  exact isClosed_diagonal

/-- The sheaf `k_Δ` is the derived direct image of the constant sheaf. -/
def diagonalConstantSheafIso :
    diagonalConstantSheaf k M ≅ (derivedClosedPushforward k
      (i := (TopCat.ofHom ⟨fun x => (x, x), continuous_id.prodMk continuous_id⟩ : TopCat.of M ⟶ TopCat.of (M × M)))
      (isClosedEmbedding_diag M)).obj ((DerivedCategory.singleFunctor _ 0).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{u} k)).obj
          (ModuleCat.of k k))) :=
  haveI := TopCat.Sheaf.Microlocal.pushforward_preservesFiniteColimits (R := k)
    (i := (TopCat.ofHom ⟨fun x => (x, x), continuous_id.prodMk continuous_id⟩ : TopCat.of M ⟶ TopCat.of (M × M)))
    (isClosedEmbedding_diag M)
  haveI := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k)
    (TopCat.ofHom ⟨fun x => (x, x), continuous_id.prodMk continuous_id⟩ :
      TopCat.of M ⟶ TopCat.of (M × M))).right_adjoint_additive
  (((TopCat.Sheaf.pushforward (ModuleCat.{u} k) _).mapDerivedCategorySingleFunctor 0).app _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H M] [IsManifold I 1 M]

/-- If the constant sheaf has micro-support in the zero section, then the micro-support of `k_Δ`
lies in the conormal bundle of the diagonal. -/
theorem microSupport_diagonalConstantSheaf_subset
    (h : microSupport I ((DerivedCategory.singleFunctor _ 0).obj
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{u} k)).obj
        (ModuleCat.of k k))) ⊆ {p | p.2 = 0}) :
    microSupport (I.prod I) (diagonalConstantSheaf k M) ⊆
      Manifold.conormalBundle (I.prod I) I fun x : M => (x, x) := by
  have hd : ContMDiff I (I.prod I) 1 fun x : M => (x, x) := contMDiff_id.prodMk contMDiff_id
  rw [microSupport_congr (diagonalConstantSheafIso k M)]
  intro q hq
  obtain ⟨⟨x, hx⟩, hq'⟩ := microSupport_derivedClosedPushforward_subset
    (isClosedEmbedding_diag M) hd continuous_fst (fun _ => rfl) _ hq
  refine ⟨x, hx, fun v => ?_⟩
  have e : (q.2 : E × E →L[ℝ] ℝ).comp
      (mfderiv I (I.prod I) (fun x : M => (x, x)) q.proj.1 : E →L[ℝ] E × E) = 0 := h hq'
  rw [← hx] at e
  exact DFunLike.congr_fun e v

end MicrolocalSheaf
