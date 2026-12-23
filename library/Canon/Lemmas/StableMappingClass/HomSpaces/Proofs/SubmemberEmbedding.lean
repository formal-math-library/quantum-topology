/-
A member contained in another embeds its surface.
-/
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.GenusComponent

/-!
# Members contained in members

If the member of one marking lies in that of another, possibly between other vertices, the
surface of the first is embedded in that of the second, preserving the orientations of the
structures and the embeddings.

## Main results

* `StableMappingClass.HomSpaces.exists_embedding_of_graph_subset`
-/

open Bundle Set Filter Topology Function Module HigherBord CobordismProgram
open StableMappingClass.PositiveBoundary (slice mem_slice_iff)
open StableMappingClass.Classifying (toInfinity toInfinity_injective padTo padTo_injective
  toInfinity_padTo ReferenceEmbedding Marking)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.HomSpaces

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {S' : Type} [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']

/-- **A member inside another embeds the surface.** -/
theorem exists_embedding_of_graph_subset [CompactSpace S] [T2Space S'] [CompactSpace S']
    {A B A' B' : CobObj ComplexModel ComplexFibre 2 0}
    {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) S'}
    (K : Marking A B S) (K' : Marking A' B' S') (ho : IsStructureOriented K.base.graph K.emb o)
    (ho' : IsStructureOriented K'.base.graph K'.emb o')
    (hsub : K.base.graph ⊆ K'.base.graph) :
    ∃ e : S → S', ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e ∧ Injective e ∧ IsClosedEmbedding e ∧
      o.Preserves o' e ∧ ∀ p, toInfinity (K'.emb.toFun (e p)) = toInfinity (K.emb.toFun p) := by
  have hmem : ∀ p, toInfinity (K.emb.toFun p) ∈ range fun q => toInfinity (K'.emb.toFun q) := by
    intro p
    rw [← K'.slice_base (ExtSimplex.vertex 0), mem_slice_iff]
    obtain ⟨z, hz, h⟩ := mem_slice_iff.1
      (show toInfinity (K.emb.toFun p) ∈ slice K.base.graph (ExtSimplex.vertex 0) by
        rw [K.slice_base]; exact mem_range_self p)
    exact ⟨z, hsub hz, h⟩
  choose e he using hmem
  have hei : Injective e := fun p q hpq => K.emb.injective
    (toInfinity_injective ((he p).symm.trans (by rw [hpq]; exact he q)))
  -- a common space
  set N := K.emb.dim + K'.emb.dim
  have hN : K.emb.dim ≤ N := Nat.le_add_right _ _
  have hN' : K'.emb.dim ≤ N := Nat.le_add_left _ _
  set v : S' → (Fin N → ℝ) × ℝ := fun q => padTo K'.emb.dim N (K'.emb.toFun q)
  set u : S → (Fin N → ℝ) × ℝ := fun p => padTo K.emb.dim N (K.emb.toFun p)
  have hve : ∀ p, v (e p) = u p := fun p => toInfinity_injective
    ((toInfinity_padTo hN' _).trans ((he p).trans (toInfinity_padTo hN _).symm))
  have hvs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ v :=
    (padTo K'.emb.dim N).contMDiff.comp K'.emb.contMDiff
  have hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ u :=
    (padTo K.emb.dim N).contMDiff.comp K.emb.contMDiff
  have hvd : ∀ q, HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, (Fin N → ℝ) × ℝ) v q
      ((padTo K'.emb.dim N).comp
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin K'.emb.dim → ℝ) × ℝ) K'.emb.toFun q)) := fun q =>
    (padTo K'.emb.dim N).hasMFDerivAt.comp q
      ((K'.emb.contMDiff q).mdifferentiableAt (by simp)).hasMFDerivAt
  have hud : ∀ p, HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, (Fin N → ℝ) × ℝ) u p
      ((padTo K.emb.dim N).comp
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin K.emb.dim → ℝ) × ℝ) K.emb.toFun p)) := fun p =>
    (padTo K.emb.dim N).hasMFDerivAt.comp p
      ((K.emb.contMDiff p).mdifferentiableAt (by simp)).hasMFDerivAt
  have hec : Continuous e :=
    (hvs.continuous.isClosedEmbedding ((padTo_injective hN').comp K'.emb.injective)).isEmbedding
      |>.continuous_iff.2 (hus.continuous.congr fun p => (hve p).symm)
  have hes : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e := fun p =>
    Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv hvs hus hec hve (by
      rw [(hvd _).mfderiv]
      exact (padTo_injective hN').comp (K'.emb.immersion _))
  refine ⟨e, hes, hei, hec.isClosedEmbedding hei, fun x => ?_, he⟩
  have hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) e x := (hes x).mdifferentiableAt (by simp)
  have hD := hasMFDerivAt_unique ((hvd (e x)).comp x hd.hasMFDerivAt)
    ((hud x).congr_of_eventuallyEq (Eventually.of_forall hve))
  have hinj : Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) e x) := fun w₁ w₂ hw =>
    K.emb.immersion x (padTo_injective hN (by
      have h1 := DFunLike.congr_fun hD w₁
      have h2 := DFunLike.congr_fun hD w₂
      refine h1.symm.trans (Eq.trans ?_ h2)
      exact congrArg (fun t => padTo K'.emb.dim N
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin K'.emb.dim → ℝ) × ℝ) K'.emb.toFun (e x) t)) hw))
  have key : ∀ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      Injective L → Bijective L := fun L hL =>
    ⟨hL, LinearMap.surjective_of_injective (f := L.toLinearMap) hL⟩
  exact preservesAt_of_markings K K' ho ho' hd
    (key _ hinj)
    (Eventually.of_forall he) fun z hz _ => hsub hz

end StableMappingClass.HomSpaces
