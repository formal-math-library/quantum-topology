import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Maps to the model space of a manifold with boundary

A model with corners embeds its model space `H`, such as a half-space, in a vector space `V`. A map
to `H` is smooth, or a smooth embedding onto an open set, when it is so in the coordinates of `V`.

## Main results

* `Published5.contMDiff_of_model`: the smooth maps from the tangent bundle of `H` to `H`.
* `Published5.isSmoothEmbedding_of_model`: the smooth open embeddings of `V` in `H`.
-/

open Manifold Set Topology
open scoped ContDiff

namespace Published5

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H}

/-- A map from the tangent bundle of the model space to the model space is smooth when it is given
in coordinates by a smooth function of the point and the vector. -/
theorem contMDiff_of_model {f : TangentBundle I H → H} {g : V × V → V} (hg : ContDiff ℝ ∞ g)
    (h : ∀ p, I (f p) = g (I p.1, p.2)) : ContMDiff I.tangent I ∞ f := by
  have h1 : ContMDiff I.tangent 𝓘(ℝ, V) ∞ fun p => I (f p) := by
    have h2 : ContMDiff (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, V × V) ∞ fun p : ModelProd H V => (I p.1, p.2) := by
      have := (I.contMDiff.comp contMDiff_fst).prodMk_space
        (contMDiff_snd (I := I) (J := 𝓘(ℝ, V)) (M := H) (N := V) (n := ∞))
      rwa [chartedSpaceSelf_prod] at this
    simp_rw [h]
    exact hg.contMDiff.comp (h2.comp contMDiff_tangentBundleModelSpaceHomeomorph)
  refine contMDiff_iff_target.2 ⟨I.isClosedEmbedding.isEmbedding.continuous_iff.2 h1.continuous,
    fun y => ?_⟩
  rw [extChartAt_self_eq]
  exact h1.contMDiffOn

/-- A map `f` from the model vector space to the model space is a smooth embedding onto an open set
when it is smooth in coordinates and has there a smooth inverse `g` on an open set `O`. -/
theorem isSmoothEmbedding_of_model {f : V → H} {g : V → V} {O : Set V} (hO : IsOpen O)
    (hf : ContDiff ℝ ∞ fun v => I (f v)) (hg : ContDiffOn ℝ ∞ g O) (hfO : ∀ v, I (f v) ∈ O)
    (hgf : ∀ v, g (I (f v)) = v) (hfg : ∀ u ∈ O, I (f (g u)) = u) :
    IsSmoothEmbedding 𝓘(ℝ, V) I ∞ f ∧ IsOpen (range f) := by
  let φ : OpenPartialHomeomorph V V :=
    { toFun := fun v => I (f v)
      invFun := g
      source := univ
      target := O
      map_source' := fun v _ => hfO v
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun v _ => hgf v
      right_inv' := hfg
      open_source := isOpen_univ
      open_target := hO
      continuousOn_toFun := hf.continuous.continuousOn
      continuousOn_invFun := hg.continuousOn }
  have hf' : IsEmbedding f := .of_comp
    (I.isClosedEmbedding.isEmbedding.continuous_iff.2 hf.continuous) I.continuous
    (φ.isOpenEmbedding rfl).isEmbedding
  refine ⟨⟨⟨PUnit, inferInstance, inferInstance, fun x => ?_⟩, hf'⟩, ?_⟩
  · refine IsImmersionAtOfComplement.mk_of_continuousAt hf'.continuous.continuousAt
      (ContinuousLinearEquiv.prodUnique ℝ _ PUnit) φ (.refl H) (mem_univ x) (mem_univ _)
      (OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ hf.contMDiff.contMDiffOn
        hg.contMDiffOn) (IsManifold.subset_maximalAtlas (mem_singleton _)) fun v hv => ?_
    simp only [OpenPartialHomeomorph.extend, mfld_simps] at hv
    exact φ.right_inv hv
  · convert hO.preimage I.continuous
    ext x
    refine ⟨?_, fun hx => ⟨g (I x), I.injective (hfg _ hx)⟩⟩
    rintro ⟨v, rfl⟩
    exact hfO v

end Published5
