import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.UniformSpace.AbstractCompletion
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Uniqueness of metric completions

Two complete metric spaces that receive maps with dense range from the same set `X`, inducing the
same distance function on `X`, are isometric by a unique isometry that commutes with the two maps.
So a metric completion of `X`, for a distance function on `X` that may vanish between distinct
points and may take the value `∞`, is determined up to a unique isometry over `X`.

## Main result

* `existsUnique_isometryEquiv_of_denseRange`: the isometry between two completions.
-/

open Set Filter Topology

variable {X Z₁ Z₂ : Type*} [EMetricSpace Z₁] [EMetricSpace Z₂] [CompleteSpace Z₁]
  [CompleteSpace Z₂] {f₁ : X → Z₁} {f₂ : X → Z₂}

/-- **Uniqueness of metric completions.** If the maps `f₁ : X → Z₁` and `f₂ : X → Z₂` into
complete metric spaces have dense range and induce the same distance function on `X`, there is a
unique isometry of `Z₁` onto `Z₂` that carries `f₁` to `f₂`. -/
theorem existsUnique_isometryEquiv_of_denseRange (h₁ : DenseRange f₁) (h₂ : DenseRange f₂)
    (h : ∀ x y, edist (f₁ x) (f₁ y) = edist (f₂ x) (f₂ y)) :
    ∃! φ : Z₁ ≃ᵢ Z₂, ∀ x, φ (f₁ x) = f₂ x := by
  let _ : PseudoEMetricSpace X := PseudoEMetricSpace.induced f₁ inferInstance
  have hi₁ : Isometry f₁ := fun _ _ => rfl
  have hi₂ : Isometry f₂ := fun x y => (h x y).symm
  let pkg₁ : AbstractCompletion X :=
    { space := Z₁
      coe := f₁
      uniformStruct := inferInstance
      complete := inferInstance
      separation := inferInstance
      isUniformInducing := hi₁.isUniformInducing
      dense := h₁ }
  let pkg₂ : AbstractCompletion X :=
    { space := Z₂
      coe := f₂
      uniformStruct := inferInstance
      complete := inferInstance
      separation := inferInstance
      isUniformInducing := hi₂.isUniformInducing
      dense := h₂ }
  have hcoe : ∀ x, pkg₁.compareEquiv pkg₂ (f₁ x) = f₂ x := fun x => pkg₁.compare_coe pkg₂ x
  have hcont : Continuous (pkg₁.compareEquiv pkg₂) :=
    (pkg₁.uniformContinuous_compareEquiv pkg₂).continuous
  have hiso : Isometry (pkg₁.compareEquiv pkg₂) := by
    intro z w
    refine h₁.induction_on₂ (p := fun z w : Z₁ =>
      edist (pkg₁.compareEquiv pkg₂ z) (pkg₁.compareEquiv pkg₂ w) = edist z w) ?_ ?_ z w
    · exact isClosed_eq ((hcont.comp continuous_fst).edist (hcont.comp continuous_snd))
        (continuous_fst.edist continuous_snd)
    · intro x y
      rw [hcoe, hcoe, h]
  refine ⟨IsometryEquiv.mk' (pkg₁.compareEquiv pkg₂) (pkg₁.compareEquiv pkg₂).symm
    (pkg₁.compareEquiv pkg₂).apply_symm_apply hiso, hcoe, fun ψ hψ => ?_⟩
  refine IsometryEquiv.ext fun z => ?_
  refine congrFun (h₁.equalizer ψ.continuous hcont (funext fun x => ?_)) z
  exact (hψ x).trans (hcoe x).symm
