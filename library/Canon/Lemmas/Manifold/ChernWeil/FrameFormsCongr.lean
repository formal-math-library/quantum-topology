/-
The forms of a connection for two vector bundles with the same changes of frames.
-/
import Canon.Lemmas.Manifold.ChernWeil.FrameForms

/-!
# Connections on bundles with the same changes of frames

Two vector bundles over the same cover whose changes of frames agree on the overlaps have the same
connections, given by the same forms.

## Main definition

* `ChernWeil.FrameForms.congr`
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace ChernWeil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold I ∞ B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*}
  {Z Z' : VectorBundleCore ℝ B F ι}

/-- The forms of a connection, for another bundle with the same changes of frames. -/
def FrameForms.congr (A : FrameForms I Z) (h : ∀ i, Z'.baseSet i = Z.baseSet i)
    (h' : ∀ i j, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, Z'.coordChange i j x = Z.coordChange i j x) :
    FrameForms I Z' where
  form := A.form
  contMDiffAt_form i x hx := A.contMDiffAt_form i x (h i ▸ hx)
  form_coordChange i j x hx v z := by
    rw [h i, h j] at hx
    have h1 : Z'.coordChange i j =ᶠ[𝓝 x] Z.coordChange i j :=
      Filter.mem_of_superset (((Z.isOpen_baseSet i).inter (Z.isOpen_baseSet j)).mem_nhds hx) (h' i j)
    rw [show mvfderiv I (Z'.coordChange i j) x = mvfderiv I (Z.coordChange i j) x from h1.mfderiv_eq,
      h' i j x hx]
    exact A.form_coordChange i j x hx v z

end ChernWeil
